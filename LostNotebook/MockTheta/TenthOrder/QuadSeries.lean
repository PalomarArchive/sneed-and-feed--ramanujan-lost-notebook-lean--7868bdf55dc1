/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG
public import LostNotebook.MockTheta.TenthOrder.Dissections
public import LostNotebook.MockTheta.ThirdOrder.Watson

/-!
# Quadratic-Growth Formal Laurent Series, Pole-Free Dual Appell Sums, and Degree-3 Theta Uniqueness

Foundational infrastructure for the tenth-order mock theta master identity:
* `sSum`, `jTheta_neg_mul_appellM_neg_one`, `jTheta_neg_one_mul_sSum_neg_one`.
* `IsQuadSeries`, `evalX`, `conv` (quadratic-growth formal Laurent series in `x` over `LSQ`).
* `thetaDeg3`, `theta_deg3_evalX_eq_basis`, `thetaDeg3_det_ne_zero`, `theta_deg3_evalX_eq_zero`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.HickersonG

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: Pole-Free Dual Appell Sum `sSum` and Jacobi Lambert Bridge -/

private lemma le_natAbs_cast (x : ℤ) : x ≤ (x.natAbs : ℤ) := by omega

private lemma natAbs_mul_self (n : ℤ) : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by
  cases n <;> simp [Int.negSucc_eq]

private lemma neg_natAbs_mul_le (a n : ℤ) : -((a.natAbs : ℤ) * (n.natAbs : ℤ)) ≤ a * n := by
  rw [Int.natCast_natAbs, Int.natCast_natAbs, ← abs_mul]
  exact neg_abs_le (a * n)

private lemma two_mul_triZ (n : ℤ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have h := two_mul_div_two_mul_pred (n + 1)
  rwa [show (n + 1) * (n + 1 - 1) = n * (n + 1) by ring] at h

lemma quad_exp_ge_linear_sSum {Q : ℤ} (hQ : 0 < Q) (a : ℤ) :
    ∃ (B : ℤ) (C : ℕ), ∀ n : ℤ,
      B ≤ Q * (n * (n + 1) / 2) + a * n ∧
      ∀ d : ℤ, d < (n.natAbs : ℤ) - C → d < Q * (n * (n + 1) / 2) + a * n := by
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear hQ (a + Q)
  refine ⟨B, C, fun n ↦ ?_⟩
  have hdiv : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
    have h1 := two_mul_div_two_mul_pred n; have h2 := two_mul_triZ n; linarith
  have heq : Q * (n * (n + 1) / 2) + a * n = jExp Q (a + Q) n := by unfold jExp; rw [hdiv]; ring
  rw [heq]; exact hBC n

lemma isSummableLS_sSum {Q : ℤ} (hQ : 0 < Q) (sx ax : ℤ) :
    IsSummableLS (fun n : ℤ ↦
      qPow (Q * (n * (n + 1) / 2)) * invOneSub (-1) (Q * n) * zSignPow sx n * qPow (ax * n)) := by
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear_sSum hQ ax
  have hz : ∀ n d, d < Q * (n * (n + 1) / 2) + ax * n →
      (qPow (Q * (n * (n + 1) / 2)) * invOneSub (-1) (Q * n) * zSignPow sx n * qPow (ax * n)).coeff d = 0 := by
    intro n d hd
    rw [show qPow (Q * (n * (n + 1) / 2)) * invOneSub (-1) (Q * n) * zSignPow sx n * qPow (ax * n) =
        zSignPow sx n * (qPow (Q * (n * (n + 1) / 2) + ax * n) * invOneSub (-1) (Q * n)) by
          rw [qPow_add]; ring,
      coeff_zSignPow_mul, coeff_qPow_mul,
      coeff_invOneSub_eq_zero_of_lt_zero hm1 _ _ (by omega), mul_zero]
  exact ⟨⟨B, fun n d hd ↦ hz n d (by have := (hBC n).1; omega)⟩,
    fun d ↦ ⟨d.natAbs + C + 1, fun n hn ↦ hz n d ((hBC n).2 d (by omega))⟩⟩

/-- Pole-free dual Appell–Lerch series in `x = s_x q^{a_x}`:
`sSum Q sx ax hQ = ∑_{n ∈ ℤ} q^{Q n(n+1)/2} / (1 + q^{Q n}) · s_x^n q^{a_x n}`. -/
noncomputable def sSum (Q : ℤ) (sx ax : ℤ) (hQ : 0 < Q) : LSQ :=
  lsSum (fun n : ℤ ↦
    qPow (Q * (n * (n + 1) / 2)) * invOneSub (-1) (Q * n) * zSignPow sx n * qPow (ax * n))
    (isSummableLS_sSum hQ sx ax)

/-- **5-line Pole-Removal Identity** from `appellM_change_z` + `appellM_inv`:
for `sx² = 1`, `0 < Q`, and `¬(Q ∣ ax)`,
`j(-s_x q^{a_x}; q^Q) · M(s_x q^{a_x}, Q, -1) = j(-1; q^Q) · sSum Q s_x a_x`. -/
theorem jTheta_neg_mul_appellM_neg_one {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {Q : ℤ} (hQ : 0 < Q) (hnd : ¬ (Q ∣ ax)) :
    jTheta (-sx) ax Q hQ * appellM hsx ax Q (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 hQ =
      jTheta (-1) 0 Q hQ * sSum Q sx ax hQ := by
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hnsx : (-sx) ^ 2 = 1 := by linear_combination hsx
  have hss : sx * (-sx) = -1 := by linear_combination -hsx
  have hcz := appellM_change_z hsx ax hm1 hnsx 0 (-ax) hQ hnd
    (fun ⟨_, hd⟩ ↦ hnd (by simpa using hd)) (fun ⟨hs, _⟩ ↦ by omega)
  have hzero : jTheta (sx * (-1) * (-sx)) (ax + 0 + (-ax)) Q hQ = 0 := by
    rw [show sx * (-1) * (-sx) = 1 by linear_combination hsx, show ax + 0 + (-ax) = 0 by ring,
      jTheta_zero_one hQ]
  rw [hzero, mul_zero] at hcz
  have hj1_ne : jTheta (sx * (-1)) (ax + 0) Q hQ ≠ 0 := by
    rw [mul_neg, mul_one, add_zero]; exact jTheta_ne_zero hnsx ax hQ (fun ⟨_, hd⟩ ↦ hnd hd)
  have hj2_ne : jTheta (sx * (-sx)) (ax + (-ax)) Q hQ ≠ 0 := by
    rw [hss, show ax + (-ax) = 0 by ring]; exact jTheta_ne_zero hm1 0 hQ (fun ⟨h, _⟩ ↦ by omega)
  have hrel : jTheta (-sx) (-ax) Q hQ * appellM hsx ax Q hm1 0 hQ =
      jTheta (-1) 0 Q hQ * appellM hsx ax Q hnsx (-ax) hQ :=
    sub_eq_zero.mp (mul_left_cancel₀ (mul_ne_zero hj1_ne hj2_ne) (by simpa only [mul_zero] using hcz))
  have hjl : jTheta (-sx) (-ax) Q hQ = zC sx * qPow (-ax) * jTheta (-sx) ax Q hQ := by
    simpa [zC_neg] using jTheta_neg hnsx ax hQ
  have hmr : appellM hsx ax Q hnsx (-ax) hQ = zC sx * qPow (-ax) * sSum Q sx ax hQ := by
    have hinv := appellM_inv hsx (-ax) hnsx ax hQ
    rw [neg_neg, hss, zC_neg, zC_one, neg_neg, one_mul, show -ax - ax = -2 * ax by ring] at hinv
    have hshift : appellM hsx (-ax) Q hnsx ax hQ = zC sx * qPow ax * sSum Q sx ax hQ := by
      unfold appellM sSum
      rw [← lsSum_shift (isSummableLS_appellM hsx (-ax) hnsx ax hQ) 1, ← lsSum_mul_left]
      refine lsSum_congr _ _ fun n ↦ ?_
      rw [hss, show -ax + ax + Q * (n + 1 - 1) = Q * n by ring, neg_neg,
        zSignPow_add hsx, zSignPow_one,
        show jExp Q ax (n + 1) = ax + (Q * (n * (n + 1) / 2) + ax * n) by
          unfold jExp; rw [show (n + 1) * (n + 1 - 1) = n * (n + 1) by ring]; ring,
        qPow_add, qPow_add]; ring
    rw [hinv, hshift, show qPow (-2 * ax) * (zC sx * qPow ax * sSum Q sx ax hQ) =
      zC sx * (qPow (-2 * ax) * qPow ax) * sSum Q sx ax hQ by ring,
      qPow_mul_qPow, show -2 * ax + ax = -ax by ring]
  rw [hjl, hmr] at hrel
  have hunit : zC sx * qPow (-ax) ≠ 0 :=
    mul_ne_zero (zC_ne_zero (by intro h; rw [h] at hsx; norm_num at hsx)) (qPow_ne_zero _)
  exact mul_left_cancel₀ hunit (by linear_combination hrel)

/-- At `x = -1`, `sSum Q (-1) 0` equals `kroneckerSum (-1) 0 Q`, and its product with
`j(-1; q^Q)` equals `(q^Q; q^Q)_∞^3` via Jacobi's Lambert series `lambert_phi_neg_sq`. -/
theorem jTheta_neg_one_mul_sSum_neg_one {k : ℕ} (hk : 0 < k) :
    jTheta (-1) 0 (k : ℤ) (by omega) * sSum (k : ℤ) (-1) 0 (by omega) =
      (toLSQ (eulerProdPow ℤ k)) ^ 3 := by
  have hk0 : k ≠ 0 := by omega
  have hQ : (0 : ℤ) < (k : ℤ) := by omega
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h2s : 2 * sSum (k : ℤ) (-1) 0 hQ =
      toLSQ (((negSubst ℤ (ramanujanPhi ℤ)).expand k hk0) ^ 2) := by
    have hlam := congrArg (PowerSeries.expand k hk0) (lambert_phi_neg_sq ℤ)
    rw [map_pow, map_add, map_one, map_mul, map_ofNat] at hlam
    rw [hlam, map_add, map_one, map_mul, show (4 : ℤ⟦X⟧) = ((4 : ℤ) : ℤ⟦X⟧) from rfl, toLSQ_intCast]
    have hterm_sym : ∀ m : ℤ,
        qPow ((k : ℤ) * ((-m) * ((-m) + 1) / 2)) * invOneSub (-1) ((k : ℤ) * (-m)) * zSignPow (-1) (-m) * qPow (0 * (-m)) =
        qPow ((k : ℤ) * (m * (m + 1) / 2)) * invOneSub (-1) ((k : ℤ) * m) * zSignPow (-1) m * qPow (0 * m) := by
      intro m
      rw [zero_mul, zero_mul, qPow_zero, mul_one, mul_one, zSignPow_neg,
        show (k : ℤ) * (-m) = -((k : ℤ) * m) by ring, invOneSub_neg_arg hm1, zC_neg, zC_one, neg_neg, one_mul]
      have hexp : (k : ℤ) * ((-m) * (-m + 1) / 2) + (k : ℤ) * m = (k : ℤ) * (m * (m + 1) / 2) := by
        have h1 := two_mul_triZ m; have h2 := two_mul_triZ (-m)
        have : (-m) * (-m + 1) / 2 + m = m * (m + 1) / 2 := by linarith
        nlinarith
      rw [show qPow ((k : ℤ) * ((-m) * (-m + 1) / 2)) * (qPow ((k : ℤ) * m) * invOneSub (-1) ((k : ℤ) * m)) * zSignPow (-1) m =
          (qPow ((k : ℤ) * ((-m) * (-m + 1) / 2)) * qPow ((k : ℤ) * m)) * invOneSub (-1) ((k : ℤ) * m) * zSignPow (-1) m by ring,
        qPow_mul_qPow, hexp]
    have h0term : (qPow ((k : ℤ) * ((0 : ℤ) * (0 + 1) / 2)) * invOneSub (-1) ((k : ℤ) * 0) *
        zSignPow (-1) 0 * qPow (0 * 0)) = HahnSeries.single 0 (1 / 2 : ℚ) := by
      simp only [zero_mul, Int.zero_ediv, mul_zero, qPow_zero, zSignPow_zero, one_mul, mul_one]
      unfold invOneSub; norm_num
      apply inv_eq_of_mul_eq_one_right
      ext d
      rw [show (2 : LSQ) = zC 2 from rfl, coeff_zC_mul, HahnSeries.coeff_single, HahnSeries.coeff_one]
      split_ifs <;> norm_num
    have hpos_term : ∀ s : ℕ,
        toLSQ (PowerSeries.expand k hk0 ((-1 : ℤ⟦X⟧) ^ (s + 1) * (X : ℤ⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
          PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1)) =
        qPow ((k : ℤ) * (((s + 1 : ℕ) : ℤ) * (((s + 1 : ℕ) : ℤ) + 1) / 2)) *
          invOneSub (-1) ((k : ℤ) * ((s + 1 : ℕ) : ℤ)) * zSignPow (-1) ((s + 1 : ℕ) : ℤ) * qPow (0 * ((s + 1 : ℕ) : ℤ)) := by
      intro s
      have hcc : (1 + (X : ℤ⟦X⟧) ^ (s + 1)).constantCoeff = 1 := by simp
      have hcc' : (1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)).constantCoeff = 1 := by
        rw [← pow_mul]; simp [show k * (s + 1) ≠ 0 by positivity]
      have hexp_inv : PowerSeries.expand k hk0 (PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1) =
          PowerSeries.invOfUnit (1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)) 1 := by
        have h1 := congrArg (PowerSeries.expand k hk0) (mul_invOfUnit_of_eq_one hcc)
        rw [map_mul, map_add, map_one, map_pow, PowerSeries.expand_X] at h1
        calc PowerSeries.expand k hk0 (PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1)
            = PowerSeries.invOfUnit (1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)) 1 *
                ((1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)) *
                  PowerSeries.expand k hk0 (PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1)) := by
                rw [← mul_assoc, invOfUnit_mul_of_eq_one hcc', one_mul]
          _ = _ := by rw [h1, mul_one]
      have hinv_eq : toLSQ (PowerSeries.invOfUnit (1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)) 1) =
          invOneSub (-1) ((k : ℤ) * ((s + 1 : ℕ) : ℤ)) := by
        have h1 : 1 - zC (-1) * qPow ((k : ℤ) * ((s + 1 : ℕ) : ℤ)) =
            toLSQ (1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)) := by
          rw [map_add, map_one, ← pow_mul, toLSQ_X_pow, zC_neg, zC_one, neg_mul, one_mul, sub_neg_eq_add]
          push_cast; rfl
        have hmul : (1 - zC (-1) * qPow ((k : ℤ) * ((s + 1 : ℕ) : ℤ))) *
            toLSQ (PowerSeries.invOfUnit (1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)) 1) = 1 := by
          rw [h1, ← map_mul, mul_invOfUnit_of_eq_one hcc', map_one]
        have hne : ¬ ((-1 : ℤ) = 1 ∧ (k : ℤ) * ((s + 1 : ℕ) : ℤ) = 0) := by omega
        exact mul_left_cancel₀ (oneSub_ne_zero hm1 _ hne) (hmul.trans (mul_invOneSub hm1 _ hne).symm)
      rw [map_mul, map_mul, map_mul, map_mul, hexp_inv, hinv_eq,
        map_pow, map_pow, map_pow, PowerSeries.expand_X, ← pow_mul,
        map_neg, map_one, map_neg, map_one, toLSQ_X_pow,
        show (-1 : LSQ) ^ (s + 1) = zSignPow (-1) ((s + 1 : ℕ) : ℤ) by
          rw [zSignPow_ofNat hm1 (s + 1), zC_neg, zC_one],
        show ((k * ((s + 1) * (s + 2) / 2) : ℕ) : ℤ) =
          (k : ℤ) * (((s + 1 : ℕ) : ℤ) * (((s + 1 : ℕ) : ℤ) + 1) / 2) by rw [Nat.cast_mul]; congr 1,
        zero_mul, qPow_zero, mul_one]; ring
    ext d
    rw [show (2 : LSQ) = zC 2 from rfl, coeff_zC_mul, HahnSeries.coeff_add, coeff_zC_mul]
    set M := d.natAbs + 3
    have hLHS : (sSum (k : ℤ) (-1) 0 hQ).coeff d =
        ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (qPow ((k : ℤ) * (n * (n + 1) / 2)) * invOneSub (-1) ((k : ℤ) * n) *
            zSignPow (-1) n * qPow (0 * n)).coeff d := by
      refine coeff_lsSum_eq_Icc (isSummableLS_sSum hQ (-1) 0) fun n hn ↦ ?_
      rw [zero_mul, qPow_zero, mul_one, mul_comm _ (zSignPow (-1) n), ← mul_assoc,
        mul_comm (zSignPow (-1) n), mul_assoc, coeff_qPow_mul]
      have h1 := two_mul_triZ n
      have hgt : d < (k : ℤ) * (n * (n + 1) / 2) := by
        have hd_le := le_natAbs_cast d
        have hna : (d.natAbs : ℤ) + 4 ≤ (n.natAbs : ℤ) := by omega
        have hnn : 2 * (d + 1) ≤ n * (n + 1) := by
          rcases le_or_gt 0 n with h | h
          · have : (n.natAbs : ℤ) = n := by omega
            nlinarith
          · have : (n.natAbs : ℤ) = -n := by omega
            nlinarith
        have h0 : 0 ≤ n * (n + 1) := by rcases le_or_gt 0 n with h | h <;> nlinarith
        nlinarith
      rw [coeff_zSignPow_mul, coeff_invOneSub_eq_zero_of_lt_zero hm1 _ _ (by omega), mul_zero]
    rw [hLHS]
    have hsplit_sum : ∀ f : ℤ → ℚ,
        ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f n =
          f 0 + ∑ s ∈ Finset.range M, (f ((s + 1 : ℕ) : ℤ) + f (-((s + 1 : ℕ) : ℤ))) := by
      intro f
      induction M with
      | zero => simp
      | succ m ih =>
        have h1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
            insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
          Finset.sum_range_succ]; ring
    rw [hsplit_sum, show ∑ s ∈ Finset.range M,
        ((qPow ((k : ℤ) * (((s + 1 : ℕ) : ℤ) * (((s + 1 : ℕ) : ℤ) + 1) / 2)) *
            invOneSub (-1) ((k : ℤ) * ((s + 1 : ℕ) : ℤ)) * zSignPow (-1) ((s + 1 : ℕ) : ℤ) *
            qPow (0 * ((s + 1 : ℕ) : ℤ))).coeff d +
         (qPow ((k : ℤ) * ((-((s + 1 : ℕ) : ℤ)) * ((-((s + 1 : ℕ) : ℤ)) + 1) / 2)) *
            invOneSub (-1) ((k : ℤ) * (-((s + 1 : ℕ) : ℤ))) * zSignPow (-1) (-((s + 1 : ℕ) : ℤ)) *
            qPow (0 * (-((s + 1 : ℕ) : ℤ)))).coeff d) =
        2 * ∑ s ∈ Finset.range M,
          (toLSQ (PowerSeries.expand k hk0 ((-1 : ℤ⟦X⟧) ^ (s + 1) * (X : ℤ⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
            PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1))).coeff d by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hterm_sym _, hpos_term s]; ring,
      h0term]
    have h0c : (2 : ℚ) * (HahnSeries.single (0 : ℤ) (1 / 2 : ℚ)).coeff d = (1 : LSQ).coeff d := by
      rw [HahnSeries.coeff_single, HahnSeries.coeff_one]; split_ifs <;> norm_num
    have hps_ord : ∀ s : ℕ, ∀ e < s,
        ((-1 : ℤ⟦X⟧) ^ (s + 1) * (X : ℤ⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
          PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1).coeff e = 0 := by
      intro s e he
      rw [show (-1 : ℤ⟦X⟧) ^ (s + 1) * (X : ℤ⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
          PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1 =
          ((-1 : ℤ⟦X⟧) ^ (s + 1) * PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1) *
          (X : ℤ⟦X⟧) ^ ((s + 1) * (s + 2) / 2) by ring]
      have h1 : 2 * ((s + 1) * (s + 2) / 2) = (s + 1) * (s + 2) := by
        have := two_mul_triNat (s + 1); unfold triNat at this; omega
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
    have hRHS_sum : (toLSQ (PowerSeries.expand k hk0 (psSum fun s ↦ (-1 : ℤ⟦X⟧) ^ (s + 1) *
        (X : ℤ⟦X⟧) ^ ((s + 1) * (s + 2) / 2) * PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1))).coeff d =
        ∑ s ∈ Finset.range M,
          (toLSQ (PowerSeries.expand k hk0 ((-1 : ℤ⟦X⟧) ^ (s + 1) * (X : ℤ⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
            PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1))).coeff d := by
      rw [← HahnSeries.coeff_sum, ← map_sum, ← map_sum]
      cases d with
      | negSucc m => rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero m), coeff_toLSQ_neg _ (Int.negSucc_lt_zero m)]
      | ofNat m =>
        change (toLSQ _).coeff (m : ℤ) = (toLSQ _).coeff (m : ℤ)
        rw [coeff_toLSQ_ofNat, coeff_toLSQ_ofNat]; congr 1
        by_cases hdiv : k ∣ m
        · obtain ⟨r, rfl⟩ := hdiv
          rw [PowerSeries.coeff_expand_mul k hk0, PowerSeries.coeff_expand_mul k hk0]
          exact coeff_psSum_eq_sum hps_ord (by
            have := Nat.le_mul_of_pos_left r hk
            have : (Int.ofNat (k * r)).natAbs = k * r := rfl
            dsimp only [M]; omega)
        · rw [PowerSeries.coeff_expand_of_not_dvd k hk0 _ hdiv, PowerSeries.coeff_expand_of_not_dvd k hk0 _ hdiv]
    rw [hRHS_sum]; push_cast; linear_combination h0c
  have hpsi_phi : ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)) ^ 2 = (eulerProd ℤ) ^ 3 := by
    have h2 : negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2 = (eulerProd ℤ) ^ 2 := by
      rw [negSubst_ramanujanPhi_eq_prod ℤ, ← eulerProd_mul_neg ℤ]
      calc eulerProd ℤ * qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * (eulerProd ℤ * qPochhammerInf (-X : ℤ⟦X⟧) X)
          = (eulerProd ℤ) ^ 2 * (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * qPochhammerInf (-X : ℤ⟦X⟧) X) := by ring
        _ = (eulerProd ℤ) ^ 2 := by rw [euler_odd_distinct ℤ, mul_one]
    have hu : IsUnit (eulerProd ℤ * (eulerProdPow ℤ 2) ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [constantCoeff_eulerProd, constantCoeff_eulerProdPow]
    exact hu.mul_left_cancel <| by
      calc (eulerProd ℤ * (eulerProdPow ℤ 2) ^ 2) * (ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)) ^ 2)
          = (eulerProd ℤ * ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2) ^ 2 := by ring
        _ = (eulerProdPow ℤ 2) ^ 2 * ((eulerProd ℤ) ^ 2) ^ 2 := by rw [ramanujanPsi_mul_eulerProd ℤ, h2]
        _ = (eulerProd ℤ * (eulerProdPow ℤ 2) ^ 2) * (eulerProd ℤ) ^ 3 := by ring
  have hexp := congrArg (fun f ↦ toLSQ (PowerSeries.expand k hk0 f)) hpsi_phi
  rw [map_mul, map_pow, map_pow, ← eulerProdPow_eq_expand ℤ hk0, map_mul, map_pow, map_pow] at hexp
  rw [jTheta_psi hk, show 2 * toLSQ ((ramanujanPsi ℤ).expand k hk0) * sSum (k : ℤ) (-1) 0 hQ =
      toLSQ ((ramanujanPsi ℤ).expand k hk0) * (2 * sSum (k : ℤ) (-1) 0 hQ) by ring, h2s, map_pow]
  exact hexp

/-! ### Section 2: Quadratic-Growth Formal Laurent Series in `x` over `LSQ` -/

/-- A sequence `c : ℤ → LSQ` has positive quadratic `q`-order growth:
`∃ β > 0, B, ∀ n d, β * d < n^2 - B → (c n).coeff d = 0`. -/
def IsQuadSeries (c : ℤ → LSQ) : Prop :=
  ∃ (β : ℕ) (B : ℤ), 0 < β ∧ ∀ n d : ℤ, (β : ℤ) * d < n * n - B → (c n).coeff d = 0

lemma IsQuadSeries.bddBelow {c : ℤ → LSQ} (hc : IsQuadSeries c) :
    ∃ B₀ : ℤ, ∀ n d : ℤ, d < B₀ → (c n).coeff d = 0 := by
  obtain ⟨β, B, hβ, h⟩ := hc
  refine ⟨-B.natAbs - 1, fun n d hd ↦ h n d ?_⟩
  have := mul_self_nonneg n; have := le_natAbs_cast B; nlinarith

lemma IsQuadSeries.summable_evalX {c : ℤ → LSQ} (hc : IsQuadSeries c) (sx ax : ℤ) :
    IsSummableLS (fun n : ℤ ↦ c n * zSignPow sx n * qPow (ax * n)) := by
  obtain ⟨β, B, hβ, h⟩ := hc
  set K : ℤ := (β : ℤ) * (ax.natAbs : ℤ) + 1
  have hz : ∀ n d, (β : ℤ) * (d - ax * n) < n * n - B →
      (c n * zSignPow sx n * qPow (ax * n)).coeff d = 0 := fun n d hlt ↦ by
    rw [show c n * zSignPow sx n * qPow (ax * n) = zSignPow sx n * (qPow (ax * n) * c n) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul, h n (d - ax * n) hlt, mul_zero]
  refine ⟨⟨-(B.natAbs : ℤ) - K * K - 1, fun n d hd ↦ hz n d ?_⟩,
    fun d ↦ ⟨β * d.natAbs + B.natAbs + (β * ax.natAbs) ^ 2 + β * ax.natAbs + 4, fun n hn ↦ hz n d ?_⟩⟩
  · have := neg_natAbs_mul_le ax n; have := natAbs_mul_self n
    have := le_natAbs_cast B; have := sq_nonneg ((n.natAbs : ℤ) - K); nlinarith
  · have := neg_natAbs_mul_le ax n; have := natAbs_mul_self n
    have := le_natAbs_cast B; have := le_natAbs_cast d
    have hna : ((β * d.natAbs + B.natAbs + (β * ax.natAbs) ^ 2 + β * ax.natAbs + 4 : ℕ) : ℤ) <
        (n.natAbs : ℤ) := by exact_mod_cast hn
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hna
    have : 0 ≤ ((β : ℤ) * (ax.natAbs : ℤ)) ^ 2 := sq_nonneg _
    have : 0 ≤ (β : ℤ) * (d.natAbs : ℤ) := by positivity
    have : 0 ≤ (B.natAbs : ℤ) := by positivity
    have : 0 ≤ (β : ℤ) * (ax.natAbs : ℤ) := by positivity
    have : 2 * (n.natAbs : ℤ) ≤ (n.natAbs : ℤ) * ((n.natAbs : ℤ) - (β : ℤ) * (ax.natAbs : ℤ)) := by nlinarith
    nlinarith

/-- Evaluate a quadratic-growth Laurent series in `x` at `x = s_x q^{a_x}`. -/
noncomputable def evalX (c : ℤ → LSQ) (hc : IsQuadSeries c) (sx ax : ℤ) : LSQ :=
  lsSum (fun n : ℤ ↦ c n * zSignPow sx n * qPow (ax * n)) (hc.summable_evalX sx ax)

lemma IsQuadSeries.zero : IsQuadSeries (fun _ ↦ (0 : LSQ)) :=
  ⟨1, 0, by omega, fun _ _ _ ↦ by simp⟩

lemma IsQuadSeries.add {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) :
    IsQuadSeries (fun n ↦ c₁ n + c₂ n) := by
  obtain ⟨β₁, B₁, hβ₁, hc₁⟩ := h₁
  obtain ⟨β₂, B₂, hβ₂, hc₂⟩ := h₂
  set β := max β₁ β₂
  set B := max (B₁.natAbs : ℤ) (B₂.natAbs : ℤ)
  have hlt : ∀ {β' : ℕ} {B' : ℤ} (n d : ℤ), 0 < β' → β' ≤ β → B' ≤ B →
      (β : ℤ) * d < n * n - (B * (β : ℤ) + B) → (β' : ℤ) * d < n * n - B' := by
    intro β' B' n d hβ' hβle hBle hd
    have := mul_self_nonneg n
    have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_left (B₁.natAbs : ℤ) (B₂.natAbs : ℤ))
    have hβ'le : (β' : ℤ) ≤ (β : ℤ) := by exact_mod_cast hβle
    rcases le_or_gt 0 d with hd0 | hd0
    · nlinarith
    · rcases lt_or_ge d (-B) with hdB | hdB <;> nlinarith
  refine ⟨β, B * (β : ℤ) + B, by omega, fun n d hd ↦ ?_⟩
  rw [HahnSeries.coeff_add,
    hc₁ n d (hlt n d hβ₁ (le_max_left _ _) (le_trans (le_natAbs_cast B₁) (le_max_left _ _)) hd),
    hc₂ n d (hlt n d hβ₂ (le_max_right _ _) (le_trans (le_natAbs_cast B₂) (le_max_right _ _)) hd),
    add_zero]

lemma IsQuadSeries.neg {c : ℤ → LSQ} (hc : IsQuadSeries c) :
    IsQuadSeries (fun n ↦ -c n) := by
  obtain ⟨β, B, hβ, h⟩ := hc
  exact ⟨β, B, hβ, fun n d hd ↦ by rw [HahnSeries.coeff_neg, h n d hd, neg_zero]⟩

lemma IsQuadSeries.sub {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) :
    IsQuadSeries (fun n ↦ c₁ n - c₂ n) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

lemma IsQuadSeries.smul_lsq (f : LSQ) {c : ℤ → LSQ} (hc : IsQuadSeries c) :
    IsQuadSeries (fun n ↦ f * c n) := by
  obtain ⟨Bc, hBc⟩ := hc.bddBelow
  obtain ⟨β, B, hβ, h⟩ := hc
  obtain ⟨Bf, hBf⟩ : ∃ Bf : ℤ, ∀ e < Bf, f.coeff e = 0 := by
    by_cases hne : f.support.Nonempty
    · exact ⟨f.isPWO_support.isWF.min hne, fun e he ↦
        by_contra fun hc0 ↦ not_le.mpr he (f.isPWO_support.isWF.min_le hne hc0)⟩
    · exact ⟨0, fun e _ ↦ by_contra fun hc0 ↦ hne ⟨e, hc0⟩⟩
  refine ⟨β, B - (β : ℤ) * Bf, hβ, fun n d hd ↦ ?_⟩
  rw [coeff_mul_eq_sum_Icc f (c n) hBf (hBc n) d]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  simp only [Finset.mem_Icc] at he
  rw [h n (d - e) (by nlinarith), mul_zero]

lemma IsQuadSeries.shift (s : ℤ) {c : ℤ → LSQ} (hc : IsQuadSeries c) :
    IsQuadSeries (fun n ↦ qPow (s * n) * c n) := by
  obtain ⟨β, B, hβ, h⟩ := hc
  refine ⟨2 * β, 2 * B + (β : ℤ) * (β : ℤ) * (s.natAbs : ℤ) * (s.natAbs : ℤ) + 1, by omega,
    fun n d hd ↦ ?_⟩
  rw [coeff_qPow_mul]
  apply h n (d - s * n)
  have := neg_natAbs_mul_le s n; have := natAbs_mul_self n
  have := sq_nonneg ((n.natAbs : ℤ) - (β : ℤ) * (s.natAbs : ℤ))
  rw [Nat.cast_mul, Nat.cast_ofNat] at hd; nlinarith

lemma IsQuadSeries.mulX (k : ℤ) {c : ℤ → LSQ} (hc : IsQuadSeries c) :
    IsQuadSeries (fun n ↦ c (n - k)) := by
  obtain ⟨β, B, hβ, h⟩ := hc
  refine ⟨2 * β, 2 * B + 2 * k * k + 1, by omega, fun n d hd ↦ h (n - k) d ?_⟩
  have := sq_nonneg (n - 2 * k); push_cast at hd; nlinarith

lemma IsQuadSeries.summable_conv {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂)
    (n : ℤ) : IsSummableLS (fun k : ℤ ↦ c₁ k * c₂ (n - k)) := by
  obtain ⟨L₁, hL₁⟩ := h₁.bddBelow
  obtain ⟨L₂, hL₂⟩ := h₂.bddBelow
  obtain ⟨β₁, B₁, hβ₁, hc₁⟩ := h₁
  obtain ⟨β₂, B₂, hβ₂, hc₂⟩ := h₂
  refine ⟨⟨L₁ + L₂, fun k d hd ↦ ?_⟩, fun d ↦ ?_⟩
  · rw [coeff_mul_eq_sum_Icc (c₁ k) (c₂ (n - k)) (hL₁ k) (hL₂ (n - k)) d]
    exact Finset.sum_eq_zero fun e he ↦ by simp only [Finset.mem_Icc] at he; omega
  · set M : ℕ := (β₁ + β₂) * d.natAbs + B₁.natAbs + B₂.natAbs + (β₁ + β₂) * (L₁.natAbs + L₂.natAbs) + 4
    refine ⟨M, fun k hk ↦ ?_⟩
    rw [coeff_mul_eq_sum_Icc (c₁ k) (c₂ (n - k)) (hL₁ k) (hL₂ (n - k)) d]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    simp only [Finset.mem_Icc] at he
    have := natAbs_mul_self k; have := le_natAbs_cast B₁; have := le_natAbs_cast d
    have hkM : (M : ℤ) < (k.natAbs : ℤ) := by exact_mod_cast hk
    have hM_def : (M : ℤ) = ((β₁ : ℤ) + (β₂ : ℤ)) * (d.natAbs : ℤ) + (B₁.natAbs : ℤ) + (B₂.natAbs : ℤ) +
        ((β₁ : ℤ) + (β₂ : ℤ)) * ((L₁.natAbs : ℤ) + (L₂.natAbs : ℤ)) + 4 := by
      dsimp only [M]; push_cast; ring
    have he_le : e ≤ (d.natAbs : ℤ) + (L₂.natAbs : ℤ) := by omega
    have hlt1 : (β₁ : ℤ) * e < k * k - B₁ := by
      have : (β₁ : ℤ) * e ≤ (M : ℤ) := by rcases le_or_gt 0 e with he0 | he0 <;> nlinarith
      nlinarith
    rw [hc₁ k e hlt1, zero_mul]

/-- Cauchy product `(c₁ * c₂)_n = ∑_{k ∈ ℤ} c₁ k * c₂ (n - k)` of quadratic-growth series. -/
noncomputable def conv (c₁ c₂ : ℤ → LSQ) (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂)
    (n : ℤ) : LSQ :=
  lsSum (fun k : ℤ ↦ c₁ k * c₂ (n - k)) (h₁.summable_conv h₂ n)

lemma IsQuadSeries.conv {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) :
    IsQuadSeries (conv c₁ c₂ h₁ h₂) := by
  obtain ⟨L₁, hL₁⟩ := h₁.bddBelow
  obtain ⟨L₂, hL₂⟩ := h₂.bddBelow
  have ⟨β₁, B₁, hβ₁, hc₁⟩ := h₁
  have ⟨β₂, B₂, hβ₂, hc₂⟩ := h₂
  set β : ℕ := β₁ + β₂
  set B : ℤ := (β : ℤ) * ((B₁.natAbs : ℤ) + (B₂.natAbs : ℤ))
  refine ⟨β, B, by omega, fun n d hd ↦ ?_⟩
  have hterm0 : ∀ k : ℤ, (c₁ k * c₂ (n - k)).coeff d = 0 := by
    intro k
    rw [coeff_mul_eq_sum_Icc (c₁ k) (c₂ (n - k)) (hL₁ k) (hL₂ (n - k)) d]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases h1 : (β₁ : ℤ) * e < k * k - B₁
    · rw [hc₁ k e h1, zero_mul]
    · have h2 : (β₂ : ℤ) * (d - e) < (n - k) * (n - k) - B₂ := by
        by_contra hge
        have h1' : k * k - B₁ ≤ (β₁ : ℤ) * e := not_lt.mp h1
        have h2' : (n - k) * (n - k) - B₂ ≤ (β₂ : ℤ) * (d - e) := not_lt.mp hge
        have hcs := sq_nonneg ((β₂ : ℤ) * k - (β₁ : ℤ) * (n - k))
        have hB1 := le_natAbs_cast B₁; have hB2 := le_natAbs_cast B₂
        have hβcast : (β : ℤ) = (β₁ : ℤ) + (β₂ : ℤ) := by dsimp only [β]; push_cast; ring
        have hB_in : (β₂ : ℤ) * B₁ + (β₁ : ℤ) * B₂ ≤
            (β₁ : ℤ) * (β₂ : ℤ) * ((B₁.natAbs : ℤ) + (B₂.natAbs : ℤ)) := by
          have : (1 : ℤ) ≤ (β₁ : ℤ) := by omega
          have : (1 : ℤ) ≤ (β₂ : ℤ) := by omega
          have ha : (β₂ : ℤ) * B₁ ≤ (β₂ : ℤ) * ((β₁ : ℤ) * (B₁.natAbs : ℤ)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [Int.natCast_nonneg B₁.natAbs]) (by positivity)
          have hb : (β₁ : ℤ) * B₂ ≤ (β₁ : ℤ) * ((β₂ : ℤ) * (B₂.natAbs : ℤ)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [Int.natCast_nonneg B₂.natAbs]) (by positivity)
          linarith
        have hmul_hd : (β₁ : ℤ) * (β₂ : ℤ) * ((β : ℤ) * d) <
            (β₁ : ℤ) * (β₂ : ℤ) * (n * n - B) := mul_lt_mul_of_pos_left hd (by positivity)
        have hB_est : ((β₁ : ℤ) + (β₂ : ℤ)) * ((β₂ : ℤ) * B₁ + (β₁ : ℤ) * B₂) ≤
            (β₁ : ℤ) * (β₂ : ℤ) * B := by
          have := mul_le_mul_of_nonneg_left hB_in (by positivity : (0 : ℤ) ≤ (β₁ : ℤ) + (β₂ : ℤ))
          dsimp only [B]; rw [hβcast]; linarith
        have hcomb : ((β₁ : ℤ) + (β₂ : ℤ)) * ((β₂ : ℤ) * (k * k - B₁) + (β₁ : ℤ) * ((n - k) * (n - k) - B₂)) ≤
            ((β₁ : ℤ) + (β₂ : ℤ)) * ((β₂ : ℤ) * ((β₁ : ℤ) * e) + (β₁ : ℤ) * ((β₂ : ℤ) * (d - e))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left h1' (by positivity))
              (mul_le_mul_of_nonneg_left h2' (by positivity))) (by positivity)
        rw [hβcast] at hmul_hd; nlinarith
      rw [hc₂ (n - k) (d - e) h2, mul_zero]
  unfold TenthOrder.conv
  rw [coeff_lsSum_eq_Icc (h₁.summable_conv h₂ n) (M := 0) (fun k _ ↦ hterm0 k)]
  simp [hterm0]

lemma evalX_congr {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂)
    (h : ∀ n, c₁ n = c₂ n) (sx ax : ℤ) :
    evalX c₁ h₁ sx ax = evalX c₂ h₂ sx ax :=
  lsSum_congr _ _ fun n ↦ by rw [h n]

lemma evalX_add {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (sx ax : ℤ) :
    evalX (fun n ↦ c₁ n + c₂ n) (h₁.add h₂) sx ax = evalX c₁ h₁ sx ax + evalX c₂ h₂ sx ax := by
  unfold evalX
  rw [← lsSum_add (h₁.summable_evalX sx ax) (h₂.summable_evalX sx ax)]
  exact lsSum_congr _ _ fun n ↦ by ring

lemma evalX_sub {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (sx ax : ℤ) :
    evalX (fun n ↦ c₁ n - c₂ n) (h₁.sub h₂) sx ax = evalX c₁ h₁ sx ax - evalX c₂ h₂ sx ax := by
  unfold evalX
  rw [← lsSum_sub (h₁.summable_evalX sx ax) (h₂.summable_evalX sx ax)]
  exact lsSum_congr _ _ fun n ↦ by ring

lemma evalX_smul_lsq (f : LSQ) {c : ℤ → LSQ} (hc : IsQuadSeries c) (sx ax : ℤ) :
    evalX (fun n ↦ f * c n) (hc.smul_lsq f) sx ax = f * evalX c hc sx ax := by
  unfold evalX
  rw [← lsSum_mul_left f (hc.summable_evalX sx ax)]
  exact lsSum_congr _ _ fun n ↦ by ring

lemma evalX_mulX (k : ℤ) {c : ℤ → LSQ} (hc : IsQuadSeries c) {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) :
    evalX (fun n ↦ c (n - k)) (hc.mulX k) sx ax =
      zSignPow sx k * qPow (ax * k) * evalX c hc sx ax := by
  unfold evalX
  rw [← lsSum_shift ((hc.mulX k).summable_evalX sx ax) k, ← lsSum_mul_left]
  refine lsSum_congr _ _ fun n ↦ ?_
  rw [show n + k - k = n by ring, zSignPow_add hsx, show ax * (n + k) = ax * n + ax * k by ring,
    qPow_add]; ring

lemma evalX_conv {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂)
    {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) :
    evalX (conv c₁ c₂ h₁ h₂) (h₁.conv h₂) sx ax = evalX c₁ h₁ sx ax * evalX c₂ h₂ sx ax := by
  obtain ⟨L₁, hL₁⟩ := (h₁.summable_evalX sx ax).bddBelow
  obtain ⟨L₂, hL₂⟩ := (h₂.summable_evalX sx ax).bddBelow
  obtain ⟨E₁, hE₁⟩ := h₁.bddBelow
  obtain ⟨E₂, hE₂⟩ := h₂.bddBelow
  have hlow : ∀ {c : ℤ → LSQ} (hc : IsQuadSeries c) {L : ℤ},
      (∀ n e, e < L → (c n * zSignPow sx n * qPow (ax * n)).coeff e = 0) →
      ∀ e < L, (evalX c hc sx ax).coeff e = 0 := fun hc _ hL e he ↦ by
    unfold evalX
    rw [coeff_lsSum_eq_Icc _ (M := 0) (fun n _ ↦ hL n e he)]
    simpa only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton] using hL 0 e he
  ext d
  obtain ⟨N₀, hN₀⟩ := ((h₁.conv h₂).summable_evalX sx ax).finCutoff d
  have ⟨β₁, B₁, hβ₁, hc₁⟩ := h₁
  have ⟨β₂, B₂, hβ₂, hc₂⟩ := h₂
  set A : ℤ := (ax.natAbs : ℤ)
  set Dmax : ℕ := d.natAbs + L₁.natAbs + L₂.natAbs + E₁.natAbs + E₂.natAbs
  set M : ℕ := N₀ + (β₁ + β₂) * Dmax + B₁.natAbs + B₂.natAbs +
      ((β₁ + β₂) * ax.natAbs) ^ 2 + (β₁ + β₂) * ax.natAbs + 6
  set K : ℕ := 2 * M + 2
  have hbound : ∀ (β : ℕ) (B : ℤ) (c : ℤ → LSQ),
      0 < β → (∀ u v, (β : ℤ) * v < u * u - B → (c u).coeff v = 0) →
      β ≤ β₁ + β₂ → B.natAbs ≤ B₁.natAbs + B₂.natAbs →
      ∀ (u v : ℤ), M < u.natAbs → v ≤ (Dmax : ℤ) →
      (c u * zSignPow sx u * qPow (ax * u)).coeff v = 0 := by
    intro β B c hβ hc hβle hBle u v hu hv
    rw [show c u * zSignPow sx u * qPow (ax * u) = zSignPow sx u * (qPow (ax * u) * c u) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    have hlt : (β : ℤ) * (v - ax * u) < u * u - B := by
      have := neg_natAbs_mul_le ax u; have := natAbs_mul_self u; have := le_natAbs_cast B
      have huM : (M : ℤ) < (u.natAbs : ℤ) := by exact_mod_cast hu
      have hM_nat : β * Dmax + B.natAbs + (β * ax.natAbs) ^ 2 + β * ax.natAbs + 6 ≤ M := by
        have h1 := Nat.mul_le_mul_right Dmax hβle
        have h2 := Nat.mul_le_mul_right ax.natAbs hβle
        have h3 := Nat.pow_le_pow_left h2 2
        dsimp only [M]; omega
      have hM_ge : ((β * Dmax + B.natAbs + (β * ax.natAbs) ^ 2 + β * ax.natAbs + 6 : ℕ) : ℤ) ≤ (M : ℤ) := by
        exact_mod_cast hM_nat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hM_ge
      have : 0 ≤ (β : ℤ) * (Dmax : ℤ) := by positivity
      have : 0 ≤ (B.natAbs : ℤ) := by positivity
      have : 0 ≤ ((β : ℤ) * (ax.natAbs : ℤ)) ^ 2 := sq_nonneg _
      have : 0 ≤ (β : ℤ) * (ax.natAbs : ℤ) := by positivity
      have hv_mul : (β : ℤ) * v ≤ (β : ℤ) * (Dmax : ℤ) := mul_le_mul_of_nonneg_left hv (by positivity)
      have h3 : 2 * (u.natAbs : ℤ) ≤ (u.natAbs : ℤ) * ((u.natAbs : ℤ) - (β : ℤ) * (ax.natAbs : ℤ)) := by nlinarith
      nlinarith
    rw [hc u (v - ax * u) hlt, mul_zero]
  have hD : (Dmax : ℤ) = (d.natAbs : ℤ) + (L₁.natAbs : ℤ) + (L₂.natAbs : ℤ) + (E₁.natAbs : ℤ) + (E₂.natAbs : ℤ) := by
    dsimp only [Dmax]; simp only [Nat.cast_add]
  have hrew_prod : ∀ k m : ℤ, c₁ k * c₂ m * zSignPow sx (k + m) * qPow (ax * (k + m)) =
      (c₁ k * zSignPow sx k * qPow (ax * k)) * (c₂ m * zSignPow sx m * qPow (ax * m)) := fun k m ↦ by
    rw [zSignPow_add hsx, show ax * (k + m) = ax * k + ax * m by ring, qPow_add]; ring
  have hterm_small : ∀ (k m : ℤ), (M < k.natAbs ∨ M < m.natAbs) →
      (c₁ k * c₂ m * zSignPow sx (k + m) * qPow (ax * (k + m))).coeff d = 0 := by
    intro k m hbig
    rw [hrew_prod, coeff_mul_eq_sum_Icc _ _ (hL₁ k) (hL₂ m) d]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    simp only [Finset.mem_Icc] at he
    rcases hbig with hk | hm
    · rw [hbound β₁ B₁ c₁ hβ₁ hc₁ (by omega) (by omega) k e hk (by omega), zero_mul]
    · rw [hbound β₂ B₂ c₂ hβ₂ hc₂ (by omega) (by omega) m (d - e) hm (by omega), mul_zero]
  have hLHS : (evalX (conv c₁ c₂ h₁ h₂) (h₁.conv h₂) sx ax).coeff d =
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (c₁ k * c₂ (n - k) * zSignPow sx n * qPow (ax * n)).coeff d := by
    unfold evalX
    rw [coeff_lsSum_eq_Icc _ (M := K) (fun n hn ↦ hN₀ n (by omega))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    unfold TenthOrder.conv
    rw [show lsSum (fun k ↦ c₁ k * c₂ (n - k)) _ * zSignPow sx n * qPow (ax * n) =
        zSignPow sx n * (qPow (ax * n) * lsSum (fun k ↦ c₁ k * c₂ (n - k)) _) by ring,
      ← lsSum_mul_left, ← lsSum_mul_left,
      coeff_lsSum_eq_Icc _ (M := K) (fun k hk ↦ by
        rw [show zSignPow sx n * (qPow (ax * n) * (c₁ k * c₂ (n - k))) =
            c₁ k * c₂ (n - k) * zSignPow sx (k + (n - k)) * qPow (ax * (k + (n - k))) by
              rw [add_sub_cancel]; ring]
        exact hterm_small k (n - k) (Or.inl (by omega)))]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
  have hRHS : (evalX c₁ h₁ sx ax * evalX c₂ h₂ sx ax).coeff d =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (c₁ k * c₂ m * zSignPow sx (k + m) * qPow (ax * (k + m))).coeff d := by
    rw [coeff_mul_eq_sum_Icc _ _ (hlow h₁ hL₁) (hlow h₂ hL₂) d]
    rw [Finset.sum_congr rfl fun e he ↦ by
      simp only [Finset.mem_Icc] at he
      rw [show (evalX c₁ h₁ sx ax).coeff e = ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (c₁ k * zSignPow sx k * qPow (ax * k)).coeff e from
            coeff_lsSum_eq_Icc _ (M := M) fun k hk ↦ hbound β₁ B₁ c₁ hβ₁ hc₁ (by omega) (by omega) k e hk (by omega),
          show (evalX c₂ h₂ sx ax).coeff (d - e) = ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (c₂ m * zSignPow sx m * qPow (ax * m)).coeff (d - e) from
            coeff_lsSum_eq_Icc _ (M := M) fun m hm ↦ hbound β₂ B₂ c₂ hβ₂ hc₂ (by omega) (by omega) m (d - e) hm (by omega)]]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← coeff_mul_eq_sum_Icc _ _ (hL₁ k) (hL₂ m) d, ← hrew_prod]
  rw [hLHS, hRHS]
  let S₁ := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let S₂ := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
  let F : ℤ × ℤ → ℚ := fun p ↦ (c₁ p.2 * c₂ (p.1 - p.2) * zSignPow sx p.1 * qPow (ax * p.1)).coeff d
  rw [show (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (c₁ k * c₂ (n - k) * zSignPow sx n * qPow (ax * n)).coeff d) = ∑ p ∈ S₂, F p by
        simp only [S₂, F, Finset.sum_product],
      show (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (c₁ k * c₂ m * zSignPow sx (k + m) * qPow (ax * (k + m))).coeff d) =
        ∑ p ∈ S₁.image (fun q : ℤ × ℤ ↦ (q.1 + q.2, q.1)), F p by
        rw [Finset.sum_image (by rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; ext <;> omega)]
        simp only [S₁, F, Finset.sum_product, add_sub_cancel_left]]
  symm
  refine Finset.sum_subset (fun p hp ↦ ?_) (fun ⟨n, k⟩ _ hnot ↦ ?_)
  · obtain ⟨⟨k, m⟩, hkm, rfl⟩ := Finset.mem_image.mp hp
    simp only [S₁, S₂, Finset.mem_product, Finset.mem_Icc] at hkm ⊢; omega
  · have hbig : M < k.natAbs ∨ M < (n - k).natAbs := by
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_image.mpr ⟨(k, n - k), by simp only [S₁, Finset.mem_product, Finset.mem_Icc]; omega, by simp⟩)
    simpa only [F, add_sub_cancel] using hterm_small k (n - k) hbig

/-! ### Section 3: Algebraic `conv` Laws (Shift & `mulX`) -/

lemma conv_shift (s : ℤ) {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (n : ℤ) :
    qPow (s * n) * conv c₁ c₂ h₁ h₂ n =
      conv (fun k ↦ qPow (s * k) * c₁ k) (fun k ↦ qPow (s * k) * c₂ k)
        (h₁.shift s) (h₂.shift s) n := by
  unfold TenthOrder.conv
  rw [← lsSum_mul_left]
  exact lsSum_congr _ _ fun k ↦ by rw [show s * n = s * k + s * (n - k) by ring, qPow_add]; ring

lemma conv_mulX_left (j : ℤ) {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (n : ℤ) :
    conv (fun k ↦ c₁ (k - j)) c₂ (h₁.mulX j) h₂ n = conv c₁ c₂ h₁ h₂ (n - j) := by
  unfold TenthOrder.conv
  rw [← lsSum_shift ((h₁.mulX j).summable_conv h₂ n) j]
  exact lsSum_congr _ _ fun k ↦ by rw [show k + j - j = k by ring, show n - (k + j) = n - j - k by ring]

lemma conv_mulX_right (j : ℤ) {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (n : ℤ) :
    conv c₁ (fun k ↦ c₂ (k - j)) h₁ (h₂.mulX j) n = conv c₁ c₂ h₁ h₂ (n - j) :=
  lsSum_congr _ _ fun k ↦ by dsimp only; rw [show n - k - j = n - j - k by ring]

lemma conv_smul_left (f : LSQ) {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (n : ℤ) :
    conv (fun k ↦ f * c₁ k) c₂ (h₁.smul_lsq f) h₂ n = f * conv c₁ c₂ h₁ h₂ n := by
  unfold TenthOrder.conv; rw [← lsSum_mul_left]; exact lsSum_congr _ _ fun k ↦ by ring

lemma conv_smul_right (f : LSQ) {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (n : ℤ) :
    conv c₁ (fun k ↦ f * c₂ k) h₁ (h₂.smul_lsq f) n = f * conv c₁ c₂ h₁ h₂ n := by
  unfold TenthOrder.conv; rw [← lsSum_mul_left]; exact lsSum_congr _ _ fun k ↦ by ring

lemma conv_add_right {c₁ c₂ c₃ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂)
    (h₃ : IsQuadSeries c₃) (n : ℤ) :
    conv c₁ (fun k ↦ c₂ k + c₃ k) h₁ (h₂.add h₃) n = conv c₁ c₂ h₁ h₂ n + conv c₁ c₃ h₁ h₃ n := by
  unfold TenthOrder.conv
  rw [← lsSum_add (h₁.summable_conv h₂ n) (h₁.summable_conv h₃ n)]
  exact lsSum_congr _ _ fun k ↦ by ring

lemma conv_sub_right {c₁ c₂ c₃ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂)
    (h₃ : IsQuadSeries c₃) (n : ℤ) :
    conv c₁ (fun k ↦ c₂ k - c₃ k) h₁ (h₂.sub h₃) n = conv c₁ c₂ h₁ h₂ n - conv c₁ c₃ h₁ h₃ n := by
  unfold TenthOrder.conv
  rw [← lsSum_sub (h₁.summable_conv h₂ n) (h₁.summable_conv h₃ n)]
  exact lsSum_congr _ _ fun k ↦ by ring

lemma conv_congr {c₁ c₁' c₂ c₂' : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₁' : IsQuadSeries c₁')
    (h₂ : IsQuadSeries c₂) (h₂' : IsQuadSeries c₂')
    (heq₁ : ∀ k, c₁ k = c₁' k) (heq₂ : ∀ k, c₂ k = c₂' k) (n : ℤ) :
    conv c₁ c₂ h₁ h₂ n = conv c₁' c₂' h₁' h₂' n :=
  lsSum_congr _ _ fun k ↦ by rw [heq₁ k, heq₂ (n - k)]

/-! ### Section 4: Degree-3 Formal Theta Uniqueness (`q^{10} x`-Shift, Degree 3) -/

/-- The 3 basis theta functions for `F(q^{10} x) = q^{-4} x^{-3} F(x)`:
`θ_k(s_x q^{a_x}) = s_x^k q^{k a_x} j(-s_x q^{10 k + 4 + 3 a_x}; q^{30})`. -/
noncomputable def thetaDeg3 (k : ℤ) (sx ax : ℤ) : LSQ :=
  zSignPow sx k * qPow (k * ax) * jTheta (-sx) (10 * k + 4 + 3 * ax) 30 (by omega)

/-- **Degree-3 Basis Expansion** for any quadratic-growth sequence satisfying
`c (n + 3) = q^{10 n + 4} * c n`:
`evalX c hc sx ax = c 0 * θ₀(x) + c 1 * θ₁(x) + c 2 * θ₂(x)`. -/
theorem theta_deg3_evalX_eq_basis (c : ℤ → LSQ) (hc : IsQuadSeries c)
    (hrec : ∀ n : ℤ, c (n + 3) = qPow (10 * n + 4) * c n)
    {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) :
    evalX c hc sx ax =
      c 0 * thetaDeg3 0 sx ax + c 1 * thetaDeg3 1 sx ax + c 2 * thetaDeg3 2 sx ax := by
  have h30 : (0 : ℤ) < 30 := by omega
  have hstep : ∀ (k m : ℤ),
      c (3 * m + k) = c k * qPow (30 * (m * (m - 1) / 2) + (10 * k + 4) * m) := by
    intro k m
    have hexp_step : ∀ u : ℤ,
        (10 * (3 * u + k) + 4) + (30 * (u * (u - 1) / 2) + (10 * k + 4) * u) =
          30 * ((u + 1) * (u + 1 - 1) / 2) + (10 * k + 4) * (u + 1) := fun u ↦ by
      have h1 := two_mul_div_two_mul_pred u; have h2 := two_mul_div_two_mul_pred (u + 1); linarith
    induction m using Int.induction_on with
    | zero => simp
    | succ t ih =>
      rw [show 3 * ((t : ℤ) + 1) + k = (3 * (t : ℤ) + k) + 3 by ring, hrec, ih,
        mul_left_comm, qPow_mul_qPow, hexp_step (t : ℤ)]
    | pred t ih =>
      have hpr := hrec (3 * (-(t : ℤ) - 1) + k)
      rw [show 3 * (-(t : ℤ) - 1) + k + 3 = 3 * (-(t : ℤ)) + k by ring, ih] at hpr
      have := hexp_step (-(t : ℤ) - 1)
      rw [show -(t : ℤ) - 1 + 1 = -(t : ℤ) by ring] at this
      calc c (3 * (-(t : ℤ) - 1) + k)
          = qPow (-(10 * (3 * (-(t : ℤ) - 1) + k) + 4)) *
              (c k * qPow (30 * ((-(t : ℤ)) * (-(t : ℤ) - 1) / 2) + (10 * k + 4) * (-(t : ℤ)))) := by
              rw [hpr, ← mul_assoc, qPow_mul_qPow, neg_add_cancel, qPow_zero, one_mul]
        _ = c k * qPow (30 * ((-(t : ℤ) - 1) * (-(t : ℤ) - 1 - 1) / 2) + (10 * k + 4) * (-(t : ℤ) - 1)) := by
              rw [mul_left_comm, qPow_mul_qPow, show -(10 * (3 * (-(t : ℤ) - 1) + k) + 4) +
                (30 * ((-(t : ℤ)) * (-(t : ℤ) - 1) / 2) + (10 * k + 4) * (-(t : ℤ))) =
                30 * ((-(t : ℤ) - 1) * (-(t : ℤ) - 1 - 1) / 2) + (10 * k + 4) * (-(t : ℤ) - 1) by omega]
  have hterm : ∀ (k m : ℤ),
      c (3 * m + k) * zSignPow sx (3 * m + k) * qPow (ax * (3 * m + k)) =
      c k * zSignPow sx k * qPow (k * ax) *
        (zSignPow (-(-sx)) m * qPow (jExp 30 (10 * k + 4 + 3 * ax) m)) := by
    intro k m
    rw [hstep k m, neg_neg,
      show zSignPow sx (3 * m + k) = zSignPow sx k * zSignPow sx m by
        rw [zSignPow_add hsx, show 3 * m = 2 * m + m by ring, zSignPow_add hsx, zSignPow_two_mul, one_mul]; ring,
      show c k * qPow (30 * (m * (m - 1) / 2) + (10 * k + 4) * m) * (zSignPow sx k * zSignPow sx m) *
          qPow (ax * (3 * m + k)) =
        c k * zSignPow sx k * zSignPow sx m *
          (qPow (30 * (m * (m - 1) / 2) + (10 * k + 4) * m) * qPow (ax * (3 * m + k))) by ring,
      qPow_mul_qPow, show 30 * (m * (m - 1) / 2) + (10 * k + 4) * m + ax * (3 * m + k) =
        k * ax + jExp 30 (10 * k + 4 + 3 * ax) m by unfold jExp; ring, qPow_add]; ring
  ext d
  obtain ⟨N₀, hN₀⟩ := (hc.summable_evalX sx ax).finCutoff d
  obtain ⟨N₁, hN₁⟩ := (isSummableLS_mul_left (c 0 * zSignPow sx 0 * qPow (0 * ax))
    (isSummableLS_jTheta (-sx) (10 * 0 + 4 + 3 * ax) h30)).finCutoff d
  obtain ⟨N₂, hN₂⟩ := (isSummableLS_mul_left (c 1 * zSignPow sx 1 * qPow (1 * ax))
    (isSummableLS_jTheta (-sx) (10 * 1 + 4 + 3 * ax) h30)).finCutoff d
  obtain ⟨N₃, hN₃⟩ := (isSummableLS_mul_left (c 2 * zSignPow sx 2 * qPow (2 * ax))
    (isSummableLS_jTheta (-sx) (10 * 2 + 4 + 3 * ax) h30)).finCutoff d
  set M : ℕ := max (max N₀ N₁) (max N₂ N₃) + 2
  have hLHS : (evalX c hc sx ax).coeff d =
      ∑ n ∈ Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ) + 2),
        (c n * zSignPow sx n * qPow (ax * n)).coeff d := by
    unfold evalX
    rw [coeff_lsSum_eq_Icc (hc.summable_evalX sx ax) (M := 3 * M + 2) (fun n hn ↦ hN₀ n (by omega))]
    symm
    exact Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun n _ hnot ↦
      hN₀ n (by simp only [Finset.mem_Icc] at hnot; omega)
  have hRHS_k : ∀ k : ℤ, (k = 0 ∨ k = 1 ∨ k = 2) →
      (c k * thetaDeg3 k sx ax).coeff d =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (c (3 * m + k) * zSignPow sx (3 * m + k) * qPow (ax * (3 * m + k))).coeff d := by
    intro k hk
    unfold thetaDeg3 jTheta
    rw [← mul_assoc, ← mul_assoc, ← lsSum_mul_left,
      coeff_lsSum_eq_Icc _ (M := M) (fun m hm ↦ by rcases hk with rfl | rfl | rfl <;> [exact hN₁ m (by omega); exact hN₂ m (by omega); exact hN₃ m (by omega)])]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hterm k m]
  rw [hLHS, HahnSeries.coeff_add, HahnSeries.coeff_add,
    hRHS_k 0 (Or.inl rfl), hRHS_k 1 (Or.inr (Or.inl rfl)), hRHS_k 2 (Or.inr (Or.inr rfl)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  let I := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have himg : ∀ r : ℤ, ∑ n ∈ I.image (fun m ↦ 3 * m + r), (c n * zSignPow sx n * qPow (ax * n)).coeff d =
      ∑ m ∈ I, (c (3 * m + r) * zSignPow sx (3 * m + r) * qPow (ax * (3 * m + r))).coeff d :=
    fun r ↦ Finset.sum_image fun _ _ _ _ h ↦ by omega
  have hdisj : ∀ r₁ r₂ : ℤ, r₁ ≠ r₂ → 0 ≤ r₁ → r₁ < 3 → 0 ≤ r₂ → r₂ < 3 →
      Disjoint (I.image (fun m ↦ 3 * m + r₁)) (I.image (fun m ↦ 3 * m + r₂)) := by
    intro r₁ r₂ hne _ _ _ _
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨m₂, _, h⟩ := Finset.mem_image.mp h2; omega
  have hunion : Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ) + 2) =
      (I.image (fun m ↦ 3 * m + 0) ∪ I.image (fun m ↦ 3 * m + 1)) ∪ I.image (fun m ↦ 3 * m + 2) := by
    ext n; simp only [I, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hn
      have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (Or.inl ⟨n / 3, by omega, by omega⟩)
      · exact Or.inl (Or.inr ⟨n / 3, by omega, by omega⟩)
      · exact Or.inr ⟨n / 3, by omega, by omega⟩
    · rintro ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩) <;> omega
  rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by omega) (by omega) (by omega) (by omega) (by omega),
      hdisj 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)⟩),
    Finset.sum_union (hdisj 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)),
    himg 0, himg 1, himg 2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

private lemma coeff_jTheta_small (s a Q d : ℤ) (hQ : 0 < Q) (M : ℕ)
    (hM : ∀ n : ℤ, M < n.natAbs → jExp Q a n ≠ d) :
    (jTheta s a Q hQ).coeff d =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (zSignPow (-s) n * qPow (jExp Q a n)).coeff d := by
  unfold jTheta
  refine coeff_lsSum_eq_Icc (isSummableLS_jTheta s a hQ) fun n hn ↦ ?_
  rw [coeff_zSignPow_mul, coeff_qPow, ite_eq_right (hM n hn), mul_zero]

private lemma jExp_30_ge_of_abs (a : ℤ) (ha : 10 ≤ a ∧ a ≤ 45) (n : ℤ) (hn : 2 < n.natAbs) :
    10 < jExp 30 a n := by
  unfold jExp
  have h2 := two_mul_div_two_mul_pred n
  rcases le_or_gt 0 n with h | h
  · have : 3 ≤ n := by omega
    nlinarith
  · have : n ≤ -3 := by omega
    nlinarith

/-- Non-vanishing of the 3×3 `thetaDeg3` determinant at `{q², q⁷, -q²}` (its `q¹`-coeff is `2`). -/
lemma thetaDeg3_det_ne_zero :
    let m00 := thetaDeg3 0 1 2; let m01 := thetaDeg3 1 1 2; let m02 := thetaDeg3 2 1 2
    let m10 := thetaDeg3 0 1 7; let m11 := thetaDeg3 1 1 7; let m12 := thetaDeg3 2 1 7
    let m20 := thetaDeg3 0 (-1) 2; let m21 := thetaDeg3 1 (-1) 2; let m22 := thetaDeg3 2 (-1) 2
    m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) +
      m02 * (m10 * m21 - m11 * m20) ≠ 0 := by
  intro m00 m01 m02 m10 m11 m12 m20 m21 m22 hdet
  have h1 : (m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) +
      m02 * (m10 * m21 - m11 * m20)).coeff 1 = 0 := by rw [hdet]; simp
  have heval : ∀ (k sx ax e : ℤ), (k = 0 ∨ k = 1 ∨ k = 2) → (sx = 1 ∨ sx = -1) →
      (ax = 2 ∨ ax = 7) → e ≤ 10 →
      (thetaDeg3 k sx ax).coeff e =
        (if k % 2 = 0 then (1 : ℚ) else (sx : ℚ)) *
          ((if jExp 30 (10 * k + 4 + 3 * ax) (-2) = e - k * ax then (1 : ℚ) else 0) +
           (sx : ℚ) * (if jExp 30 (10 * k + 4 + 3 * ax) (-1) = e - k * ax then (1 : ℚ) else 0) +
           (if jExp 30 (10 * k + 4 + 3 * ax) 0 = e - k * ax then (1 : ℚ) else 0) +
           (sx : ℚ) * (if jExp 30 (10 * k + 4 + 3 * ax) 1 = e - k * ax then (1 : ℚ) else 0) +
           (if jExp 30 (10 * k + 4 + 3 * ax) 2 = e - k * ax then (1 : ℚ) else 0)) := by
    intro k sx ax e hk hsx hax he
    unfold thetaDeg3
    rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
    congr 1
    rw [coeff_jTheta_small (-sx) (10 * k + 4 + 3 * ax) 30 (e - k * ax) (by omega) 2 (fun n hn ↦ by
      have ha : 10 ≤ 10 * k + 4 + 3 * ax ∧ 10 * k + 4 + 3 * ax ≤ 45 := by
        rcases hk with rfl | rfl | rfl <;> rcases hax with rfl | rfl <;> omega
      have := jExp_30_ge_of_abs _ ha n hn
      have : 0 ≤ k * ax := by rcases hk with rfl | rfl | rfl <;> rcases hax with rfl | rfl <;> omega
      omega),
      show Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = {-2, -1, 0, 1, 2} by decide]
    simp only [neg_neg, coeff_zSignPow_mul, coeff_qPow]; norm_num; ring
  have hlow_aux : ∀ (k sx ax b : ℤ), (k = 0 ∨ k = 1 ∨ k = 2) → (sx = 1 ∨ sx = -1) →
      (ax = 2 ∨ ax = 7) → b ≤ 10 →
      (∀ n ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), b ≤ jExp 30 (10 * k + 4 + 3 * ax) n + k * ax) →
      ∀ e < b, (thetaDeg3 k sx ax).coeff e = 0 := by
    intro k sx ax b hk hsx hax hb hall e he
    rw [heval k sx ax e hk hsx hax (by omega)]
    have hne : ∀ n ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), jExp 30 (10 * k + 4 + 3 * ax) n ≠ e - k * ax :=
      fun n hn ↦ by have := hall n hn; omega
    simp [hne (-2) (by decide), hne (-1) (by decide), hne 0 (by decide),
      hne 1 (by decide), hne 2 (by decide)]
  have hm00_low : ∀ e < 0, m00.coeff e = 0 := hlow_aux 0 1 2 0 (by omega) (by omega) (by omega) (by omega) (by decide)
  have hm10_low : ∀ e < 0, m10.coeff e = 0 := hlow_aux 0 1 7 0 (by omega) (by omega) (by omega) (by omega) (by decide)
  have hm20_low : ∀ e < 0, m20.coeff e = 0 := hlow_aux 0 (-1) 2 0 (by omega) (by omega) (by omega) (by omega) (by decide)
  have hm01_low : ∀ e < 2, m01.coeff e = 0 := hlow_aux 1 1 2 2 (by omega) (by omega) (by omega) (by omega) (by decide)
  have hm11_low : ∀ e < 2, m11.coeff e = 0 := hlow_aux 1 1 7 2 (by omega) (by omega) (by omega) (by omega) (by decide)
  have hm21_low : ∀ e < 2, m21.coeff e = 0 := hlow_aux 1 (-1) 2 2 (by omega) (by omega) (by omega) (by omega) (by decide)
  have hm02_low : ∀ e < 4, m02.coeff e = 0 := hlow_aux 2 1 2 4 (by omega) (by omega) (by omega) (by omega) (by decide)
  have hm22_low : ∀ e < 4, m22.coeff e = 0 := hlow_aux 2 (-1) 2 4 (by omega) (by omega) (by omega) (by omega) (by decide)
  have hm12_low : ∀ e < -1, m12.coeff e = 0 := hlow_aux 2 1 7 (-1) (by omega) (by omega) (by omega) (by omega) (by decide)
  have hc_m00 : m00.coeff 0 = 1 := by rw [heval 0 1 2 0 (by omega) (by omega) (by omega) (by omega)]; norm_num [jExp]
  have hc_m20 : m20.coeff 0 = 1 := by rw [heval 0 (-1) 2 0 (by omega) (by omega) (by omega) (by omega)]; norm_num [jExp]
  have hc_m01 : m01.coeff 2 = 1 := by rw [heval 1 1 2 2 (by omega) (by omega) (by omega) (by omega)]; norm_num [jExp]
  have hc_m21 : m21.coeff 2 = -1 := by rw [heval 1 (-1) 2 2 (by omega) (by omega) (by omega) (by omega)]; norm_num [jExp]
  have hc_m12 : m12.coeff (-1) = 1 := by rw [heval 2 1 7 (-1) (by omega) (by omega) (by omega) (by omega)]; norm_num [jExp]
  have hmul0 : ∀ (f g : LSQ) (a b d : ℤ), (∀ e < a, f.coeff e = 0) →
      (∀ e < b, g.coeff e = 0) → d < a + b → (f * g).coeff d = 0 := fun f g a b d hf hg hd ↦ by
    rw [coeff_mul_eq_sum_Icc f g hf hg d]
    exact Finset.sum_eq_zero fun e he ↦ by simp only [Finset.mem_Icc] at he; omega
  have hmul_lead : ∀ (f g : LSQ) (a b : ℤ), (∀ e < a, f.coeff e = 0) →
      (∀ e < b, g.coeff e = 0) → (f * g).coeff (a + b) = f.coeff a * g.coeff b := fun f g a b hf hg ↦ by
    rw [coeff_mul_eq_sum_Icc f g hf hg (a + b), show a + b - b = a by ring, Finset.Icc_self,
      Finset.sum_singleton, show a + b - a = b by ring]
  have hp1 : (m00 * (m11 * m22)).coeff 1 = 0 :=
    hmul0 _ _ 0 6 1 hm00_low (fun e he ↦ hmul0 _ _ 2 4 e hm11_low hm22_low he) (by omega)
  have hp2 : (m00 * (m12 * m21)).coeff 1 = -1 := by
    have h1221 : (m12 * m21).coeff 1 = -1 := by simpa [hc_m12, hc_m21] using hmul_lead m12 m21 (-1) 2 hm12_low hm21_low
    simpa [hc_m00, h1221] using hmul_lead m00 (m12 * m21) 0 1 hm00_low (fun e he ↦ hmul0 _ _ (-1) 2 e hm12_low hm21_low (by omega))
  have hp3 : (m01 * (m10 * m22)).coeff 1 = 0 :=
    hmul0 _ _ 2 4 1 hm01_low (fun e he ↦ hmul0 _ _ 0 4 e hm10_low hm22_low he) (by omega)
  have hp4 : (m01 * (m12 * m20)).coeff 1 = 1 := by
    have h1220 : (m12 * m20).coeff (-1) = 1 := by simpa [hc_m12, hc_m20] using hmul_lead m12 m20 (-1) 0 hm12_low hm20_low
    simpa [hc_m01, h1220] using hmul_lead m01 (m12 * m20) 2 (-1) hm01_low (fun e he ↦ hmul0 _ _ (-1) 0 e hm12_low hm20_low (by omega))
  have hp5 : (m02 * (m10 * m21)).coeff 1 = 0 :=
    hmul0 _ _ 4 2 1 hm02_low (fun e he ↦ hmul0 _ _ 0 2 e hm10_low hm21_low he) (by omega)
  have hp6 : (m02 * (m11 * m20)).coeff 1 = 0 :=
    hmul0 _ _ 4 2 1 hm02_low (fun e he ↦ hmul0 _ _ 2 0 e hm11_low hm20_low he) (by omega)
  rw [show m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) + m02 * (m10 * m21 - m11 * m20) =
      m00 * (m11 * m22) - m00 * (m12 * m21) - m01 * (m10 * m22) + m01 * (m12 * m20) +
      m02 * (m10 * m21) - m02 * (m11 * m20) by ring] at h1
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, hp1, hp2, hp3, hp4, hp5, hp6] at h1
  norm_num at h1

/-- **Degree-3 Formal Theta Uniqueness**: if `c` satisfies `c(n+3) = q^{10 n + 4} c(n)` and
`evalX c` vanishes at `x = q²`, `x = q⁷`, and `x = -q²`, then `evalX c = 0` everywhere! -/
theorem theta_deg3_evalX_eq_zero (c : ℤ → LSQ) (hc : IsQuadSeries c)
    (hrec : ∀ n : ℤ, c (n + 3) = qPow (10 * n + 4) * c n)
    (h0 : evalX c hc 1 2 = 0) (h1 : evalX c hc 1 7 = 0) (h2 : evalX c hc (-1) 2 = 0) :
    ∀ {sx : ℤ}, sx ^ 2 = 1 → ∀ ax : ℤ, evalX c hc sx ax = 0 := by
  have e0 := theta_deg3_evalX_eq_basis c hc hrec (by norm_num : (1 : ℤ) ^ 2 = 1) 2
  have e1 := theta_deg3_evalX_eq_basis c hc hrec (by norm_num : (1 : ℤ) ^ 2 = 1) 7
  have e2 := theta_deg3_evalX_eq_basis c hc hrec (by norm_num : (-1 : ℤ) ^ 2 = 1) 2
  rw [h0] at e0; rw [h1] at e1; rw [h2] at e2
  set m00 := thetaDeg3 0 1 2; set m01 := thetaDeg3 1 1 2; set m02 := thetaDeg3 2 1 2
  set m10 := thetaDeg3 0 1 7; set m11 := thetaDeg3 1 1 7; set m12 := thetaDeg3 2 1 7
  set m20 := thetaDeg3 0 (-1) 2; set m21 := thetaDeg3 1 (-1) 2; set m22 := thetaDeg3 2 (-1) 2
  set det := m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) +
      m02 * (m10 * m21 - m11 * m20)
  have hdet_ne : det ≠ 0 := thetaDeg3_det_ne_zero
  have hc0 : c 0 = 0 := (mul_eq_zero.mp (by
    linear_combination -(m11 * m22 - m12 * m21) * e0 + (m01 * m22 - m02 * m21) * e1 -
      (m01 * m12 - m02 * m11) * e2 : det * c 0 = 0)).resolve_left hdet_ne
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (by
    linear_combination (m10 * m22 - m12 * m20) * e0 - (m00 * m22 - m02 * m20) * e1 +
      (m00 * m12 - m02 * m10) * e2 : det * c 1 = 0)).resolve_left hdet_ne
  have hc2 : c 2 = 0 := (mul_eq_zero.mp (by
    linear_combination -(m10 * m21 - m11 * m20) * e0 + (m00 * m21 - m01 * m20) * e1 -
      (m00 * m11 - m01 * m10) * e2 : det * c 2 = 0)).resolve_left hdet_ne
  intro sx hsx ax
  rw [theta_deg3_evalX_eq_basis c hc hrec hsx ax, hc0, hc1, hc2]; simp

end LostNotebook.MockTheta.TenthOrder
