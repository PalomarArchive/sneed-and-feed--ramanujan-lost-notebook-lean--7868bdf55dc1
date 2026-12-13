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

lemma quad_exp_ge_linear_sSum {Q : ℤ} (hQ : 0 < Q) (a : ℤ) :
    ∃ (B : ℤ) (C : ℕ), ∀ n : ℤ,
      B ≤ Q * (n * (n + 1) / 2) + a * n ∧
      ∀ d : ℤ, d < (n.natAbs : ℤ) - C → d < Q * (n * (n + 1) / 2) + a * n := by
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear hQ (a + Q)
  refine ⟨B, C, fun n ↦ ?_⟩
  have h1 := two_mul_div_two_mul_pred n
  have h2 := two_mul_div_two_mul_pred (n + 1)
  have hdiv : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
    have : 2 * (n * (n + 1) / 2) = 2 * (n * (n - 1) / 2 + n) := by
      have hm : (n + 1) * (n + 1 - 1) = n * (n + 1) := by ring
      rw [hm] at h2; linarith
    omega
  have heq : Q * (n * (n + 1) / 2) + a * n = jExp Q (a + Q) n := by
    unfold jExp; rw [hdiv]; ring
  rw [heq]; exact hBC n

lemma isSummableLS_sSum {Q : ℤ} (hQ : 0 < Q) (sx ax : ℤ) :
    IsSummableLS (fun n : ℤ ↦
      qPow (Q * (n * (n + 1) / 2)) * invOneSub (-1) (Q * n) * zSignPow sx n * qPow (ax * n)) := by
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear_sSum hQ ax
  refine ⟨⟨B, fun n d hd ↦ ?_⟩, fun d ↦ ⟨d.natAbs + C + 1, fun n hn ↦ ?_⟩⟩
  · rw [show qPow (Q * (n * (n + 1) / 2)) * invOneSub (-1) (Q * n) * zSignPow sx n * qPow (ax * n) =
        zSignPow sx n * (qPow (Q * (n * (n + 1) / 2) + ax * n) * invOneSub (-1) (Q * n)) by
          rw [qPow_add]; ring,
      coeff_zSignPow_mul, coeff_qPow_mul,
      coeff_invOneSub_eq_zero_of_lt_zero hm1 _ _ (by have := (hBC n).1; omega), mul_zero]
  · rw [show qPow (Q * (n * (n + 1) / 2)) * invOneSub (-1) (Q * n) * zSignPow sx n * qPow (ax * n) =
        zSignPow sx n * (qPow (Q * (n * (n + 1) / 2) + ax * n) * invOneSub (-1) (Q * n)) by
          rw [qPow_add]; ring,
      coeff_zSignPow_mul, coeff_qPow_mul,
      coeff_invOneSub_eq_zero_of_lt_zero hm1 _ _ (by have := (hBC n).2 d (by omega); omega), mul_zero]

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
  have hnsx : (-sx) ^ 2 = 1 := by ring_nf; exact hsx
  have hnd1 : ¬ (sx * (-1) = 1 ∧ Q ∣ (ax + 0)) := fun ⟨_, hd⟩ ↦ hnd (by simpa using hd)
  have hnd2 : ¬ (sx * (-sx) = 1 ∧ Q ∣ (ax + (-ax))) := by
    intro ⟨hs, _⟩
    have : sx * (-sx) = -1 := by linear_combination -hsx
    omega
  have hcz := appellM_change_z hsx ax hm1 hnsx 0 (-ax) hQ hnd hnd1 hnd2
  have hzero : jTheta (sx * (-1) * (-sx)) (ax + 0 + (-ax)) Q hQ = 0 := by
    have hs1 : sx * (-1) * (-sx) = 1 := by linear_combination hsx
    rw [hs1, show ax + 0 + (-ax) = 0 by ring, jTheta_zero_one hQ]
  rw [hzero, mul_zero] at hcz
  have hj1_ne : jTheta (sx * (-1)) (ax + 0) Q hQ ≠ 0 := by
    rw [mul_neg, mul_one, add_zero]
    exact jTheta_ne_zero hnsx ax hQ (fun ⟨_, hd⟩ ↦ hnd hd)
  have hj2_ne : jTheta (sx * (-sx)) (ax + (-ax)) Q hQ ≠ 0 := by
    have hs1 : sx * (-sx) = -1 := by linear_combination -hsx
    rw [hs1, show ax + (-ax) = 0 by ring]
    exact jTheta_ne_zero hm1 0 hQ (fun ⟨h, _⟩ ↦ by omega)
  have hsub0 : jTheta (-sx) (-ax) Q hQ * appellM hsx ax Q hm1 0 hQ -
      jTheta (-1) 0 Q hQ * appellM hsx ax Q hnsx (-ax) hQ = 0 :=
    mul_left_cancel₀ (mul_ne_zero hj1_ne hj2_ne) (by simpa only [mul_zero] using hcz)
  have hrel : jTheta (-sx) (-ax) Q hQ * appellM hsx ax Q hm1 0 hQ =
      jTheta (-1) 0 Q hQ * appellM hsx ax Q hnsx (-ax) hQ := sub_eq_zero.mp hsub0
  -- Rewrite LHS via jTheta_neg
  have hjl : jTheta (-sx) (-ax) Q hQ = zC sx * qPow (-ax) * jTheta (-sx) ax Q hQ := by
    have h := jTheta_neg hnsx ax hQ
    rw [zC_neg, neg_neg] at h
    exact h
  -- Rewrite RHS via appellM_inv + index shift r = n + 1
  have hmr : appellM hsx ax Q hnsx (-ax) hQ = zC sx * qPow (-ax) * sSum Q sx ax hQ := by
    have hinv := appellM_inv hsx (-ax) hnsx ax hQ
    rw [neg_neg] at hinv
    have hss : sx * (-sx) = -1 := by linear_combination -hsx
    rw [hss, zC_neg, zC_one, neg_neg, one_mul, show -ax - ax = -2 * ax by ring] at hinv
    have hshift : appellM hsx (-ax) Q hnsx ax hQ = zC sx * qPow ax * sSum Q sx ax hQ := by
      unfold appellM sSum
      rw [← lsSum_shift (isSummableLS_appellM hsx (-ax) hnsx ax hQ) 1, ← lsSum_mul_left]
      refine lsSum_congr _ _ fun n ↦ ?_
      have harg : -ax + ax + Q * (n + 1 - 1) = Q * n := by ring
      rw [hss, harg, neg_neg]
      have hsign : zSignPow sx (n + 1) = zC sx * zSignPow sx n := by
        rw [zSignPow_add hsx, zSignPow_one]; ring
      have hexp : jExp Q ax (n + 1) = ax + (Q * (n * (n + 1) / 2) + ax * n) := by
        unfold jExp
        have hm : (n + 1) * (n + 1 - 1) = n * (n + 1) := by ring
        rw [hm]; ring
      rw [hsign, hexp, qPow_add, qPow_add]; ring
    rw [hinv, hshift]
    calc qPow (-2 * ax) * (zC sx * qPow ax * sSum Q sx ax hQ)
        = zC sx * (qPow (-2 * ax) * qPow ax) * sSum Q sx ax hQ := by ring
      _ = zC sx * qPow (-ax) * sSum Q sx ax hQ := by rw [qPow_mul_qPow, show -2 * ax + ax = -ax by ring]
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
  -- Step 1: 2 * sSum k (-1) 0 = toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand k ^ 2)
  have h2s : 2 * sSum (k : ℤ) (-1) 0 hQ =
      toLSQ (((negSubst ℤ (ramanujanPhi ℤ)).expand k hk0) ^ 2) := by
    have hlam := congrArg (PowerSeries.expand k hk0) (lambert_phi_neg_sq ℤ)
    rw [map_pow, map_add, map_one, map_mul, map_ofNat] at hlam
    rw [hlam, map_add, map_one, map_mul, show (4 : ℤ⟦X⟧) = ((4 : ℤ) : ℤ⟦X⟧) from rfl, toLSQ_intCast]
    -- Show 2 * sSum = 1 + 4 * toLSQ (expand k (psSum ...))
    have hterm_sym : ∀ m : ℤ, 0 < m →
        qPow ((k : ℤ) * ((-m) * ((-m) + 1) / 2)) * invOneSub (-1) ((k : ℤ) * (-m)) * zSignPow (-1) (-m) * qPow (0 * (-m)) =
        qPow ((k : ℤ) * (m * (m + 1) / 2)) * invOneSub (-1) ((k : ℤ) * m) * zSignPow (-1) m * qPow (0 * m) := by
      intro m _
      rw [zero_mul, zero_mul, qPow_zero, mul_one, mul_one, zSignPow_neg,
        show (k : ℤ) * (-m) = -((k : ℤ) * m) by ring, invOneSub_neg_arg hm1, zC_neg, zC_one, neg_neg, one_mul]
      have h1 := two_mul_div_two_mul_pred (m + 1)
      have h2 := two_mul_div_two_mul_pred (-m + 1)
      have hm1' : (m + 1) * (m + 1 - 1) = m * (m + 1) := by ring
      have hm2' : (-m + 1) * (-m + 1 - 1) = (-m) * (-m + 1) := by ring
      rw [hm1'] at h1; rw [hm2'] at h2
      have hexp : (k : ℤ) * ((-m) * (-m + 1) / 2) + (k : ℤ) * m = (k : ℤ) * (m * (m + 1) / 2) := by
        have : 2 * ((-m) * (-m + 1) / 2 + m) = 2 * (m * (m + 1) / 2) := by linarith
        have : (-m) * (-m + 1) / 2 + m = m * (m + 1) / 2 := by omega
        nlinarith
      calc qPow ((k : ℤ) * ((-m) * (-m + 1) / 2)) * (qPow ((k : ℤ) * m) * invOneSub (-1) ((k : ℤ) * m)) * zSignPow (-1) m
          = (qPow ((k : ℤ) * ((-m) * (-m + 1) / 2)) * qPow ((k : ℤ) * m)) * invOneSub (-1) ((k : ℤ) * m) * zSignPow (-1) m := by ring
        _ = qPow ((k : ℤ) * (m * (m + 1) / 2)) * invOneSub (-1) ((k : ℤ) * m) * zSignPow (-1) m := by
            rw [qPow_mul_qPow, hexp]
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
        have h1 : PowerSeries.expand k hk0 (1 + (X : ℤ⟦X⟧) ^ (s + 1)) *
            PowerSeries.expand k hk0 (PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1) = 1 := by
          rw [← map_mul, mul_invOfUnit_of_eq_one hcc, map_one]
        rw [map_add, map_one, map_pow, PowerSeries.expand_X] at h1
        calc PowerSeries.expand k hk0 (PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1)
            = PowerSeries.invOfUnit (1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)) 1 *
                ((1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)) *
                  PowerSeries.expand k hk0 (PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1)) := by
                rw [← mul_assoc, invOfUnit_mul_of_eq_one hcc', one_mul]
          _ = PowerSeries.invOfUnit (1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)) 1 := by rw [h1, mul_one]
      have hinv_eq : toLSQ (PowerSeries.invOfUnit (1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)) 1) =
          invOneSub (-1) ((k : ℤ) * ((s + 1 : ℕ) : ℤ)) := by
        have hmul : (1 - zC (-1) * qPow ((k : ℤ) * ((s + 1 : ℕ) : ℤ))) *
            toLSQ (PowerSeries.invOfUnit (1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)) 1) = 1 := by
          have h1 : 1 - zC (-1) * qPow ((k : ℤ) * ((s + 1 : ℕ) : ℤ)) =
              toLSQ (1 + ((X : ℤ⟦X⟧) ^ k) ^ (s + 1)) := by
            rw [map_add, map_one, ← pow_mul, toLSQ_X_pow, zC_neg, zC_one, neg_mul, one_mul, sub_neg_eq_add]
            push_cast; rfl
          rw [h1, ← map_mul, mul_invOfUnit_of_eq_one hcc', map_one]
        have hne : ¬ ((-1 : ℤ) = 1 ∧ (k : ℤ) * ((s + 1 : ℕ) : ℤ) = 0) := by omega
        exact mul_left_cancel₀ (oneSub_ne_zero hm1 _ hne)
          (hmul.trans (mul_invOneSub hm1 _ hne).symm)
      rw [map_mul, map_mul, map_mul, map_mul, hexp_inv, hinv_eq,
        map_pow, map_pow, map_pow, PowerSeries.expand_X, ← pow_mul,
        map_neg, map_one, map_neg, map_one, toLSQ_X_pow]
      have hsign : (-1 : LSQ) ^ (s + 1) = zSignPow (-1) ((s + 1 : ℕ) : ℤ) := by
        rw [zSignPow_ofNat hm1 (s + 1), zC_neg, zC_one]
      have htri : ((k * ((s + 1) * (s + 2) / 2) : ℕ) : ℤ) =
          (k : ℤ) * (((s + 1 : ℕ) : ℤ) * (((s + 1 : ℕ) : ℤ) + 1) / 2) := by
        rw [Nat.cast_mul]; congr 1
      rw [hsign, htri, zero_mul, qPow_zero, mul_one]; ring
    ext d
    rw [show (2 : LSQ) = zC 2 from rfl, coeff_zC_mul, HahnSeries.coeff_add, coeff_zC_mul]
    set M := d.natAbs + 3
    have hLHS : (sSum (k : ℤ) (-1) 0 hQ).coeff d =
        ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (qPow ((k : ℤ) * (n * (n + 1) / 2)) * invOneSub (-1) ((k : ℤ) * n) *
            zSignPow (-1) n * qPow (0 * n)).coeff d := by
      unfold sSum
      refine coeff_lsSum_eq_Icc (isSummableLS_sSum hQ (-1) 0) fun n hn ↦ ?_
      rw [zero_mul, qPow_zero, mul_one, mul_comm _ (zSignPow (-1) n), ← mul_assoc,
        mul_comm (zSignPow (-1) n), mul_assoc, coeff_qPow_mul]
      have h1 := two_mul_div_two_mul_pred (n + 1)
      have hm : (n + 1) * (n + 1 - 1) = n * (n + 1) := by ring
      rw [hm] at h1
      have hgt : d < (k : ℤ) * (n * (n + 1) / 2) := by
        have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
        have hna : (d.natAbs : ℤ) + 4 ≤ (n.natAbs : ℤ) := by
          have : (M : ℤ) + 1 ≤ (n.natAbs : ℤ) := by omega
          have hM : (M : ℤ) = (d.natAbs : ℤ) + 3 := by dsimp only [M]; push_cast; ring
          linarith
        have hnn : 2 * (d + 1) ≤ n * (n + 1) := by
          rcases le_or_gt 0 n with h | h
          · have : (n.natAbs : ℤ) = n := by omega
            nlinarith
          · have : (n.natAbs : ℤ) = -n := by omega
            nlinarith
        have hpos : d + 1 ≤ n * (n + 1) / 2 := by omega
        have h0 : 0 ≤ n * (n + 1) / 2 := by
          have : 0 ≤ n * (n + 1) := by rcases le_or_gt 0 n with h | h <;> nlinarith
          omega
        nlinarith
      rw [coeff_zSignPow_mul, coeff_invOneSub_eq_zero_of_lt_zero hm1 _ _ (by omega), mul_zero]
    rw [hLHS]
    -- Split Icc (-M) M into {0}, {1..M}, and {-M..-1}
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
          Finset.sum_range_succ]
        ring
    rw [hsplit_sum]
    have hsym_sum : ∑ s ∈ Finset.range M,
        ((qPow ((k : ℤ) * (((s + 1 : ℕ) : ℤ) * (((s + 1 : ℕ) : ℤ) + 1) / 2)) *
            invOneSub (-1) ((k : ℤ) * ((s + 1 : ℕ) : ℤ)) * zSignPow (-1) ((s + 1 : ℕ) : ℤ) *
            qPow (0 * ((s + 1 : ℕ) : ℤ))).coeff d +
         (qPow ((k : ℤ) * ((-((s + 1 : ℕ) : ℤ)) * ((-((s + 1 : ℕ) : ℤ)) + 1) / 2)) *
            invOneSub (-1) ((k : ℤ) * (-((s + 1 : ℕ) : ℤ))) * zSignPow (-1) (-((s + 1 : ℕ) : ℤ)) *
            qPow (0 * (-((s + 1 : ℕ) : ℤ)))).coeff d) =
        2 * ∑ s ∈ Finset.range M,
          (toLSQ (PowerSeries.expand k hk0 ((-1 : ℤ⟦X⟧) ^ (s + 1) * (X : ℤ⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
            PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (s + 1)) 1))).coeff d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hterm_sym ((s + 1 : ℕ) : ℤ) (by omega), hpos_term s]; ring
    rw [hsym_sum, h0term]
    have h0c : (2 : ℚ) * (HahnSeries.single (0 : ℤ) (1 / 2 : ℚ)).coeff d = (1 : LSQ).coeff d := by
      rw [HahnSeries.coeff_single, HahnSeries.coeff_one]
      split_ifs with h1 <;> norm_num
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
      | negSucc m =>
        rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero m), coeff_toLSQ_neg _ (Int.negSucc_lt_zero m)]
      | ofNat m =>
        change (toLSQ _).coeff (m : ℤ) = (toLSQ _).coeff (m : ℤ)
        rw [coeff_toLSQ_ofNat, coeff_toLSQ_ofNat]
        congr 1
        by_cases hdiv : k ∣ m
        · obtain ⟨r, rfl⟩ := hdiv
          rw [PowerSeries.coeff_expand_mul k hk0, PowerSeries.coeff_expand_mul k hk0]
          have hle : r < M := by
            have : r ≤ k * r := Nat.le_mul_of_pos_left r hk
            have hm : (Int.ofNat (k * r)).natAbs = k * r := rfl
            dsimp only [M]; rw [hm]; omega
          exact coeff_psSum_eq_sum hps_ord hle
        · rw [PowerSeries.coeff_expand_of_not_dvd k hk0 _ hdiv,
            PowerSeries.coeff_expand_of_not_dvd k hk0 _ hdiv]
    rw [hRHS_sum]
    push_cast
    linear_combination h0c
  -- Step 2: Combine jTheta_psi, h2s, and ψ(q) φ(-q)² = (q; q)_∞³
  have hpsi_phi : ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)) ^ 2 = (eulerProd ℤ) ^ 3 := by
    have h1 := ramanujanPsi_mul_eulerProd ℤ
    have h2 : negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2 = (eulerProd ℤ) ^ 2 := by
      have ha := negSubst_ramanujanPhi_eq_prod ℤ
      have hb := eulerProd_mul_neg ℤ
      have hc := euler_odd_distinct ℤ
      calc negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2
          = (eulerProd ℤ * qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2)) *
              (eulerProd ℤ * qPochhammerInf (-X : ℤ⟦X⟧) X) := by rw [ha, ← hb]
        _ = (eulerProd ℤ) ^ 2 * (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * qPochhammerInf (-X : ℤ⟦X⟧) X) := by ring
        _ = (eulerProd ℤ) ^ 2 := by rw [hc, mul_one]
    have hmul : (eulerProd ℤ * (eulerProdPow ℤ 2) ^ 2) *
        (ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)) ^ 2) =
        (eulerProd ℤ * (eulerProdPow ℤ 2) ^ 2) * (eulerProd ℤ) ^ 3 := by
      calc (eulerProd ℤ * (eulerProdPow ℤ 2) ^ 2) *
            (ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)) ^ 2)
          = (eulerProd ℤ * ramanujanPsi ℤ) *
              (negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2) ^ 2 := by ring
        _ = (eulerProdPow ℤ 2) ^ 2 * ((eulerProd ℤ) ^ 2) ^ 2 := by rw [h1, h2]
        _ = (eulerProd ℤ * (eulerProdPow ℤ 2) ^ 2) * (eulerProd ℤ) ^ 3 := by ring
    have hu : IsUnit (eulerProd ℤ * (eulerProdPow ℤ 2) ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [constantCoeff_eulerProd, constantCoeff_eulerProdPow]
    exact hu.mul_left_cancel hmul
  have hexp := congrArg (fun f ↦ toLSQ (PowerSeries.expand k hk0 f)) hpsi_phi
  rw [map_mul, map_pow, map_pow, ← eulerProdPow_eq_expand ℤ hk0, map_mul, map_pow, map_pow] at hexp
  rw [jTheta_psi hk]
  calc 2 * toLSQ ((ramanujanPsi ℤ).expand k hk0) * sSum (k : ℤ) (-1) 0 hQ
      = toLSQ ((ramanujanPsi ℤ).expand k hk0) * (2 * sSum (k : ℤ) (-1) 0 hQ) := by ring
    _ = toLSQ ((ramanujanPsi ℤ).expand k hk0) *
          toLSQ (((negSubst ℤ (ramanujanPhi ℤ)).expand k hk0) ^ 2) := by rw [h2s]
    _ = toLSQ ((ramanujanPsi ℤ).expand k hk0) *
          (toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand k hk0)) ^ 2 := by rw [map_pow]
    _ = (toLSQ (eulerProdPow ℤ k)) ^ 3 := hexp

/-! ### Section 2: Quadratic-Growth Formal Laurent Series in `x` over `LSQ` -/

/-- A sequence `c : ℤ → LSQ` has positive quadratic `q`-order growth:
`∃ β > 0, B, ∀ n d, β * d < n^2 - B → (c n).coeff d = 0`. -/
def IsQuadSeries (c : ℤ → LSQ) : Prop :=
  ∃ (β : ℕ) (B : ℤ), 0 < β ∧ ∀ n d : ℤ, (β : ℤ) * d < n * n - B → (c n).coeff d = 0

lemma IsQuadSeries.bddBelow {c : ℤ → LSQ} (hc : IsQuadSeries c) :
    ∃ B₀ : ℤ, ∀ n d : ℤ, d < B₀ → (c n).coeff d = 0 := by
  obtain ⟨β, B, hβ, h⟩ := hc
  refine ⟨-B.natAbs - 1, fun n d hd ↦ h n d ?_⟩
  have hnn : 0 ≤ n * n := mul_self_nonneg n
  have hB : B ≤ (B.natAbs : ℤ) := le_trans (le_abs_self B) (by rw [Int.abs_eq_natAbs])
  have h1 : (β : ℤ) * d ≤ d := by nlinarith
  linarith

lemma IsQuadSeries.summable_evalX {c : ℤ → LSQ} (hc : IsQuadSeries c) (sx ax : ℤ) :
    IsSummableLS (fun n : ℤ ↦ c n * zSignPow sx n * qPow (ax * n)) := by
  obtain ⟨β, B, hβ, h⟩ := hc
  set A : ℤ := (ax.natAbs : ℤ)
  set K : ℤ := (β : ℤ) * A + 1
  refine ⟨⟨-(B.natAbs : ℤ) - K * K - 1, fun n d hd ↦ ?_⟩,
    fun d ↦ ⟨(β * d.natAbs + B.natAbs + (β * ax.natAbs) ^ 2 + β * ax.natAbs + 4 : ℕ), fun n hn ↦ ?_⟩⟩
  · rw [show c n * zSignPow sx n * qPow (ax * n) = zSignPow sx n * (qPow (ax * n) * c n) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    have hlt : (β : ℤ) * (d - ax * n) < n * n - B := by
      have hax : -((A : ℤ) * (n.natAbs : ℤ)) ≤ ax * n := by
        rw [show A = (ax.natAbs : ℤ) from rfl, Int.natCast_natAbs, Int.natCast_natAbs, ← abs_mul]
        exact neg_abs_le (ax * n)
      have hsq : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by cases n <;> simp [Int.negSucc_eq]
      have hB : B ≤ (B.natAbs : ℤ) := le_trans (le_abs_self B) (by rw [Int.abs_eq_natAbs])
      have hnn : 0 ≤ ((n.natAbs : ℤ) - K) ^ 2 := sq_nonneg _
      have hβd : (β : ℤ) * d ≤ d := by nlinarith
      nlinarith
    rw [h n (d - ax * n) hlt, mul_zero]
  · rw [show c n * zSignPow sx n * qPow (ax * n) = zSignPow sx n * (qPow (ax * n) * c n) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    have hlt : (β : ℤ) * (d - ax * n) < n * n - B := by
      have hax : -((A : ℤ) * (n.natAbs : ℤ)) ≤ ax * n := by
        rw [show A = (ax.natAbs : ℤ) from rfl, Int.natCast_natAbs, Int.natCast_natAbs, ← abs_mul]
        exact neg_abs_le (ax * n)
      have hsq : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by cases n <;> simp [Int.negSucc_eq]
      have hB : B ≤ (B.natAbs : ℤ) := le_trans (le_abs_self B) (by rw [Int.abs_eq_natAbs])
      have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      have hna : (β : ℤ) * (d.natAbs : ℤ) + (B.natAbs : ℤ) + ((β : ℤ) * (ax.natAbs : ℤ)) ^ 2 +
          (β : ℤ) * (ax.natAbs : ℤ) + 4 < (n.natAbs : ℤ) := by
        have h' : ((β * d.natAbs + B.natAbs + (β * ax.natAbs) ^ 2 + β * ax.natAbs + 4 : ℕ) : ℤ) <
            (n.natAbs : ℤ) := by exact_mod_cast hn
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
        exact h'
      have h1 : (β : ℤ) * (ax.natAbs : ℤ) + 2 < (n.natAbs : ℤ) := by
        have : 0 ≤ (β : ℤ) * (d.natAbs : ℤ) := by positivity
        have : 0 ≤ (B.natAbs : ℤ) := by positivity
        have : 0 ≤ ((β : ℤ) * (ax.natAbs : ℤ)) ^ 2 := sq_nonneg _
        linarith
      have h2 : (β : ℤ) * (d.natAbs : ℤ) + (B.natAbs : ℤ) + 2 < (n.natAbs : ℤ) := by
        have : 0 ≤ ((β : ℤ) * (ax.natAbs : ℤ)) ^ 2 := sq_nonneg _
        have : 0 ≤ (β : ℤ) * (ax.natAbs : ℤ) := by positivity
        linarith
      have h3 : (n.natAbs : ℤ) * ((n.natAbs : ℤ) - (β : ℤ) * (ax.natAbs : ℤ)) ≥ 2 * (n.natAbs : ℤ) := by
        nlinarith
      nlinarith
    rw [h n (d - ax * n) hlt, mul_zero]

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
  refine ⟨β, B * (β : ℤ) + B, by omega, fun n d hd ↦ ?_⟩
  rw [HahnSeries.coeff_add]
  have hlt1 : (β₁ : ℤ) * d < n * n - B₁ := by
    have hnn : 0 ≤ n * n := mul_self_nonneg n
    have hB1 : B₁ ≤ B := le_trans (le_trans (le_abs_self B₁) (by rw [Int.abs_eq_natAbs])) (le_max_left _ _)
    have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_left (B₁.natAbs : ℤ) (B₂.natAbs : ℤ))
    have hβ1 : (β₁ : ℤ) ≤ (β : ℤ) := by exact_mod_cast le_max_left β₁ β₂
    rcases le_or_gt 0 d with hd0 | hd0
    · nlinarith
    · rcases lt_or_ge d (-B) with hdB | hdB
      · have : (β₁ : ℤ) * d ≤ d := by nlinarith
        linarith
      · have : -(B * (β : ℤ)) ≤ (β : ℤ) * d := by nlinarith
        have : B < n * n := by linarith
        have : (β₁ : ℤ) * d < 0 := by nlinarith
        linarith
  have hlt2 : (β₂ : ℤ) * d < n * n - B₂ := by
    have hnn : 0 ≤ n * n := mul_self_nonneg n
    have hB2 : B₂ ≤ B := le_trans (le_trans (le_abs_self B₂) (by rw [Int.abs_eq_natAbs])) (le_max_right _ _)
    have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_left (B₁.natAbs : ℤ) (B₂.natAbs : ℤ))
    have hβ2 : (β₂ : ℤ) ≤ (β : ℤ) := by exact_mod_cast le_max_right β₁ β₂
    rcases le_or_gt 0 d with hd0 | hd0
    · nlinarith
    · rcases lt_or_ge d (-B) with hdB | hdB
      · have : (β₂ : ℤ) * d ≤ d := by nlinarith
        linarith
      · have : -(B * (β : ℤ)) ≤ (β : ℤ) * d := by nlinarith
        have : B < n * n := by linarith
        have : (β₂ : ℤ) * d < 0 := by nlinarith
        linarith
  rw [hc₁ n d hlt1, hc₂ n d hlt2, add_zero]

lemma IsQuadSeries.neg {c : ℤ → LSQ} (hc : IsQuadSeries c) :
    IsQuadSeries (fun n ↦ -c n) := by
  obtain ⟨β, B, hβ, h⟩ := hc
  exact ⟨β, B, hβ, fun n d hd ↦ by rw [HahnSeries.coeff_neg, h n d hd, neg_zero]⟩

lemma IsQuadSeries.sub {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) :
    IsQuadSeries (fun n ↦ c₁ n - c₂ n) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

lemma IsQuadSeries.smul_lsq (f : LSQ) {c : ℤ → LSQ} (hc : IsQuadSeries c) :
    IsQuadSeries (fun n ↦ f * c n) := by
  have hBc_ex := hc.bddBelow
  obtain ⟨β, B, hβ, h⟩ := hc
  have hBf : ∃ Bf : ℤ, ∀ e < Bf, f.coeff e = 0 := by
    by_cases hne : f.support.Nonempty
    · refine ⟨f.isPWO_support.isWF.min hne, fun e he ↦ ?_⟩
      by_contra hc0
      exact absurd (f.isPWO_support.isWF.min_le hne hc0) (not_le.mpr he)
    · refine ⟨0, fun e _ ↦ ?_⟩
      by_contra hc0
      exact hne ⟨e, hc0⟩
  obtain ⟨Bf, hBf⟩ := hBf
  obtain ⟨Bc, hBc⟩ := hBc_ex
  refine ⟨β, B - (β : ℤ) * Bf, hβ, fun n d hd ↦ ?_⟩
  rw [coeff_mul_eq_sum_Icc f (c n) hBf (hBc n) d]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  simp only [Finset.mem_Icc] at he
  have hlt : (β : ℤ) * (d - e) < n * n - B := by nlinarith
  rw [h n (d - e) hlt, mul_zero]

lemma IsQuadSeries.shift (s : ℤ) {c : ℤ → LSQ} (hc : IsQuadSeries c) :
    IsQuadSeries (fun n ↦ qPow (s * n) * c n) := by
  obtain ⟨β, B, hβ, h⟩ := hc
  set S : ℤ := (s.natAbs : ℤ)
  refine ⟨2 * β, 2 * B + (β : ℤ) * (β : ℤ) * S * S + 1, by omega, fun n d hd ↦ ?_⟩
  rw [coeff_qPow_mul]
  apply h n (d - s * n)
  have hsn : -(S * (n.natAbs : ℤ)) ≤ s * n := by
    rw [show S = (s.natAbs : ℤ) from rfl, Int.natCast_natAbs, Int.natCast_natAbs, ← abs_mul]
    exact neg_abs_le (s * n)
  have hsq : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by cases n <;> simp [Int.negSucc_eq]
  have hnn : 0 ≤ ((n.natAbs : ℤ) - (β : ℤ) * S) ^ 2 := sq_nonneg _
  push_cast at hd
  nlinarith

lemma IsQuadSeries.mulX (k : ℤ) {c : ℤ → LSQ} (hc : IsQuadSeries c) :
    IsQuadSeries (fun n ↦ c (n - k)) := by
  obtain ⟨β, B, hβ, h⟩ := hc
  refine ⟨2 * β, 2 * B + 2 * k * k + 1, by omega, fun n d hd ↦ ?_⟩
  apply h (n - k) d
  have hsq : 0 ≤ (n - 2 * k) ^ 2 := sq_nonneg _
  push_cast at hd
  nlinarith

lemma IsQuadSeries.summable_conv {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂)
    (n : ℤ) : IsSummableLS (fun k : ℤ ↦ c₁ k * c₂ (n - k)) := by
  obtain ⟨L₁, hL₁⟩ := h₁.bddBelow
  obtain ⟨L₂, hL₂⟩ := h₂.bddBelow
  obtain ⟨β₁, B₁, hβ₁, hc₁⟩ := h₁
  obtain ⟨β₂, B₂, hβ₂, hc₂⟩ := h₂
  refine ⟨⟨L₁ + L₂, fun k d hd ↦ ?_⟩, fun d ↦ ?_⟩
  · rw [coeff_mul_eq_sum_Icc (c₁ k) (c₂ (n - k)) (hL₁ k) (hL₂ (n - k)) d]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    simp only [Finset.mem_Icc] at he; omega
  · set M : ℕ := (β₁ + β₂) * d.natAbs + B₁.natAbs + B₂.natAbs + (β₁ + β₂) * (L₁.natAbs + L₂.natAbs) + 4
    refine ⟨M, fun k hk ↦ ?_⟩
    rw [coeff_mul_eq_sum_Icc (c₁ k) (c₂ (n - k)) (hL₁ k) (hL₂ (n - k)) d]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    simp only [Finset.mem_Icc] at he
    have hlt1 : (β₁ : ℤ) * e < k * k - B₁ := by
      have hsq : (k.natAbs : ℤ) * (k.natAbs : ℤ) = k * k := by cases k <;> simp [Int.negSucc_eq]
      have hB1 : B₁ ≤ (B₁.natAbs : ℤ) := le_trans (le_abs_self B₁) (by rw [Int.abs_eq_natAbs])
      have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      have hL2 : -L₂ ≤ (L₂.natAbs : ℤ) := by omega
      have hkM : (M : ℤ) < (k.natAbs : ℤ) := by exact_mod_cast hk
      have he_le : e ≤ (d.natAbs : ℤ) + (L₂.natAbs : ℤ) := by omega
      have hM_def : (M : ℤ) = ((β₁ : ℤ) + (β₂ : ℤ)) * (d.natAbs : ℤ) + (B₁.natAbs : ℤ) + (B₂.natAbs : ℤ) +
          ((β₁ : ℤ) + (β₂ : ℤ)) * ((L₁.natAbs : ℤ) + (L₂.natAbs : ℤ)) + 4 := by
        dsimp only [M]; push_cast; ring
      have h1 : (β₁ : ℤ) * e ≤ (M : ℤ) := by
        rcases le_or_gt 0 e with he0 | he0 <;> nlinarith
      have h2 : (B₁.natAbs : ℤ) < (M : ℤ) := by nlinarith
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
  unfold TenthOrder.conv
  have hterm0 : ∀ k : ℤ, (c₁ k * c₂ (n - k)).coeff d = 0 := by
    intro k
    rw [coeff_mul_eq_sum_Icc (c₁ k) (c₂ (n - k)) (hL₁ k) (hL₂ (n - k)) d]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases h1 : (β₁ : ℤ) * e < k * k - B₁
    · rw [hc₁ k e h1, zero_mul]
    · have h2 : (β₂ : ℤ) * (d - e) < (n - k) * (n - k) - B₂ := by
        have hcs : ((β₁ : ℤ) + (β₂ : ℤ)) * ((β₂ : ℤ) * (k * k) + (β₁ : ℤ) * ((n - k) * (n - k))) -
            (β₁ : ℤ) * (β₂ : ℤ) * (n * n) =
            ((β₂ : ℤ) * k - (β₁ : ℤ) * (n - k)) ^ 2 := by ring
        have hcs_ge : (β₁ : ℤ) * (β₂ : ℤ) * (n * n) ≤
            ((β₁ : ℤ) + (β₂ : ℤ)) * ((β₂ : ℤ) * (k * k) + (β₁ : ℤ) * ((n - k) * (n - k))) := by
          have := sq_nonneg ((β₂ : ℤ) * k - (β₁ : ℤ) * (n - k))
          linarith
        have hB1 : B₁ ≤ (B₁.natAbs : ℤ) := le_trans (le_abs_self B₁) (by rw [Int.abs_eq_natAbs])
        have hB2 : B₂ ≤ (B₂.natAbs : ℤ) := le_trans (le_abs_self B₂) (by rw [Int.abs_eq_natAbs])
        have hβcast : (β : ℤ) = (β₁ : ℤ) + (β₂ : ℤ) := by dsimp only [β]; push_cast; ring
        have h1' : k * k - B₁ ≤ (β₁ : ℤ) * e := not_lt.mp h1
        have hmul_sum : (β₁ : ℤ) * (β₂ : ℤ) * ((β : ℤ) * d) <
            (β₁ : ℤ) * (β₂ : ℤ) * (n * n - B) :=
          mul_lt_mul_of_pos_left hd (by positivity)
        have hB_inner : (β₂ : ℤ) * B₁ + (β₁ : ℤ) * B₂ ≤
            (β₁ : ℤ) * (β₂ : ℤ) * ((B₁.natAbs : ℤ) + (B₂.natAbs : ℤ)) := by
          have h1b : (1 : ℤ) ≤ (β₁ : ℤ) := by omega
          have h2b : (1 : ℤ) ≤ (β₂ : ℤ) := by omega
          have h01 : 0 ≤ (B₁.natAbs : ℤ) := by positivity
          have h02 : 0 ≤ (B₂.natAbs : ℤ) := by positivity
          have ha : (β₂ : ℤ) * B₁ ≤ (β₂ : ℤ) * ((β₁ : ℤ) * (B₁.natAbs : ℤ)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          have hb : (β₁ : ℤ) * B₂ ≤ (β₁ : ℤ) * ((β₂ : ℤ) * (B₂.natAbs : ℤ)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          linarith
        have hB_est : ((β₁ : ℤ) + (β₂ : ℤ)) * ((β₂ : ℤ) * B₁ + (β₁ : ℤ) * B₂) ≤
            (β₁ : ℤ) * (β₂ : ℤ) * B := by
          have := mul_le_mul_of_nonneg_left hB_inner (by positivity : (0 : ℤ) ≤ (β₁ : ℤ) + (β₂ : ℤ))
          dsimp only [B]; rw [hβcast]; linarith
        have hlin : (β₁ : ℤ) * (β₂ : ℤ) * ((β : ℤ) * d) =
            ((β₁ : ℤ) + (β₂ : ℤ)) * ((β₂ : ℤ) * ((β₁ : ℤ) * e) + (β₁ : ℤ) * ((β₂ : ℤ) * (d - e))) := by
          rw [hβcast]; ring
        have hpos : (0 : ℤ) < ((β₁ : ℤ) + (β₂ : ℤ)) * (β₁ : ℤ) := by positivity
        by_contra hge
        have h2' : (n - k) * (n - k) - B₂ ≤ (β₂ : ℤ) * (d - e) := not_lt.mp hge
        have hcomb : ((β₁ : ℤ) + (β₂ : ℤ)) * ((β₂ : ℤ) * (k * k - B₁) + (β₁ : ℤ) * ((n - k) * (n - k) - B₂)) ≤
            ((β₁ : ℤ) + (β₂ : ℤ)) * ((β₂ : ℤ) * ((β₁ : ℤ) * e) + (β₁ : ℤ) * ((β₂ : ℤ) * (d - e))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_left h1' (by positivity))
            (mul_le_mul_of_nonneg_left h2' (by positivity))
        linarith
      rw [hc₂ (n - k) (d - e) h2, mul_zero]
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
  have hlow1 : ∀ e < L₁, (evalX c₁ h₁ sx ax).coeff e = 0 := fun e he ↦ by
    unfold evalX
    rw [coeff_lsSum_eq_Icc _ (M := 0) (fun n _ ↦ hL₁ n e he)]
    simpa only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton] using hL₁ 0 e he
  have hlow2 : ∀ e < L₂, (evalX c₂ h₂ sx ax).coeff e = 0 := fun e he ↦ by
    unfold evalX
    rw [coeff_lsSum_eq_Icc _ (M := 0) (fun n _ ↦ hL₂ n e he)]
    simpa only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton] using hL₂ 0 e he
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
      have hax : -(A * (u.natAbs : ℤ)) ≤ ax * u := by
        rw [show A = (ax.natAbs : ℤ) from rfl, Int.natCast_natAbs, Int.natCast_natAbs, ← abs_mul]
        exact neg_abs_le (ax * u)
      have hsq : (u.natAbs : ℤ) * (u.natAbs : ℤ) = u * u := by cases u <;> simp [Int.negSucc_eq]
      have hB : B ≤ (B.natAbs : ℤ) := le_trans (le_abs_self B) (by rw [Int.abs_eq_natAbs])
      have huM : (M : ℤ) < (u.natAbs : ℤ) := by exact_mod_cast hu
      have hM_nat : β * Dmax + B.natAbs + (β * ax.natAbs) ^ 2 + β * ax.natAbs + 6 ≤ M := by
        have h1 : β * Dmax ≤ (β₁ + β₂) * Dmax := Nat.mul_le_mul_right Dmax hβle
        have h2 : β * ax.natAbs ≤ (β₁ + β₂) * ax.natAbs := Nat.mul_le_mul_right ax.natAbs hβle
        have h3 : (β * ax.natAbs) ^ 2 ≤ ((β₁ + β₂) * ax.natAbs) ^ 2 := Nat.pow_le_pow_left h2 2
        dsimp only [M]; omega
      have hM_ge : (β : ℤ) * (Dmax : ℤ) + (B.natAbs : ℤ) + ((β : ℤ) * A) ^ 2 + (β : ℤ) * A + 6 ≤ (M : ℤ) := by
        have h' : ((β * Dmax + B.natAbs + (β * ax.natAbs) ^ 2 + β * ax.natAbs + 6 : ℕ) : ℤ) ≤ (M : ℤ) := by
          exact_mod_cast hM_nat
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
        exact h'
      have h1 : (β : ℤ) * A + 2 < (u.natAbs : ℤ) := by
        have : 0 ≤ (β : ℤ) * (Dmax : ℤ) := by positivity
        have : 0 ≤ (B.natAbs : ℤ) := by positivity
        have : 0 ≤ ((β : ℤ) * A) ^ 2 := sq_nonneg _
        linarith
      have h2 : (β : ℤ) * (Dmax : ℤ) + (B.natAbs : ℤ) + 2 < (u.natAbs : ℤ) := by
        have : 0 ≤ ((β : ℤ) * A) ^ 2 := sq_nonneg _
        have : 0 ≤ (β : ℤ) * A := by positivity
        linarith
      have h3 : 2 * (u.natAbs : ℤ) ≤ (u.natAbs : ℤ) * ((u.natAbs : ℤ) - (β : ℤ) * A) := by nlinarith
      have hv_mul : (β : ℤ) * v ≤ (β : ℤ) * (Dmax : ℤ) := mul_le_mul_of_nonneg_left hv (by positivity)
      have hax_mul : -((β : ℤ) * A * (u.natAbs : ℤ)) ≤ (β : ℤ) * (ax * u) := by
        have := mul_le_mul_of_nonneg_left hax (by positivity : (0 : ℤ) ≤ (β : ℤ))
        linarith
      linarith
    rw [hc u (v - ax * u) hlt, mul_zero]
  have hterm_small : ∀ (k m : ℤ), (M < k.natAbs ∨ M < m.natAbs) →
      (c₁ k * c₂ m * zSignPow sx (k + m) * qPow (ax * (k + m))).coeff d = 0 := by
    intro k m hbig
    have hrew : c₁ k * c₂ m * zSignPow sx (k + m) * qPow (ax * (k + m)) =
        (c₁ k * zSignPow sx k * qPow (ax * k)) * (c₂ m * zSignPow sx m * qPow (ax * m)) := by
      rw [zSignPow_add hsx, show ax * (k + m) = ax * k + ax * m by ring, qPow_add]; ring
    rw [hrew, coeff_mul_eq_sum_Icc _ _ (hL₁ k) (hL₂ m) d]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    simp only [Finset.mem_Icc] at he
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    have hL1_le : -L₁ ≤ (L₁.natAbs : ℤ) := by omega
    have hL2_le : -L₂ ≤ (L₂.natAbs : ℤ) := by omega
    have hD : (Dmax : ℤ) = (d.natAbs : ℤ) + (L₁.natAbs : ℤ) + (L₂.natAbs : ℤ) + (E₁.natAbs : ℤ) + (E₂.natAbs : ℤ) := by
      dsimp only [Dmax]; simp only [Nat.cast_add]
    rcases hbig with hk | hm
    · rw [hbound β₁ B₁ c₁ hβ₁ hc₁ (by omega) (by omega) k e hk (by omega), zero_mul]
    · rw [hbound β₂ B₂ c₂ hβ₂ hc₂ (by omega) (by omega) m (d - e) hm (by omega), mul_zero]
  -- LHS as double sum over n ∈ [-K, K], k ∈ [-K, K]
  have hLHS : (evalX (conv c₁ c₂ h₁ h₂) (h₁.conv h₂) sx ax).coeff d =
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (c₁ k * c₂ (n - k) * zSignPow sx n * qPow (ax * n)).coeff d := by
    unfold evalX
    rw [coeff_lsSum_eq_Icc _ (M := K) (fun n hn ↦ hN₀ n (by omega))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    unfold TenthOrder.conv
    rw [show lsSum (fun k ↦ c₁ k * c₂ (n - k)) _ * zSignPow sx n * qPow (ax * n) =
        zSignPow sx n * (qPow (ax * n) * lsSum (fun k ↦ c₁ k * c₂ (n - k)) _) by ring,
      ← lsSum_mul_left, ← lsSum_mul_left]
    rw [coeff_lsSum_eq_Icc _ (M := K) (fun k hk ↦ by
      have heq : zSignPow sx n * (qPow (ax * n) * (c₁ k * c₂ (n - k))) =
          c₁ k * c₂ (n - k) * zSignPow sx (k + (n - k)) * qPow (ax * (k + (n - k))) := by
        rw [show k + (n - k) = n by ring]; ring
      rw [heq]; exact hterm_small k (n - k) (Or.inl (by omega)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ring
  -- RHS as double sum over k ∈ [-M, M], m ∈ [-M, M]
  have hRHS : (evalX c₁ h₁ sx ax * evalX c₂ h₂ sx ax).coeff d =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (c₁ k * c₂ m * zSignPow sx (k + m) * qPow (ax * (k + m))).coeff d := by
    rw [coeff_mul_eq_sum_Icc _ _ hlow1 hlow2 d]
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    have hL1_le : -L₁ ≤ (L₁.natAbs : ℤ) := by omega
    have hL2_le : -L₂ ≤ (L₂.natAbs : ℤ) := by omega
    have hD : (Dmax : ℤ) = (d.natAbs : ℤ) + (L₁.natAbs : ℤ) + (L₂.natAbs : ℤ) + (E₁.natAbs : ℤ) + (E₂.natAbs : ℤ) := by
      dsimp only [Dmax]; simp only [Nat.cast_add]
    have h1e : ∀ e ∈ Finset.Icc L₁ (d - L₂),
        (evalX c₁ h₁ sx ax).coeff e =
          ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c₁ k * zSignPow sx k * qPow (ax * k)).coeff e := by
      intro e he; simp only [Finset.mem_Icc] at he
      unfold evalX
      exact coeff_lsSum_eq_Icc _ (M := M) fun k hk ↦
        hbound β₁ B₁ c₁ hβ₁ hc₁ (by omega) (by omega) k e hk (by omega)
    have h2e : ∀ e ∈ Finset.Icc L₁ (d - L₂),
        (evalX c₂ h₂ sx ax).coeff (d - e) =
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c₂ m * zSignPow sx m * qPow (ax * m)).coeff (d - e) := by
      intro e he; simp only [Finset.mem_Icc] at he
      unfold evalX
      exact coeff_lsSum_eq_Icc _ (M := M) fun m hm ↦
        hbound β₂ B₂ c₂ hβ₂ hc₂ (by omega) (by omega) m (d - e) hm (by omega)
    rw [Finset.sum_congr rfl fun e he ↦ by rw [h1e e he, h2e e he]]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← coeff_mul_eq_sum_Icc _ _ (hL₁ k) (hL₂ m) d]
    congr 1
    rw [zSignPow_add hsx, show ax * (k + m) = ax * k + ax * m by ring, qPow_add]; ring
  rw [hLHS, hRHS]
  -- Biject (k, m) ∈ [-M, M]² into (k + m, k) ∈ [-K, K]²; all outside points vanish by hterm_small
  let S₁ := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let S₂ := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
  let F : ℤ × ℤ → ℚ := fun p ↦ (c₁ p.2 * c₂ (p.1 - p.2) * zSignPow sx p.1 * qPow (ax * p.1)).coeff d
  have h1 : (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (c₁ k * c₂ (n - k) * zSignPow sx n * qPow (ax * n)).coeff d) = ∑ p ∈ S₂, F p := by
    simp only [S₂, F, Finset.sum_product]
  have h2 : (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (c₁ k * c₂ m * zSignPow sx (k + m) * qPow (ax * (k + m))).coeff d) =
      ∑ p ∈ S₁.image (fun q : ℤ × ℤ ↦ (q.1 + q.2, q.1)), F p := by
    rw [Finset.sum_image (by rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; ext <;> omega)]
    simp only [S₁, F, Finset.sum_product, add_sub_cancel_left]
  rw [h1, h2]
  symm
  refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
  · obtain ⟨⟨k, m⟩, hkm, rfl⟩ := Finset.mem_image.mp hp
    simp only [S₁, S₂, Finset.mem_product, Finset.mem_Icc] at hkm ⊢; omega
  · rcases p with ⟨n, k⟩
    have hbig : M < k.natAbs ∨ M < (n - k).natAbs := by
      by_contra hle; push Not at hle
      apply hnot
      refine Finset.mem_image.mpr ⟨(k, n - k), ?_, by simp⟩
      simp only [S₁, Finset.mem_product, Finset.mem_Icc]; omega
    have := hterm_small k (n - k) hbig
    simpa only [F, add_sub_cancel] using this

/-! ### Section 3: Algebraic `conv` Laws (Shift & `mulX`) -/

lemma conv_shift (s : ℤ) {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (n : ℤ) :
    qPow (s * n) * conv c₁ c₂ h₁ h₂ n =
      conv (fun k ↦ qPow (s * k) * c₁ k) (fun k ↦ qPow (s * k) * c₂ k)
        (h₁.shift s) (h₂.shift s) n := by
  unfold TenthOrder.conv
  rw [← lsSum_mul_left]
  refine lsSum_congr _ _ fun k ↦ ?_
  have hexp : s * n = s * k + s * (n - k) := by ring
  rw [hexp, qPow_add]; ring

lemma conv_mulX_left (j : ℤ) {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (n : ℤ) :
    conv (fun k ↦ c₁ (k - j)) c₂ (h₁.mulX j) h₂ n = conv c₁ c₂ h₁ h₂ (n - j) := by
  unfold TenthOrder.conv
  rw [← lsSum_shift ((h₁.mulX j).summable_conv h₂ n) j]
  refine lsSum_congr _ _ fun k ↦ ?_
  rw [show k + j - j = k by ring, show n - (k + j) = n - j - k by ring]

lemma conv_mulX_right (j : ℤ) {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (n : ℤ) :
    conv c₁ (fun k ↦ c₂ (k - j)) h₁ (h₂.mulX j) n = conv c₁ c₂ h₁ h₂ (n - j) := by
  unfold TenthOrder.conv
  refine lsSum_congr _ _ fun k ↦ ?_
  dsimp only
  rw [show n - k - j = n - j - k by ring]

lemma conv_smul_left (f : LSQ) {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (n : ℤ) :
    conv (fun k ↦ f * c₁ k) c₂ (h₁.smul_lsq f) h₂ n = f * conv c₁ c₂ h₁ h₂ n := by
  unfold TenthOrder.conv
  rw [← lsSum_mul_left]
  exact lsSum_congr _ _ fun k ↦ by ring

lemma conv_smul_right (f : LSQ) {c₁ c₂ : ℤ → LSQ} (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (n : ℤ) :
    conv c₁ (fun k ↦ f * c₂ k) h₁ (h₂.smul_lsq f) n = f * conv c₁ c₂ h₁ h₂ n := by
  unfold TenthOrder.conv
  rw [← lsSum_mul_left]
  exact lsSum_congr _ _ fun k ↦ by ring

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
  have hstep : ∀ (k : ℤ) (m : ℤ),
      c (3 * m + k) = c k * qPow (30 * (m * (m - 1) / 2) + (10 * k + 4) * m) := by
    intro k m
    induction m using Int.induction_on with
    | zero => simp
    | succ t ih =>
      rw [show 3 * ((t : ℤ) + 1) + k = (3 * (t : ℤ) + k) + 3 by ring, hrec, ih]
      have h1 := two_mul_div_two_mul_pred (t : ℤ)
      have h2 := two_mul_div_two_mul_pred ((t : ℤ) + 1)
      have hexp : (10 * (3 * (t : ℤ) + k) + 4) + (30 * ((t : ℤ) * ((t : ℤ) - 1) / 2) + (10 * k + 4) * (t : ℤ)) =
          30 * (((t : ℤ) + 1) * ((t : ℤ) + 1 - 1) / 2) + (10 * k + 4) * ((t : ℤ) + 1) := by
        have : 2 * ((10 * (3 * (t : ℤ) + k) + 4) + (30 * ((t : ℤ) * ((t : ℤ) - 1) / 2) + (10 * k + 4) * (t : ℤ))) =
            2 * (30 * (((t : ℤ) + 1) * ((t : ℤ) + 1 - 1) / 2) + (10 * k + 4) * ((t : ℤ) + 1)) := by
          linear_combination 30 * h1 - 30 * h2
        omega
      calc qPow (10 * (3 * (t : ℤ) + k) + 4) * (c k * qPow (30 * ((t : ℤ) * ((t : ℤ) - 1) / 2) + (10 * k + 4) * (t : ℤ)))
          = c k * (qPow (10 * (3 * (t : ℤ) + k) + 4) * qPow (30 * ((t : ℤ) * ((t : ℤ) - 1) / 2) + (10 * k + 4) * (t : ℤ))) := by ring
        _ = c k * qPow (30 * (((t : ℤ) + 1) * ((t : ℤ) + 1 - 1) / 2) + (10 * k + 4) * ((t : ℤ) + 1)) := by
            rw [qPow_mul_qPow, hexp]
    | pred t ih =>
      have hpr := hrec (3 * (-(t : ℤ) - 1) + k)
      rw [show 3 * (-(t : ℤ) - 1) + k + 3 = 3 * (-(t : ℤ)) + k by ring, ih] at hpr
      have h1 := two_mul_div_two_mul_pred (-(t : ℤ))
      have h2 := two_mul_div_two_mul_pred (-(t : ℤ) - 1)
      have hexp : -(10 * (3 * (-(t : ℤ) - 1) + k) + 4) +
          (30 * ((-(t : ℤ)) * (-(t : ℤ) - 1) / 2) + (10 * k + 4) * (-(t : ℤ))) =
          30 * ((-(t : ℤ) - 1) * (-(t : ℤ) - 1 - 1) / 2) + (10 * k + 4) * (-(t : ℤ) - 1) := by
        have : 2 * (-(10 * (3 * (-(t : ℤ) - 1) + k) + 4) +
            (30 * ((-(t : ℤ)) * (-(t : ℤ) - 1) / 2) + (10 * k + 4) * (-(t : ℤ)))) =
            2 * (30 * ((-(t : ℤ) - 1) * (-(t : ℤ) - 1 - 1) / 2) + (10 * k + 4) * (-(t : ℤ) - 1)) := by
          linear_combination 30 * h1 - 30 * h2
        omega
      calc c (3 * (-(t : ℤ) - 1) + k)
          = qPow (-(10 * (3 * (-(t : ℤ) - 1) + k) + 4)) *
              (qPow (10 * (3 * (-(t : ℤ) - 1) + k) + 4) * c (3 * (-(t : ℤ) - 1) + k)) := by
              rw [← mul_assoc, qPow_mul_qPow, neg_add_cancel, qPow_zero, one_mul]
        _ = qPow (-(10 * (3 * (-(t : ℤ) - 1) + k) + 4)) *
              (c k * qPow (30 * ((-(t : ℤ)) * (-(t : ℤ) - 1) / 2) + (10 * k + 4) * (-(t : ℤ)))) := by
              rw [← hpr]
        _ = c k * qPow (30 * ((-(t : ℤ) - 1) * (-(t : ℤ) - 1 - 1) / 2) + (10 * k + 4) * (-(t : ℤ) - 1)) := by
              rw [mul_left_comm, qPow_mul_qPow, hexp]
  have hterm : ∀ (k : ℤ) (m : ℤ),
      c (3 * m + k) * zSignPow sx (3 * m + k) * qPow (ax * (3 * m + k)) =
      c k * zSignPow sx k * qPow (k * ax) *
        (zSignPow (-(-sx)) m * qPow (jExp 30 (10 * k + 4 + 3 * ax) m)) := by
    intro k m
    rw [hstep k m, neg_neg]
    have hsign : zSignPow sx (3 * m + k) = zSignPow sx k * zSignPow sx m := by
      rw [zSignPow_add hsx, show 3 * m = 2 * m + m by ring, zSignPow_add hsx,
        zSignPow_two_mul, one_mul]; ring
    have hexp : 30 * (m * (m - 1) / 2) + (10 * k + 4) * m + ax * (3 * m + k) =
        k * ax + jExp 30 (10 * k + 4 + 3 * ax) m := by unfold jExp; ring
    rw [hsign]
    calc c k * qPow (30 * (m * (m - 1) / 2) + (10 * k + 4) * m) * (zSignPow sx k * zSignPow sx m) *
          qPow (ax * (3 * m + k))
        = c k * zSignPow sx k * zSignPow sx m *
            (qPow (30 * (m * (m - 1) / 2) + (10 * k + 4) * m) * qPow (ax * (3 * m + k))) := by ring
      _ = c k * zSignPow sx k * zSignPow sx m * (qPow (k * ax) * qPow (jExp 30 (10 * k + 4 + 3 * ax) m)) := by
            rw [qPow_mul_qPow, hexp, qPow_add]
      _ = _ := by ring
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
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun n _ hnot ↦ ?_
    simp only [Finset.mem_Icc] at hnot
    exact hN₀ n (by omega)
  have hRHS_k : ∀ (k : ℤ), (k = 0 ∨ k = 1 ∨ k = 2) →
      (c k * thetaDeg3 k sx ax).coeff d =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (c (3 * m + k) * zSignPow sx (3 * m + k) * qPow (ax * (3 * m + k))).coeff d := by
    intro k hk
    unfold thetaDeg3 jTheta
    rw [← mul_assoc, ← mul_assoc, ← lsSum_mul_left]
    rw [coeff_lsSum_eq_Icc _ (M := M) (fun m hm ↦ by
      rcases hk with rfl | rfl | rfl
      · exact hN₁ m (by omega)
      · exact hN₂ m (by omega)
      · exact hN₃ m (by omega))]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hterm k m]
  rw [hLHS, HahnSeries.coeff_add, HahnSeries.coeff_add,
    hRHS_k 0 (Or.inl rfl), hRHS_k 1 (Or.inr (Or.inl rfl)), hRHS_k 2 (Or.inr (Or.inr rfl)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  -- Partition Icc (-3M) (3M + 2) into 3m, 3m + 1, 3m + 2 for m ∈ Icc (-M) M
  have hpart : ∀ f : ℤ → ℚ,
      ∑ n ∈ Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ) + 2), f n =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (f (3 * m + 0) + f (3 * m + 1) + f (3 * m + 2)) := by
    intro f
    have hdisj01 : Disjoint ((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 3 * m + 0))
        ((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 3 * m + 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨m₂, _, h⟩ := Finset.mem_image.mp hx2; omega
    have hdisj012 : Disjoint (((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 3 * m + 0)) ∪
        ((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 3 * m + 1)))
        ((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 3 * m + 2)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp hx2
      rcases Finset.mem_union.mp hx1 with h | h
      · obtain ⟨m₁, _, h⟩ := Finset.mem_image.mp h; omega
      · obtain ⟨m₁, _, h⟩ := Finset.mem_image.mp h; omega
    have hunion : Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ) + 2) =
        (((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 3 * m + 0)) ∪
         ((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 3 * m + 1))) ∪
        ((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 3 * m + 2)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hn
        have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hm with hm | hm | hm
        · left; left; exact ⟨n / 3, by omega, by omega⟩
        · left; right; exact ⟨n / 3, by omega, by omega⟩
        · right; exact ⟨n / 3, by omega, by omega⟩
      · rintro ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩) <;> omega
    rw [hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01,
      Finset.sum_image (fun x _ y _ h ↦ by omega),
      Finset.sum_image (fun x _ y _ h ↦ by omega),
      Finset.sum_image (fun x _ y _ h ↦ by omega),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact hpart _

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
    have : 6 ≤ n * (n - 1) := by nlinarith
    have : 3 ≤ n * (n - 1) / 2 := by omega
    nlinarith
  · have : n ≤ -3 := by omega
    have : 12 ≤ n * (n - 1) := by nlinarith
    have : 6 ≤ n * (n - 1) / 2 := by omega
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
  -- Exact finite-sum evaluation of every entry on e ≤ 10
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
      have hgt := jExp_30_ge_of_abs _ ha n hn
      have hkax : 0 ≤ k * ax := by rcases hk with rfl | rfl | rfl <;> rcases hax with rfl | rfl <;> omega
      omega)]
    have hIcc : Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = {-2, -1, 0, 1, 2} := by decide
    rw [hIcc]
    simp only [neg_neg, coeff_zSignPow_mul, coeff_qPow]
    norm_num; ring
  have hm00_low : ∀ e < 0, m00.coeff e = 0 := fun e he ↦ by
    rw [heval 0 1 2 e (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by omega)]
    norm_num [jExp]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  have hm10_low : ∀ e < 0, m10.coeff e = 0 := fun e he ↦ by
    rw [heval 0 1 7 e (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by omega)]
    norm_num [jExp]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  have hm20_low : ∀ e < 0, m20.coeff e = 0 := fun e he ↦ by
    rw [heval 0 (-1) 2 e (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by omega)]
    norm_num [jExp]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  have hm01_low : ∀ e < 2, m01.coeff e = 0 := fun e he ↦ by
    rw [heval 1 1 2 e (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl) (by omega)]
    norm_num [jExp]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  have hm11_low : ∀ e < 2, m11.coeff e = 0 := fun e he ↦ by
    rw [heval 1 1 7 e (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr rfl) (by omega)]
    norm_num [jExp]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  have hm21_low : ∀ e < 2, m21.coeff e = 0 := fun e he ↦ by
    rw [heval 1 (-1) 2 e (Or.inr (Or.inl rfl)) (Or.inr rfl) (Or.inl rfl) (by omega)]
    norm_num [jExp]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  have hm02_low : ∀ e < 4, m02.coeff e = 0 := fun e he ↦ by
    rw [heval 2 1 2 e (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inl rfl) (by omega)]
    norm_num [jExp]
    repeat rw [ite_eq_right (by omega)]
    norm_num
  have hm22_low : ∀ e < 4, m22.coeff e = 0 := fun e he ↦ by
    rw [heval 2 (-1) 2 e (Or.inr (Or.inr rfl)) (Or.inr rfl) (Or.inl rfl) (by omega)]
    norm_num [jExp]
    repeat rw [ite_eq_right (by omega)]
    norm_num
  have hm12_low : ∀ e < -1, m12.coeff e = 0 := fun e he ↦ by
    rw [heval 2 1 7 e (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr rfl) (by omega)]
    norm_num [jExp]
    repeat rw [ite_eq_right (by omega)]
    norm_num
  -- Compute the 5 leading coefficients needed!
  have hc_m00 : m00.coeff 0 = 1 := by
    rw [heval 0 1 2 0 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by omega)]; norm_num [jExp]
  have hc_m20 : m20.coeff 0 = 1 := by
    rw [heval 0 (-1) 2 0 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by omega)]; norm_num [jExp]
  have hc_m01 : m01.coeff 2 = 1 := by
    rw [heval 1 1 2 2 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl) (by omega)]; norm_num [jExp]
  have hc_m21 : m21.coeff 2 = -1 := by
    rw [heval 1 (-1) 2 2 (Or.inr (Or.inl rfl)) (Or.inr rfl) (Or.inl rfl) (by omega)]; norm_num [jExp]
  have hc_m12 : m12.coeff (-1) = 1 := by
    rw [heval 2 1 7 (-1) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr rfl) (by omega)]; norm_num [jExp]
  -- Compute coeff 1 of each of the 6 products in the determinant!
  have hmul_zero_of_lt : ∀ (f g : LSQ) (a b d : ℤ), (∀ e < a, f.coeff e = 0) →
      (∀ e < b, g.coeff e = 0) → d < a + b → (f * g).coeff d = 0 := by
    intro f g a b d hf hg hd
    rw [coeff_mul_eq_sum_Icc f g hf hg d]
    refine Finset.sum_eq_zero fun e he ↦ ?_; simp only [Finset.mem_Icc] at he; omega
  have hmul_lead : ∀ (f g : LSQ) (a b : ℤ), (∀ e < a, f.coeff e = 0) →
      (∀ e < b, g.coeff e = 0) → (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
    intro f g a b hf hg
    rw [coeff_mul_eq_sum_Icc f g hf hg (a + b), show a + b - b = a by ring, Finset.Icc_self,
      Finset.sum_singleton, show a + b - a = b by ring]
  have hp1 : (m00 * (m11 * m22)).coeff 1 = 0 :=
    hmul_zero_of_lt m00 (m11 * m22) 0 6 1 hm00_low (fun e he ↦ hmul_zero_of_lt m11 m22 2 4 e hm11_low hm22_low he) (by omega)
  have hp2 : (m00 * (m12 * m21)).coeff 1 = -1 := by
    have hlow1221 : ∀ e < 1, (m12 * m21).coeff e = 0 :=
      fun e he ↦ hmul_zero_of_lt m12 m21 (-1) 2 e hm12_low hm21_low (by omega)
    have h1221 : (m12 * m21).coeff 1 = -1 := by
      simpa [hc_m12, hc_m21] using hmul_lead m12 m21 (-1) 2 hm12_low hm21_low
    simpa [hc_m00, h1221] using hmul_lead m00 (m12 * m21) 0 1 hm00_low hlow1221
  have hp3 : (m01 * (m10 * m22)).coeff 1 = 0 :=
    hmul_zero_of_lt m01 (m10 * m22) 2 4 1 hm01_low (fun e he ↦ hmul_zero_of_lt m10 m22 0 4 e hm10_low hm22_low he) (by omega)
  have hp4 : (m01 * (m12 * m20)).coeff 1 = 1 := by
    have hlow1220 : ∀ e < -1, (m12 * m20).coeff e = 0 :=
      fun e he ↦ hmul_zero_of_lt m12 m20 (-1) 0 e hm12_low hm20_low (by omega)
    have h1220 : (m12 * m20).coeff (-1) = 1 := by
      simpa [hc_m12, hc_m20] using hmul_lead m12 m20 (-1) 0 hm12_low hm20_low
    simpa [hc_m01, h1220] using hmul_lead m01 (m12 * m20) 2 (-1) hm01_low hlow1220
  have hp5 : (m02 * (m10 * m21)).coeff 1 = 0 :=
    hmul_zero_of_lt m02 (m10 * m21) 4 2 1 hm02_low (fun e he ↦ hmul_zero_of_lt m10 m21 0 2 e hm10_low hm21_low he) (by omega)
  have hp6 : (m02 * (m11 * m20)).coeff 1 = 0 :=
    hmul_zero_of_lt m02 (m11 * m20) 4 2 1 hm02_low (fun e he ↦ hmul_zero_of_lt m11 m20 2 0 e hm11_low hm20_low he) (by omega)
  have hexp : m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) +
      m02 * (m10 * m21 - m11 * m20) =
      m00 * (m11 * m22) - m00 * (m12 * m21) - m01 * (m10 * m22) + m01 * (m12 * m20) +
      m02 * (m10 * m21) - m02 * (m11 * m20) := by ring
  rw [hexp] at h1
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
  have hc0 : c 0 = 0 := by
    have h : det * c 0 = 0 := by
      linear_combination -(m11 * m22 - m12 * m21) * e0 + (m01 * m22 - m02 * m21) * e1 -
        (m01 * m12 - m02 * m11) * e2
    exact (mul_eq_zero.mp h).resolve_left hdet_ne
  have hc1 : c 1 = 0 := by
    have h : det * c 1 = 0 := by
      linear_combination (m10 * m22 - m12 * m20) * e0 - (m00 * m22 - m02 * m20) * e1 +
        (m00 * m12 - m02 * m10) * e2
    exact (mul_eq_zero.mp h).resolve_left hdet_ne
  have hc2 : c 2 = 0 := by
    have h : det * c 2 = 0 := by
      linear_combination -(m10 * m21 - m11 * m20) * e0 + (m00 * m21 - m01 * m20) * e1 -
        (m00 * m11 - m01 * m10) * e2
    exact (mul_eq_zero.mp h).resolve_left hdet_ne
  intro sx hsx ax
  rw [theta_deg3_evalX_eq_basis c hc hrec hsx ax, hc0, hc1, hc2]
  simp


end LostNotebook.MockTheta.TenthOrder
