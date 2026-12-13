/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG.ThetaJ

/-!
# Hickerson (1988) `jTheta` Dissection, Multisection, and Quintuple Product Identities

Proves the fundamental formal theta identities over `LSQ = HahnSeries ℤ ℚ` from
Hickerson (1988) Section 1 and Hickerson–Mortenson (2014) Section 1:
* `jTheta_psi`: `j(-1; q^k) = 2 · ψ(q^k)`.
* `jTheta_dissect` (Hickerson 1988, Theorem 1.1 / HM (1.2f)): general `m`-dissection of `j(s q^a; q^Q)`,
  with explicit `m = 2`, `m = 3`, `m = 5` specializations.
* `jTheta_sign_sub`, `jTheta_sign_add` (Hickerson 1988, Theorem 1.2 / HM (1.4c)–(1.4d)):
  sign-split product formulas derived from `schroeter_identity`.
* `jTheta_neg_mul` (HM (1.2c)): `J_{2Q} · j(s q^a; q^Q) · j(-s q^a; q^Q) = J_Q² · j(q^{2a}; q^{2Q})`.
* `jTheta_split_n` (HM (1.2d)): `J_{nQ}^n · j(s q^a; q^Q) = J_Q · ∏_{k=0}^{n-1} j(s q^{a+kQ}; q^{nQ})`,
  with `jTheta_split2`, `jTheta_split3` corollaries.
* `quintuple_product_jTheta` (Hickerson 1988, Theorem 1.0 / HM (1.4a)):
  `j(s q^a; q^Q) · (j(s q^{Q+3a}; q^{3Q}) + s q^a j(s q^{2Q+3a}; q^{3Q})) = J_Q · j(q^{2a}; q^Q)`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.Core.HickersonG

/-! ### Section 1: Bridge to `ramanujanPsi` and Product Form of `j(-1; q^k)` -/

private lemma eulerProd_mul_qPochhammerInf_neg_sq :
    eulerProd ℤ * (qPochhammerInf (-X : ℤ⟦X⟧) X) ^ 2 = ramanujanPsi ℤ := by
  have h1 := ramanujanPsi_mul_qPochhammerInf ℤ
  have h2 := euler_odd_distinct ℤ
  have h3 := eulerProd_mul_neg ℤ
  calc eulerProd ℤ * (qPochhammerInf (-X : ℤ⟦X⟧) X) ^ 2
      = (eulerProd ℤ * qPochhammerInf (-X : ℤ⟦X⟧) X) * qPochhammerInf (-X : ℤ⟦X⟧) X := by ring
    _ = eulerProdPow ℤ 2 * qPochhammerInf (-X : ℤ⟦X⟧) X := by rw [h3]
    _ = (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * ramanujanPsi ℤ) * qPochhammerInf (-X : ℤ⟦X⟧) X := by
          rw [← h1]
    _ = (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * qPochhammerInf (-X : ℤ⟦X⟧) X) * ramanujanPsi ℤ := by
          ring
    _ = ramanujanPsi ℤ := by rw [h2, one_mul]

/-- Bridge from `j(-1; q^k)` to Ramanujan's `ψ(q^k)`:
`jTheta (-1) 0 k = 2 * toLSQ ((ramanujanPsi ℤ).expand k)`. -/
lemma jTheta_psi {k : ℕ} (hk : 0 < k) :
    jTheta (-1) 0 (k : ℤ) (by omega) =
      2 * toLSQ ((ramanujanPsi ℤ).expand k (by omega)) := by
  have hk0 : k ≠ 0 := by omega
  have hQ : (0 : ℤ) < k := by omega
  ext d
  unfold jTheta
  have hker : ∀ n : ℤ, jExp (k : ℤ) 0 n = (k : ℤ) * (n * (n - 1) / 2) := fun n ↦ by
    unfold jExp; ring
  have hnn : ∀ n : ℤ, 0 ≤ n * (n - 1) / 2 := fun n ↦ by
    have h2 := two_mul_div_two_mul_pred n
    have : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with h | h <;> nlinarith
    omega
  have hM : ∀ n : ℤ, d.natAbs + 2 < n.natAbs →
      (zSignPow (-(-1 : ℤ)) n * qPow (jExp (k : ℤ) 0 n)).coeff d = 0 := by
    intro n hn
    rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, ite_eq_right]
    have h2 := two_mul_div_two_mul_pred n
    have hna : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by cases n <;> simp [Int.negSucc_eq]
    have h1 : (d.natAbs : ℤ) + 3 ≤ (n.natAbs : ℤ) := by omega
    have hge : 2 * ((d.natAbs : ℤ) + 1) < n * (n - 1) := by
      rcases le_or_gt 0 n with h | h
      · have : (n.natAbs : ℤ) = n := by omega
        nlinarith
      · have : (n.natAbs : ℤ) = -n := by omega
        nlinarith
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    have : d < (k : ℤ) * (n * (n - 1) / 2) := by nlinarith
    omega
  rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta (-1) 0 hQ) hM]
  rw [show (2 : LSQ) = zC 2 from rfl, coeff_zC_mul]
  cases d with
  | negSucc m =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero m), mul_zero]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, ite_eq_right]
    have := hnn n; have : (Int.negSucc m : ℤ) < 0 := Int.negSucc_lt_zero m; nlinarith
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    rw [coeff_toLSQ_ofNat]
    by_cases hdiv : k ∣ m
    · obtain ⟨r, rfl⟩ := hdiv
      rw [PowerSeries.coeff_expand_mul k hk0, coeff_ramanujanPsi]
      by_cases htri : ∃ t : ℕ, triNat t = r
      · rw [ite_eq_left htri]
        obtain ⟨t, ht⟩ := htri
        have ht2 : 2 * r = t * (t + 1) := by
          have := two_mul_triNat t; omega
        have hj_pos : jExp (k : ℤ) 0 ((t : ℤ) + 1) = ((k * r : ℕ) : ℤ) := by
          rw [hker]
          have h2 := two_mul_div_two_mul_pred ((t : ℤ) + 1)
          have : ((t : ℤ) + 1) * ((t : ℤ) + 1 - 1) / 2 = (r : ℤ) := by
            have ht2z : (2 : ℤ) * (r : ℤ) = (t : ℤ) * ((t : ℤ) + 1) := by exact_mod_cast ht2
            nlinarith
          rw [this]; push_cast; ring
        have hj_neg : jExp (k : ℤ) 0 (-(t : ℤ)) = ((k * r : ℕ) : ℤ) := by
          rw [hker]
          have h2 := two_mul_div_two_mul_pred (-(t : ℤ))
          have : (-(t : ℤ)) * (-(t : ℤ) - 1) / 2 = (r : ℤ) := by
            have ht2z : (2 : ℤ) * (r : ℤ) = (t : ℤ) * ((t : ℤ) + 1) := by exact_mod_cast ht2
            nlinarith
          rw [this]; push_cast; ring
        have htle : t ≤ k * r + 1 := by
          have h1 : t ≤ r + 1 := by nlinarith
          have h2 : r ≤ k * r := Nat.le_mul_of_pos_left r hk
          omega
        have hsub : ({-(t : ℤ), (t : ℤ) + 1} : Finset ℤ) ⊆
            Finset.Icc (-((k * r + 2 : ℕ) : ℤ)) ((k * r + 2 : ℕ) : ℤ) := by
          intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hn ⊢
          rcases hn with rfl | rfl <;> omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by omega : -(t : ℤ) ≠ (t : ℤ) + 1)]
          rw [neg_neg, zSignPow_one_base, one_mul, zSignPow_one_base, one_mul,
            coeff_qPow, coeff_qPow, ite_eq_left hj_neg, ite_eq_left hj_pos]
          norm_num
        · intro n _ hnot
          rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow, ite_eq_right]
          intro heq
          apply hnot
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rw [hker] at heq
          have h2 := two_mul_div_two_mul_pred n
          have hdiv' : n * (n - 1) / 2 = (r : ℤ) := by push_cast at heq; nlinarith
          have hquad : n * (n - 1) = (t : ℤ) * ((t : ℤ) + 1) := by
            have ht2z : (2 : ℤ) * (r : ℤ) = (t : ℤ) * ((t : ℤ) + 1) := by exact_mod_cast ht2
            omega
          have hfac : (n + (t : ℤ)) * (n - ((t : ℤ) + 1)) = 0 := by nlinarith
          rcases mul_eq_zero.mp hfac with h' | h' <;> omega
      · rw [ite_eq_right htri, Int.cast_zero, mul_zero]
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, ite_eq_right]
        intro heq
        apply htri
        have h2 := two_mul_div_two_mul_pred n
        have hdiv' : n * (n - 1) / 2 = (r : ℤ) := by push_cast at heq; nlinarith
        rcases le_or_gt 0 n with h | h
        · rcases eq_or_lt_of_le h with rfl | hpos
          · exact ⟨0, by unfold triNat; omega⟩
          · refine ⟨(n - 1).toNat, ?_⟩
            have hnt : ((n - 1).toNat : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
            have h2t := two_mul_triNat (n - 1).toNat
            zify at h2t; rw [hnt] at h2t; nlinarith
        · refine ⟨(-n).toNat, ?_⟩
          have hnt : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
          have h2t := two_mul_triNat (-n).toNat
          zify at h2t; rw [hnt] at h2t; nlinarith
    · rw [PowerSeries.coeff_expand_of_not_dvd k hk0 (ramanujanPsi ℤ) hdiv, Int.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, ite_eq_right]
      intro heq
      apply hdiv
      have hnn' := hnn n
      refine ⟨(n * (n - 1) / 2).toNat, ?_⟩
      have hcast : ((n * (n - 1) / 2).toNat : ℤ) = n * (n - 1) / 2 := Int.toNat_of_nonneg hnn'
      exact_mod_cast (by push_cast; rw [hcast]; exact heq.symm :
        (m : ℤ) = ((k * (n * (n - 1) / 2).toNat : ℕ) : ℤ))

lemma jTheta_neg_one_zero_eq_prod {k : ℕ} (hk : 0 < k) :
    jTheta (-1) 0 (k : ℤ) (by omega) =
      2 * toLSQ (eulerProdPow ℤ k * (qPochhammerInf (-((X : ℤ⟦X⟧) ^ k)) (X ^ k)) ^ 2) := by
  have hk0 : k ≠ 0 := by omega
  rw [jTheta_psi hk]
  congr 2
  rw [← eulerProd_mul_qPochhammerInf_neg_sq, map_mul, map_pow,
    eulerProdPow_eq_expand ℤ hk0, expand_qPochhammerInf hk0 PowerSeries.constantCoeff_X,
    map_neg, PowerSeries.expand_X]

/-! ### Section 2: General `m`-Dissection of `jTheta` (Hickerson 1988, Theorem 1.1) -/

/-- **Hickerson (1988), Theorem 1.1 (`m`-dissection of `jTheta`)**:
for any `m > 0`, `s² = 1`, `a : ℤ`, `Q > 0`:
$$j(s q^a; q^Q) = \sum_{k=0}^{m-1} (-s)^k q^{Q \binom{k}{2} + a k}
  j\bigl(-(-s)^m q^{Q \binom{m}{2} + m a + m k Q};\; q^{m^2 Q}\bigr).$$ -/
theorem jTheta_dissect {m : ℕ} (hm : 0 < m) {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ)
    {Q : ℤ} (hQ : 0 < Q) :
    jTheta s a Q hQ =
      ∑ k ∈ Finset.range m,
        zSignPow (-s) (k : ℤ) * qPow (Q * ((k : ℤ) * ((k : ℤ) - 1) / 2) + a * (k : ℤ)) *
          jTheta (-((-s) ^ m))
            (Q * ((m : ℤ) * ((m : ℤ) - 1) / 2) + (m : ℤ) * a + (m : ℤ) * (k : ℤ) * Q)
            ((m : ℤ) * (m : ℤ) * Q) (by positivity) := by
  have hQ' : 0 < (m : ℤ) * (m : ℤ) * Q := by positivity
  have hns : (-s) ^ 2 = 1 := by ring_nf; exact hs
  have hexp_split : ∀ (k : ℕ) (r : ℤ),
      Q * ((k : ℤ) * ((k : ℤ) - 1) / 2) + a * (k : ℤ) +
        jExp ((m : ℤ) * (m : ℤ) * Q)
          (Q * ((m : ℤ) * ((m : ℤ) - 1) / 2) + (m : ℤ) * a + (m : ℤ) * (k : ℤ) * Q) r =
      jExp Q a ((m : ℤ) * r + (k : ℤ)) := by
    intro k r
    unfold jExp
    have h1 := two_mul_div_two_mul_pred (k : ℤ)
    have h2 := two_mul_div_two_mul_pred r
    have h3 := two_mul_div_two_mul_pred (m : ℤ)
    have h4 := two_mul_div_two_mul_pred ((m : ℤ) * r + (k : ℤ))
    have hmul : 2 * (Q * ((k : ℤ) * ((k : ℤ) - 1) / 2) + a * (k : ℤ) +
        ((m : ℤ) * (m : ℤ) * Q * (r * (r - 1) / 2) +
          (Q * ((m : ℤ) * ((m : ℤ) - 1) / 2) + (m : ℤ) * a + (m : ℤ) * (k : ℤ) * Q) * r)) =
        2 * (Q * (((m : ℤ) * r + (k : ℤ)) * ((m : ℤ) * r + (k : ℤ) - 1) / 2) +
          a * ((m : ℤ) * r + (k : ℤ))) := by
      linear_combination Q * h1 + (m : ℤ) * (m : ℤ) * Q * h2 + Q * r * h3 - Q * h4
    omega
  have hsign_split : ∀ (k : ℕ) (r : ℤ),
      zSignPow (-s) (k : ℤ) * zSignPow (-(-((-s) ^ m))) r =
        zSignPow (-s) ((m : ℤ) * r + (k : ℤ)) := by
    intro k r
    rw [neg_neg, add_comm, zSignPow_add hns]
    congr 1
    -- Show zSignPow ((-s)^m) r = zSignPow (-s) (m * r)
    have hpow : ∀ n : ℕ, (-s) ^ n = if (n : ℤ) % 2 = 0 then 1 else -s := by
      intro n
      rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [ite_eq_left (by omega), show t + t = 2 * t by ring, pow_mul, hns, one_pow]
      · rw [ite_eq_right (by omega), pow_succ, pow_mul, hns, one_pow, one_mul]
    rw [hpow m]
    unfold zSignPow
    by_cases hm2 : (m : ℤ) % 2 = 0
    · rw [ite_eq_left hm2]
      have hmr : ((m : ℤ) * r) % 2 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t : ℤ, (m : ℤ) = 2 * t := Int.dvd_of_emod_eq_zero hm2
        rw [ht, show 2 * t * r = 2 * (t * r) by ring]; omega
      rw [ite_eq_left hmr]
      split_ifs <;> simp
    · rw [ite_eq_right hm2]
      have hiff : ((m : ℤ) * r) % 2 = 0 ↔ r % 2 = 0 := by
        have hm1 : (m : ℤ) % 2 = 1 := by omega
        constructor <;> intro h
        · by_contra hr
          have hr1 : r % 2 = 1 := by omega
          have : ((m : ℤ) * r) % 2 = 1 := by rw [Int.mul_emod, hm1, hr1]; decide
          omega
        · rw [Int.mul_emod, hm1, h]; decide
      by_cases hr : r % 2 = 0
      · rw [ite_eq_left hr, ite_eq_left (hiff.mpr hr)]
      · rw [ite_eq_right hr, ite_eq_right (fun hc ↦ hr (hiff.mp hc))]
  ext d
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear hQ a
  set L : ℕ := d.natAbs + C + m + 2
  have hLHS : (jTheta s a Q hQ).coeff d =
      ∑ n ∈ Finset.Icc (-((m * L : ℕ) : ℤ)) (((m * L + m - 1 : ℕ) : ℤ)),
        (zSignPow (-s) n * qPow (jExp Q a n)).coeff d := by
    unfold jTheta
    have hbig := coeff_lsSum_eq_Icc (isSummableLS_jTheta s a hQ) (d := d) (M := m * L + m) fun n hn ↦ by
      have : L ≤ m * L := Nat.le_mul_of_pos_left L hm
      have hne : jExp Q a n ≠ d := by have := (hBC n).2 d (by omega); unfold jExp; omega
      rw [coeff_zSignPow_mul, coeff_qPow, ite_eq_right hne, mul_zero]
    rw [hbig]
    symm
    refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hn hnot ↦ ?_)
    · simp only [Finset.mem_Icc] at hn ⊢; omega
    · simp only [Finset.mem_Icc] at hn hnot
      have hna : d.natAbs + C + 1 < n.natAbs := by
        have : L ≤ m * L := Nat.le_mul_of_pos_left L hm
        omega
      have hne : jExp Q a n ≠ d := by have := (hBC n).2 d (by omega); unfold jExp; omega
      rw [coeff_zSignPow_mul, coeff_qPow, ite_eq_right hne, mul_zero]
  have hRHS : (∑ k ∈ Finset.range m,
        zSignPow (-s) (k : ℤ) * qPow (Q * ((k : ℤ) * ((k : ℤ) - 1) / 2) + a * (k : ℤ)) *
          jTheta (-((-s) ^ m))
            (Q * ((m : ℤ) * ((m : ℤ) - 1) / 2) + (m : ℤ) * a + (m : ℤ) * (k : ℤ) * Q)
            ((m : ℤ) * (m : ℤ) * Q) hQ').coeff d =
      ∑ k ∈ Finset.range m, ∑ r ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (zSignPow (-s) ((m : ℤ) * r + (k : ℤ)) * qPow (jExp Q a ((m : ℤ) * r + (k : ℤ)))).coeff d := by
    have hcoeff_sum : ∀ (S : Finset ℕ) (f : ℕ → LSQ), (∑ i ∈ S, f i).coeff d = ∑ i ∈ S, (f i).coeff d := by
      intro S f
      induction S using Finset.cons_induction with
      | empty => simp
      | cons x S hx ih => rw [Finset.sum_cons, Finset.sum_cons, HahnSeries.coeff_add, ih]
    rw [hcoeff_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    unfold jTheta
    rw [← lsSum_mul_left]
    rw [coeff_lsSum_eq_Icc (isSummableLS_mul_left _ (isSummableLS_jTheta _ _ hQ')) (M := L) fun r hr ↦ by
      have hterm : zSignPow (-s) (k : ℤ) * qPow (Q * ((k : ℤ) * ((k : ℤ) - 1) / 2) + a * (k : ℤ)) *
          (zSignPow (- -(-s) ^ m) r * qPow (jExp ((m : ℤ) * (m : ℤ) * Q)
            (Q * ((m : ℤ) * ((m : ℤ) - 1) / 2) + (m : ℤ) * a + (m : ℤ) * (k : ℤ) * Q) r)) =
          zSignPow (-s) ((m : ℤ) * r + (k : ℤ)) * qPow (jExp Q a ((m : ℤ) * r + (k : ℤ))) := by
        calc _ = (zSignPow (-s) (k : ℤ) * zSignPow (- -(-s) ^ m) r) *
              (qPow (Q * ((k : ℤ) * ((k : ℤ) - 1) / 2) + a * (k : ℤ)) *
                qPow (jExp ((m : ℤ) * (m : ℤ) * Q)
                  (Q * ((m : ℤ) * ((m : ℤ) - 1) / 2) + (m : ℤ) * a + (m : ℤ) * (k : ℤ) * Q) r)) := by ring
          _ = _ := by rw [hsign_split k r, qPow_mul_qPow, hexp_split k r]
      have hna : d.natAbs + C + 1 < ((m : ℤ) * r + (k : ℤ)).natAbs := by
        have h1 : (L : ℤ) + 1 ≤ (r.natAbs : ℤ) := by omega
        have h2 : (L : ℤ) + 1 ≤ (m : ℤ) * (r.natAbs : ℤ) := by nlinarith
        have h3 : (m : ℤ) * (r.natAbs : ℤ) = (((m : ℤ) * r).natAbs : ℤ) := by
          rw [Int.natAbs_mul]; simp
        omega
      have hne : jExp Q a ((m : ℤ) * r + (k : ℤ)) ≠ d := by
        have := (hBC ((m : ℤ) * r + (k : ℤ))).2 d (by omega); unfold jExp; omega
      rw [hterm, coeff_zSignPow_mul, coeff_qPow, ite_eq_right hne, mul_zero]]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    calc _ = (zSignPow (-s) (k : ℤ) * zSignPow (- -(-s) ^ m) r) *
          (qPow (Q * ((k : ℤ) * ((k : ℤ) - 1) / 2) + a * (k : ℤ)) *
            qPow (jExp ((m : ℤ) * (m : ℤ) * Q)
              (Q * ((m : ℤ) * ((m : ℤ) - 1) / 2) + (m : ℤ) * a + (m : ℤ) * (k : ℤ) * Q) r)) := by ring
      _ = _ := by rw [hsign_split k r, qPow_mul_qPow, hexp_split k r]
  rw [hLHS, hRHS, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p : ℕ × ℤ ↦ (m : ℤ) * p.2 + (p.1 : ℤ))
    (fun n : ℤ ↦ ((n % (m : ℤ)).toNat, n / (m : ℤ))) ?_ ?_ ?_ ?_ ?_
  · intro ⟨k, r⟩ hkr
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hkr ⊢
    have h1 : -((m : ℤ) * (L : ℤ)) ≤ (m : ℤ) * r := by nlinarith
    have h2 : (m : ℤ) * r ≤ (m : ℤ) * (L : ℤ) := by nlinarith
    push_cast; omega
  · intro n hn
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hn ⊢
    have hmod_nn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
    have hmod_lt : n % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos n (by omega)
    have hdiv := Int.mul_ediv_add_emod n (m : ℤ)
    refine ⟨by omega, ?_, ?_⟩
    · by_contra hlt
      have h1 : n / (m : ℤ) ≤ -(L : ℤ) - 1 := by omega
      have h2 : (m : ℤ) * (n / (m : ℤ)) ≤ (m : ℤ) * (-(L : ℤ) - 1) := by nlinarith
      push_cast at hn; nlinarith
    · by_contra hgt
      have h1 : (L : ℤ) + 1 ≤ n / (m : ℤ) := by omega
      have h2 : (m : ℤ) * ((L : ℤ) + 1) ≤ (m : ℤ) * (n / (m : ℤ)) := by nlinarith
      have hhi : ((m * L + m - 1 : ℕ) : ℤ) = (m : ℤ) * (L : ℤ) + (m : ℤ) - 1 := by omega
      rw [hhi] at hn; nlinarith
  · intro ⟨k, r⟩ hkr
    simp only [Finset.mem_product, Finset.mem_range] at hkr
    ext <;> dsimp only
    · rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; simp
    · rw [Int.mul_add_ediv_left r (k : ℤ) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
        add_zero]
  · intro n _
    have hmod_nn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
    rw [Int.toNat_of_nonneg hmod_nn, Int.mul_ediv_add_emod]
  · intro _ _; rfl

/-- `m = 2` dissection of `jTheta`:
`j(s q^a; q^Q) = j(-q^{Q + 2a}; q^{4Q}) - s q^a j(-q^{3Q + 2a}; q^{4Q})`. -/
lemma jTheta_dissect2 {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta s a Q hQ =
      jTheta (-1) (Q + 2 * a) (4 * Q) (by omega) -
      zC s * qPow a * jTheta (-1) (3 * Q + 2 * a) (4 * Q) (by omega) := by
  have h := jTheta_dissect (m := 2) (by decide) hs a hQ
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have hns2 : -((-s) ^ 2) = -1 := by
    calc -((-s) ^ 2) = -(s ^ 2) := by ring
      _ = -1 := by rw [hs]
  rw [h]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, mul_zero, add_zero, zero_add,
    mul_one, Int.zero_ediv, sub_self, zSignPow_zero, qPow_zero, one_mul, zSignPow_one, zC_neg,
    show (2 : ℤ) * (2 - 1) / 2 = 1 by decide,
    show (2 : ℤ) * 2 * Q = 4 * Q by ring,
    show Q + 2 * a + 2 * Q = 3 * Q + 2 * a by ring, hns2]
  ring

/-- `m = 3` dissection of `jTheta`:
`j(s q^a; q^Q) = j(s q^{3Q+3a}; q^{9Q}) - s q^a j(s q^{6Q+3a}; q^{9Q}) + q^{Q+2a} j(s q^{9Q+3a}; q^{9Q})`. -/
lemma jTheta_dissect3 {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta s a Q hQ =
      jTheta s (3 * Q + 3 * a) (9 * Q) (by omega) -
      zC s * qPow a * jTheta s (6 * Q + 3 * a) (9 * Q) (by omega) +
      qPow (Q + 2 * a) * jTheta s (9 * Q + 3 * a) (9 * Q) (by omega) := by
  have h := jTheta_dissect (m := 3) (by decide) hs a hQ
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have hns3 : -((-s) ^ 3) = s := by
    calc -((-s) ^ 3) = s ^ 2 * s := by ring
      _ = s := by rw [hs, one_mul]
  rw [h]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, mul_zero, add_zero, zero_add,
    mul_one, Int.zero_ediv, sub_self, zSignPow_zero, qPow_zero, one_mul, zSignPow_one, zC_neg,
    show zSignPow (-s) 2 = 1 from by simpa using zSignPow_two_mul (-s) 1,
    show (3 : ℤ) * (3 - 1) / 2 = 3 by decide,
    show (2 : ℤ) * (2 - 1) / 2 = 1 by decide,
    show (3 : ℤ) * 3 * Q = 9 * Q by ring,
    show Q * 3 + 3 * a = 3 * Q + 3 * a by ring,
    show 3 * Q + 3 * a + 3 * Q = 6 * Q + 3 * a by ring,
    show 3 * Q + 3 * a + 3 * 2 * Q = 9 * Q + 3 * a by ring,
    show Q + a * 2 = Q + 2 * a by ring, hns3]
  ring

/-! ### Section 3: Sign-Split Product Identities (Hickerson 1988, Theorem 1.2) -/

/-- **Hickerson (1988), Theorem 1.2 (difference)** (HM (1.4c)):
`j(-s₁ q^a; q^Q) j(s₂ q^b; q^Q) - j(s₁ q^a; q^Q) j(-s₂ q^b; q^Q)`
`= 2 s₁ q^a j(s₁ s₂ q^{b - a}; q^{2Q}) j(s₁ s₂ q^{Q + a + b}; q^{2Q})`. -/
theorem jTheta_sign_sub {s₁ s₂ : ℤ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (a b : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta (-s₁) a Q hQ * jTheta s₂ b Q hQ - jTheta s₁ a Q hQ * jTheta (-s₂) b Q hQ =
      2 * zC s₁ * qPow a * jTheta (s₁ * s₂) (b - a) (2 * Q) (by omega) *
        jTheta (s₁ * s₂) (Q + a + b) (2 * Q) (by omega) := by
  have hns₁ : (-s₁) ^ 2 = 1 := by ring_nf; exact hs₁
  have hns₂ : (-s₂) ^ 2 = 1 := by ring_nf; exact hs₂
  have h1 := schroeter_identity hs₂ hns₁ b a hQ
  have h2 := schroeter_identity hns₂ hs₁ b a hQ
  have hsign1 : -(s₂ * -s₁) = s₁ * s₂ := by ring
  have hsign2 : -(-s₂ * s₁) = s₁ * s₂ := by ring
  rw [hsign1, zC_neg] at h1
  rw [hsign2] at h2
  have hcomm : jTheta (-s₁) a Q hQ * jTheta s₂ b Q hQ - jTheta s₁ a Q hQ * jTheta (-s₂) b Q hQ =
      jTheta s₂ b Q hQ * jTheta (-s₁) a Q hQ - jTheta (-s₂) b Q hQ * jTheta s₁ a Q hQ := by ring
  rw [hcomm, h1, h2, show b + a = a + b by ring, show Q + b + a = Q + a + b by ring]
  ring

/-- **Hickerson (1988), Theorem 1.2 (sum)** (HM (1.4d)):
`j(-s₁ q^a; q^Q) j(s₂ q^b; q^Q) + j(s₁ q^a; q^Q) j(-s₂ q^b; q^Q)`
`= 2 j(s₁ s₂ q^{a + b}; q^{2Q}) j(s₁ s₂ q^{Q + b - a}; q^{2Q})`. -/
theorem jTheta_sign_add {s₁ s₂ : ℤ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (a b : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta (-s₁) a Q hQ * jTheta s₂ b Q hQ + jTheta s₁ a Q hQ * jTheta (-s₂) b Q hQ =
      2 * jTheta (s₁ * s₂) (a + b) (2 * Q) (by omega) *
        jTheta (s₁ * s₂) (Q + b - a) (2 * Q) (by omega) := by
  have hns₁ : (-s₁) ^ 2 = 1 := by ring_nf; exact hs₁
  have hns₂ : (-s₂) ^ 2 = 1 := by ring_nf; exact hs₂
  have h1 := schroeter_identity hs₂ hns₁ b a hQ
  have h2 := schroeter_identity hns₂ hs₁ b a hQ
  have hsign1 : -(s₂ * -s₁) = s₁ * s₂ := by ring
  have hsign2 : -(-s₂ * s₁) = s₁ * s₂ := by ring
  rw [hsign1, zC_neg] at h1
  rw [hsign2] at h2
  have hcomm : jTheta (-s₁) a Q hQ * jTheta s₂ b Q hQ + jTheta s₁ a Q hQ * jTheta (-s₂) b Q hQ =
      jTheta s₂ b Q hQ * jTheta (-s₁) a Q hQ + jTheta (-s₂) b Q hQ * jTheta s₁ a Q hQ := by ring
  rw [hcomm, h1, h2, show b + a = a + b by ring, show Q + b + a = Q + a + b by ring]
  ring

/-! ### Section 4: `jTheta_neg_mul` (HM (1.2c)) and `jTheta_split_n` (HM (1.2d)) -/

/-- **Sign-Pairing Identity for `jTheta`** (HM (1.2c)):
`J_{2Q} · j(s q^a; q^Q) · j(-s q^a; q^Q) = J_Q² · j(q^{2a}; q^{2Q})`. -/
theorem jTheta_neg_mul {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    toLSQ (eulerProdPow ℤ (2 * Q).toNat) * jTheta s a Q hQ * jTheta (-s) a Q hQ =
      (toLSQ (eulerProdPow ℤ Q.toNat)) ^ 2 * jTheta 1 (2 * a) (2 * Q) (by omega) := by
  have hcases : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> omega
  suffices h1 : toLSQ (eulerProdPow ℤ (2 * Q).toNat) * jTheta 1 a Q hQ * jTheta (-1) a Q hQ =
      (toLSQ (eulerProdPow ℤ Q.toNat)) ^ 2 * jTheta 1 (2 * a) (2 * Q) (by omega) by
    rcases hcases with rfl | rfl
    · exact h1
    · rw [neg_neg, mul_right_comm]; exact h1
  set r := a % Q
  set k := a / Q
  have ha : a = r + k * Q := by have := Int.mul_ediv_add_emod a Q; linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg a (by omega)
  have hrQ : r < Q := Int.emod_lt_of_pos a hQ
  have h2a : 2 * (r + k * Q) = 2 * r + k * (2 * Q) := by ring
  rw [ha, h2a, jTheta_shift_mul (by norm_num) r k hQ,
    jTheta_shift_mul (by norm_num) r k hQ,
    jTheta_shift_mul (by norm_num) (2 * r) k (by omega : 0 < 2 * Q)]
  rw [neg_neg, zSignPow_one_base, one_mul]
  have hexp : -(Q * (k * (k - 1) / 2) + r * k) + -(Q * (k * (k - 1) / 2) + r * k) =
      -(2 * Q * (k * (k - 1) / 2) + 2 * r * k) := by ring
  have hq : qPow (-(Q * (k * (k - 1) / 2) + r * k)) * qPow (-(Q * (k * (k - 1) / 2) + r * k)) =
      qPow (-(2 * Q * (k * (k - 1) / 2) + 2 * r * k)) := by rw [qPow_mul_qPow, hexp]
  suffices hred : toLSQ (eulerProdPow ℤ (2 * Q).toNat) * jTheta 1 r Q hQ * jTheta (-1) r Q hQ =
      (toLSQ (eulerProdPow ℤ Q.toNat)) ^ 2 * jTheta 1 (2 * r) (2 * Q) (by omega) by
    calc toLSQ (eulerProdPow ℤ (2 * Q).toNat) *
          (zSignPow (-1) k * qPow (-(Q * (k * (k - 1) / 2) + r * k)) * jTheta 1 r Q hQ) *
          (qPow (-(Q * (k * (k - 1) / 2) + r * k)) * jTheta (-1) r Q hQ)
        = zSignPow (-1) k *
            (qPow (-(Q * (k * (k - 1) / 2) + r * k)) * qPow (-(Q * (k * (k - 1) / 2) + r * k))) *
            (toLSQ (eulerProdPow ℤ (2 * Q).toNat) * jTheta 1 r Q hQ * jTheta (-1) r Q hQ) := by ring
      _ = zSignPow (-1) k * qPow (-(2 * Q * (k * (k - 1) / 2) + 2 * r * k)) *
            ((toLSQ (eulerProdPow ℤ Q.toNat)) ^ 2 * jTheta 1 (2 * r) (2 * Q) (by omega)) := by
            rw [hq, hred]
      _ = _ := by ring
  rcases eq_or_lt_of_le hr0 with hrz | hrpos
  · rw [← hrz, mul_zero, jTheta_zero_one hQ, jTheta_zero_one (by omega : 0 < 2 * Q)]
    ring
  · clear ha h2a
    obtain ⟨QN, hQN0, hQN⟩ : ∃ QN : ℕ, 0 < QN ∧ Q = (QN : ℤ) :=
      ⟨Q.toNat, by omega, (Int.toNat_of_nonneg (by omega)).symm⟩
    subst hQN
    obtain ⟨rN, hr0N, hrN⟩ : ∃ rN : ℕ, 0 < rN ∧ r = (rN : ℤ) :=
      ⟨r.toNat, by omega, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hrQN : rN < QN := by omega
    have htoNatQ : ((QN : ℤ)).toNat = QN := Int.toNat_natCast QN
    have h2QN : (2 * (QN : ℤ)).toNat = 2 * QN := by
      rw [show (2 : ℤ) * (QN : ℤ) = ((2 * QN : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    rw [h2QN, htoNatQ, hrN]
    rw [jTheta_one_eq_toLSQ_fTheta hr0N hrQN, jTheta_neg_one_eq_toLSQ_fTheta hr0N hrQN]
    have hj2 : jTheta 1 (2 * (rN : ℤ)) (2 * (QN : ℤ)) (by omega) =
        toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ (2 * rN))) (-((X : ℤ⟦X⟧) ^ (2 * QN - 2 * rN)))) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        jTheta_one_eq_toLSQ_fTheta (a := 2 * rN) (Q := 2 * QN) (by omega) (by omega)
    rw [hj2]
    rw [← map_mul, ← map_mul, ← map_pow, ← map_mul]
    congr 1
    unfold fTheta eulerProdPow
    have hqQ : ((X : ℤ⟦X⟧) ^ QN).constantCoeff = 0 := by simp [show QN ≠ 0 by omega]
    have hmul1 : (-((X : ℤ⟦X⟧) ^ rN)) * (-((X : ℤ⟦X⟧) ^ (QN - rN))) = (X : ℤ⟦X⟧) ^ QN := by
      rw [neg_mul_neg, ← pow_add, Nat.add_sub_cancel' (le_of_lt hrQN)]
    have hmul2 : (X : ℤ⟦X⟧) ^ rN * (X : ℤ⟦X⟧) ^ (QN - rN) = (X : ℤ⟦X⟧) ^ QN := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hrQN)]
    have hmul3 : (-((X : ℤ⟦X⟧) ^ (2 * rN))) * (-((X : ℤ⟦X⟧) ^ (2 * QN - 2 * rN))) =
        (X : ℤ⟦X⟧) ^ (2 * QN) := by
      rw [neg_mul_neg, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hmul1, hmul2, hmul3, neg_neg, neg_neg, neg_neg, neg_neg]
    have hp1 := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ rN) (q := X ^ QN) hqQ
    have hp2 := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ (QN - rN)) (q := X ^ QN) hqQ
    rw [← pow_mul, ← pow_mul, mul_comm rN 2, mul_comm QN 2] at hp1
    rw [← pow_mul, ← pow_mul, mul_comm (QN - rN) 2, mul_comm QN 2,
      show 2 * (QN - rN) = 2 * QN - 2 * rN by omega] at hp2
    calc qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * QN)) (X ^ (2 * QN)) *
          (qPochhammerInf ((X : ℤ⟦X⟧) ^ rN) (X ^ QN) *
            qPochhammerInf ((X : ℤ⟦X⟧) ^ (QN - rN)) (X ^ QN) *
            qPochhammerInf ((X : ℤ⟦X⟧) ^ QN) (X ^ QN)) *
          (qPochhammerInf (-((X : ℤ⟦X⟧) ^ rN)) (X ^ QN) *
            qPochhammerInf (-((X : ℤ⟦X⟧) ^ (QN - rN))) (X ^ QN) *
            qPochhammerInf ((X : ℤ⟦X⟧) ^ QN) (X ^ QN))
        = (qPochhammerInf ((X : ℤ⟦X⟧) ^ QN) (X ^ QN)) ^ 2 *
            ((qPochhammerInf ((X : ℤ⟦X⟧) ^ rN) (X ^ QN) *
              qPochhammerInf (-((X : ℤ⟦X⟧) ^ rN)) (X ^ QN)) *
             (qPochhammerInf ((X : ℤ⟦X⟧) ^ (QN - rN)) (X ^ QN) *
              qPochhammerInf (-((X : ℤ⟦X⟧) ^ (QN - rN))) (X ^ QN)) *
             qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * QN)) (X ^ (2 * QN))) := by ring
      _ = _ := by rw [hp1, hp2]

/-- **General `n`-Fold Product Multisection of `jTheta`** (HM (1.2d)):
for any `n > 0`, `s² = 1`, `a : ℤ`, `Q > 0`:
$$J_{nQ}^n \cdot j(s q^a; q^Q) = J_Q \cdot \prod_{k=0}^{n-1} j(s q^{a + k Q}; q^{n Q}).$$ -/
theorem jTheta_split_n {n : ℕ} (hn : 0 < n) {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ)
    {Q : ℤ} (hQ : 0 < Q) :
    (toLSQ (eulerProdPow ℤ ((n : ℤ) * Q).toNat)) ^ n * jTheta s a Q hQ =
      toLSQ (eulerProdPow ℤ Q.toNat) *
        ∏ k ∈ Finset.range n, jTheta s (a + (k : ℤ) * Q) ((n : ℤ) * Q) (by positivity) := by
  have hnQ : 0 < (n : ℤ) * Q := by positivity
  -- Shift invariance: identity at `b` ↔ identity at `b + Q`!
  have hstep : ∀ b : ℤ,
      ((toLSQ (eulerProdPow ℤ ((n : ℤ) * Q).toNat)) ^ n * jTheta s b Q hQ =
        toLSQ (eulerProdPow ℤ Q.toNat) *
          ∏ k ∈ Finset.range n, jTheta s (b + (k : ℤ) * Q) ((n : ℤ) * Q) hnQ) ↔
      ((toLSQ (eulerProdPow ℤ ((n : ℤ) * Q).toNat)) ^ n * jTheta s (b + Q) Q hQ =
        toLSQ (eulerProdPow ℤ Q.toNat) *
          ∏ k ∈ Finset.range n, jTheta s ((b + Q) + (k : ℤ) * Q) ((n : ℤ) * Q) hnQ) := by
    intro b
    have hprod_shift :
        (∏ k ∈ Finset.range n, jTheta s ((b + Q) + (k : ℤ) * Q) ((n : ℤ) * Q) hnQ) =
        -zC s * qPow (-b) *
          ∏ k ∈ Finset.range n, jTheta s (b + (k : ℤ) * Q) ((n : ℤ) * Q) hnQ := by
      have h1 : ∏ k ∈ Finset.range n, jTheta s ((b + Q) + (k : ℤ) * Q) ((n : ℤ) * Q) hnQ =
          ∏ k ∈ Finset.range n, jTheta s (b + ((k + 1 : ℕ) : ℤ) * Q) ((n : ℤ) * Q) hnQ :=
        Finset.prod_congr rfl fun k _ ↦ by congr 1; push_cast; ring
      rw [h1]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.prod_range_succ, Finset.prod_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hlast : jTheta s (b + ((m + 1 : ℕ) : ℤ) * Q) (((m + 1 : ℕ) : ℤ) * Q) hnQ =
          -zC s * qPow (-b) * jTheta s b (((m + 1 : ℕ) : ℤ) * Q) hnQ :=
        jTheta_shift hs b hnQ
      rw [hlast]; ring
    have hunit : -zC s * qPow (-b) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (zC_ne_zero (by intro h; rw [h] at hs; norm_num at hs)))
        (qPow_ne_zero _)
    rw [jTheta_shift hs b hQ, hprod_shift]
    constructor
    · intro h
      calc (toLSQ (eulerProdPow ℤ ((n : ℤ) * Q).toNat)) ^ n *
            (-zC s * qPow (-b) * jTheta s b Q hQ)
          = -zC s * qPow (-b) * ((toLSQ (eulerProdPow ℤ ((n : ℤ) * Q).toNat)) ^ n * jTheta s b Q hQ) := by ring
        _ = -zC s * qPow (-b) * (toLSQ (eulerProdPow ℤ Q.toNat) *
              ∏ k ∈ Finset.range n, jTheta s (b + (k : ℤ) * Q) ((n : ℤ) * Q) hnQ) := by rw [h]
        _ = _ := by ring
    · intro h
      have hdiff : (-zC s * qPow (-b)) *
          ((toLSQ (eulerProdPow ℤ ((n : ℤ) * Q).toNat)) ^ n * jTheta s b Q hQ -
            toLSQ (eulerProdPow ℤ Q.toNat) *
              ∏ k ∈ Finset.range n, jTheta s (b + (k : ℤ) * Q) ((n : ℤ) * Q) hnQ) = 0 := by
        linear_combination h
      have hz := (mul_eq_zero.mp hdiff).resolve_left hunit
      linear_combination hz
  have hshift_all : ∀ (b k : ℤ),
      ((toLSQ (eulerProdPow ℤ ((n : ℤ) * Q).toNat)) ^ n * jTheta s b Q hQ =
        toLSQ (eulerProdPow ℤ Q.toNat) *
          ∏ j ∈ Finset.range n, jTheta s (b + (j : ℤ) * Q) ((n : ℤ) * Q) hnQ) →
      ((toLSQ (eulerProdPow ℤ ((n : ℤ) * Q).toNat)) ^ n * jTheta s (b + k * Q) Q hQ =
        toLSQ (eulerProdPow ℤ Q.toNat) *
          ∏ j ∈ Finset.range n, jTheta s ((b + k * Q) + (j : ℤ) * Q) ((n : ℤ) * Q) hnQ) := by
    intro b k h0
    induction k using Int.induction_on with
    | zero => simpa using h0
    | succ m ih =>
      rw [show b + ((m : ℤ) + 1) * Q = (b + (m : ℤ) * Q) + Q by ring]
      exact (hstep _).mp ih
    | pred m ih =>
      have hs' := (hstep (b + (-(m : ℤ) - 1) * Q)).mpr
      rw [show b + (-(m : ℤ) - 1) * Q + Q = b + -(m : ℤ) * Q by ring] at hs'
      exact hs' ih
  set r := a % Q
  set qk := a / Q
  have ha : a = r + qk * Q := by have := Int.mul_ediv_add_emod a Q; linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg a (by omega)
  have hrQ : r < Q := Int.emod_lt_of_pos a hQ
  rw [ha]
  refine hshift_all r qk ?_
  clear ha hstep hshift_all
  obtain ⟨QN, hQN0, hQN⟩ : ∃ QN : ℕ, 0 < QN ∧ Q = (QN : ℤ) :=
    ⟨Q.toNat, by omega, (Int.toNat_of_nonneg (by omega)).symm⟩
  subst hQN
  have htoNatQ : ((QN : ℤ)).toNat = QN := Int.toNat_natCast QN
  have hnQN : ((n : ℤ) * (QN : ℤ)).toNat = n * QN := by
    rw [← Nat.cast_mul, Int.toNat_natCast]
  have hqQ : ((X : ℤ⟦X⟧) ^ QN).constantCoeff = 0 := by simp [show QN ≠ 0 by omega]
  have hs_cases : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> omega
  rcases eq_or_lt_of_le hr0 with hrz | hrpos
  · rw [← hrz]
    rcases hs_cases with rfl | rfl
    · rw [jTheta_zero_one hQ, mul_zero]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, jTheta_zero_one hnQ, mul_zero]
    · -- Case `r = 0, s = -1`
      rw [hnQN, htoNatQ]
      rw [jTheta_neg_one_zero_eq_prod hQN0]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have h0 : jTheta (-1) 0 (((m + 1 : ℕ) : ℤ) * (QN : ℤ)) (by positivity) =
          2 * toLSQ (eulerProdPow ℤ ((m + 1) * QN) *
            (qPochhammerInf (-((X : ℤ⟦X⟧) ^ ((m + 1) * QN))) (X ^ ((m + 1) * QN))) ^ 2) := by
        simpa only [Nat.cast_mul] using jTheta_neg_one_zero_eq_prod (k := (m + 1) * QN) (by positivity)
      rw [h0]
      have hrest : ∏ k ∈ Finset.range m,
          jTheta (-1) (0 + ((k + 1 : ℕ) : ℤ) * (QN : ℤ)) (((m + 1 : ℕ) : ℤ) * (QN : ℤ)) (by positivity) =
          toLSQ (∏ k ∈ Finset.range m,
            fTheta ((X : ℤ⟦X⟧) ^ ((k + 1) * QN)) ((X : ℤ⟦X⟧) ^ ((m + 1) * QN - (k + 1) * QN))) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hklt : k < m := Finset.mem_range.mp hk
        simpa only [zero_add, Nat.cast_mul] using
          jTheta_neg_one_eq_toLSQ_fTheta (a := (k + 1) * QN) (Q := (m + 1) * QN) (by positivity) (by nlinarith)
      rw [hrest]
      have hmul_lhs : (toLSQ (eulerProdPow ℤ ((m + 1) * QN))) ^ (m + 1) *
            (2 * toLSQ (eulerProdPow ℤ QN * (qPochhammerInf (-((X : ℤ⟦X⟧) ^ QN)) (X ^ QN)) ^ 2)) =
          2 * toLSQ ((eulerProdPow ℤ ((m + 1) * QN)) ^ (m + 1) *
            (eulerProdPow ℤ QN * (qPochhammerInf (-((X : ℤ⟦X⟧) ^ QN)) (X ^ QN)) ^ 2)) := by
        simp only [map_mul, map_pow]; ring
      have hmul_rhs : toLSQ (eulerProdPow ℤ QN) *
            (toLSQ (∏ k ∈ Finset.range m,
              fTheta ((X : ℤ⟦X⟧) ^ ((k + 1) * QN)) ((X : ℤ⟦X⟧) ^ ((m + 1) * QN - (k + 1) * QN))) *
              (2 * toLSQ (eulerProdPow ℤ ((m + 1) * QN) *
                (qPochhammerInf (-((X : ℤ⟦X⟧) ^ ((m + 1) * QN))) (X ^ ((m + 1) * QN))) ^ 2))) =
          2 * toLSQ (eulerProdPow ℤ QN *
            ((∏ k ∈ Finset.range m,
              fTheta ((X : ℤ⟦X⟧) ^ ((k + 1) * QN)) ((X : ℤ⟦X⟧) ^ ((m + 1) * QN - (k + 1) * QN))) *
              (eulerProdPow ℤ ((m + 1) * QN) *
                (qPochhammerInf (-((X : ℤ⟦X⟧) ^ ((m + 1) * QN))) (X ^ ((m + 1) * QN))) ^ 2))) := by
        simp only [map_mul]; ring
      rw [hmul_lhs, hmul_rhs]
      congr 2
      have hf_prod :
          (∏ k ∈ Finset.range m,
            fTheta ((X : ℤ⟦X⟧) ^ ((k + 1) * QN)) ((X : ℤ⟦X⟧) ^ ((m + 1) * QN - (k + 1) * QN))) =
          (∏ k ∈ Finset.range m, qPochhammerInf (-((X : ℤ⟦X⟧) ^ ((k + 1) * QN))) (X ^ ((m + 1) * QN))) *
          (∏ k ∈ Finset.range m, qPochhammerInf (-((X : ℤ⟦X⟧) ^ ((m + 1) * QN - (k + 1) * QN))) (X ^ ((m + 1) * QN))) *
          (eulerProdPow ℤ ((m + 1) * QN)) ^ m := by
        rw [show (eulerProdPow ℤ ((m + 1) * QN)) ^ m =
          ∏ _ ∈ Finset.range m, eulerProdPow ℤ ((m + 1) * QN) by simp,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hklt : k < m := Finset.mem_range.mp hk
        unfold fTheta eulerProdPow
        have hadd : (X : ℤ⟦X⟧) ^ ((k + 1) * QN) * (X : ℤ⟦X⟧) ^ ((m + 1) * QN - (k + 1) * QN) =
            (X : ℤ⟦X⟧) ^ ((m + 1) * QN) := by
          rw [← pow_add, Nat.add_sub_cancel' (by nlinarith)]
        rw [hadd]
      have hrev :
          (∏ k ∈ Finset.range m, qPochhammerInf (-((X : ℤ⟦X⟧) ^ ((m + 1) * QN - (k + 1) * QN))) (X ^ ((m + 1) * QN))) =
          ∏ k ∈ Finset.range m, qPochhammerInf (-((X : ℤ⟦X⟧) ^ ((k + 1) * QN))) (X ^ ((m + 1) * QN)) := by
        refine Finset.prod_nbij' (fun k ↦ m - 1 - k) (fun j ↦ m - 1 - j) ?_ ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro k hk; simp only [Finset.mem_range] at hk; omega
        · intro j hj; simp only [Finset.mem_range] at hj; omega
        · intro k hk
          simp only [Finset.mem_range] at hk
          have hpow : (m + 1) * QN - (k + 1) * QN = (m - 1 - k + 1) * QN := by
            have : m - 1 - k + 1 = m - k := by omega
            rw [this, ← Nat.sub_mul, show m + 1 - (k + 1) = m - k by omega]
          rw [hpow]
      have hms := qPochhammerInf_multisection (a := -((X : ℤ⟦X⟧) ^ QN)) (q := X ^ QN) hqQ
        (m := m + 1) (Nat.succ_ne_zero m)
      have hms_split : qPochhammerInf (-((X : ℤ⟦X⟧) ^ QN)) (X ^ QN) =
          (∏ k ∈ Finset.range m, qPochhammerInf (-((X : ℤ⟦X⟧) ^ ((k + 1) * QN))) (X ^ ((m + 1) * QN))) *
          qPochhammerInf (-((X : ℤ⟦X⟧) ^ ((m + 1) * QN))) (X ^ ((m + 1) * QN)) := by
        rw [hms, Finset.prod_range_succ, ← pow_mul, mul_comm QN (m + 1)]
        congr 1
        · refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [← pow_mul, neg_mul, ← pow_add, show QN + QN * k = (k + 1) * QN by ring]
        · rw [← pow_mul, neg_mul, ← pow_add, show QN + QN * m = (m + 1) * QN by ring]
      rw [hf_prod, hrev, hms_split, pow_succ]
      ring
  · -- Case `0 < r < Q`
    set rN := r.toNat
    have hrN : (rN : ℤ) = r := Int.toNat_of_nonneg (by omega)
    have hr0N : 0 < rN := by omega
    have hrQN : rN < QN := by omega
    rw [hnQN, htoNatQ, ← hrN]
    rcases hs_cases with rfl | rfl
    · rw [jTheta_one_eq_toLSQ_fTheta hr0N hrQN]
      have hprod_eq : ∏ k ∈ Finset.range n,
          jTheta 1 ((rN : ℤ) + (k : ℤ) * (QN : ℤ)) ((n : ℤ) * (QN : ℤ)) (by positivity) =
          toLSQ (∏ k ∈ Finset.range n,
            fTheta (-((X : ℤ⟦X⟧) ^ (rN + k * QN))) (-((X : ℤ⟦X⟧) ^ (n * QN - (rN + k * QN))))) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hklt : k < n := Finset.mem_range.mp hk
        simpa only [Nat.cast_add, Nat.cast_mul] using
          jTheta_one_eq_toLSQ_fTheta (a := rN + k * QN) (Q := n * QN) (by omega) (by nlinarith)
      rw [hprod_eq, ← map_pow, ← map_mul, ← map_mul]
      congr 1
      have hf_prod :
          (∏ k ∈ Finset.range n,
            fTheta (-((X : ℤ⟦X⟧) ^ (rN + k * QN))) (-((X : ℤ⟦X⟧) ^ (n * QN - (rN + k * QN))))) =
          (∏ k ∈ Finset.range n, qPochhammerInf ((X : ℤ⟦X⟧) ^ (rN + k * QN)) (X ^ (n * QN))) *
          (∏ k ∈ Finset.range n, qPochhammerInf ((X : ℤ⟦X⟧) ^ (n * QN - (rN + k * QN))) (X ^ (n * QN))) *
          (eulerProdPow ℤ (n * QN)) ^ n := by
        rw [show (eulerProdPow ℤ (n * QN)) ^ n =
          ∏ _ ∈ Finset.range n, eulerProdPow ℤ (n * QN) by simp,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hklt : k < n := Finset.mem_range.mp hk
        unfold fTheta eulerProdPow
        have hadd : (-((X : ℤ⟦X⟧) ^ (rN + k * QN))) * (-((X : ℤ⟦X⟧) ^ (n * QN - (rN + k * QN)))) =
            (X : ℤ⟦X⟧) ^ (n * QN) := by
          rw [neg_mul_neg, ← pow_add, Nat.add_sub_cancel' (by nlinarith)]
        rw [hadd, neg_neg, neg_neg]
      have hms1 : ∏ k ∈ Finset.range n, qPochhammerInf ((X : ℤ⟦X⟧) ^ (rN + k * QN)) (X ^ (n * QN)) =
          qPochhammerInf ((X : ℤ⟦X⟧) ^ rN) (X ^ QN) := by
        rw [qPochhammerInf_multisection hqQ (by omega : n ≠ 0)]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm QN n, mul_comm QN k]
      have hms2 : ∏ k ∈ Finset.range n, qPochhammerInf ((X : ℤ⟦X⟧) ^ (n * QN - (rN + k * QN))) (X ^ (n * QN)) =
          qPochhammerInf ((X : ℤ⟦X⟧) ^ (QN - rN)) (X ^ QN) := by
        rw [qPochhammerInf_multisection hqQ (by omega : n ≠ 0)]
        refine Finset.prod_nbij' (fun k ↦ n - 1 - k) (fun j ↦ n - 1 - j) ?_ ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro k hk; simp only [Finset.mem_range] at hk; omega
        · intro j hj; simp only [Finset.mem_range] at hj; omega
        · intro k hk
          simp only [Finset.mem_range] at hk
          rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm QN n]
          have hpow : n * QN - (rN + k * QN) = QN - rN + QN * (n - 1 - k) := by
            have h1 : QN - rN + rN = QN := Nat.sub_add_cancel (le_of_lt hrQN)
            have h2 : n - 1 - k + k + 1 = n := by omega
            have : (QN - rN) + QN * (n - 1 - k) + (rN + k * QN) = n * QN := by
              calc (QN - rN) + QN * (n - 1 - k) + (rN + k * QN)
                  = (QN - rN + rN) + ((n - 1 - k) + k) * QN := by ring
                _ = QN + ((n - 1 - k) + k) * QN := by rw [h1]
                _ = (n - 1 - k + k + 1) * QN := by ring
                _ = n * QN := by rw [h2]
            omega
          rw [hpow]
      rw [hf_prod, hms1, hms2]
      unfold fTheta eulerProdPow
      have hadd : (-((X : ℤ⟦X⟧) ^ rN)) * (-((X : ℤ⟦X⟧) ^ (QN - rN))) = (X : ℤ⟦X⟧) ^ QN := by
        rw [neg_mul_neg, ← pow_add, Nat.add_sub_cancel' (le_of_lt hrQN)]
      rw [hadd, neg_neg, neg_neg]; ring
    · rw [jTheta_neg_one_eq_toLSQ_fTheta hr0N hrQN]
      have hprod_eq : ∏ k ∈ Finset.range n,
          jTheta (-1) ((rN : ℤ) + (k : ℤ) * (QN : ℤ)) ((n : ℤ) * (QN : ℤ)) (by positivity) =
          toLSQ (∏ k ∈ Finset.range n,
            fTheta ((X : ℤ⟦X⟧) ^ (rN + k * QN)) ((X : ℤ⟦X⟧) ^ (n * QN - (rN + k * QN)))) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hklt : k < n := Finset.mem_range.mp hk
        simpa only [Nat.cast_add, Nat.cast_mul] using
          jTheta_neg_one_eq_toLSQ_fTheta (a := rN + k * QN) (Q := n * QN) (by omega) (by nlinarith)
      rw [hprod_eq, ← map_pow, ← map_mul, ← map_mul]
      congr 1
      have hf_prod :
          (∏ k ∈ Finset.range n,
            fTheta ((X : ℤ⟦X⟧) ^ (rN + k * QN)) ((X : ℤ⟦X⟧) ^ (n * QN - (rN + k * QN)))) =
          (∏ k ∈ Finset.range n, qPochhammerInf (-((X : ℤ⟦X⟧) ^ (rN + k * QN))) (X ^ (n * QN))) *
          (∏ k ∈ Finset.range n, qPochhammerInf (-((X : ℤ⟦X⟧) ^ (n * QN - (rN + k * QN)))) (X ^ (n * QN))) *
          (eulerProdPow ℤ (n * QN)) ^ n := by
        rw [show (eulerProdPow ℤ (n * QN)) ^ n =
          ∏ _ ∈ Finset.range n, eulerProdPow ℤ (n * QN) by simp,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hklt : k < n := Finset.mem_range.mp hk
        unfold fTheta eulerProdPow
        have hadd : (X : ℤ⟦X⟧) ^ (rN + k * QN) * (X : ℤ⟦X⟧) ^ (n * QN - (rN + k * QN)) =
            (X : ℤ⟦X⟧) ^ (n * QN) := by
          rw [← pow_add, Nat.add_sub_cancel' (by nlinarith)]
        rw [hadd]
      have hms1 : ∏ k ∈ Finset.range n, qPochhammerInf (-((X : ℤ⟦X⟧) ^ (rN + k * QN))) (X ^ (n * QN)) =
          qPochhammerInf (-((X : ℤ⟦X⟧) ^ rN)) (X ^ QN) := by
        rw [qPochhammerInf_multisection hqQ (by omega : n ≠ 0)]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [← pow_mul, ← pow_mul, neg_mul, ← pow_add, mul_comm QN n, mul_comm QN k]
      have hms2 : ∏ k ∈ Finset.range n, qPochhammerInf (-((X : ℤ⟦X⟧) ^ (n * QN - (rN + k * QN)))) (X ^ (n * QN)) =
          qPochhammerInf (-((X : ℤ⟦X⟧) ^ (QN - rN))) (X ^ QN) := by
        rw [qPochhammerInf_multisection hqQ (by omega : n ≠ 0)]
        refine Finset.prod_nbij' (fun k ↦ n - 1 - k) (fun j ↦ n - 1 - j) ?_ ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro k hk; simp only [Finset.mem_range] at hk; omega
        · intro j hj; simp only [Finset.mem_range] at hj; omega
        · intro k hk
          simp only [Finset.mem_range] at hk
          rw [← pow_mul, ← pow_mul, neg_mul, ← pow_add, mul_comm QN n]
          have hpow : n * QN - (rN + k * QN) = QN - rN + QN * (n - 1 - k) := by
            have h1 : QN - rN + rN = QN := Nat.sub_add_cancel (le_of_lt hrQN)
            have h2 : n - 1 - k + k + 1 = n := by omega
            have : (QN - rN) + QN * (n - 1 - k) + (rN + k * QN) = n * QN := by
              calc (QN - rN) + QN * (n - 1 - k) + (rN + k * QN)
                  = (QN - rN + rN) + ((n - 1 - k) + k) * QN := by ring
                _ = QN + ((n - 1 - k) + k) * QN := by rw [h1]
                _ = (n - 1 - k + k + 1) * QN := by ring
                _ = n * QN := by rw [h2]
            omega
          rw [hpow]
      rw [hf_prod, hms1, hms2]
      unfold fTheta eulerProdPow
      have hadd : (X : ℤ⟦X⟧) ^ rN * (X : ℤ⟦X⟧) ^ (QN - rN) = (X : ℤ⟦X⟧) ^ QN := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hrQN)]
      rw [hadd]; ring

lemma jTheta_split2 {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    (toLSQ (eulerProdPow ℤ (2 * Q).toNat)) ^ 2 * jTheta s a Q hQ =
      toLSQ (eulerProdPow ℤ Q.toNat) *
        jTheta s a (2 * Q) (by omega) * jTheta s (a + Q) (2 * Q) (by omega) := by
  have h := jTheta_split_n (n := 2) (by decide) hs a hQ
  rw [Finset.prod_range_succ, Finset.prod_range_one] at h
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero, one_mul] at h
  rw [h]; ring

lemma jTheta_split3 {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    (toLSQ (eulerProdPow ℤ (3 * Q).toNat)) ^ 3 * jTheta s a Q hQ =
      toLSQ (eulerProdPow ℤ Q.toNat) *
        jTheta s a (3 * Q) (by omega) *
        jTheta s (a + Q) (3 * Q) (by omega) *
        jTheta s (a + 2 * Q) (3 * Q) (by omega) := by
  have h := jTheta_split_n (n := 3) (by decide) hs a hQ
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero, one_mul] at h
  rw [h]; ring

/-! ### Section 5: Quintuple Product Identity for `jTheta` (Hickerson 1988, Theorem 1.0) -/

private lemma coeff_jTheta_mul_eq_double_sum'
    (sA aA QA : ℤ) (hQA : 0 < QA) (sB aB QB : ℤ) (hQB : 0 < QB)
    (BA BB : ℤ) (CA CB : ℕ)
    (hA : ∀ n, BA ≤ jExp QA aA n ∧ ∀ e < (n.natAbs : ℤ) - CA, e < jExp QA aA n)
    (hB : ∀ n, BB ≤ jExp QB aB n ∧ ∀ e < (n.natAbs : ℤ) - CB, e < jExp QB aB n)
    (L : ℕ) (e : ℤ) (hL : e.natAbs + BA.natAbs + BB.natAbs + CA + CB + 2 ≤ L) :
    (jTheta sA aA QA hQA * jTheta sB aB QB hQB).coeff e =
      ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        if jExp QA aA m + jExp QB aB n = e then
          (if m % 2 = 0 then (1 : ℚ) else (-sA : ℚ)) * (if n % 2 = 0 then (1 : ℚ) else (-sB : ℚ))
        else 0 := by
  have hzero : ∀ (s e1 e2 : ℤ) (n : ℤ), e1 ≠ e2 → (zSignPow s n * qPow e1).coeff e2 = 0 := by
    intro s e1 e2 n hne
    rw [coeff_zSignPow_mul, coeff_qPow, ite_eq_right hne, mul_zero]
  have hlowA : ∀ k < BA, (jTheta sA aA QA hQA).coeff k = 0 := fun k hk ↦ by
    unfold jTheta
    rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta sA aA hQA) (M := 0) (fun m _ ↦
      hzero _ _ _ m (by have := (hA m).1; omega))]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    exact hzero _ _ _ 0 (by have := (hA 0).1; omega)
  have hlowB : ∀ k < BB, (jTheta sB aB QB hQB).coeff k = 0 := fun k hk ↦ by
    unfold jTheta
    rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta sB aB hQB) (M := 0) (fun n _ ↦
      hzero _ _ _ n (by have := (hB n).1; omega))]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    exact hzero _ _ _ 0 (by have := (hB 0).1; omega)
  rw [coeff_mul_eq_sum_Icc _ _ hlowA hlowB e]
  have hrew : ∑ k ∈ Finset.Icc BA (e - BB),
      (jTheta sA aA QA hQA).coeff k * (jTheta sB aB QB hQB).coeff (e - k) =
      ∑ k ∈ Finset.Icc BA (e - BB),
        (∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (zSignPow (-sA) m * qPow (jExp QA aA m)).coeff k) *
        (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (zSignPow (-sB) n * qPow (jExp QB aB n)).coeff (e - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    congr 1
    · exact coeff_lsSum_eq_Icc (isSummableLS_jTheta sA aA hQA) (M := L) fun m hm ↦
        hzero _ _ _ m (by have := (hA m).2 k (by omega); omega)
    · exact coeff_lsSum_eq_Icc (isSummableLS_jTheta sB aB hQB) (M := L) fun n hn ↦
        hzero _ _ _ n (by have := (hB n).2 (e - k) (by omega); omega)
  rw [hrew]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hsum : jExp QA aA m + jExp QB aB n = e
  · rw [ite_eq_left hsum]
    have hmem : jExp QA aA m ∈ Finset.Icc BA (e - BB) := by
      simp only [Finset.mem_Icc]; have := (hA m).1; have := (hB n).1; omega
    rw [Finset.sum_eq_single (jExp QA aA m)]
    · have h1 : jExp QA aA m = jExp QA aA m := rfl
      have h2 : jExp QB aB n = e - jExp QA aA m := by omega
      rw [coeff_zSignPow_mul, coeff_qPow, ite_eq_left h1, mul_one,
        coeff_zSignPow_mul, coeff_qPow, ite_eq_left h2, mul_one]
      simp only [Int.cast_neg]
    · intro k _ hne; rw [hzero _ _ _ m (Ne.symm hne), zero_mul]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hsum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : jExp QA aA m = k
    · rw [hzero _ _ _ n (by omega), mul_zero]
    · rw [hzero _ _ _ m h1, zero_mul]

private lemma toLSQ_eulerProdPow_toNat_eq_jTheta {Q : ℤ} (hQ : 0 < Q) :
    toLSQ (eulerProdPow ℤ Q.toNat) = jTheta 1 Q (3 * Q) (by omega) := by
  obtain ⟨QN, hQN0, hQN⟩ : ∃ QN : ℕ, 0 < QN ∧ Q = (QN : ℤ) :=
    ⟨Q.toNat, by omega, (Int.toNat_of_nonneg (by omega)).symm⟩
  subst hQN
  rw [Int.toNat_natCast]
  exact (jTheta_euler hQN0).symm

private lemma quintuple_sgn_even {s : ℤ} (hsq : (s : ℚ) * (s : ℚ) = 1) (m n : ℤ) (hpar : (m + n) % 2 = 0) :
    (if m % 2 = 0 then (1 : ℚ) else -(s : ℚ)) * (if n % 2 = 0 then (1 : ℚ) else -(s : ℚ)) = 1 := by
  by_cases hm : m % 2 = 0
  · rw [ite_eq_left hm, ite_eq_left (by omega), one_mul]
  · rw [ite_eq_right hm, ite_eq_right (by omega), neg_mul_neg, hsq]

private lemma quintuple_sgn_odd {s : ℤ} (m n : ℤ) (hpar : (m + n) % 2 ≠ 0) :
    (if m % 2 = 0 then (1 : ℚ) else -(s : ℚ)) * (if n % 2 = 0 then (1 : ℚ) else -(s : ℚ)) = -(s : ℚ) := by
  by_cases hm : m % 2 = 0
  · rw [ite_eq_left hm, ite_eq_right (by omega), one_mul]
  · rw [ite_eq_right hm, ite_eq_left (by omega), mul_one]

private lemma quintuple_part1 {s : ℤ} (hsq : (s : ℚ) * (s : ℚ) = 1) (a Q d : ℤ) (M0 L : ℕ)
    (hML : 4 * M0 + 4 ≤ L)
    (hbd1 : ∀ p : ℤ × ℤ, jExp Q a p.1 + jExp (3 * Q) (Q + 3 * a) p.2 = d →
      p.1.natAbs ≤ M0 ∧ p.2.natAbs ≤ M0)
    (hbdR : ∀ p : ℤ × ℤ, jExp (3 * Q) Q p.1 + jExp Q (2 * a) p.2 = d →
      p.1.natAbs ≤ M0 ∧ p.2.natAbs ≤ M0) :
    ∑ p ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun p ↦ (p.1 + p.2) % 2 = 0),
      (if jExp Q a p.1 + jExp (3 * Q) (Q + 3 * a) p.2 = d then
        (if p.1 % 2 = 0 then (1 : ℚ) else (-s : ℚ)) * (if p.2 % 2 = 0 then (1 : ℚ) else (-s : ℚ))
      else 0) =
    ∑ q ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun p ↦ (p.1 + p.2) % 2 = 0),
      (if jExp (3 * Q) Q q.1 + jExp Q (2 * a) q.2 = d then
        (if q.1 % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) * (if q.2 % 2 = 0 then (1 : ℚ) else (-1 : ℚ))
      else 0) := by
  let Box := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  let S := (Finset.Icc (-(M0 : ℤ)) (M0 : ℤ) ×ˢ Finset.Icc (-(M0 : ℤ)) (M0 : ℤ)).filter
    (fun p ↦ (p.1 + p.2) % 2 = 0)
  let φ : ℤ × ℤ → ℤ × ℤ := fun p ↦ ((p.1 - p.2) / 2, (p.1 + 3 * p.2) / 2)
  have hsub1 : S ⊆ Box.filter (fun p ↦ (p.1 + p.2) % 2 = 0) := by
    intro p hp; simp only [S, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  have hsub2 : S.image φ ⊆ Box.filter (fun p ↦ (p.1 + p.2) % 2 = 0) := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [S, Box, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  rw [← Finset.sum_subset hsub1 (fun p hp hnot ↦ by
    by_cases he : jExp Q a p.1 + jExp (3 * Q) (Q + 3 * a) p.2 = d
    · exfalso; have ⟨h1, h2⟩ := hbd1 p he
      simp only [S, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hnot
      exact hnot ⟨⟨by omega, by omega⟩, hp.2⟩
    · rw [ite_eq_right he])]
  rw [← Finset.sum_subset hsub2 (fun q hq hnot ↦ by
    by_cases he : jExp (3 * Q) Q q.1 + jExp Q (2 * a) q.2 = d
    · exfalso; have ⟨h1, h2⟩ := hbdR q he
      simp only [Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      have hp_mem : ((3 * q.1 + q.2) / 2, (q.2 - q.1) / 2) ∈ S := by
        have hexp' : jExp Q a ((3 * q.1 + q.2) / 2) + jExp (3 * Q) (Q + 3 * a) ((q.2 - q.1) / 2) = d := by
          rw [← he]; unfold jExp
          have e1 := two_mul_div_two_mul_pred ((3 * q.1 + q.2) / 2)
          have e2 := two_mul_div_two_mul_pred ((q.2 - q.1) / 2)
          have e3 := two_mul_div_two_mul_pred q.1
          have e4 := two_mul_div_two_mul_pred q.2
          have hm : 2 * ((3 * q.1 + q.2) / 2) = 3 * q.1 + q.2 := by omega
          have hn : 2 * ((q.2 - q.1) / 2) = q.2 - q.1 := by omega
          have : 8 * (Q * (((3 * q.1 + q.2) / 2) * ((3 * q.1 + q.2) / 2 - 1) / 2) + a * ((3 * q.1 + q.2) / 2) +
              (3 * Q * (((q.2 - q.1) / 2) * ((q.2 - q.1) / 2 - 1) / 2) + (Q + 3 * a) * ((q.2 - q.1) / 2))) =
              8 * (3 * Q * (q.1 * (q.1 - 1) / 2) + Q * q.1 + (Q * (q.2 * (q.2 - 1) / 2) + 2 * a * q.2)) := by
            linear_combination 4 * Q * e1 + 12 * Q * e2 - 12 * Q * e3 - 4 * Q * e4 +
              Q * (2 * ((3 * q.1 + q.2) / 2) + 3 * q.1 + q.2 - 2) * hm +
              3 * Q * (2 * ((q.2 - q.1) / 2) + q.2 - q.1 - 2) * hn +
              4 * a * hm + (4 * Q + 12 * a) * hn
          omega
        have ⟨hb1, hb2⟩ := hbd1 ((3 * q.1 + q.2) / 2, (q.2 - q.1) / 2) hexp'
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
      apply hnot
      refine Finset.mem_image.mpr ⟨((3 * q.1 + q.2) / 2, (q.2 - q.1) / 2), hp_mem, ?_⟩
      ext <;> dsimp only [φ] <;> omega
    · rw [ite_eq_right he])]
  rw [Finset.sum_image (fun p1 hp1 p2 hp2 h ↦ by
    simp only [S] at hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    simp only [φ, Prod.mk.injEq] at h
    ext <;> omega)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [S, Finset.mem_filter] at hp
  have hexp : jExp (3 * Q) Q (φ p).1 + jExp Q (2 * a) (φ p).2 =
      jExp Q a p.1 + jExp (3 * Q) (Q + 3 * a) p.2 := by
    unfold jExp; dsimp only [φ]
    have e1 := two_mul_div_two_mul_pred ((p.1 - p.2) / 2)
    have e2 := two_mul_div_two_mul_pred ((p.1 + 3 * p.2) / 2)
    have e3 := two_mul_div_two_mul_pred p.1
    have e4 := two_mul_div_two_mul_pred p.2
    have hu : 2 * ((p.1 - p.2) / 2) = p.1 - p.2 := by omega
    have hv : 2 * ((p.1 + 3 * p.2) / 2) = p.1 + 3 * p.2 := by omega
    have : 8 * (3 * Q * (((p.1 - p.2) / 2) * ((p.1 - p.2) / 2 - 1) / 2) + Q * ((p.1 - p.2) / 2) +
        (Q * (((p.1 + 3 * p.2) / 2) * ((p.1 + 3 * p.2) / 2 - 1) / 2) + 2 * a * ((p.1 + 3 * p.2) / 2))) =
        8 * (Q * (p.1 * (p.1 - 1) / 2) + a * p.1 + (3 * Q * (p.2 * (p.2 - 1) / 2) + (Q + 3 * a) * p.2)) := by
      linear_combination 12 * Q * e1 + 4 * Q * e2 - 4 * Q * e3 - 12 * Q * e4 +
        3 * Q * (2 * ((p.1 - p.2) / 2) + p.1 - p.2 - 2) * hu +
        Q * (2 * ((p.1 + 3 * p.2) / 2) + p.1 + 3 * p.2 - 2) * hv +
        4 * Q * hu + 8 * a * hv
    omega
  rw [hexp]
  by_cases hcond : jExp Q a p.1 + jExp (3 * Q) (Q + 3 * a) p.2 = d
  · rw [ite_eq_left hcond, ite_eq_left hcond, quintuple_sgn_even hsq p.1 p.2 hp.2]
    have hpar' : ((φ p).1 + (φ p).2) % 2 = 0 := by dsimp only [φ]; omega
    by_cases h1 : (φ p).1 % 2 = 0
    · rw [ite_eq_left h1, ite_eq_left (by omega), one_mul]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]; norm_num
  · rw [ite_eq_right hcond, ite_eq_right hcond]

private lemma quintuple_part2 {s : ℤ} (hsq : (s : ℚ) * (s : ℚ) = 1) (a Q d : ℤ) (M0 L : ℕ)
    (hML : 4 * M0 + 4 ≤ L)
    (hbd2 : ∀ p : ℤ × ℤ, jExp Q a p.1 + jExp (3 * Q) (2 * Q + 3 * a) p.2 = d - a →
      p.1.natAbs ≤ M0 ∧ p.2.natAbs ≤ M0)
    (hbdR : ∀ p : ℤ × ℤ, jExp (3 * Q) Q p.1 + jExp Q (2 * a) p.2 = d →
      p.1.natAbs ≤ M0 ∧ p.2.natAbs ≤ M0) :
    ∑ p ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun p ↦ ¬ (p.1 + p.2) % 2 = 0),
      (s : ℚ) * (if jExp Q a p.1 + jExp (3 * Q) (2 * Q + 3 * a) p.2 = d - a then
        (if p.1 % 2 = 0 then (1 : ℚ) else (-s : ℚ)) * (if p.2 % 2 = 0 then (1 : ℚ) else (-s : ℚ))
      else 0) =
    ∑ q ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun p ↦ ¬ (p.1 + p.2) % 2 = 0),
      (if jExp (3 * Q) Q q.1 + jExp Q (2 * a) q.2 = d then
        (if q.1 % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) * (if q.2 % 2 = 0 then (1 : ℚ) else (-1 : ℚ))
      else 0) := by
  let Box := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  let S := (Finset.Icc (-(M0 : ℤ)) (M0 : ℤ) ×ˢ Finset.Icc (-(M0 : ℤ)) (M0 : ℤ)).filter
    (fun p ↦ ¬ (p.1 + p.2) % 2 = 0)
  let φ : ℤ × ℤ → ℤ × ℤ := fun p ↦ ((p.2 - p.1 + 1) / 2, (p.1 + 3 * p.2 + 1) / 2)
  have hsub1 : S ⊆ Box.filter (fun p ↦ ¬ (p.1 + p.2) % 2 = 0) := by
    intro p hp; simp only [S, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  have hsub2 : S.image φ ⊆ Box.filter (fun p ↦ ¬ (p.1 + p.2) % 2 = 0) := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [S, Box, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  rw [← Finset.sum_subset hsub1 (fun p hp hnot ↦ by
    by_cases he : jExp Q a p.1 + jExp (3 * Q) (2 * Q + 3 * a) p.2 = d - a
    · exfalso; have ⟨h1, h2⟩ := hbd2 p he
      simp only [S, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hnot
      exact hnot ⟨⟨by omega, by omega⟩, hp.2⟩
    · rw [ite_eq_right he, mul_zero])]
  rw [← Finset.sum_subset hsub2 (fun q hq hnot ↦ by
    by_cases he : jExp (3 * Q) Q q.1 + jExp Q (2 * a) q.2 = d
    · exfalso; have ⟨h1, h2⟩ := hbdR q he
      simp only [Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      have hp_mem : ((q.2 - 3 * q.1 + 1) / 2, (q.1 + q.2 - 1) / 2) ∈ S := by
        have hexp' : jExp Q a ((q.2 - 3 * q.1 + 1) / 2) +
            jExp (3 * Q) (2 * Q + 3 * a) ((q.1 + q.2 - 1) / 2) = d - a := by
          rw [← he]; unfold jExp
          have e1 := two_mul_div_two_mul_pred ((q.2 - 3 * q.1 + 1) / 2)
          have e2 := two_mul_div_two_mul_pred ((q.1 + q.2 - 1) / 2)
          have e3 := two_mul_div_two_mul_pred q.1
          have e4 := two_mul_div_two_mul_pred q.2
          have hm : 2 * ((q.2 - 3 * q.1 + 1) / 2) = q.2 - 3 * q.1 + 1 := by omega
          have hn : 2 * ((q.1 + q.2 - 1) / 2) = q.1 + q.2 - 1 := by omega
          have : 8 * (Q * (((q.2 - 3 * q.1 + 1) / 2) * ((q.2 - 3 * q.1 + 1) / 2 - 1) / 2) +
              a * ((q.2 - 3 * q.1 + 1) / 2) +
              (3 * Q * (((q.1 + q.2 - 1) / 2) * ((q.1 + q.2 - 1) / 2 - 1) / 2) +
                (2 * Q + 3 * a) * ((q.1 + q.2 - 1) / 2))) =
              8 * (3 * Q * (q.1 * (q.1 - 1) / 2) + Q * q.1 + (Q * (q.2 * (q.2 - 1) / 2) + 2 * a * q.2) - a) := by
            linear_combination 4 * Q * e1 + 12 * Q * e2 - 12 * Q * e3 - 4 * Q * e4 +
              Q * (2 * ((q.2 - 3 * q.1 + 1) / 2) + q.2 - 3 * q.1 - 1) * hm +
              3 * Q * (2 * ((q.1 + q.2 - 1) / 2) + q.1 + q.2 - 3) * hn +
              4 * a * hm + (8 * Q + 12 * a) * hn
          omega
        have ⟨hb1, hb2⟩ := hbd2 ((q.2 - 3 * q.1 + 1) / 2, (q.1 + q.2 - 1) / 2) hexp'
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
      apply hnot
      refine Finset.mem_image.mpr ⟨((q.2 - 3 * q.1 + 1) / 2, (q.1 + q.2 - 1) / 2), hp_mem, ?_⟩
      ext <;> dsimp only [φ] <;> omega
    · rw [ite_eq_right he])]
  rw [Finset.sum_image (fun p1 hp1 p2 hp2 h ↦ by
    simp only [S] at hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    simp only [φ, Prod.mk.injEq] at h
    ext <;> omega)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [S, Finset.mem_filter] at hp
  have hexp : jExp (3 * Q) Q (φ p).1 + jExp Q (2 * a) (φ p).2 =
      jExp Q a p.1 + jExp (3 * Q) (2 * Q + 3 * a) p.2 + a := by
    unfold jExp; dsimp only [φ]
    have e1 := two_mul_div_two_mul_pred ((p.2 - p.1 + 1) / 2)
    have e2 := two_mul_div_two_mul_pred ((p.1 + 3 * p.2 + 1) / 2)
    have e3 := two_mul_div_two_mul_pred p.1
    have e4 := two_mul_div_two_mul_pred p.2
    have hu : 2 * ((p.2 - p.1 + 1) / 2) = p.2 - p.1 + 1 := by omega
    have hv : 2 * ((p.1 + 3 * p.2 + 1) / 2) = p.1 + 3 * p.2 + 1 := by omega
    have : 8 * (3 * Q * (((p.2 - p.1 + 1) / 2) * ((p.2 - p.1 + 1) / 2 - 1) / 2) + Q * ((p.2 - p.1 + 1) / 2) +
        (Q * (((p.1 + 3 * p.2 + 1) / 2) * ((p.1 + 3 * p.2 + 1) / 2 - 1) / 2) + 2 * a * ((p.1 + 3 * p.2 + 1) / 2))) =
        8 * (Q * (p.1 * (p.1 - 1) / 2) + a * p.1 + (3 * Q * (p.2 * (p.2 - 1) / 2) + (2 * Q + 3 * a) * p.2) + a) := by
      linear_combination 12 * Q * e1 + 4 * Q * e2 - 4 * Q * e3 - 12 * Q * e4 +
        3 * Q * (2 * ((p.2 - p.1 + 1) / 2) + p.2 - p.1 - 1) * hu +
        Q * (2 * ((p.1 + 3 * p.2 + 1) / 2) + p.1 + 3 * p.2 - 1) * hv +
        4 * Q * hu + 8 * a * hv
    omega
  have hiff : jExp Q a p.1 + jExp (3 * Q) (2 * Q + 3 * a) p.2 = d - a ↔
      jExp (3 * Q) Q (φ p).1 + jExp Q (2 * a) (φ p).2 = d := by omega
  by_cases hcond : jExp Q a p.1 + jExp (3 * Q) (2 * Q + 3 * a) p.2 = d - a
  · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond), quintuple_sgn_odd p.1 p.2 hp.2]
    have hpar' : ((φ p).1 + (φ p).2) % 2 ≠ 0 := by dsimp only [φ]; omega
    by_cases h1 : (φ p).1 % 2 = 0
    · rw [ite_eq_left h1, ite_eq_right (by omega), one_mul]; linarith
    · rw [ite_eq_right h1, ite_eq_left (by omega), mul_one]; linarith
  · rw [ite_eq_right hcond, ite_eq_right (fun hc ↦ hcond (hiff.mpr hc)), mul_zero]

private lemma quintuple_part3 {s : ℤ} (hsq : (s : ℚ) * (s : ℚ) = 1) (a Q d : ℤ) (M0 L : ℕ)
    (hML : 4 * M0 + 4 ≤ L)
    (hbd1 : ∀ p : ℤ × ℤ, jExp Q a p.1 + jExp (3 * Q) (Q + 3 * a) p.2 = d →
      p.1.natAbs ≤ M0 ∧ p.2.natAbs ≤ M0)
    (hbd2 : ∀ p : ℤ × ℤ, jExp Q a p.1 + jExp (3 * Q) (2 * Q + 3 * a) p.2 = d - a →
      p.1.natAbs ≤ M0 ∧ p.2.natAbs ≤ M0) :
    (∑ p ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun p ↦ ¬ (p.1 + p.2) % 2 = 0),
      (if jExp Q a p.1 + jExp (3 * Q) (Q + 3 * a) p.2 = d then
        (if p.1 % 2 = 0 then (1 : ℚ) else (-s : ℚ)) * (if p.2 % 2 = 0 then (1 : ℚ) else (-s : ℚ))
      else 0)) +
    (∑ q ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun p ↦ (p.1 + p.2) % 2 = 0),
      (s : ℚ) * (if jExp Q a q.1 + jExp (3 * Q) (2 * Q + 3 * a) q.2 = d - a then
        (if q.1 % 2 = 0 then (1 : ℚ) else (-s : ℚ)) * (if q.2 % 2 = 0 then (1 : ℚ) else (-s : ℚ))
      else 0)) = 0 := by
  let Box := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  let S := (Finset.Icc (-(M0 : ℤ)) (M0 : ℤ) ×ˢ Finset.Icc (-(M0 : ℤ)) (M0 : ℤ)).filter
    (fun p ↦ ¬ (p.1 + p.2) % 2 = 0)
  let ψ : ℤ × ℤ → ℤ × ℤ := fun p ↦ ((-p.1 + 3 * p.2 + 1) / 2, (p.1 + p.2 - 1) / 2)
  have hsub1 : S ⊆ Box.filter (fun p ↦ ¬ (p.1 + p.2) % 2 = 0) := by
    intro p hp; simp only [S, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  have hsub2 : S.image ψ ⊆ Box.filter (fun p ↦ (p.1 + p.2) % 2 = 0) := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [S, Box, ψ, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  rw [← Finset.sum_subset hsub1 (fun p hp hnot ↦ by
    by_cases he : jExp Q a p.1 + jExp (3 * Q) (Q + 3 * a) p.2 = d
    · exfalso; have ⟨h1, h2⟩ := hbd1 p he
      simp only [S, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hnot
      exact hnot ⟨⟨by omega, by omega⟩, hp.2⟩
    · rw [ite_eq_right he])]
  rw [← Finset.sum_subset hsub2 (fun q hq hnot ↦ by
    by_cases he : jExp Q a q.1 + jExp (3 * Q) (2 * Q + 3 * a) q.2 = d - a
    · exfalso; have ⟨h1, h2⟩ := hbd2 q he
      simp only [Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      have hp_mem : ((-q.1 + 3 * q.2 + 2) / 2, (q.1 + q.2) / 2) ∈ S := by
        have hexp' : jExp Q a ((-q.1 + 3 * q.2 + 2) / 2) +
            jExp (3 * Q) (Q + 3 * a) ((q.1 + q.2) / 2) = d := by
          have he' : jExp Q a q.1 + jExp (3 * Q) (2 * Q + 3 * a) q.2 + a = d := by omega
          rw [← he']; unfold jExp
          have e1 := two_mul_div_two_mul_pred ((-q.1 + 3 * q.2 + 2) / 2)
          have e2 := two_mul_div_two_mul_pred ((q.1 + q.2) / 2)
          have e3 := two_mul_div_two_mul_pred q.1
          have e4 := two_mul_div_two_mul_pred q.2
          have hm : 2 * ((-q.1 + 3 * q.2 + 2) / 2) = -q.1 + 3 * q.2 + 2 := by omega
          have hn : 2 * ((q.1 + q.2) / 2) = q.1 + q.2 := by omega
          have : 8 * (Q * (((-q.1 + 3 * q.2 + 2) / 2) * ((-q.1 + 3 * q.2 + 2) / 2 - 1) / 2) +
              a * ((-q.1 + 3 * q.2 + 2) / 2) +
              (3 * Q * (((q.1 + q.2) / 2) * ((q.1 + q.2) / 2 - 1) / 2) + (Q + 3 * a) * ((q.1 + q.2) / 2))) =
              8 * (Q * (q.1 * (q.1 - 1) / 2) + a * q.1 + (3 * Q * (q.2 * (q.2 - 1) / 2) + (2 * Q + 3 * a) * q.2) + a) := by
            linear_combination 4 * Q * e1 + 12 * Q * e2 - 4 * Q * e3 - 12 * Q * e4 +
              Q * (2 * ((-q.1 + 3 * q.2 + 2) / 2) - q.1 + 3 * q.2) * hm +
              3 * Q * (2 * ((q.1 + q.2) / 2) + q.1 + q.2 - 2) * hn +
              4 * a * hm + (4 * Q + 12 * a) * hn
          omega
        have ⟨hb1, hb2⟩ := hbd1 ((-q.1 + 3 * q.2 + 2) / 2, (q.1 + q.2) / 2) hexp'
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
      apply hnot
      refine Finset.mem_image.mpr ⟨((-q.1 + 3 * q.2 + 2) / 2, (q.1 + q.2) / 2), hp_mem, ?_⟩
      ext <;> dsimp only [ψ] <;> omega
    · rw [ite_eq_right he, mul_zero])]
  rw [Finset.sum_image (fun p1 hp1 p2 hp2 h ↦ by
    simp only [S] at hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    simp only [ψ, Prod.mk.injEq] at h
    ext <;> omega), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [S, Finset.mem_filter] at hp
  have hexp : jExp Q a (ψ p).1 + jExp (3 * Q) (2 * Q + 3 * a) (ψ p).2 + a =
      jExp Q a p.1 + jExp (3 * Q) (Q + 3 * a) p.2 := by
    unfold jExp; dsimp only [ψ]
    have e1 := two_mul_div_two_mul_pred ((-p.1 + 3 * p.2 + 1) / 2)
    have e2 := two_mul_div_two_mul_pred ((p.1 + p.2 - 1) / 2)
    have e3 := two_mul_div_two_mul_pred p.1
    have e4 := two_mul_div_two_mul_pred p.2
    have hu : 2 * ((-p.1 + 3 * p.2 + 1) / 2) = -p.1 + 3 * p.2 + 1 := by omega
    have hv : 2 * ((p.1 + p.2 - 1) / 2) = p.1 + p.2 - 1 := by omega
    have : 8 * (Q * (((-p.1 + 3 * p.2 + 1) / 2) * ((-p.1 + 3 * p.2 + 1) / 2 - 1) / 2) +
        a * ((-p.1 + 3 * p.2 + 1) / 2) +
        (3 * Q * (((p.1 + p.2 - 1) / 2) * ((p.1 + p.2 - 1) / 2 - 1) / 2) +
          (2 * Q + 3 * a) * ((p.1 + p.2 - 1) / 2)) + a) =
        8 * (Q * (p.1 * (p.1 - 1) / 2) + a * p.1 + (3 * Q * (p.2 * (p.2 - 1) / 2) + (Q + 3 * a) * p.2)) := by
      linear_combination 4 * Q * e1 + 12 * Q * e2 - 4 * Q * e3 - 12 * Q * e4 +
        Q * (2 * ((-p.1 + 3 * p.2 + 1) / 2) - p.1 + 3 * p.2 - 1) * hu +
        3 * Q * (2 * ((p.1 + p.2 - 1) / 2) + p.1 + p.2 - 3) * hv +
        4 * a * hu + (8 * Q + 12 * a) * hv
    omega
  have hiff : jExp Q a (ψ p).1 + jExp (3 * Q) (2 * Q + 3 * a) (ψ p).2 = d - a ↔
      jExp Q a p.1 + jExp (3 * Q) (Q + 3 * a) p.2 = d := by omega
  by_cases hcond : jExp Q a p.1 + jExp (3 * Q) (Q + 3 * a) p.2 = d
  · rw [ite_eq_left hcond, ite_eq_left (hiff.mpr hcond), quintuple_sgn_odd p.1 p.2 hp.2,
      quintuple_sgn_even hsq (ψ p).1 (ψ p).2 (by dsimp only [ψ]; omega)]
    ring
  · rw [ite_eq_right hcond, ite_eq_right (fun hc ↦ hcond (hiff.mp hc)), mul_zero, add_zero]

/-- **Quintuple Product Identity for `jTheta`** (Hickerson 1988, Theorem 1.0 / HM (1.4a)):
for `s² = 1`, `a : ℤ`, `Q > 0`:
$$j(s q^a; q^Q) \cdot \bigl(j(s q^{Q + 3a}; q^{3Q}) + s q^a j(s q^{2Q + 3a}; q^{3Q})\bigr)
  = (q^Q; q^Q)_\infty \cdot j(q^{2a}; q^Q).$$ -/
theorem quintuple_product_jTheta {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta s a Q hQ *
      (jTheta s (Q + 3 * a) (3 * Q) (by omega) +
        zC s * qPow a * jTheta s (2 * Q + 3 * a) (3 * Q) (by omega)) =
    toLSQ (eulerProdPow ℤ Q.toNat) * jTheta 1 (2 * a) Q hQ := by
  have h3Q : 0 < 3 * Q := by omega
  have heul : toLSQ (eulerProdPow ℤ Q.toNat) = jTheta 1 Q (3 * Q) h3Q :=
    toLSQ_eulerProdPow_toNat_eq_jTheta hQ
  rw [heul, mul_add, show jTheta s a Q hQ * (zC s * qPow a * jTheta s (2 * Q + 3 * a) (3 * Q) h3Q) =
    zC s * (qPow a * (jTheta s a Q hQ * jTheta s (2 * Q + 3 * a) (3 * Q) h3Q)) by ring]
  have hsq : (s : ℚ) * (s : ℚ) = 1 := by exact_mod_cast (by rw [← sq]; exact hs : s * s = 1)
  ext d
  have hlin : ∀ {Q' : ℤ} (_ : 0 < Q') (a' : ℤ),
      ∃ (B : ℤ) (C : ℕ), ∀ n : ℤ, B ≤ jExp Q' a' n ∧ ∀ e < (n.natAbs : ℤ) - C, e < jExp Q' a' n :=
    fun {Q'} hQ' a' ↦ quad_exp_ge_linear hQ' a'
  obtain ⟨B1, C1, hB1⟩ := hlin hQ a
  obtain ⟨B2, C2, hB2⟩ := hlin h3Q (Q + 3 * a)
  obtain ⟨B3, C3, hB3⟩ := hlin h3Q (2 * Q + 3 * a)
  obtain ⟨B4, C4, hB4⟩ := hlin h3Q Q
  obtain ⟨B5, C5, hB5⟩ := hlin hQ (2 * a)
  have hpair_bd : ∀ {f g : ℤ → ℤ} {Bf Bg e : ℤ} {Cf Cg M : ℕ},
      (∀ n, Bf ≤ f n ∧ ∀ x < (n.natAbs : ℤ) - Cf, x < f n) →
      (∀ n, Bg ≤ g n ∧ ∀ x < (n.natAbs : ℤ) - Cg, x < g n) →
      e.natAbs + Bf.natAbs + Bg.natAbs + Cf + Cg ≤ M →
      ∀ p : ℤ × ℤ, f p.1 + g p.2 = e → p.1.natAbs ≤ M ∧ p.2.natAbs ≤ M := by
    intro f g Bf Bg e Cf Cg M hf hg hM p hp
    constructor
    · by_contra hgt; have := (hg p.2).1; have := (hf p.1).2 (e - g p.2) (by omega); omega
    · by_contra hgt; have := (hf p.1).1; have := (hg p.2).2 (e - f p.1) (by omega); omega
  set M0 : ℕ := d.natAbs + (d - a).natAbs + B1.natAbs + B2.natAbs + B3.natAbs + B4.natAbs +
    B5.natAbs + C1 + C2 + C3 + C4 + C5 + 4
  set L : ℕ := 4 * M0 + 4
  have hbd1 : ∀ p : ℤ × ℤ, jExp Q a p.1 + jExp (3 * Q) (Q + 3 * a) p.2 = d →
      p.1.natAbs ≤ M0 ∧ p.2.natAbs ≤ M0 := hpair_bd hB1 hB2 (by omega)
  have hbd2 : ∀ p : ℤ × ℤ, jExp Q a p.1 + jExp (3 * Q) (2 * Q + 3 * a) p.2 = d - a →
      p.1.natAbs ≤ M0 ∧ p.2.natAbs ≤ M0 := hpair_bd hB1 hB3 (by omega)
  have hbdR : ∀ p : ℤ × ℤ, jExp (3 * Q) Q p.1 + jExp Q (2 * a) p.2 = d →
      p.1.natAbs ≤ M0 ∧ p.2.natAbs ≤ M0 := hpair_bd hB4 hB5 (by omega)
  rw [HahnSeries.coeff_add, coeff_zC_mul, coeff_qPow_mul,
    coeff_jTheta_mul_eq_double_sum' s a Q hQ s (Q + 3 * a) (3 * Q) h3Q B1 B2 C1 C2 hB1 hB2 L d (by omega),
    coeff_jTheta_mul_eq_double_sum' s a Q hQ s (2 * Q + 3 * a) (3 * Q) h3Q B1 B3 C1 C3 hB1 hB3 L (d - a) (by omega),
    coeff_jTheta_mul_eq_double_sum' 1 Q (3 * Q) h3Q 1 (2 * a) Q hQ B4 B5 C4 C5 hB4 hB5 L d (by omega)]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
  let Box := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  rw [← Finset.sum_filter_add_sum_filter_not Box (fun p ↦ (p.1 + p.2) % 2 = 0)]
  rw [← Finset.sum_filter_add_sum_filter_not Box (fun p ↦ (p.1 + p.2) % 2 = 0)]
  rw [← Finset.sum_filter_add_sum_filter_not Box (fun p ↦ (p.1 + p.2) % 2 = 0)]
  have h1 := quintuple_part1 hsq a Q d M0 L (le_refl _) hbd1 hbdR
  have h2 := quintuple_part2 hsq a Q d M0 L (le_refl _) hbd2 hbdR
  have h3 := quintuple_part3 hsq a Q d M0 L (le_refl _) hbd1 hbd2
  linear_combination h1 + h2 + h3

end LostNotebook.Core.HickersonG
