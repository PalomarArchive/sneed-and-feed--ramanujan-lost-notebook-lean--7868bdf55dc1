/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Theta34Bridge

/-!
# Tenth-Order Elementary Theta & 3-Dissection Core for `ψ₁₀` and `φ₁₀` (`Theta12Core`)

Purely elementary `LSQ` theta and Rogers–Ramanujan identities underlying `LN_p009_mt10_01`
and `LN_p009_mt10_02`:
1. `jTheta` / `lJ` product evaluations (`j(q;2)`, `j(q⁵;10)`, `j(-q;2)`, `j(-q⁵;10)`, `j(-1;k)`).
2. `j(-q;10) j(-q³;10) J₁ J₄ = J₂² J₅ J₂₀` and
   `j(-q;10) j(q;5) j(q⁸;20) = j(-q³;10) j(q²;5) j(q⁴;20)`.
3. The 6-factor simplifications for `T_psi` and `q T_phi` (`T_psi_six_factor`, `qT_phi_six_factor`).
4. `q (k₁⁻¹ - k₁) = J₂ J₅⁵ / (J₁ J₁₀⁵)` from `rr_param_k_master_int`.
5. 3-dissections of `ψ(q)`, `ψ(q²)`, and `ψ(q¹⁰)` in `LSQ`.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook LostNotebook.Core.BilateralTheta LostNotebook.Core.HickersonG
open LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular
open LostNotebook.Wave3.Level5Dissections
open LostNotebook.MockTheta.SixthOrder (lsExpand lsExpand_toLSQ lsExpand_qPow)

namespace LostNotebook.MockTheta.TenthOrder

private lemma fTheta_eq_fo' (a b : ℤ⟦X⟧) :
    LostNotebook.MockTheta.FifthOrderConjectures.fTheta a b = fTheta a b := rfl

/-! ### Section 1: Basic `jTheta` / `lJ` Evaluations -/

lemma jTheta_1_1_2_mul : jTheta 1 1 2 (by omega) * lJ 2 = lJ 1 ^ 2 := by
  have hφ : jTheta 1 1 2 (by omega) = toLSQ (negSubst ℤ (ramanujanPhi ℤ)) := by
    have := jTheta_phi_neg (k := 1) (by decide)
    simpa only [PowerSeries.expand_one, AlgHom.id_apply, Nat.cast_one, mul_one] using this
  rw [hφ, lJ, lJ, ← map_mul, negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ, map_pow, ← eulerProdPow_one]

lemma jTheta_1_3_6_mul : jTheta 1 3 6 (by omega) * lJ 6 = lJ 3 ^ 2 := by
  have hφ : jTheta 1 3 6 (by omega) = toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)) :=
    jTheta_phi_neg (k := 3) (by decide)
  rw [hφ, lJ, lJ, ← map_mul]
  have h := congrArg (PowerSeries.expand 3 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
  rw [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide),
    ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] at h
  rw [h, map_pow]

lemma jTheta_1_5_10_mul : jTheta 1 5 10 (by omega) * lJ 10 = lJ 5 ^ 2 := by
  have hφ : jTheta 1 5 10 (by omega) = toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) :=
    jTheta_phi_neg (k := 5) (by decide)
  rw [hφ, lJ, lJ, ← map_mul]
  have h := congrArg (PowerSeries.expand 5 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
  rw [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
    ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] at h
  rw [h, map_pow]

lemma jTheta_neg_one_0_k_mul (k : ℕ) (hk : 0 < k) :
    jTheta (-1) 0 k (by omega) * lJ k = 2 * lJ (2 * k) ^ 2 := by
  have hψ : jTheta (-1) 0 k (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand k (Nat.ne_of_gt hk)) :=
    jTheta_psi hk
  have h := congrArg (PowerSeries.expand k (Nat.ne_of_gt hk)) (ramanujanPsi_mul_eulerProd ℤ)
  rw [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := k) (by decide) (Nat.ne_of_gt hk),
    ← eulerProdPow_eq_expand ℤ (Nat.ne_of_gt hk)] at h
  have h' : (ramanujanPsi ℤ).expand k (Nat.ne_of_gt hk) * eulerProdPow ℤ k =
      eulerProdPow ℤ (2 * k) ^ 2 := by rw [mul_comm]; exact h
  rw [hψ, lJ, lJ, mul_assoc, ← map_mul, h', map_pow]

lemma jTheta_neg_one_1_2_mul :
    jTheta (-1) 1 2 (by omega) * lJ 1 ^ 2 * lJ 4 ^ 2 = lJ 2 ^ 5 := by
  have h1 : jTheta (-1) 1 2 (by omega) = toLSQ (fTheta (X : ℤ⟦X⟧) X) := by
    simpa [pow_one, fTheta_eq_fo'] using jTheta_neg_one_eq_toLSQ_fTheta (a := 1) (Q := 2) (by decide) (by decide)
  have hm := qPochhammerInf_multisection (a := (-X : ℤ⟦X⟧)) (q := X)
    PowerSeries.constantCoeff_X (m := 2) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one] at hm
  have h2 : (-X : ℤ⟦X⟧) * X = -(X ^ 2) := by ring
  rw [h2] at hm
  have h12 := qPochhammerInf_negX_X_mul_J1 ℤ
  have h24 : qPochhammerInf (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) * eulerProdPow ℤ 2 = eulerProdPow ℤ 4 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) h12
    rw [map_mul, expand_qPochhammerInf (by decide) (by simp), map_neg, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (m := 1) (n := 2) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide)] at h
    exact h
  have hqp : qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 2) * eulerProdPow ℤ 1 * eulerProdPow ℤ 4 =
      eulerProdPow ℤ 2 ^ 2 := by
    apply (isUnit_eulerProdPow ℤ (k := 2) (by decide)).mul_right_cancel
    calc qPochhammerInf (-X) (X ^ 2) * eulerProdPow ℤ 1 * eulerProdPow ℤ 4 * eulerProdPow ℤ 2
        = qPochhammerInf (-X) (X ^ 2) * (qPochhammerInf (-(X ^ 2)) (X ^ 2) * eulerProdPow ℤ 2) *
            eulerProdPow ℤ 1 * eulerProdPow ℤ 2 := by rw [h24]; ring
      _ = (qPochhammerInf (-X) (X ^ 2) * qPochhammerInf (-(X ^ 2)) (X ^ 2)) *
            eulerProdPow ℤ 1 * eulerProdPow ℤ 2 ^ 2 := by ring
      _ = (qPochhammerInf (-X) X * eulerProdPow ℤ 1) * eulerProdPow ℤ 2 ^ 2 := by rw [← hm]
      _ = eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 2 := by rw [h12]; ring
  have hf : fTheta (X : ℤ⟦X⟧) X * eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 4 ^ 2 =
      eulerProdPow ℤ 2 ^ 5 := by
    unfold fTheta
    rw [show (X : ℤ⟦X⟧) * X = X ^ 2 by ring,
      show qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) = eulerProdPow ℤ 2 from rfl]
    calc qPochhammerInf (-X) (X ^ 2) * qPochhammerInf (-X) (X ^ 2) * eulerProdPow ℤ 2 *
          eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 4 ^ 2
        = (qPochhammerInf (-X) (X ^ 2) * eulerProdPow ℤ 1 * eulerProdPow ℤ 4) ^ 2 *
            eulerProdPow ℤ 2 := by ring
      _ = (eulerProdPow ℤ 2 ^ 2) ^ 2 * eulerProdPow ℤ 2 := by rw [hqp]
      _ = eulerProdPow ℤ 2 ^ 5 := by ring
  rw [h1]; dsimp only [lJ]
  simpa only [map_mul, map_pow] using congrArg toLSQ hf

lemma jTheta_neg_one_5_10_mul :
    jTheta (-1) 5 10 (by omega) * lJ 5 ^ 2 * lJ 20 ^ 2 = lJ 10 ^ 5 := by
  have hj5 : jTheta (-1) 5 10 (by omega) = toLSQ (fTheta ((X : ℤ⟦X⟧) ^ 5) (X ^ 5)) := by
    simpa [fTheta_eq_fo'] using jTheta_neg_one_eq_toLSQ_fTheta (a := 5) (Q := 10) (by decide) (by decide)
  have hj1 : jTheta (-1) 1 2 (by omega) = toLSQ (fTheta (X : ℤ⟦X⟧) X) := by
    simpa [pow_one, fTheta_eq_fo'] using jTheta_neg_one_eq_toLSQ_fTheta (a := 1) (Q := 2) (by decide) (by decide)
  have h1 : jTheta (-1) 5 10 (by omega) = lsExpand 5 (by decide) (jTheta (-1) 1 2 (by omega)) := by
    rw [hj5, hj1, lsExpand_toLSQ]
    congr 1
    rw [expand_fTheta (by decide) (by simp), PowerSeries.expand_X]
  have h := congrArg (lsExpand 5 (by decide)) jTheta_neg_one_1_2_mul
  have he : ∀ d : ℕ, d ≠ 0 → lsExpand 5 (by decide) (lJ d) = lJ (5 * d) := fun d hd ↦ by
    rw [lJ, lJ, lsExpand_toLSQ, expand_eulerProdPow ℤ hd (by decide), mul_comm]
  simp only [map_mul, map_pow, he 1 (by decide), he 2 (by decide), he 4 (by decide)] at h
  simpa only [h1] using h

lemma jTheta_1_5_mul_2_5 :
    jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) = lJ 1 * lJ 5 := by
  have h1 : jTheta 1 1 5 (by omega) = toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))) := by
    simpa [pow_one, fTheta_eq_fo'] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
  have h2 : jTheta 1 2 5 (by omega) = toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3))) := by
    simpa [fTheta_eq_fo'] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
  rw [h1, h2, fTheta_neg_one_four ℤ, fTheta_neg_two_three ℤ, map_mul, map_mul]
  have hgh := toLSQ_rogersG_H_prod 1 (by decide)
  simp only [PowerSeries.expand_one, AlgHom.id_apply, mul_one] at hgh
  rw [← eulerProdPow_one]; dsimp only [lJ]
  linear_combination toLSQ (eulerProdPow ℤ 1) * hgh

lemma jTheta_1_2_10_mul_4_10 :
    jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) = lJ 2 * lJ 10 := by
  have h := congrArg (lsExpand 2 (by decide)) jTheta_1_5_mul_2_5
  have hj15 : jTheta 1 1 5 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 1)) (-(X ^ 4))) := by
    simpa [fTheta_eq_fo'] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
  have hj25 : jTheta 1 2 5 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-(X ^ 3))) := by
    simpa [fTheta_eq_fo'] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
  have hj210 : jTheta 1 2 10 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-(X ^ 8))) := by
    simpa [fTheta_eq_fo'] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
  have hj410 : jTheta 1 4 10 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 4)) (-(X ^ 6))) := by
    simpa [fTheta_eq_fo'] using jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
  have h210 : lsExpand 2 (by decide) (jTheta 1 1 5 (by omega)) = jTheta 1 2 10 (by omega) := by
    rw [hj15, hj210, lsExpand_toLSQ]
    congr 1; exact fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)
  have h410 : lsExpand 2 (by decide) (jTheta 1 2 5 (by omega)) = jTheta 1 4 10 (by omega) := by
    rw [hj25, hj410, lsExpand_toLSQ]
    congr 1; exact fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)
  simp only [map_mul, h210, h410, lJ, toLSQ_expand2_euler 1 (by decide),
    toLSQ_expand2_euler 5 (by decide)] at h
  exact h

lemma jTheta_1_4_20_mul_8_20 :
    jTheta 1 4 20 (by omega) * jTheta 1 8 20 (by omega) = lJ 4 * lJ 20 := by
  have h := congrArg (lsExpand 2 (by decide)) jTheta_1_2_10_mul_4_10
  have hj210 : jTheta 1 2 10 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-(X ^ 8))) := by
    simpa [fTheta_eq_fo'] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
  have hj410 : jTheta 1 4 10 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 4)) (-(X ^ 6))) := by
    simpa [fTheta_eq_fo'] using jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
  have hj420 : jTheta 1 4 20 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 4)) (-(X ^ 16))) := by
    simpa [fTheta_eq_fo'] using jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 20) (by decide) (by decide)
  have hj820 : jTheta 1 8 20 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 8)) (-(X ^ 12))) := by
    simpa [fTheta_eq_fo'] using jTheta_one_eq_toLSQ_fTheta (a := 8) (Q := 20) (by decide) (by decide)
  have h420 : lsExpand 2 (by decide) (jTheta 1 2 10 (by omega)) = jTheta 1 4 20 (by omega) := by
    rw [hj210, hj420, lsExpand_toLSQ]
    congr 1; exact fTheta_expand_eq 2 8 2 (by decide) (by decide) (by decide)
  have h820 : lsExpand 2 (by decide) (jTheta 1 4 10 (by omega)) = jTheta 1 8 20 (by omega) := by
    rw [hj410, hj820, lsExpand_toLSQ]
    congr 1; exact fTheta_expand_eq 4 6 2 (by decide) (by decide) (by decide)
  simp only [map_mul, h420, h820, lJ, toLSQ_expand2_euler 2 (by decide),
    toLSQ_expand2_euler 10 (by decide)] at h
  exact h

/-! ### Section 2: `j(-q; 10)` & `j(-q³; 10)` Product and Ratio Identities -/

lemma jTheta_neg_one_1_10_mul_3_10 :
    jTheta (-1) 1 10 (by omega) * jTheta (-1) 3 10 (by omega) * lJ 1 * lJ 4 =
      lJ 2 ^ 2 * lJ 5 * lJ 20 := by
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hsp := jTheta_split_n (n := 5) (by decide) hm1 1 (Q := 2) (by omega)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    show ((5 : ℕ) : ℤ) * 2 = 10 by norm_num, show (10 : ℤ).toNat = 10 by decide,
    show (2 : ℤ).toNat = 2 by decide] at hsp
  norm_num at hsp
  have h9 : jTheta (-1) 9 10 (by omega) = jTheta (-1) 1 10 (by omega) :=
    jTheta_sub_eq hm1 9 1 10 (by omega) (by omega)
  have h7 : jTheta (-1) 7 10 (by omega) = jTheta (-1) 3 10 (by omega) :=
    jTheta_sub_eq hm1 7 3 10 (by omega) (by omega)
  rw [h9, h7] at hsp
  have hsp' : lJ 10 ^ 5 * jTheta (-1) 1 2 (by omega) =
      lJ 2 * (jTheta (-1) 1 10 (by omega) * jTheta (-1) 3 10 (by omega) *
        jTheta (-1) 5 10 (by omega) * jTheta (-1) 3 10 (by omega) * jTheta (-1) 1 10 (by omega)) := by
    simpa [lJ] using hsp
  have hsq : (jTheta (-1) 1 10 (by omega) * jTheta (-1) 3 10 (by omega) * lJ 1 * lJ 4) ^ 2 =
      (lJ 2 ^ 2 * lJ 5 * lJ 20) ^ 2 := by
    have hne : lJ 10 ^ 5 * lJ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 5 (lJ_ne 10 (by decide))) (lJ_ne 2 (by decide))
    apply mul_left_cancel₀ hne
    have h12 := jTheta_neg_one_1_2_mul
    have h510 := jTheta_neg_one_5_10_mul
    calc lJ 10 ^ 5 * lJ 2 *
          (jTheta (-1) 1 10 (by omega) * jTheta (-1) 3 10 (by omega) * lJ 1 * lJ 4) ^ 2
        = (lJ 2 * (jTheta (-1) 1 10 (by omega) * jTheta (-1) 3 10 (by omega) *
            jTheta (-1) 5 10 (by omega) * jTheta (-1) 3 10 (by omega) * jTheta (-1) 1 10 (by omega))) *
            (lJ 5 ^ 2 * lJ 20 ^ 2 * lJ 1 ^ 2 * lJ 4 ^ 2) := by
              rw [← h510]; ring
      _ = (lJ 10 ^ 5 * jTheta (-1) 1 2 (by omega)) * (lJ 5 ^ 2 * lJ 20 ^ 2 * lJ 1 ^ 2 * lJ 4 ^ 2) := by
              rw [← hsp']
      _ = lJ 10 ^ 5 * (jTheta (-1) 1 2 (by omega) * lJ 1 ^ 2 * lJ 4 ^ 2) * (lJ 5 ^ 2 * lJ 20 ^ 2) := by ring
      _ = lJ 10 ^ 5 * lJ 2 ^ 5 * (lJ 5 ^ 2 * lJ 20 ^ 2) := by rw [h12]
      _ = _ := by ring
  have hj110 : jTheta (-1) 1 10 (by omega) = toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 9)) := by
    simpa [pow_one, fTheta_eq_fo'] using jTheta_neg_one_eq_toLSQ_fTheta (a := 1) (Q := 10) (by decide) (by decide)
  have hj310 : jTheta (-1) 3 10 (by omega) = toLSQ (fTheta ((X : ℤ⟦X⟧) ^ 3) (X ^ 7)) := by
    simpa [fTheta_eq_fo'] using jTheta_neg_one_eq_toLSQ_fTheta (a := 3) (Q := 10) (by decide) (by decide)
  have hL : jTheta (-1) 1 10 (by omega) * jTheta (-1) 3 10 (by omega) * lJ 1 * lJ 4 =
      toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 9) * fTheta (X ^ 3) (X ^ 7) * eulerProdPow ℤ 1 * eulerProdPow ℤ 4) := by
    rw [hj110, hj310, lJ, lJ]; simp [map_mul]
  have hR : lJ 2 ^ 2 * lJ 5 * lJ 20 =
      toLSQ (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 5 * eulerProdPow ℤ 20) := by
    simp [lJ, map_mul, map_pow]
  rw [hL, hR] at hsq ⊢
  have hcc_pos : ∀ (a b : ℕ), 0 < a → 0 < b → (fTheta ((X : ℤ⟦X⟧) ^ a) (X ^ b)).constantCoeff = 1 :=
    fun a b ha hb ↦ by
      unfold fTheta
      have h1 : (-(X : ℤ⟦X⟧) ^ a).constantCoeff = 0 := by simp [zero_pow (Nat.ne_of_gt ha)]
      have h2 : (-(X : ℤ⟦X⟧) ^ b).constantCoeff = 0 := by simp [zero_pow (Nat.ne_of_gt hb)]
      have h3 : ((X : ℤ⟦X⟧) ^ a * X ^ b).constantCoeff = 0 := by simp [zero_pow (Nat.ne_of_gt ha)]
      simp only [map_mul, constantCoeff_qPochhammerInf_eq_one h1,
        constantCoeff_qPochhammerInf_eq_one h2, constantCoeff_qPochhammerInf_eq_one h3, mul_one]
  have hcc_e : ∀ d : ℕ, 0 < d → (eulerProdPow ℤ d).constantCoeff = 1 := fun d hd ↦ by
    unfold eulerProdPow
    exact constantCoeff_qPochhammerInf_eq_one (by simp [zero_pow (Nat.ne_of_gt hd)])
  have h19 : (fTheta (X : ℤ⟦X⟧) (X ^ 9)).constantCoeff = 1 := by
    simpa [pow_one] using hcc_pos 1 9 (by decide) (by decide)
  refine toLSQ_eq_of_sq_eq hsq ?_ ?_
  · simp only [map_mul, h19, hcc_pos 3 7 (by decide) (by decide),
      hcc_e 1 (by decide), hcc_e 4 (by decide), mul_one]
  · simp only [map_mul, map_pow, hcc_e 2 (by decide), hcc_e 5 (by decide), hcc_e 20 (by decide),
      one_pow, mul_one]

lemma jTheta_neg_one_1_10_ratio :
    jTheta (-1) 1 10 (by omega) * jTheta 1 1 5 (by omega) * jTheta 1 8 20 (by omega) =
      jTheta (-1) 3 10 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 4 20 (by omega) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hnm1 : lJ 20 * jTheta 1 1 10 (by omega) * jTheta (-1) 1 10 (by omega) =
      lJ 10 ^ 2 * jTheta 1 2 20 (by omega) := by
    simpa [lJ, show (2 : ℤ) * 1 = 2 by norm_num, show (2 : ℤ) * 10 = 20 by norm_num] using
      jTheta_neg_mul h1 1 (Q := 10) (by omega)
  have hnm3 : lJ 20 * jTheta 1 3 10 (by omega) * jTheta (-1) 3 10 (by omega) =
      lJ 10 ^ 2 * jTheta 1 6 20 (by omega) := by
    simpa [lJ, show (2 : ℤ) * 3 = 6 by norm_num, show (2 : ℤ) * 10 = 20 by norm_num] using
      jTheta_neg_mul h1 3 (Q := 10) (by omega)
  have hsp2 : lJ 20 ^ 2 * jTheta 1 2 10 (by omega) =
      lJ 10 * jTheta 1 2 20 (by omega) * jTheta 1 8 20 (by omega) := by
    have h := jTheta_split2 h1 2 (Q := 10) (by omega)
    have h12 : jTheta 1 12 20 (by omega) = jTheta 1 8 20 (by omega) :=
      jTheta_sub_eq h1 12 8 20 (by omega) (by omega)
    simpa [lJ, h12] using h
  have hsp4 : lJ 20 ^ 2 * jTheta 1 4 10 (by omega) =
      lJ 10 * jTheta 1 4 20 (by omega) * jTheta 1 6 20 (by omega) := by
    have h := jTheta_split2 h1 4 (Q := 10) (by omega)
    have h14 : jTheta 1 14 20 (by omega) = jTheta 1 6 20 (by omega) :=
      jTheta_sub_eq h1 14 6 20 (by omega) (by omega)
    simpa [lJ, h14] using h
  have h14 := jTheta_1_10_mul_4_10
  have h32 := jTheta_3_10_mul_2_10
  have hne : lJ 20 * jTheta (-1) 0 5 (by omega) ≠ 0 :=
    mul_ne_zero (lJ_ne 20 (by decide)) (jTheta_ne_zero hm1 0 (by omega) (by omega))
  apply mul_left_cancel₀ hne
  have hLHS : lJ 20 * jTheta (-1) 0 5 (by omega) *
      (jTheta (-1) 1 10 (by omega) * jTheta 1 1 5 (by omega) * jTheta 1 8 20 (by omega)) =
      2 * lJ 10 * lJ 20 ^ 2 * jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) := by
    calc lJ 20 * jTheta (-1) 0 5 (by omega) *
          (jTheta (-1) 1 10 (by omega) * jTheta 1 1 5 (by omega) * jTheta 1 8 20 (by omega))
        = lJ 20 * jTheta (-1) 1 10 (by omega) * jTheta 1 8 20 (by omega) *
            (jTheta 1 1 5 (by omega) * jTheta (-1) 0 5 (by omega)) := by ring
      _ = lJ 20 * jTheta (-1) 1 10 (by omega) * jTheta 1 8 20 (by omega) *
            (2 * jTheta 1 1 10 (by omega) * jTheta 1 4 10 (by omega)) := by rw [← h14]
      _ = 2 * (lJ 20 * jTheta 1 1 10 (by omega) * jTheta (-1) 1 10 (by omega)) *
            jTheta 1 8 20 (by omega) * jTheta 1 4 10 (by omega) := by ring
      _ = 2 * lJ 10 * (lJ 10 * jTheta 1 2 20 (by omega) * jTheta 1 8 20 (by omega)) *
            jTheta 1 4 10 (by omega) := by rw [hnm1]; ring
      _ = 2 * lJ 10 * (lJ 20 ^ 2 * jTheta 1 2 10 (by omega)) * jTheta 1 4 10 (by omega) := by
            rw [← hsp2]
      _ = _ := by ring
  have hRHS : lJ 20 * jTheta (-1) 0 5 (by omega) *
      (jTheta (-1) 3 10 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 4 20 (by omega)) =
      2 * lJ 10 * lJ 20 ^ 2 * jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) := by
    calc lJ 20 * jTheta (-1) 0 5 (by omega) *
          (jTheta (-1) 3 10 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 4 20 (by omega))
        = lJ 20 * jTheta (-1) 3 10 (by omega) * jTheta 1 4 20 (by omega) *
            (jTheta 1 2 5 (by omega) * jTheta (-1) 0 5 (by omega)) := by ring
      _ = lJ 20 * jTheta (-1) 3 10 (by omega) * jTheta 1 4 20 (by omega) *
            (2 * jTheta 1 3 10 (by omega) * jTheta 1 2 10 (by omega)) := by rw [← h32]
      _ = 2 * (lJ 20 * jTheta 1 3 10 (by omega) * jTheta (-1) 3 10 (by omega)) *
            jTheta 1 4 20 (by omega) * jTheta 1 2 10 (by omega) := by ring
      _ = 2 * lJ 10 * (lJ 10 * jTheta 1 4 20 (by omega) * jTheta 1 6 20 (by omega)) *
            jTheta 1 2 10 (by omega) := by rw [hnm3]; ring
      _ = 2 * lJ 10 * (lJ 20 ^ 2 * jTheta 1 4 10 (by omega)) * jTheta 1 2 10 (by omega) := by
            rw [← hsp4]
      _ = _ := by ring
  rw [hLHS, hRHS]

/-! ### Section 3: The 6-Factor Miracles for `T_psi` and `q T_phi` -/

theorem T_psi_six_factor (T_psi : LSQ)
    (hT : jTheta (-1) 0 10 (by omega) * jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * T_psi =
      jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) *
        jTheta 1 2 5 (by omega) * jTheta 1 1 10 (by omega)) :
    jTheta (-1) 0 10 (by omega) * jTheta 1 1 5 (by omega) * jTheta 1 4 10 (by omega) * T_psi =
      jTheta (-1) 0 2 (by omega) * lJ 5 * lJ 10 * jTheta 1 2 10 (by omega) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hneg2 : lJ 10 * jTheta 1 2 5 (by omega) * jTheta (-1) 2 5 (by omega) =
      lJ 5 ^ 2 * jTheta 1 4 10 (by omega) := by
    simpa [lJ, show (2 : ℤ) * 2 = 4 by norm_num, show (2 : ℤ) * 5 = 10 by norm_num] using
      jTheta_neg_mul h1 2 (Q := 5) (by omega)
  have h14 : lJ 5 * jTheta 1 1 10 (by omega) * jTheta 1 4 10 (by omega) =
      lJ 10 ^ 2 * jTheta 1 1 5 (by omega) := by
    have h := jTheta_1_10_mul_4_10
    have hψ5 : jTheta (-1) 0 5 (by omega) * lJ 5 = 2 * lJ 10 ^ 2 := by
      simpa using jTheta_neg_one_0_k_mul 5 (by decide)
    have h2ne : (2 : LSQ) ≠ 0 := lsq_nat_ne 2 (by decide)
    apply mul_left_cancel₀ h2ne
    calc 2 * (lJ 5 * jTheta 1 1 10 (by omega) * jTheta 1 4 10 (by omega))
        = lJ 5 * (2 * jTheta 1 1 10 (by omega) * jTheta 1 4 10 (by omega)) := by ring
      _ = lJ 5 * (jTheta 1 1 5 (by omega) * jTheta (-1) 0 5 (by omega)) := by rw [h]
      _ = jTheta 1 1 5 (by omega) * (jTheta (-1) 0 5 (by omega) * lJ 5) := by ring
      _ = jTheta 1 1 5 (by omega) * (2 * lJ 10 ^ 2) := by rw [hψ5]
      _ = _ := by ring
  have hne : jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 2 5 (by omega) *
      lJ 2 * lJ 5 * lJ 10 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (jTheta_ne_zero hm1 2 (by omega) (by omega))
      (jTheta_ne_zero h1 1 (by omega) (by omega)))
      (jTheta_ne_zero h1 2 (by omega) (by omega)))
      (lJ_ne 2 (by decide))) (lJ_ne 5 (by decide))) (lJ_ne 10 (by decide))
  apply mul_left_cancel₀ hne
  have h510 := jTheta_1_5_10_mul
  have h112 := jTheta_1_1_2_mul
  have h125 := jTheta_1_5_mul_2_5
  have h2410 := jTheta_1_2_10_mul_4_10
  have hLHS : jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 2 5 (by omega) *
        lJ 2 * lJ 5 * lJ 10 *
        (jTheta (-1) 0 10 (by omega) * jTheta 1 1 5 (by omega) * jTheta 1 4 10 (by omega) * T_psi) =
      jTheta (-1) 0 2 (by omega) * lJ 1 ^ 2 * lJ 2 * lJ 5 ^ 4 * lJ 10 ^ 2 := by
    calc jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 2 5 (by omega) *
          lJ 2 * lJ 5 * lJ 10 *
          (jTheta (-1) 0 10 (by omega) * jTheta 1 1 5 (by omega) * jTheta 1 4 10 (by omega) * T_psi)
        = (jTheta (-1) 0 10 (by omega) * jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * T_psi) *
            (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 4 10 (by omega) *
              lJ 2 * lJ 5 * lJ 10) := by ring
      _ = (jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) * jTheta 1 2 5 (by omega) *
            jTheta 1 1 10 (by omega)) *
            (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 4 10 (by omega) *
              lJ 2 * lJ 5 * lJ 10) := by rw [hT]
      _ = jTheta (-1) 0 2 (by omega) * (jTheta 1 5 10 (by omega) * lJ 10) *
            (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega)) *
            (lJ 5 * jTheta 1 1 10 (by omega) * jTheta 1 4 10 (by omega)) *
            jTheta 1 2 5 (by omega) * lJ 2 := by ring
      _ = jTheta (-1) 0 2 (by omega) * lJ 5 ^ 2 * (lJ 1 * lJ 5) *
            (lJ 10 ^ 2 * jTheta 1 1 5 (by omega)) * jTheta 1 2 5 (by omega) * lJ 2 := by
              rw [h510, h125, h14]
      _ = jTheta (-1) 0 2 (by omega) * lJ 1 * lJ 2 * lJ 5 ^ 3 * lJ 10 ^ 2 *
            (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega)) := by ring
      _ = jTheta (-1) 0 2 (by omega) * lJ 1 * lJ 2 * lJ 5 ^ 3 * lJ 10 ^ 2 * (lJ 1 * lJ 5) := by
            rw [h125]
      _ = _ := by ring
  have hRHS : jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 2 5 (by omega) *
        lJ 2 * lJ 5 * lJ 10 *
        (jTheta (-1) 0 2 (by omega) * lJ 5 * lJ 10 * jTheta 1 2 10 (by omega)) =
      jTheta (-1) 0 2 (by omega) * lJ 1 ^ 2 * lJ 2 * lJ 5 ^ 4 * lJ 10 ^ 2 := by
    calc jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 2 5 (by omega) *
          lJ 2 * lJ 5 * lJ 10 *
          (jTheta (-1) 0 2 (by omega) * lJ 5 * lJ 10 * jTheta 1 2 10 (by omega))
        = jTheta (-1) 0 2 (by omega) *
            (lJ 10 * jTheta 1 2 5 (by omega) * jTheta (-1) 2 5 (by omega)) *
            (jTheta 1 1 2 (by omega) * lJ 2) * lJ 5 ^ 2 * lJ 10 * jTheta 1 2 10 (by omega) := by ring
      _ = jTheta (-1) 0 2 (by omega) * (lJ 5 ^ 2 * jTheta 1 4 10 (by omega)) * lJ 1 ^ 2 *
            lJ 5 ^ 2 * lJ 10 * jTheta 1 2 10 (by omega) := by rw [hneg2, h112]
      _ = jTheta (-1) 0 2 (by omega) * lJ 1 ^ 2 * lJ 5 ^ 4 * lJ 10 *
            (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega)) := by ring
      _ = jTheta (-1) 0 2 (by omega) * lJ 1 ^ 2 * lJ 5 ^ 4 * lJ 10 * (lJ 2 * lJ 10) := by rw [h2410]
      _ = _ := by ring
  rw [hLHS, hRHS]

theorem qT_phi_six_factor (T_phi : LSQ)
    (hT : jTheta (-1) 0 10 (by omega) * jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * T_phi =
      qPow (-1) * jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) *
        jTheta 1 1 5 (by omega) * jTheta 1 3 10 (by omega)) :
    jTheta (-1) 0 10 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 2 10 (by omega) * (qPow 1 * T_phi) =
      jTheta (-1) 0 2 (by omega) * lJ 5 * lJ 10 * jTheta 1 4 10 (by omega) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hneg1 : lJ 10 * jTheta 1 1 5 (by omega) * jTheta (-1) 1 5 (by omega) =
      lJ 5 ^ 2 * jTheta 1 2 10 (by omega) := by
    simpa [lJ, show (2 : ℤ) * 1 = 2 by norm_num, show (2 : ℤ) * 5 = 10 by norm_num] using
      jTheta_neg_mul h1 1 (Q := 5) (by omega)
  have h32 : lJ 5 * jTheta 1 3 10 (by omega) * jTheta 1 2 10 (by omega) =
      lJ 10 ^ 2 * jTheta 1 2 5 (by omega) := by
    have h := jTheta_3_10_mul_2_10
    have hψ5 : jTheta (-1) 0 5 (by omega) * lJ 5 = 2 * lJ 10 ^ 2 := by
      simpa using jTheta_neg_one_0_k_mul 5 (by decide)
    have h2ne : (2 : LSQ) ≠ 0 := lsq_nat_ne 2 (by decide)
    apply mul_left_cancel₀ h2ne
    calc 2 * (lJ 5 * jTheta 1 3 10 (by omega) * jTheta 1 2 10 (by omega))
        = lJ 5 * (2 * jTheta 1 3 10 (by omega) * jTheta 1 2 10 (by omega)) := by ring
      _ = lJ 5 * (jTheta 1 2 5 (by omega) * jTheta (-1) 0 5 (by omega)) := by rw [h]
      _ = jTheta 1 2 5 (by omega) * (jTheta (-1) 0 5 (by omega) * lJ 5) := by ring
      _ = jTheta 1 2 5 (by omega) * (2 * lJ 10 ^ 2) := by rw [hψ5]
      _ = _ := by ring
  have hne : jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 1 5 (by omega) *
      lJ 2 * lJ 5 * lJ 10 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (jTheta_ne_zero hm1 1 (by omega) (by omega))
      (jTheta_ne_zero h1 1 (by omega) (by omega)))
      (jTheta_ne_zero h1 1 (by omega) (by omega)))
      (lJ_ne 2 (by decide))) (lJ_ne 5 (by decide))) (lJ_ne 10 (by decide))
  apply mul_left_cancel₀ hne
  have h510 := jTheta_1_5_10_mul
  have h112 := jTheta_1_1_2_mul
  have h125 := jTheta_1_5_mul_2_5
  have h2410 := jTheta_1_2_10_mul_4_10
  have hq1 : qPow 1 * qPow (-1) = 1 := by rw [qPow_mul_qPow]; simp [qPow_zero]
  have hLHS : jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 1 5 (by omega) *
        lJ 2 * lJ 5 * lJ 10 *
        (jTheta (-1) 0 10 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 2 10 (by omega) * (qPow 1 * T_phi)) =
      jTheta (-1) 0 2 (by omega) * lJ 1 ^ 2 * lJ 2 * lJ 5 ^ 4 * lJ 10 ^ 2 := by
    calc jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 1 5 (by omega) *
          lJ 2 * lJ 5 * lJ 10 *
          (jTheta (-1) 0 10 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 2 10 (by omega) * (qPow 1 * T_phi))
        = (jTheta (-1) 0 10 (by omega) * jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * T_phi) *
            qPow 1 * (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 2 10 (by omega) *
              lJ 2 * lJ 5 * lJ 10) := by ring
      _ = (qPow (-1) * jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) *
            jTheta 1 1 5 (by omega) * jTheta 1 3 10 (by omega)) * qPow 1 *
            (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 2 10 (by omega) *
              lJ 2 * lJ 5 * lJ 10) := by rw [hT]
      _ = (qPow 1 * qPow (-1)) * jTheta (-1) 0 2 (by omega) * (jTheta 1 5 10 (by omega) * lJ 10) *
            (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega)) *
            (lJ 5 * jTheta 1 3 10 (by omega) * jTheta 1 2 10 (by omega)) *
            jTheta 1 1 5 (by omega) * lJ 2 := by ring
      _ = 1 * jTheta (-1) 0 2 (by omega) * lJ 5 ^ 2 * (lJ 1 * lJ 5) *
            (lJ 10 ^ 2 * jTheta 1 2 5 (by omega)) * jTheta 1 1 5 (by omega) * lJ 2 := by
              rw [hq1, h510, h125, h32]
      _ = jTheta (-1) 0 2 (by omega) * lJ 1 * lJ 2 * lJ 5 ^ 3 * lJ 10 ^ 2 *
            (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega)) := by ring
      _ = jTheta (-1) 0 2 (by omega) * lJ 1 * lJ 2 * lJ 5 ^ 3 * lJ 10 ^ 2 * (lJ 1 * lJ 5) := by
            rw [h125]
      _ = _ := by ring
  have hRHS : jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 1 5 (by omega) *
        lJ 2 * lJ 5 * lJ 10 *
        (jTheta (-1) 0 2 (by omega) * lJ 5 * lJ 10 * jTheta 1 4 10 (by omega)) =
      jTheta (-1) 0 2 (by omega) * lJ 1 ^ 2 * lJ 2 * lJ 5 ^ 4 * lJ 10 ^ 2 := by
    calc jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 1 5 (by omega) *
          lJ 2 * lJ 5 * lJ 10 *
          (jTheta (-1) 0 2 (by omega) * lJ 5 * lJ 10 * jTheta 1 4 10 (by omega))
        = jTheta (-1) 0 2 (by omega) *
            (lJ 10 * jTheta 1 1 5 (by omega) * jTheta (-1) 1 5 (by omega)) *
            (jTheta 1 1 2 (by omega) * lJ 2) * lJ 5 ^ 2 * lJ 10 * jTheta 1 4 10 (by omega) := by ring
      _ = jTheta (-1) 0 2 (by omega) * (lJ 5 ^ 2 * jTheta 1 2 10 (by omega)) * lJ 1 ^ 2 *
            lJ 5 ^ 2 * lJ 10 * jTheta 1 4 10 (by omega) := by rw [hneg1, h112]
      _ = jTheta (-1) 0 2 (by omega) * lJ 1 ^ 2 * lJ 5 ^ 4 * lJ 10 *
            (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega)) := by ring
      _ = jTheta (-1) 0 2 (by omega) * lJ 1 ^ 2 * lJ 5 ^ 4 * lJ 10 * (lJ 2 * lJ 10) := by rw [h2410]
      _ = _ := by ring
  rw [hLHS, hRHS]

/-! ### Section 4: Rogers–Ramanujan `k₁` Difference Identity & `ψ` 3-Dissections -/

lemma q_Ek1m_LSQ :
    qPow 1 * (lk1⁻¹ - lk1) = toLSQ (E30 (-1) 1 0 5 0 (-5) 0 0) := by
  have hmZ : (X * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2) *
      (eulerProdPow ℤ 5 ^ 5 * eulerProdPow ℤ 2) =
      X * (eulerProdPow ℤ 10 ^ 5 * eulerProdPow ℤ 1) *
        (1 - (X * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2) ^ 2) := by
    set R1 : ℤ⟦X⟧ := rogersCF ℤ
    set R2 : ℤ⟦X⟧ := (rogersCF ℤ).expand 2 (by decide)
    set k : ℤ⟦X⟧ := X * R1 * R2 ^ 2
    set f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5
    set f2 : ℤ⟦X⟧ := eulerProdPow ℤ 2
    set κ₁ : ℤ⟦X⟧ := (eulerProdPow ℤ 10 * PowerSeries.invOfUnit f5 1) ^ 5 *
        (eulerProd ℤ * PowerSeries.invOfUnit f2 1)
    have h1 : k = X * κ₁ * (1 - k ^ 2) := rr_param_k_master_int.1
    have hinv5 : PowerSeries.invOfUnit f5 1 * f5 = 1 := PowerSeries.invOfUnit_mul f5 1 (by simp [f5])
    have hinv2 : PowerSeries.invOfUnit f2 1 * f2 = 1 := PowerSeries.invOfUnit_mul f2 1 (by simp [f2])
    have hκ : κ₁ * (f5 ^ 5 * f2) = eulerProdPow ℤ 10 ^ 5 * eulerProdPow ℤ 1 := by
      calc κ₁ * (f5 ^ 5 * f2)
          = eulerProdPow ℤ 10 ^ 5 * eulerProdPow ℤ 1 *
              (PowerSeries.invOfUnit f5 1 * f5) ^ 5 * (PowerSeries.invOfUnit f2 1 * f2) := by
                dsimp only [κ₁]; rw [← eulerProdPow_one]; ring
        _ = eulerProdPow ℤ 10 ^ 5 * eulerProdPow ℤ 1 := by rw [hinv5, hinv2]; ring
    calc k * (f5 ^ 5 * f2) = (X * κ₁ * (1 - k ^ 2)) * (f5 ^ 5 * f2) := congrArg (· * (f5 ^ 5 * f2)) h1
      _ = X * (κ₁ * (f5 ^ 5 * f2)) * (1 - k ^ 2) := by ring
      _ = X * (eulerProdPow ℤ 10 ^ 5 * eulerProdPow ℤ 1) * (1 - k ^ 2) := by rw [hκ]
  have hm := congrArg toLSQ hmZ
  simp only [map_mul, map_sub, map_one, map_pow, toLSQ_X] at hm
  have hkm : lk1 * (lJ 5 ^ 5 * lJ 2) = qPow 1 * (lJ 10 ^ 5 * lJ 1) * (1 - lk1 ^ 2) := by
    simpa only [lk1, lc1, lc2, lJ] using hm
  have hk0 : lk1 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 1) lc1_ne) (pow_ne_zero 2 lc2_ne)
  have h1 := lJ_ne 1 (by decide); have h10 := lJ_ne 10 (by decide)
  rw [toLSQ_E30_eq]
  simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one]
  dsimp only [lJ] at hkm h1 h10
  field_simp; linear_combination -hkm

lemma psi_dissect3_LSQ :
    toLSQ (ramanujanPsi ℤ) =
      lsExpand 3 (by decide) (lJ 2 * lJ 3 ^ 2 / (lJ 1 * lJ 6)) +
        qPow 1 * lsExpand 3 (by decide) (lJ 6 ^ 2 / lJ 3) := by
  have h := congrArg toLSQ ramanujanPsi_dissect3
  simp only [map_add, map_mul, toLSQ_X, ← lsExpand_toLSQ 3 (by decide)] at h
  have hf12 : toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) = lJ 2 * lJ 3 ^ 2 / (lJ 1 * lJ 6) := by
    have hm := congrArg toLSQ fTheta_one_two_mul
    simp only [map_mul, map_pow] at hm
    change toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) * lJ 1 * lJ 6 = lJ 2 * lJ 3 ^ 2 at hm
    have h1 := lJ_ne 1 (by decide); have h6 := lJ_ne 6 (by decide)
    field_simp; linear_combination hm
  have hψ3 : toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) = lJ 6 ^ 2 / lJ 3 := by
    have hm := congrArg (PowerSeries.expand 3 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    rw [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] at hm
    have hm' := congrArg toLSQ hm
    simp only [map_mul, map_pow] at hm'
    change lJ 3 * toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) = lJ 6 ^ 2 at hm'
    have h3 := lJ_ne 3 (by decide)
    field_simp; linear_combination hm'
  have hexp9 : toLSQ ((ramanujanPsi ℤ).expand 9 (by decide)) =
      lsExpand 3 (by decide) (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide))) := by
    rw [lsExpand_toLSQ, expand_expand_ls 3 3 (by decide) (by decide)]
  rw [hexp9, hf12, hψ3] at h
  exact h

private lemma psi_dissect3_expand (d : ℕ) (hd : 0 < d) :
    toLSQ ((ramanujanPsi ℤ).expand d (Nat.ne_of_gt hd)) =
      lsExpand 3 (by decide) (lJ (2 * d) * lJ (3 * d) ^ 2 / (lJ d * lJ (6 * d))) +
        qPow d * lsExpand 3 (by decide) (lJ (6 * d) ^ 2 / lJ (3 * d)) := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hZ := congrArg (PowerSeries.expand d hd0) ramanujanPsi_dissect3
  have hexp_eq : ∀ (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a = b) (f : ℤ⟦X⟧),
      f.expand a ha = f.expand b hb := fun a b ha hb hab f ↦ by subst hab; rfl
  have hexp3 : ((fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide)).expand d hd0 =
      ((fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand d hd0).expand 3 (by decide) := by
    rw [expand_expand_ls 3 d (by decide) hd0, expand_expand_ls d 3 hd0 (by decide)]
    exact hexp_eq (3 * d) (d * 3) _ _ (by ring) _
  have hexp9 : ((ramanujanPsi ℤ).expand 9 (by decide)).expand d hd0 =
      ((ramanujanPsi ℤ).expand (3 * d) (by omega)).expand 3 (by decide) := by
    rw [expand_expand_ls 9 d (by decide) hd0, expand_expand_ls (3 * d) 3 (by omega) (by decide)]
    exact hexp_eq (9 * d) ((3 * d) * 3) _ _ (by ring) _
  rw [map_add, map_mul, PowerSeries.expand_X, hexp3, hexp9] at hZ
  have h := congrArg toLSQ hZ
  simp only [map_add, map_mul, toLSQ_X_pow, ← lsExpand_toLSQ 3 (by decide)] at h
  have hf : toLSQ ((fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand d hd0) =
      lJ (2 * d) * lJ (3 * d) ^ 2 / (lJ d * lJ (6 * d)) := by
    have hm := congrArg (PowerSeries.expand d hd0) fTheta_one_two_mul
    simp only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 1) (by decide) hd0,
      expand_eulerProdPow ℤ (m := 2) (by decide) hd0,
      expand_eulerProdPow ℤ (m := 3) (by decide) hd0,
      expand_eulerProdPow ℤ (m := 6) (by decide) hd0, one_mul] at hm
    have hm' := congrArg toLSQ hm
    simp only [map_mul, map_pow] at hm'
    change toLSQ ((fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand d hd0) * lJ d * lJ (6 * d) =
      lJ (2 * d) * lJ (3 * d) ^ 2 at hm'
    have h1 := lJ_ne d hd0; have h6 := lJ_ne (6 * d) (by omega)
    field_simp; linear_combination hm'
  have hψ3d : toLSQ ((ramanujanPsi ℤ).expand (3 * d) (by omega)) = lJ (6 * d) ^ 2 / lJ (3 * d) := by
    have hm := congrArg (PowerSeries.expand (3 * d) (by omega)) (ramanujanPsi_mul_eulerProd ℤ)
    rw [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 3 * d) (by decide) (by omega),
      show 2 * (3 * d) = 6 * d by ring,
      ← eulerProdPow_eq_expand ℤ (k := 3 * d) (by omega)] at hm
    have hm' := congrArg toLSQ hm
    simp only [map_mul, map_pow] at hm'
    change lJ (3 * d) * toLSQ ((ramanujanPsi ℤ).expand (3 * d) (by omega)) = lJ (6 * d) ^ 2 at hm'
    have h3 := lJ_ne (3 * d) (by omega)
    field_simp; linear_combination hm'
  rw [hf, hψ3d] at h
  exact h

lemma psi2_dissect3_LSQ :
    toLSQ ((ramanujanPsi ℤ).expand 2 (by decide)) =
      lsExpand 3 (by decide) (lJ 4 * lJ 6 ^ 2 / (lJ 2 * lJ 12)) +
        qPow 2 * lsExpand 3 (by decide) (lJ 12 ^ 2 / lJ 6) :=
  psi_dissect3_expand 2 (by decide)

lemma psi10_dissect3_LSQ :
    toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) =
      lsExpand 3 (by decide) (lJ 20 * lJ 30 ^ 2 / (lJ 10 * lJ 60)) +
        qPow 10 * lsExpand 3 (by decide) (lJ 60 ^ 2 / lJ 30) :=
  psi_dissect3_expand 10 (by decide)

end LostNotebook.MockTheta.TenthOrder
