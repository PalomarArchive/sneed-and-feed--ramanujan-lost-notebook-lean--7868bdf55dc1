/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Dissect3Core
public import LostNotebook.MockTheta.TenthOrder.Identities.Dissect3M
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta34Core
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta34Norms
public import LostNotebook.MockTheta.TenthOrder.Identities.Level15Eta
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta34Sturm

/-!
# `LSQ` Bridge & Algebraic Steps 1–5 for `X₁₀` and `χ₁₀` (`Theta34Bridge`)

Assembles the pure-theta 3-dissections (`Dissect3M`), cubic norms (`Theta34Norms`), level-15
`η`-identities (`Level15Eta`), and factored `Γ₀(30)` Sturm certificates (`Theta34Sturm`) in `LSQ`
to prove `FA_X + FE_X = E₄` and `FA_chi + FE_chi = E₄`, establishing:
- `LN_p009_mt10_04` (Ramanujan's Lost Notebook p. 9, id (4)) over any commutative ring `R`.
- `LN_p009_mt10_03_corrected` (the corrected form of p. 9, id (3)) over any commutative ring `R`.
-/

@[expose] public section

open PowerSeries
open LostNotebook LostNotebook.Core.BilateralTheta LostNotebook.Core.HickersonG
open LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular
open LostNotebook.Wave3.Level5Dissections
open LostNotebook.MockTheta.SixthOrder (lsExpand lsExpand_toLSQ lsExpand_qPow)

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: `LSQ` Bridge Helpers & Basic Nonzero Lemmas -/

lemma toLSQ_of_intCast (n : ℤ) : toLSQ (n : ℤ⟦X⟧) = (n : LSQ) := map_intCast toLSQ n

lemma toLSQ_X_pow (k : ℕ) : toLSQ ((X : ℤ⟦X⟧) ^ k) = qPow (k : ℤ) := by
  induction k with
  | zero => simp [qPow_zero]
  | succ k ih =>
    rw [pow_succ, map_mul, ih, toLSQ_X, qPow_mul_qPow]
    push_cast; rfl

lemma toLSQ_ne_zero_of_cc_one {f : ℤ⟦X⟧} (h : f.constantCoeff = 1) : toLSQ f ≠ 0 := by
  intro h0
  have hf : f = 0 := toLSQ_injective (by simpa using h0)
  rw [hf, map_zero] at h
  exact zero_ne_one h

lemma toLSQ_eq_of_sq_eq {A B : ℤ⟦X⟧} (hsq : toLSQ A ^ 2 = toLSQ B ^ 2)
    (hA : A.constantCoeff = 1) (hB : B.constantCoeff = 1) : toLSQ A = toLSQ B := by
  have hZ : A ^ 2 = B ^ 2 := toLSQ_injective (by simpa only [map_pow] using hsq)
  have hAB : A = B := eq_of_sq_eq_of_coeff_ne_neg hZ (n := 0) (by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, hA, hB]
    decide)
  exact congrArg toLSQ hAB

lemma lsq_eq_of_sq_eq_cc1 {A B : LSQ} {f g : ℤ⟦X⟧}
    (hsq : A ^ 2 = B ^ 2) (hmul : toLSQ g * A = toLSQ f)
    (hf : f.constantCoeff = 1) (hg : g.constantCoeff = 1)
    {f' g' : ℤ⟦X⟧} (hmul' : toLSQ g' * B = toLSQ f')
    (hf' : f'.constantCoeff = 1) (hg' : g'.constantCoeff = 1) : A = B := by
  have h1 : (A - B) * (A + B) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp h1 with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hZ : g' * f + g * f' = 0 := toLSQ_injective (by
      simp only [map_add, map_mul, map_zero, ← hmul, ← hmul']
      linear_combination (toLSQ g * toLSQ g') * hadd)
    have hc := congrArg PowerSeries.constantCoeff hZ
    simp only [map_add, map_mul, map_zero, hf, hg, hf', hg'] at hc
    norm_num at hc

lemma expand_expand_ls (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (f : ℤ⟦X⟧) :
    (f.expand a ha).expand b hb = f.expand (a * b) (mul_ne_zero ha hb) := by
  ext n
  by_cases h : a * b ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul, show a * b * m = b * (a * m) by ring,
      PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h]
    by_cases hb' : b ∣ n
    · obtain ⟨k, rfl⟩ := hb'
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_of_not_dvd]
      intro ha'; obtain ⟨m, rfl⟩ := ha'; exact h ⟨m, by ring⟩
    · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hb']

lemma toLSQ_E30_eq (a1 a2 a3 a5 a6 a10 a15 a30 : ℤ) :
    toLSQ (E30 a1 a2 a3 a5 a6 a10 a15 a30) =
      toLSQ (eulerProdPow ℤ 1) ^ a1 * toLSQ (eulerProdPow ℤ 2) ^ a2 *
      toLSQ (eulerProdPow ℤ 3) ^ a3 * toLSQ (eulerProdPow ℤ 5) ^ a5 *
      toLSQ (eulerProdPow ℤ 6) ^ a6 * toLSQ (eulerProdPow ℤ 10) ^ a10 *
      toLSQ (eulerProdPow ℤ 15) ^ a15 * toLSQ (eulerProdPow ℤ 30) ^ a30 := by
  have hsplit : ∀ z : ℤ, z + ((-z).toNat : ℤ) = (z.toNat : ℤ) := fun z ↦ by omega
  have hnn : ∀ (n1 n2 n3 n5 n6 n10 n15 n30 : ℕ),
      toLSQ (E30 n1 n2 n3 n5 n6 n10 n15 n30) =
        toLSQ (eulerProdPow ℤ 1) ^ (n1 : ℤ) * toLSQ (eulerProdPow ℤ 2) ^ (n2 : ℤ) *
        toLSQ (eulerProdPow ℤ 3) ^ (n3 : ℤ) * toLSQ (eulerProdPow ℤ 5) ^ (n5 : ℤ) *
        toLSQ (eulerProdPow ℤ 6) ^ (n6 : ℤ) * toLSQ (eulerProdPow ℤ 10) ^ (n10 : ℤ) *
        toLSQ (eulerProdPow ℤ 15) ^ (n15 : ℤ) * toLSQ (eulerProdPow ℤ 30) ^ (n30 : ℤ) := by
    intro n1 n2 n3 n5 n6 n10 n15 n30
    rw [E30_eq_eulerProdPow_nonneg]
    simp only [map_mul, map_pow, zpow_natCast]
  have hmul : E30 a1 a2 a3 a5 a6 a10 a15 a30 *
      E30 ((-a1).toNat : ℤ) ((-a2).toNat : ℤ) ((-a3).toNat : ℤ) ((-a5).toNat : ℤ)
          ((-a6).toNat : ℤ) ((-a10).toNat : ℤ) ((-a15).toNat : ℤ) ((-a30).toNat : ℤ) =
      E30 (a1.toNat : ℤ) (a2.toNat : ℤ) (a3.toNat : ℤ) (a5.toNat : ℤ)
          (a6.toNat : ℤ) (a10.toNat : ℤ) (a15.toNat : ℤ) (a30.toNat : ℤ) := by
    rw [E30_mul, hsplit a1, hsplit a2, hsplit a3, hsplit a5, hsplit a6, hsplit a10, hsplit a15, hsplit a30]
  have hm := congrArg toLSQ hmul
  rw [map_mul, hnn, hnn] at hm
  have hne : ∀ d : ℕ, 0 < d → toLSQ (eulerProdPow ℤ d) ≠ 0 := fun d hd ↦ toLSQ_eulerProdPow_ne_zero d hd
  have hpow : ∀ (d : ℕ) (hd : 0 < d) (z : ℤ),
      toLSQ (eulerProdPow ℤ d) ^ z * toLSQ (eulerProdPow ℤ d) ^ ((-z).toNat : ℤ) =
        toLSQ (eulerProdPow ℤ d) ^ (z.toNat : ℤ) := fun d hd z ↦ by
    rw [← zpow_add₀ (hne d hd), hsplit z]
  have hden_ne : toLSQ (eulerProdPow ℤ 1) ^ ((-a1).toNat : ℤ) * toLSQ (eulerProdPow ℤ 2) ^ ((-a2).toNat : ℤ) *
      toLSQ (eulerProdPow ℤ 3) ^ ((-a3).toNat : ℤ) * toLSQ (eulerProdPow ℤ 5) ^ ((-a5).toNat : ℤ) *
      toLSQ (eulerProdPow ℤ 6) ^ ((-a6).toNat : ℤ) * toLSQ (eulerProdPow ℤ 10) ^ ((-a10).toNat : ℤ) *
      toLSQ (eulerProdPow ℤ 15) ^ ((-a15).toNat : ℤ) * toLSQ (eulerProdPow ℤ 30) ^ ((-a30).toNat : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (zpow_ne_zero _ (hne 1 (by omega))) (zpow_ne_zero _ (hne 2 (by omega))))
      (zpow_ne_zero _ (hne 3 (by omega)))) (zpow_ne_zero _ (hne 5 (by omega))))
      (zpow_ne_zero _ (hne 6 (by omega)))) (zpow_ne_zero _ (hne 10 (by omega))))
      (zpow_ne_zero _ (hne 15 (by omega)))) (zpow_ne_zero _ (hne 30 (by omega)))
  apply mul_right_cancel₀ hden_ne
  rw [hm]
  rw [← hpow 1 (by omega) a1, ← hpow 2 (by omega) a2, ← hpow 3 (by omega) a3, ← hpow 5 (by omega) a5,
    ← hpow 6 (by omega) a6, ← hpow 10 (by omega) a10, ← hpow 15 (by omega) a15, ← hpow 30 (by omega) a30]
  ring

lemma toLSQ_evalPoly8_cons (t : Term8) (ts : Poly8) :
    toLSQ (evalPoly8 (t :: ts)) =
      (t.coeff : LSQ) * (qPow (t.shift : ℤ) *
        toLSQ (E30 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30)) +
      toLSQ (evalPoly8 ts) := by
  simp only [evalPoly8, evalTerm8, List.map_cons, List.sum_cons, map_add, map_mul,
    toLSQ_of_intCast, toLSQ_X_pow]

lemma toLSQ_evalPoly8_nil : toLSQ (evalPoly8 []) = 0 := by simp [evalPoly8]

lemma qPow1_sq : qPow 1 ^ 2 = qPow 2 := by rw [sq, qPow_mul_qPow]; norm_num
lemma qPow1_pow4 : qPow 1 ^ 4 = qPow 4 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, qPow1_sq, qPow_mul_qPow]; norm_num
lemma qPow_nat0 : qPow ((0 : ℕ) : ℤ) = 1 := by simp [qPow_zero]

private lemma quad_ratio_alg {α : Type*} [Field α] {q x u v0 u1 v2 J1 J315 Q : α}
    (hu : u ≠ 0) (hv2 : v2 ≠ 0) (hJ : J315 ≠ 0)
    (h1 : u * v0 - q * u1 * v2 = J1)
    (h2 : (u * v0 + q * u1 * v2) * x = J1 * Q)
    (h3 : u * v2 = J315) :
    2 * q * x * (u1 / u) = J1 / J315 * (Q - x) ∧
    2 * x * (v0 / v2) = J1 / J315 * (Q + x) := by
  constructor
  · field_simp
    calc 2 * q * x * u1 * J315 = 2 * q * x * u1 * (u * v2) := by rw [← h3]
      _ = u * ((u * v0 + q * u1 * v2) * x - (u * v0 - q * u1 * v2) * x) := by ring
      _ = u * (J1 * Q - J1 * x) := by rw [h2, h1]
      _ = _ := by ring
  · field_simp
    calc 2 * x * v0 * J315 = 2 * x * v0 * (u * v2) := by rw [← h3]
      _ = v2 * ((u * v0 + q * u1 * v2) * x + (u * v0 - q * u1 * v2) * x) := by ring
      _ = v2 * (J1 * Q + J1 * x) := by rw [h2, h1]
      _ = _ := by ring

private lemma step5_FE_alg {α : Type*} [Field α]
    {q1 q3 q4 E E30s M4 MT1 M2 E4 NPA NQA x2 A B preE v2 T1X T1c F2X F2c : α}
    (hne : 432 * q4 * MT1 * M2 * x2 ^ 2 ≠ 0)
    (hq13 : q1 * q3 = q4)
    (hPE : preE * E30s * M4 = q3 * E)
    (hA' : -25 * E * x2 * (B - A) = 72 * MT1 * M2 * (150 * E4 * M4 - NPA) * x2 ^ 2)
    (hB' : -25 * E * x2 * (A - B * x2 ^ 2) = -24 * MT1 * M2 * NQA * x2 ^ 2)
    (hvX : 2 * q4 * (1 + v2) = E30s * (1 - x2))
    (hvc : 2 * q4 * ((1 + v2) / v2) = E30s * (1 + x2))
    (hprodX : (6 * MT1 * x2 * T1X) * (36 * M2 * x2 * F2X) = q1 * (A + B * x2))
    (hprodC : (6 * MT1 * x2 * T1c) * (36 * M2 * x2 * F2c) = q1 * (A - B * x2)) :
    450 * M4 * x2 * (-preE * (1 + v2) * T1X * F2X) = 450 * E4 * M4 * x2 - (3 * NPA * x2 + NQA) ∧
    450 * M4 * x2 * (preE * ((1 + v2) / v2) * T1c * F2c) = 450 * E4 * M4 * x2 - (3 * NPA * x2 - NQA) := by
  constructor
  · apply mul_left_cancel₀ hne
    have hLHS : 432 * q4 * MT1 * M2 * x2 ^ 2 * (450 * M4 * x2 * (-preE * (1 + v2) * T1X * F2X)) =
        -450 * q4 * E * x2 * (1 - x2) * (A + B * x2) := by
      calc 432 * q4 * MT1 * M2 * x2 ^ 2 * (450 * M4 * x2 * (-preE * (1 + v2) * T1X * F2X))
          = -450 * M4 * x2 * preE * (2 * q4 * (1 + v2)) *
              ((6 * MT1 * x2 * T1X) * (36 * M2 * x2 * F2X)) := by ring
        _ = -450 * (preE * E30s * M4) * q1 * x2 * (1 - x2) * (A + B * x2) := by
              rw [hvX, hprodX]; ring
        _ = -450 * (q1 * q3) * E * x2 * (1 - x2) * (A + B * x2) := by rw [hPE]; ring
        _ = _ := by rw [hq13]
    rw [hLHS]
    linear_combination 18 * q4 * x2 * hA' + 18 * q4 * hB'
  · apply mul_left_cancel₀ hne
    have hLHS : 432 * q4 * MT1 * M2 * x2 ^ 2 * (450 * M4 * x2 * (preE * ((1 + v2) / v2) * T1c * F2c)) =
        450 * q4 * E * x2 * (1 + x2) * (A - B * x2) := by
      calc 432 * q4 * MT1 * M2 * x2 ^ 2 * (450 * M4 * x2 * (preE * ((1 + v2) / v2) * T1c * F2c))
          = 450 * M4 * x2 * preE * (2 * q4 * ((1 + v2) / v2)) *
              ((6 * MT1 * x2 * T1c) * (36 * M2 * x2 * F2c)) := by ring
        _ = 450 * (preE * E30s * M4) * q1 * x2 * (1 + x2) * (A - B * x2) := by
              rw [hvc, hprodC]; ring
        _ = 450 * (q1 * q3) * E * x2 * (1 + x2) * (A - B * x2) := by rw [hPE]; ring
        _ = _ := by rw [hq13]
    rw [hLHS]
    linear_combination 18 * q4 * x2 * hA' - 18 * q4 * hB'

lemma lsq_nat_ne (n : ℕ) (hn : n ≠ 0) : (n : LSQ) ≠ 0 := by
  intro h
  have hZ : (n : ℤ⟦X⟧) = 0 := toLSQ_injective (by simpa [map_natCast] using h)
  have hc := congrArg PowerSeries.constantCoeff hZ
  simp only [map_natCast, map_zero, Nat.cast_eq_zero] at hc
  exact hn hc

lemma toLSQ_expand2_euler (d : ℕ) (hd : d ≠ 0) :
    lsExpand 2 (by decide) (toLSQ (eulerProdPow ℤ d)) = toLSQ (eulerProdPow ℤ (2 * d)) := by
  rw [lsExpand_toLSQ, expand_eulerProdPow ℤ hd (by decide), mul_comm]

lemma lsExpand2_E30_15 (a1 a3 a5 a15 : ℤ) :
    lsExpand 2 (by decide) (toLSQ (E30 a1 0 a3 a5 0 0 a15 0)) =
      toLSQ (E30 0 a1 0 0 a3 a5 0 a15) := by
  simp only [toLSQ_E30_eq, zpow_zero, one_mul, mul_one, map_mul, map_zpow₀,
    toLSQ_expand2_euler 1 (by decide), toLSQ_expand2_euler 3 (by decide),
    toLSQ_expand2_euler 5 (by decide), toLSQ_expand2_euler 15 (by decide)]

lemma cc_fTheta_neg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (fTheta (-(X : ℤ⟦X⟧) ^ a) (-(X ^ b))).constantCoeff = 1 := by
  unfold fTheta
  have h1 : (-(-(X : ℤ⟦X⟧) ^ a)).constantCoeff = 0 := by simp [zero_pow (Nat.ne_of_gt ha)]
  have h2 : (-(-(X : ℤ⟦X⟧) ^ b)).constantCoeff = 0 := by simp [zero_pow (Nat.ne_of_gt hb)]
  have h3 : ((-(X : ℤ⟦X⟧) ^ a) * -(X ^ b)).constantCoeff = 0 := by
    simp [zero_pow (Nat.ne_of_gt ha)]
  simp only [map_mul, constantCoeff_qPochhammerInf_eq_one h1,
    constantCoeff_qPochhammerInf_eq_one h2, constantCoeff_qPochhammerInf_eq_one h3, mul_one]

lemma cc_rogersCF : (rogersCF ℤ).constantCoeff = 1 := by
  have h := rogersCF_eq_rogersH_div_rogersG ℤ
  have hc := congrArg PowerSeries.constantCoeff h
  rw [map_mul, constantCoeff_rogersG, constantCoeff_rogersH, mul_one] at hc
  exact hc

lemma toLSQ_rogersCF_eq_ratio :
    toLSQ (rogersCF ℤ) * toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3))) =
      toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))) := by
  rw [← map_mul]; apply congrArg toLSQ
  rw [fTheta_neg_two_three ℤ, fTheta_neg_one_four ℤ]
  calc rogersCF ℤ * (eulerProd ℤ * rogersG ℤ) = eulerProd ℤ * (rogersCF ℤ * rogersG ℤ) := by ring
    _ = eulerProd ℤ * rogersH ℤ := by rw [rogersCF_eq_rogersH_div_rogersG ℤ]

lemma toLSQ_rogersG_H_prod (d : ℕ) (hd : d ≠ 0) :
    toLSQ ((rogersG ℤ).expand d hd) * toLSQ ((rogersH ℤ).expand d hd) *
      toLSQ (eulerProdPow ℤ d) = toLSQ (eulerProdPow ℤ (5 * d)) := by
  rw [← map_mul, ← map_mul]; apply congrArg toLSQ
  have h := congrArg (PowerSeries.expand d hd) (rogersG_mul_rogersH_mul_eulerProd ℤ)
  simpa only [map_mul, ← eulerProdPow_eq_expand ℤ hd, expand_eulerProdPow ℤ (m := 5) (by decide) hd] using h

lemma fTheta_expand_eq (a b d : ℕ) (ha : 0 < a) (_hb : 0 < b) (hd : d ≠ 0) :
    (fTheta (-(X : ℤ⟦X⟧) ^ a) (-(X ^ b))).expand d hd =
      fTheta (-(X : ℤ⟦X⟧) ^ (a * d)) (-(X ^ (b * d))) := by
  have hcc : ((-(X : ℤ⟦X⟧) ^ a) * -(X ^ b)).constantCoeff = 0 := by
    simp [zero_pow (Nat.ne_of_gt ha)]
  rw [expand_fTheta hd hcc, map_neg, map_neg, map_pow, map_pow, PowerSeries.expand_X,
    ← pow_mul, ← pow_mul, mul_comm d a, mul_comm d b]

/-! ### Section 2: Level-15 & Level-30 Field Ratios and `Level15Eta` Lifts in `LSQ` -/

noncomputable def lJ (d : ℕ) : LSQ := toLSQ (eulerProdPow ℤ d)

lemma lJ_ne (d : ℕ) (hd : d ≠ 0) : lJ d ≠ 0 := toLSQ_eulerProdPow_ne_zero d (Nat.pos_of_ne_zero hd)

noncomputable def lc1 : LSQ := toLSQ (rogersCF ℤ)
noncomputable def lc2 : LSQ := toLSQ ((rogersCF ℤ).expand 2 (by decide))
noncomputable def lc3 : LSQ := toLSQ ((rogersCF ℤ).expand 3 (by decide))
noncomputable def lc6 : LSQ := toLSQ ((rogersCF ℤ).expand 6 (by decide))

lemma lc1_ne : lc1 ≠ 0 := toLSQ_ne_zero_of_cc_one cc_rogersCF
lemma lc2_ne : lc2 ≠ 0 := toLSQ_ne_zero_of_cc_one (by rw [PowerSeries.constantCoeff_expand, cc_rogersCF])
lemma lc3_ne : lc3 ≠ 0 := toLSQ_ne_zero_of_cc_one (by rw [PowerSeries.constantCoeff_expand, cc_rogersCF])
lemma lc6_ne : lc6 ≠ 0 := toLSQ_ne_zero_of_cc_one (by rw [PowerSeries.constantCoeff_expand, cc_rogersCF])

noncomputable def lv1 : LSQ := qPow 2 * lc1 * lc3 ^ 3
noncomputable def lv2 : LSQ := qPow 4 * lc2 * lc6 ^ 3
noncomputable def lxi1 : LSQ := (1 - lv1) / (1 + lv1)
noncomputable def lxi2 : LSQ := (1 - lv2) / (1 + lv2)
noncomputable def lt1 : LSQ := lc3 / lc1 ^ 3
noncomputable def lt2 : LSQ := lc6 / lc2 ^ 3
noncomputable def ls1 : LSQ := qPow 1 * lc1 ^ 2 * lc3
noncomputable def ls2 : LSQ := qPow 2 * lc2 ^ 2 * lc6
noncomputable def lk1 : LSQ := qPow 1 * lc1 * lc2 ^ 2
noncomputable def lW : LSQ := lk1⁻¹ + lk1

noncomputable def lu0 : LSQ := toLSQ u0_15
noncomputable def lu1 : LSQ := toLSQ u1_15
noncomputable def lv0 : LSQ := toLSQ v0_15
noncomputable def lv2t : LSQ := toLSQ v2_15
noncomputable def lu0_2 : LSQ := toLSQ (u0_15.expand 2 (by decide))
noncomputable def lu1_2 : LSQ := toLSQ (u1_15.expand 2 (by decide))
noncomputable def lv0_2 : LSQ := toLSQ (v0_15.expand 2 (by decide))
noncomputable def lv2t_2 : LSQ := toLSQ (v2_15.expand 2 (by decide))

noncomputable def la1 : LSQ := lu1 / lu0
noncomputable def lb1 : LSQ := lv0 / lv2t
noncomputable def lal : LSQ := lu1_2 / lu0_2
noncomputable def lqb : LSQ := lv0_2 / lv2t_2

lemma lu0_ne : lu0 ≠ 0 := toLSQ_ne_zero_of_cc_one (cc_fTheta_neg (a := 6) (b := 9) (by decide) (by decide))
lemma lv2t_ne : lv2t ≠ 0 := toLSQ_ne_zero_of_cc_one (cc_fTheta_neg (a := 3) (b := 12) (by decide) (by decide))
lemma lu0_2_ne : lu0_2 ≠ 0 :=
  toLSQ_ne_zero_of_cc_one (by rw [PowerSeries.constantCoeff_expand]; exact cc_fTheta_neg (a := 6) (b := 9) (by decide) (by decide))
lemma lv2t_2_ne : lv2t_2 ≠ 0 :=
  toLSQ_ne_zero_of_cc_one (by rw [PowerSeries.constantCoeff_expand]; exact cc_fTheta_neg (a := 3) (b := 12) (by decide) (by decide))

lemma one_add_lv1_ne : (1 : LSQ) + lv1 ≠ 0 := by
  have hcc : (1 + (X : ℤ⟦X⟧) ^ 2 * rogersCF ℤ * ((rogersCF ℤ).expand 3 (by decide)) ^ 3).constantCoeff = 1 := by
    simp
  have h := toLSQ_ne_zero_of_cc_one hcc
  simpa only [map_add, map_one, map_mul, map_pow, toLSQ_X, qPow1_sq, lv1, lc1, lc3] using h

lemma one_add_lv2_ne : (1 : LSQ) + lv2 ≠ 0 := by
  have hcc : (1 + (X : ℤ⟦X⟧) ^ 4 * (rogersCF ℤ).expand 2 (by decide) *
      ((rogersCF ℤ).expand 6 (by decide)) ^ 3).constantCoeff = 1 := by simp
  have h := toLSQ_ne_zero_of_cc_one hcc
  simpa only [map_add, map_one, map_mul, map_pow, toLSQ_X, qPow1_pow4, lv2, lc2, lc6] using h

lemma lxi1_ne : lxi1 ≠ 0 := by
  have hcc : (1 - (X : ℤ⟦X⟧) ^ 2 * rogersCF ℤ * ((rogersCF ℤ).expand 3 (by decide)) ^ 3).constantCoeff = 1 := by
    simp
  have h := toLSQ_ne_zero_of_cc_one hcc
  have hnum : (1 : LSQ) - lv1 ≠ 0 := by
    simpa only [map_sub, map_one, map_mul, map_pow, toLSQ_X, qPow1_sq, lv1, lc1, lc3] using h
  exact div_ne_zero hnum one_add_lv1_ne

lemma lxi2_ne : lxi2 ≠ 0 := by
  have hcc : (1 - (X : ℤ⟦X⟧) ^ 4 * (rogersCF ℤ).expand 2 (by decide) *
      ((rogersCF ℤ).expand 6 (by decide)) ^ 3).constantCoeff = 1 := by simp
  have h := toLSQ_ne_zero_of_cc_one hcc
  have hnum : (1 : LSQ) - lv2 ≠ 0 := by
    simpa only [map_sub, map_one, map_mul, map_pow, toLSQ_X, qPow1_pow4, lv2, lc2, lc6] using h
  exact div_ne_zero hnum one_add_lv2_ne

lemma one_add_lk1_ne : (1 : LSQ) + lk1 ≠ 0 := by
  have hcc : (1 + (X : ℤ⟦X⟧) * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2).constantCoeff = 1 := by
    simp
  have h := toLSQ_ne_zero_of_cc_one hcc
  simpa only [map_add, map_one, map_mul, map_pow, toLSQ_X, lk1, lc1, lc2] using h

lemma one_sub_lk1_ne : (1 : LSQ) - lk1 ≠ 0 := by
  have hcc : (1 - (X : ℤ⟦X⟧) * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2).constantCoeff = 1 := by
    simp
  have h := toLSQ_ne_zero_of_cc_one hcc
  simpa only [map_sub, map_one, map_mul, map_pow, toLSQ_X, lk1, lc1, lc2] using h

lemma lsq_expand2_v1 : lsExpand 2 (by decide) lv1 = lv2 := by
  have h6 : ((rogersCF ℤ).expand 3 (by decide)).expand 2 (by decide) = (rogersCF ℤ).expand 6 (by decide) :=
    expand_expand_ls 3 2 (by decide) (by decide) (rogersCF ℤ)
  simp only [lv1, lv2, lc1, lc2, lc3, lc6, map_mul, map_pow, lsExpand_qPow, lsExpand_toLSQ, h6]
  norm_num

lemma lsq_expand2_xi1 : lsExpand 2 (by decide) lxi1 = lxi2 := by
  simp only [lxi1, lxi2, map_div₀, map_sub, map_add, map_one, lsq_expand2_v1]

lemma lsq_expand2_t1 : lsExpand 2 (by decide) lt1 = lt2 := by
  have h6 : ((rogersCF ℤ).expand 3 (by decide)).expand 2 (by decide) = (rogersCF ℤ).expand 6 (by decide) :=
    expand_expand_ls 3 2 (by decide) (by decide) (rogersCF ℤ)
  simp only [lt1, lt2, lc1, lc2, lc3, lc6, map_div₀, map_pow, lsExpand_toLSQ, h6]

lemma lsq_expand2_s1 : lsExpand 2 (by decide) ls1 = ls2 := by
  have h6 : ((rogersCF ℤ).expand 3 (by decide)).expand 2 (by decide) = (rogersCF ℤ).expand 6 (by decide) :=
    expand_expand_ls 3 2 (by decide) (by decide) (rogersCF ℤ)
  simp only [ls1, ls2, lc1, lc2, lc3, lc6, map_mul, map_pow, lsExpand_qPow, lsExpand_toLSQ, h6]
  norm_num

/-- `5 q ξ₁ = evalPoly8 p8_xi1_s` in `LSQ`. -/
lemma lxi1_eq_p8 : 5 * qPow 1 * lxi1 = toLSQ (evalPoly8 p8_xi1_s) := by
  have h := congrArg toLSQ xi1_eta_cleared
  simp only [map_mul, map_sub, map_add, map_one, map_pow, toLSQ_X, qPow1_sq,
    show toLSQ (5 : ℤ⟦X⟧) = 5 from map_ofNat toLSQ 5] at h
  change 5 * qPow 1 * lJ 1 * lJ 3 * lJ 5 ^ 2 * lJ 15 ^ 2 * (1 - lv1) =
    (1 + lv1) * (lJ 3 ^ 5 * lJ 5 - lJ 1 ^ 5 * lJ 15) at h
  have hp : toLSQ (evalPoly8 p8_xi1_s) =
      (lJ 3 ^ 5 * lJ 5 - lJ 1 ^ 5 * lJ 15) / (lJ 1 * lJ 3 * lJ 5 ^ 2 * lJ 15 ^ 2) := by
    simp only [p8_xi1_s, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      qPow_nat0, one_mul, Int.cast_one, Int.cast_neg, zpow_neg, zpow_ofNat, lJ]
    have h1 := lJ_ne 1 (by decide); have h3 := lJ_ne 3 (by decide)
    have h5 := lJ_ne 5 (by decide); have h15 := lJ_ne 15 (by decide)
    dsimp only [lJ] at h1 h3 h5 h15
    field_simp; ring
  rw [hp, lxi1]
  have h1 := lJ_ne 1 (by decide); have h3 := lJ_ne 3 (by decide)
  have h5 := lJ_ne 5 (by decide); have h15 := lJ_ne 15 (by decide)
  have hv := one_add_lv1_ne
  field_simp
  linear_combination h

/-- `5 q² ξ₂ = evalPoly8 p8_xi2_s` in `LSQ`. -/
lemma lxi2_eq_p8 : 5 * qPow 2 * lxi2 = toLSQ (evalPoly8 p8_xi2_s) := by
  have h := congrArg (lsExpand 2 (by decide)) lxi1_eq_p8
  simp only [map_mul, map_ofNat, lsExpand_qPow, lsq_expand2_xi1] at h
  have hp : lsExpand 2 (by decide) (toLSQ (evalPoly8 p8_xi1_s)) = toLSQ (evalPoly8 p8_xi2_s) := by
    simp only [p8_xi1_s, p8_xi2_s, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
      map_add, map_mul, map_neg, map_one, qPow_nat0, one_mul, Int.cast_one, Int.cast_neg,
      lsExpand2_E30_15]
  simpa only [hp, Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num] using h

/-- `v₁ / (1 + v₁)² = evalPoly8 p8_invE15` and `ξ₁² = evalPoly8 p8_xi1_sq`. -/
lemma lv1_div_sq : lv1 / (1 + lv1) ^ 2 = toLSQ (evalPoly8 p8_invE15) := by
  have h := congrArg toLSQ (level15_eta_W ℤ)
  simp only [map_mul, map_add, map_one, map_pow, toLSQ_X, qPow1_sq, ← eulerProdPow_one] at h
  change lJ 5 ^ 5 * lJ 3 * (lc1 * lc3 ^ 3) = lJ 1 * lJ 15 ^ 5 * (1 + lv1) ^ 2 at h
  have hp : toLSQ (evalPoly8 p8_invE15) = qPow 2 * (lJ 1 * lJ 15 ^ 5) / (lJ 3 * lJ 5 ^ 5) := by
    simp only [p8_invE15, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      Int.cast_one, Nat.cast_ofNat, one_mul, zpow_neg, zpow_ofNat, lJ]
    have h3 := lJ_ne 3 (by decide); have h5 := lJ_ne 5 (by decide)
    dsimp only [lJ] at h3 h5
    field_simp
  rw [hp]
  have h3 := lJ_ne 3 (by decide); have h5 := lJ_ne 5 (by decide); have hv := one_add_lv1_ne
  field_simp
  conv_lhs => rw [lv1]
  linear_combination qPow 2 * h

lemma lv2_div_sq : lv2 / (1 + lv2) ^ 2 = toLSQ (evalPoly8 p8_invE30) := by
  have h := congrArg (lsExpand 2 (by decide)) lv1_div_sq
  simp only [map_div₀, map_pow, map_add, map_one, lsq_expand2_v1] at h
  have hp : lsExpand 2 (by decide) (toLSQ (evalPoly8 p8_invE15)) = toLSQ (evalPoly8 p8_invE30) := by
    simp only [p8_invE15, p8_invE30, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
      map_mul, lsExpand_qPow, Int.cast_one, one_mul, lsExpand2_E30_15]
    norm_num
  rwa [hp] at h

lemma lxi1_sq_eq : lxi1 ^ 2 = toLSQ (evalPoly8 p8_xi1_sq) := by
  have h : lxi1 ^ 2 = 1 - 4 * (lv1 / (1 + lv1) ^ 2) := by
    rw [lxi1]; have hv := one_add_lv1_ne; field_simp; ring
  rw [h, lv1_div_sq]
  simp only [p8_xi1_sq, p8_invE15, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
    toLSQ_E30_eq, qPow_nat0, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, zpow_zero, one_mul,
    mul_one]; ring

lemma lxi2_sq_eq : lxi2 ^ 2 = toLSQ (evalPoly8 p8_xi2_sq) := by
  have h : lxi2 ^ 2 = 1 - 4 * (lv2 / (1 + lv2) ^ 2) := by
    rw [lxi2]; have hv := one_add_lv2_ne; field_simp; ring
  rw [h, lv2_div_sq]
  simp only [p8_xi2_sq, p8_invE30, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
    toLSQ_E30_eq, qPow_nat0, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, zpow_zero, one_mul,
    mul_one]; ring

lemma E15_mul_invE15 :
    toLSQ (evalPoly8 p8_E15_s) * toLSQ (evalPoly8 p8_invE15) = qPow 2 := by
  simp only [p8_E15_s, p8_invE15, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
    toLSQ_E30_eq, qPow_nat0, Int.cast_one, Nat.cast_ofNat, one_mul, zpow_zero, mul_one]
  have h1 := lJ_ne 1 (by decide); have h3 := lJ_ne 3 (by decide)
  have h5 := lJ_ne 5 (by decide); have h15 := lJ_ne 15 (by decide)
  dsimp only [lJ] at h1 h3 h5 h15
  simp only [zpow_neg, zpow_ofNat]; field_simp

lemma E30_mul_invE30 :
    toLSQ (evalPoly8 p8_E30_s) * toLSQ (evalPoly8 p8_invE30) = qPow 4 := by
  simp only [p8_E30_s, p8_invE30, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
    toLSQ_E30_eq, qPow_nat0, Int.cast_one, Nat.cast_ofNat, one_mul, zpow_zero, mul_one]
  have h2 := lJ_ne 2 (by decide); have h6 := lJ_ne 6 (by decide)
  have h10 := lJ_ne 10 (by decide); have h30 := lJ_ne 30 (by decide)
  dsimp only [lJ] at h2 h6 h10 h30
  simp only [zpow_neg, zpow_ofNat]; field_simp

lemma two_q2_one_add_v1 :
    2 * qPow 2 * (1 + lv1) = toLSQ (evalPoly8 p8_E15_s) * (1 - lxi1) := by
  have h1 : 1 - lxi1 = 2 * lv1 / (1 + lv1) := by
    rw [lxi1]; have hv := one_add_lv1_ne; field_simp; ring
  have h2 : toLSQ (evalPoly8 p8_E15_s) * (lv1 / (1 + lv1) ^ 2) = qPow 2 := by
    rw [lv1_div_sq, E15_mul_invE15]
  rw [h1]
  have hv := one_add_lv1_ne
  calc 2 * qPow 2 * (1 + lv1) = 2 * (toLSQ (evalPoly8 p8_E15_s) * (lv1 / (1 + lv1) ^ 2)) * (1 + lv1) := by rw [h2]
    _ = toLSQ (evalPoly8 p8_E15_s) * (2 * lv1 / (1 + lv1)) := by field_simp

lemma two_q4_one_add_v2 :
    2 * qPow 4 * (1 + lv2) = toLSQ (evalPoly8 p8_E30_s) * (1 - lxi2) := by
  have h1 : 1 - lxi2 = 2 * lv2 / (1 + lv2) := by
    rw [lxi2]; have hv := one_add_lv2_ne; field_simp; ring
  have h2 : toLSQ (evalPoly8 p8_E30_s) * (lv2 / (1 + lv2) ^ 2) = qPow 4 := by
    rw [lv2_div_sq, E30_mul_invE30]
  rw [h1]
  have hv := one_add_lv2_ne
  calc 2 * qPow 4 * (1 + lv2) = 2 * (toLSQ (evalPoly8 p8_E30_s) * (lv2 / (1 + lv2) ^ 2)) * (1 + lv2) := by rw [h2]
    _ = toLSQ (evalPoly8 p8_E30_s) * (2 * lv2 / (1 + lv2)) := by field_simp

lemma two_q4_one_add_v2_div_v2 :
    2 * qPow 4 * ((1 + lv2) / lv2) = toLSQ (evalPoly8 p8_E30_s) * (1 + lxi2) := by
  have h1 : 1 + lxi2 = 2 / (1 + lv2) := by
    rw [lxi2]; have hv := one_add_lv2_ne; field_simp; ring
  have h2 : toLSQ (evalPoly8 p8_E30_s) * (lv2 / (1 + lv2) ^ 2) = qPow 4 := by
    rw [lv2_div_sq, E30_mul_invE30]
  have hv := one_add_lv2_ne
  have hv0 : lv2 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 4) lc2_ne) (pow_ne_zero 3 lc6_ne)
  rw [h1]
  calc 2 * qPow 4 * ((1 + lv2) / lv2)
      = 2 * (toLSQ (evalPoly8 p8_E30_s) * (lv2 / (1 + lv2) ^ 2)) * ((1 + lv2) / lv2) := by rw [h2]
    _ = toLSQ (evalPoly8 p8_E30_s) * (2 / (1 + lv2)) := by field_simp

/-- `q * (1/s₁ - s₁) = evalPoly8 p8_S15_s` and its `q²`-expansion `q² * (1/s₂ - s₂) = evalPoly8 p8_S30_s`. -/
lemma q_S15_eq : qPow 1 * (ls1⁻¹ - ls1) = toLSQ (evalPoly8 p8_S15_s) := by
  have h := congrArg toLSQ S15_eta_cleared
  simp only [map_mul, map_sub, map_one, map_pow, toLSQ_X, qPow1_sq,
    show toLSQ (9 : ℤ⟦X⟧) = 9 from map_ofNat toLSQ 9] at h
  change lJ 1 ^ 3 * lJ 5 ^ 2 * lJ 15 ^ 3 * (1 - qPow 2 * lc1 ^ 4 * lc3 ^ 2) =
    lc1 ^ 2 * lc3 * (lJ 3 ^ 3 * lJ 5 ^ 5 - 9 * qPow 2 * lJ 1 * lJ 3 ^ 2 * lJ 15 ^ 5 -
      qPow 1 * lJ 1 ^ 3 * lJ 5 ^ 2 * lJ 15 ^ 3) at h
  have hp : toLSQ (evalPoly8 p8_S15_s) =
      (lJ 3 ^ 3 * lJ 5 ^ 5 - 9 * qPow 2 * lJ 1 * lJ 3 ^ 2 * lJ 15 ^ 5 -
        qPow 1 * lJ 1 ^ 3 * lJ 5 ^ 2 * lJ 15 ^ 3) / (lJ 1 ^ 3 * lJ 5 ^ 2 * lJ 15 ^ 3) := by
    simp only [p8_S15_s, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      qPow_nat0, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_one, Nat.cast_ofNat,
      zpow_neg, zpow_ofNat, one_mul, lJ]
    have h1 := lJ_ne 1 (by decide); have h3 := lJ_ne 3 (by decide)
    have h5 := lJ_ne 5 (by decide); have h15 := lJ_ne 15 (by decide)
    dsimp only [lJ] at h1 h3 h5 h15
    field_simp; ring
  rw [hp, ls1]
  have h1 := lJ_ne 1 (by decide); have h5 := lJ_ne 5 (by decide); have h15 := lJ_ne 15 (by decide)
  have hq1 := qPow_ne_zero 1
  have hc1 := lc1_ne; have hc3 := lc3_ne
  field_simp; rw [qPow1_sq]
  linear_combination h

lemma q2_S30_eq : qPow 2 * (ls2⁻¹ - ls2) = toLSQ (evalPoly8 p8_S30_s) := by
  have h := congrArg (lsExpand 2 (by decide)) q_S15_eq
  simp only [map_mul, map_sub, map_inv₀, lsExpand_qPow, lsq_expand2_s1] at h
  have hp : lsExpand 2 (by decide) (toLSQ (evalPoly8 p8_S15_s)) = toLSQ (evalPoly8 p8_S30_s) := by
    simp only [p8_S15_s, p8_S30_s, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
      map_add, map_mul, map_neg, map_one, map_ofNat, lsExpand_qPow, qPow_nat0,
      Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul, lsExpand2_E30_15]
    norm_num
  simpa only [hp, Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num] using h

/-- `q * W = evalPoly8 p8_W_s` in `LSQ`. -/
lemma q_W_eq : qPow 1 * lW = toLSQ (evalPoly8 p8_W_s) := by
  have h := congrArg toLSQ W_eta_cleared
  simp only [map_mul, map_add, map_one, map_pow, toLSQ_X, qPow1_sq,
    show toLSQ (2 : ℤ⟦X⟧) = 2 from map_ofNat toLSQ 2] at h
  change lJ 1 * lJ 3 * lJ 6 * lJ 10 ^ 4 * lJ 15 * lJ 30 * (1 + qPow 2 * lc1 ^ 2 * lc2 ^ 4) =
    lc1 * lc2 ^ 2 * (lJ 2 * lJ 3 ^ 3 * lJ 5 * lJ 10 * lJ 15 ^ 3 +
      2 * qPow 2 * lJ 1 * lJ 5 ^ 2 * lJ 6 ^ 3 * lJ 30 ^ 3) at h
  have hp : toLSQ (evalPoly8 p8_W_s) =
      (lJ 2 * lJ 3 ^ 3 * lJ 5 * lJ 10 * lJ 15 ^ 3 +
        2 * qPow 2 * lJ 1 * lJ 5 ^ 2 * lJ 6 ^ 3 * lJ 30 ^ 3) /
      (lJ 1 * lJ 3 * lJ 6 * lJ 10 ^ 4 * lJ 15 * lJ 30) := by
    simp only [p8_W_s, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      qPow_nat0, Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat, zpow_neg, zpow_ofNat,
      one_mul, lJ]
    have h1 := lJ_ne 1 (by decide); have h3 := lJ_ne 3 (by decide)
    have h6 := lJ_ne 6 (by decide); have h10 := lJ_ne 10 (by decide)
    have h15 := lJ_ne 15 (by decide); have h30 := lJ_ne 30 (by decide)
    dsimp only [lJ] at h1 h3 h6 h10 h15 h30
    field_simp
  rw [hp, lW, lk1]
  have h1 := lJ_ne 1 (by decide); have h3 := lJ_ne 3 (by decide); have h6 := lJ_ne 6 (by decide)
  have h10 := lJ_ne 10 (by decide); have h15 := lJ_ne 15 (by decide); have h30 := lJ_ne 30 (by decide)
  have hq1 := qPow_ne_zero 1
  have hc1 := lc1_ne; have hc2 := lc2_ne
  field_simp; rw [qPow1_sq]
  linear_combination h

/-- Rogers-Ramanujan duplication identity from `rr_param_k_master_int`: `c₁² / c₂ = (1 - k₁) / (1 + k₁)`. -/
lemma lc1_sq_div_lc2 : lc1 ^ 2 / lc2 = (1 - lk1) / (1 + lk1) := by
  have hm := congrArg toLSQ rr_param_k_master_int.2.2.2.1
  simp only [map_mul, map_sub, map_add, map_one, map_pow, toLSQ_X] at hm
  change lc2 * (1 - lk1) = lc1 ^ 2 * (1 + lk1) at hm
  have hc2 := lc2_ne; have hk := one_add_lk1_ne
  field_simp; linear_combination hm.symm

/-- `u₀ v₂ = J₃ J₁₅`, `u₁ v₀ = J₅² ξ₁`, `u₀ v₀ - q u₁ v₂ = J₁²`, `(u₀ v₀ + q u₁ v₂) ξ₁ = J₁² Qs₁`. -/
lemma lu0_mul_lv2t : lu0 * lv2t = lJ 3 * lJ 15 := by
  have h1 := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg_two_three ℤ)
  have h2 := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg_one_four ℤ)
  rw [fTheta_expand_eq 2 3 3 (by decide) (by decide) (by decide)] at h1
  rw [show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp, fTheta_expand_eq 1 4 3 (by decide) (by decide) (by decide)] at h2
  have hu : lu0 = lJ 3 * toLSQ ((rogersG ℤ).expand 3 (by decide)) := by
    have h1' : u0_15 = eulerProdPow ℤ 3 * (rogersG ℤ).expand 3 (by decide) := by
      simp only [map_mul, ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] at h1
      exact h1
    have := congrArg toLSQ h1'
    rw [map_mul] at this
    exact this
  have hv : lv2t = lJ 3 * toLSQ ((rogersH ℤ).expand 3 (by decide)) := by
    have h2' : v2_15 = eulerProdPow ℤ 3 * (rogersH ℤ).expand 3 (by decide) := by
      simp only [map_mul, ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] at h2
      exact h2
    have := congrArg toLSQ h2'
    rw [map_mul] at this
    exact this
  have hgh := toLSQ_rogersG_H_prod 3 (by decide)
  rw [hu, hv]; dsimp only [lJ]
  linear_combination toLSQ (eulerProdPow ℤ 3) * hgh

lemma lu0_2_mul_lv2t_2 : lu0_2 * lv2t_2 = lJ 6 * lJ 30 := by
  have h := congrArg (lsExpand 2 (by decide)) lu0_mul_lv2t
  simp only [map_mul, lu0, lv2t, lsExpand_toLSQ, lJ,
    toLSQ_expand2_euler 3 (by decide), toLSQ_expand2_euler 15 (by decide)] at h
  exact h

lemma lu1_mul_lv0 : lu1 * lv0 = lJ 5 ^ 2 * lxi1 := by
  have h := congrArg toLSQ u1_mul_v0_eq
  simp only [map_mul, map_sub, map_add, map_one, map_pow, toLSQ_X, qPow1_sq] at h
  have hu1_e : toLSQ (fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 11))) + qPow 1 * toLSQ (fTheta (-X) (-(X ^ 14))) = lu1 := by
    simp [lu1, u1_15, toLSQ_X]
  have hv0_e : toLSQ (fTheta (-(X ^ 7) : ℤ⟦X⟧) (-(X ^ 8))) - qPow 1 * toLSQ (fTheta (-(X ^ 2)) (-(X ^ 13))) = lv0 := by
    simp [lv0, v0_15, toLSQ_X]
  rw [hu1_e, hv0_e] at h
  change lu1 * lv0 * (1 + lv1) = lJ 5 ^ 2 * (1 - lv1) at h
  rw [lxi1]; have hv := one_add_lv1_ne; field_simp; exact h

lemma lu1_2_mul_lv0_2 : lu1_2 * lv0_2 = lJ 10 ^ 2 * lxi2 := by
  have h := congrArg (lsExpand 2 (by decide)) lu1_mul_lv0
  simp only [map_mul, map_pow, lu1, lv0, lsExpand_toLSQ, lsq_expand2_xi1, lJ,
    toLSQ_expand2_euler 5 (by decide)] at h
  exact h

lemma lu0_lv0_sub_q_lu1_lv2t : lu0 * lv0 - qPow 1 * lu1 * lv2t = lJ 1 ^ 2 := by
  have h := congrArg toLSQ u0v0_sub_qu1v2_eq
  simpa only [map_sub, map_mul, map_add, map_pow, toLSQ_X, lu0, lu1, lv0, lv2t,
    u0_15, u1_15, v0_15, v2_15, lJ] using h

lemma lu0_2_lv0_2_sub_q2_lu1_2_lv2t_2 : lu0_2 * lv0_2 - qPow 2 * lu1_2 * lv2t_2 = lJ 2 ^ 2 := by
  have h := congrArg (lsExpand 2 (by decide)) lu0_lv0_sub_q_lu1_lv2t
  simp only [map_sub, map_mul, map_pow, lsExpand_qPow, lu0, lu1, lv0, lv2t,
    lsExpand_toLSQ, lJ, toLSQ_expand2_euler 1 (by decide),
    Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num, show 2 * 1 = 2 by rfl] at h
  exact h

lemma lR0_mul_lxi1 : (lu0 * lv0 + qPow 1 * lu1 * lv2t) * lxi1 = lJ 1 ^ 2 * toLSQ (evalPoly8 p8_Qs1) := by
  have h := congrArg toLSQ R0_mul_xi1_cleared
  simp only [map_mul, map_add, map_sub, map_one, map_pow, toLSQ_X, qPow1_sq,
    show toLSQ (2 : ℤ⟦X⟧) = 2 from map_ofNat toLSQ 2] at h
  have hu1_e : toLSQ (fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 11))) + qPow 1 * toLSQ (fTheta (-X) (-(X ^ 14))) = lu1 := by simp [lu1, u1_15, toLSQ_X]
  have hv0_e : toLSQ (fTheta (-(X ^ 7) : ℤ⟦X⟧) (-(X ^ 8))) - qPow 1 * toLSQ (fTheta (-(X ^ 2)) (-(X ^ 13))) = lv0 := by simp [lv0, v0_15, toLSQ_X]
  rw [hu1_e, hv0_e] at h
  change (lu0 * lv0 + qPow 1 * lu1 * lv2t) * (1 - lv1) * lJ 5 ^ 2 =
    (1 + lv1) * (lJ 1 ^ 2 * lJ 5 ^ 2 + 2 * qPow 1 * lJ 3 ^ 2 * lJ 15 ^ 2) at h
  have hp : toLSQ (evalPoly8 p8_Qs1) = 1 + 2 * qPow 1 * (lJ 3 ^ 2 * lJ 15 ^ 2) / (lJ 1 ^ 2 * lJ 5 ^ 2) := by
    simp only [p8_Qs1, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      qPow_nat0, Int.cast_one, Int.cast_ofNat, Nat.cast_one, zpow_neg, zpow_ofNat,
      one_mul, lJ]
    have h1 := lJ_ne 1 (by decide); have h5 := lJ_ne 5 (by decide); dsimp only [lJ] at h1 h5
    field_simp
  rw [hp, lxi1]
  have h1 := lJ_ne 1 (by decide); have h5 := lJ_ne 5 (by decide); have hv := one_add_lv1_ne
  field_simp; linear_combination h

lemma lR0_2_mul_lxi2 : (lu0_2 * lv0_2 + qPow 2 * lu1_2 * lv2t_2) * lxi2 = lJ 2 ^ 2 * toLSQ (evalPoly8 p8_Qs2) := by
  have h := congrArg (lsExpand 2 (by decide)) lR0_mul_lxi1
  have hp : lsExpand 2 (by decide) (toLSQ (evalPoly8 p8_Qs1)) = toLSQ (evalPoly8 p8_Qs2) := by
    simp only [p8_Qs1, p8_Qs2, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
      map_add, map_mul, map_ofNat, lsExpand_qPow, qPow_nat0,
      Int.cast_one, Int.cast_ofNat, one_mul, lsExpand2_E30_15]
    norm_num
  simp only [map_mul, map_add, map_pow, lsExpand_qPow, hp, lu0, lu1, lv0, lv2t,
    lsExpand_toLSQ, lsq_expand2_xi1, lJ, toLSQ_expand2_euler 1 (by decide),
    Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num, show 2 * 1 = 2 by rfl] at h
  exact h

/-! ### Section 3: Algebraic Steps 1–5 (`N_xi`, `T1`, `2tv1`, `P_t`/`Q_t`, `F2`, `FE`) -/

noncomputable def lP (p : Poly8) : LSQ := toLSQ (evalPoly8 p)

lemma lM2_ne : lP p8_M2 ≠ 0 := by
  simp only [lP, p8_M2, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
    qPow_nat0, Int.cast_one, one_mul, zpow_zero, mul_one]
  change lJ 5 ^ (3:ℤ) * lJ 10 ^ (3:ℤ) * lJ 15 ^ (-1:ℤ) * lJ 30 ^ (-1:ℤ) ≠ 0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (lJ_ne 5 (by decide)))
    (zpow_ne_zero _ (lJ_ne 10 (by decide)))) (zpow_ne_zero _ (lJ_ne 15 (by decide))))
    (zpow_ne_zero _ (lJ_ne 30 (by decide)))

lemma lMT1_ne : lP p8_MT1 ≠ 0 := by
  simp only [lP, p8_MT1, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
    Int.cast_one, one_mul, zpow_zero, mul_one]
  change qPow 1 * (lJ 2 ^ (-1:ℤ) * lJ 5 ^ (-1:ℤ) * lJ 6 ^ (1:ℤ) * lJ 10 ^ (4:ℤ) * lJ 15 ^ (3:ℤ) * lJ 30 ^ (-2:ℤ)) ≠ 0
  exact mul_ne_zero (qPow_ne_zero 1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (zpow_ne_zero _ (lJ_ne 2 (by decide))) (zpow_ne_zero _ (lJ_ne 5 (by decide))))
    (zpow_ne_zero _ (lJ_ne 6 (by decide)))) (zpow_ne_zero _ (lJ_ne 10 (by decide))))
    (zpow_ne_zero _ (lJ_ne 15 (by decide)))) (zpow_ne_zero _ (lJ_ne 30 (by decide))))

lemma lM4_15_ne : lP p8_M4_15 ≠ 0 := by
  simp only [lP, p8_M4_15, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
    qPow_nat0, Int.cast_one, one_mul, zpow_zero, mul_one]
  change lJ 1 ^ (1:ℤ) * lJ 3 ^ (3:ℤ) * lJ 5 ^ (7:ℤ) * lJ 15 ^ (-3:ℤ) ≠ 0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (lJ_ne 1 (by decide)))
    (zpow_ne_zero _ (lJ_ne 3 (by decide)))) (zpow_ne_zero _ (lJ_ne 5 (by decide))))
    (zpow_ne_zero _ (lJ_ne 15 (by decide)))

lemma lM4_ne : lP p8_M4 ≠ 0 := by
  simp only [lP, p8_M4, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
    Int.cast_one, one_mul]
  change qPow 3 * (lJ 1 ^ (-2:ℤ) * lJ 2 ^ (1:ℤ) * lJ 3 ^ (2:ℤ) * lJ 5 ^ (4:ℤ) * lJ 6 ^ (1:ℤ) * lJ 10 ^ (2:ℤ) * lJ 15 ^ (-1:ℤ) * lJ 30 ^ (1:ℤ)) ≠ 0
  exact mul_ne_zero (qPow_ne_zero 3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (lJ_ne 1 (by decide)))
      (zpow_ne_zero _ (lJ_ne 2 (by decide)))) (zpow_ne_zero _ (lJ_ne 3 (by decide))))
      (zpow_ne_zero _ (lJ_ne 5 (by decide)))) (zpow_ne_zero _ (lJ_ne 6 (by decide))))
      (zpow_ne_zero _ (lJ_ne 10 (by decide)))) (zpow_ne_zero _ (lJ_ne 15 (by decide))))
      (zpow_ne_zero _ (lJ_ne 30 (by decide))))

/-- Step 1: `3 * M2 * ξ₁ * ξ₂ = N_xi`. -/
lemma step1_Nxi : 3 * lP p8_M2 * (lxi1 * lxi2) = lP p8_Nxi := by
  have h := congrArg toLSQ sturm_Nxi
  simp only [map_mul, map_pow, toLSQ_X, show toLSQ (3 : ℤ⟦X⟧) = 3 from map_ofNat toLSQ 3,
    show toLSQ (25 : ℤ⟦X⟧) = 25 from map_ofNat toLSQ 25] at h
  change 3 * lP p8_M2 * (toLSQ (evalPoly8 p8_xi1_s) * toLSQ (evalPoly8 p8_xi2_s)) =
    25 * qPow 1 ^ 3 * lP p8_Nxi at h
  rw [← lxi1_eq_p8, ← lxi2_eq_p8] at h
  have hq3 : qPow 1 * qPow 2 = qPow 1 ^ 3 := by
    rw [pow_three, qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; norm_num
  have hne : (25 : LSQ) * qPow 1 ^ 3 ≠ 0 := mul_ne_zero (lsq_nat_ne 25 (by decide)) (pow_ne_zero 3 (qPow_ne_zero 1))
  apply mul_left_cancel₀ hne
  linear_combination h - 75 * lP p8_M2 * lxi1 * lxi2 * hq3

lemma lNxi_ne : lP p8_Nxi ≠ 0 := by
  rw [← step1_Nxi]
  exact mul_ne_zero (mul_ne_zero (lsq_nat_ne 3 (by decide)) lM2_ne) (mul_ne_zero lxi1_ne lxi2_ne)

/-- Step 2: `T1_X = q - a₁ * qb` and `T1_chi = q - q * b₁ * al` in terms of `NP1, ND1`. -/
noncomputable def lT1_X : LSQ := qPow 1 - la1 * lqb
noncomputable def lT1_chi : LSQ := qPow 1 - qPow 1 * lb1 * lal

lemma step2_T1 :
    6 * lP p8_MT1 * lxi2 * lT1_X = qPow 1 * (lP p8_NP1 * lxi2 + lP p8_ND1) ∧
    6 * lP p8_MT1 * lxi2 * lT1_chi = qPow 1 * (lP p8_NP1 * lxi2 - lP p8_ND1) := by
  have ⟨h2u, h2b⟩ := quad_ratio_alg lu0_ne lv2t_ne
    (mul_ne_zero (lJ_ne 3 (by decide)) (lJ_ne 15 (by decide)))
    lu0_lv0_sub_q_lu1_lv2t lR0_mul_lxi1 lu0_mul_lv2t
  have ⟨h2al, h2qb⟩ := quad_ratio_alg lu0_2_ne lv2t_2_ne
    (mul_ne_zero (lJ_ne 6 (by decide)) (lJ_ne 30 (by decide)))
    lu0_2_lv0_2_sub_q2_lu1_2_lv2t_2 lR0_2_mul_lxi2 lu0_2_mul_lv2t_2
  change 2 * qPow 1 * lxi1 * la1 = lJ 1 ^ 2 / (lJ 3 * lJ 15) * (lP p8_Qs1 - lxi1) at h2u
  change 2 * lxi1 * lb1 = lJ 1 ^ 2 / (lJ 3 * lJ 15) * (lP p8_Qs1 + lxi1) at h2b
  change 2 * qPow 2 * lxi2 * lal = lJ 2 ^ 2 / (lJ 6 * lJ 30) * (lP p8_Qs2 - lxi2) at h2al
  change 2 * lxi2 * lqb = lJ 2 ^ 2 / (lJ 6 * lJ 30) * (lP p8_Qs2 + lxi2) at h2qb
  -- Combine `T1_X + T1_chi` and `T1_X - T1_chi` via `sturm_T1_P` & `sturm_T1_D`!
  have hPab : lP p8_MT1 * (lJ 1 ^ 2 / (lJ 3 * lJ 15)) * (lJ 2 ^ 2 / (lJ 6 * lJ 30)) =
      qPow 1 * toLSQ (E30 2 1 (-1) (-1) 0 4 2 (-3)) := by
    simp only [lP, p8_MT1, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      Int.cast_one, Nat.cast_one, one_mul, zpow_neg, zpow_ofNat, lJ]
    have h2 := lJ_ne 2 (by decide); have h3 := lJ_ne 3 (by decide); have h5 := lJ_ne 5 (by decide)
    have h6 := lJ_ne 6 (by decide); have h15 := lJ_ne 15 (by decide); have h30 := lJ_ne 30 (by decide)
    dsimp only [lJ] at h2 h3 h5 h6 h15 h30
    field_simp
  have hstP := congrArg toLSQ sturm_T1_P
  have hstD := congrArg toLSQ sturm_T1_D
  simp only [map_mul, map_sub, map_neg, toLSQ_X,
    show toLSQ (4 : ℤ⟦X⟧) = 4 from map_ofNat toLSQ 4,
    show toLSQ (24 : ℤ⟦X⟧) = 24 from map_ofNat toLSQ 24,
    show toLSQ (6 : ℤ⟦X⟧) = 6 from map_ofNat toLSQ 6,
    show toLSQ (3 : ℤ⟦X⟧) = 3 from map_ofNat toLSQ 3] at hstP hstD
  change 4 * qPow 1 * lP p8_NP1 * lP p8_Nxi =
    24 * qPow 1 * lP p8_MT1 * lP p8_Nxi -
      6 * toLSQ (E30 2 1 (-1) (-1) 0 4 2 (-3)) *
        (3 * lP p8_M2 * lP p8_Qs1 * lP p8_Qs2 - lP p8_Nxi) at hstP
  change 4 * qPow 1 * lP p8_ND1 * lP p8_Nxi =
    -6 * toLSQ (E30 2 1 (-1) (-1) 0 4 2 (-3)) *
      (3 * lP p8_M2 * lP p8_Qs1 * lP p8_xi2_sq - lP p8_Qs2 * lP p8_Nxi) at hstD
  have hq2 : qPow 2 = qPow 1 ^ 2 := by rw [sq, qPow_mul_qPow]; norm_num
  have hsum : 6 * lP p8_MT1 * lxi2 * (lT1_X + lT1_chi) = 2 * qPow 1 * lP p8_NP1 * lxi2 := by
    have hxi12 := step1_Nxi
    have hne : 4 * qPow 1 * lP p8_Nxi * lxi1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (lsq_nat_ne 4 (by decide)) (qPow_ne_zero 1)) lNxi_ne) lxi1_ne
    apply mul_left_cancel₀ hne
    have h1 : 4 * qPow 1 * lxi1 * lxi2 * (la1 * lqb + qPow 1 * lb1 * lal) =
        (lJ 1 ^ 2 / (lJ 3 * lJ 15)) * (lJ 2 ^ 2 / (lJ 6 * lJ 30)) *
          (2 * lP p8_Qs1 * lP p8_Qs2 - 2 * lxi1 * lxi2) := by
      have hp1 : (2 * qPow 1 * lxi1 * la1) * (2 * lxi2 * lqb) =
          (lJ 1 ^ 2 / (lJ 3 * lJ 15) * (lP p8_Qs1 - lxi1)) *
          (lJ 2 ^ 2 / (lJ 6 * lJ 30) * (lP p8_Qs2 + lxi2)) := by rw [h2u, h2qb]
      have hp2 : (2 * lxi1 * lb1) * (2 * qPow 2 * lxi2 * lal) =
          (lJ 1 ^ 2 / (lJ 3 * lJ 15) * (lP p8_Qs1 + lxi1)) *
          (lJ 2 ^ 2 / (lJ 6 * lJ 30) * (lP p8_Qs2 - lxi2)) := by rw [h2b, h2al]
      rw [hq2] at hp2
      linear_combination hp1 + hp2
    rw [lT1_X, lT1_chi]
    have hPab' : 6 * (lP p8_MT1 * (lJ 1 ^ 2 / (lJ 3 * lJ 15)) * (lJ 2 ^ 2 / (lJ 6 * lJ 30))) *
        (2 * lP p8_Qs1 * lP p8_Qs2 - 2 * lxi1 * lxi2) * (3 * lP p8_M2 * (lxi1 * lxi2)) =
        12 * qPow 1 * toLSQ (E30 2 1 (-1) (-1) 0 4 2 (-3)) *
          (3 * lP p8_M2 * lP p8_Qs1 * lP p8_Qs2 - lP p8_Nxi) * lxi1 * lxi2 := by
      rw [hPab]
      linear_combination -12 * qPow 1 * toLSQ (E30 2 1 (-1) (-1) 0 4 2 (-3)) * lxi1 * lxi2 * hxi12
    have hLHS : 4 * qPow 1 * lP p8_Nxi * lxi1 *
          (6 * lP p8_MT1 * lxi2 * (qPow 1 - la1 * lqb + (qPow 1 - qPow 1 * lb1 * lal))) =
        2 * lxi1 * lxi2 * (24 * qPow 1 ^ 2 * lP p8_MT1 * lP p8_Nxi -
          6 * qPow 1 * toLSQ (E30 2 1 (-1) (-1) 0 4 2 (-3)) *
            (3 * lP p8_M2 * lP p8_Qs1 * lP p8_Qs2 - lP p8_Nxi)) := by
      linear_combination -6 * lP p8_MT1 * lP p8_Nxi * h1 +
        6 * (lP p8_MT1 * (lJ 1 ^ 2 / (lJ 3 * lJ 15)) * (lJ 2 ^ 2 / (lJ 6 * lJ 30))) *
          (2 * lP p8_Qs1 * lP p8_Qs2 - 2 * lxi1 * lxi2) * hxi12 - hPab'
    rw [hLHS]
    linear_combination -2 * qPow 1 * lxi1 * lxi2 * hstP
  have hdiff : 6 * lP p8_MT1 * lxi2 * (lT1_X - lT1_chi) = 2 * qPow 1 * lP p8_ND1 := by
    have hxi12 := step1_Nxi
    have hne : 4 * qPow 1 * lP p8_Nxi * lxi1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (lsq_nat_ne 4 (by decide)) (qPow_ne_zero 1)) lNxi_ne) lxi1_ne
    apply mul_left_cancel₀ hne
    have h1 : 4 * qPow 1 * lxi1 * lxi2 * (la1 * lqb - qPow 1 * lb1 * lal) =
        (lJ 1 ^ 2 / (lJ 3 * lJ 15)) * (lJ 2 ^ 2 / (lJ 6 * lJ 30)) *
          (2 * lP p8_Qs1 * lxi2 - 2 * lP p8_Qs2 * lxi1) := by
      have hp1 : (2 * qPow 1 * lxi1 * la1) * (2 * lxi2 * lqb) =
          (lJ 1 ^ 2 / (lJ 3 * lJ 15) * (lP p8_Qs1 - lxi1)) *
          (lJ 2 ^ 2 / (lJ 6 * lJ 30) * (lP p8_Qs2 + lxi2)) := by rw [h2u, h2qb]
      have hp2 : (2 * lxi1 * lb1) * (2 * qPow 2 * lxi2 * lal) =
          (lJ 1 ^ 2 / (lJ 3 * lJ 15) * (lP p8_Qs1 + lxi1)) *
          (lJ 2 ^ 2 / (lJ 6 * lJ 30) * (lP p8_Qs2 - lxi2)) := by rw [h2b, h2al]
      rw [hq2] at hp2
      linear_combination hp1 - hp2
    rw [lT1_X, lT1_chi]
    have hPab' : 6 * (lP p8_MT1 * (lJ 1 ^ 2 / (lJ 3 * lJ 15)) * (lJ 2 ^ 2 / (lJ 6 * lJ 30))) *
        (2 * lP p8_Qs1 * lxi2 - 2 * lP p8_Qs2 * lxi1) * (3 * lP p8_M2 * (lxi1 * lxi2)) =
        12 * qPow 1 * toLSQ (E30 2 1 (-1) (-1) 0 4 2 (-3)) *
          (3 * lP p8_M2 * lP p8_Qs1 * lP p8_xi2_sq - lP p8_Qs2 * lP p8_Nxi) * lxi1 := by
      have hx2sq : lP p8_xi2_sq = lxi2 ^ 2 := lxi2_sq_eq.symm
      rw [hPab, hx2sq]
      linear_combination -12 * qPow 1 * toLSQ (E30 2 1 (-1) (-1) 0 4 2 (-3)) * lP p8_Qs2 * lxi1 * hxi12
    have hLHS : 4 * qPow 1 * lP p8_Nxi * lxi1 *
          (6 * lP p8_MT1 * lxi2 * (qPow 1 - la1 * lqb - (qPow 1 - qPow 1 * lb1 * lal))) =
        2 * qPow 1 * lxi1 * (-6 * toLSQ (E30 2 1 (-1) (-1) 0 4 2 (-3)) *
          (3 * lP p8_M2 * lP p8_Qs1 * lP p8_xi2_sq - lP p8_Qs2 * lP p8_Nxi)) := by
      linear_combination -6 * lP p8_MT1 * lP p8_Nxi * h1 +
        6 * (lP p8_MT1 * (lJ 1 ^ 2 / (lJ 3 * lJ 15)) * (lJ 2 ^ 2 / (lJ 6 * lJ 30))) *
          (2 * lP p8_Qs1 * lxi2 - 2 * lP p8_Qs2 * lxi1) * hxi12 - hPab'
    rw [hLHS]
    linear_combination -2 * qPow 1 * lxi1 * hstD
  constructor
  · apply mul_left_cancel₀ (lsq_nat_ne 2 (by decide))
    linear_combination hsum + hdiff
  · apply mul_left_cancel₀ (lsq_nat_ne 2 (by decide))
    linear_combination hsum - hdiff

/-- Algebraic `2 q² t₁ (1 + v₁) ξ₁ = 2tv1A * ξ₁ + 2tv1B` and its `σ`-conjugate! -/
lemma two_q2_t1_v1_both :
    2 * qPow 2 * lt1 * (1 + lv1) * lxi1 = toLSQ e_2tv1A_s.eval * lxi1 + toLSQ e_2tv1B_s.eval ∧
    2 * qPow 2 * ((1 + lv1) / (lv1 * lt1)) * (-lxi1) =
      toLSQ e_2tv1A_s.eval * (-lxi1) + toLSQ e_2tv1B_s.eval := by
  have hts : lt1 * ls1 ^ 2 = lv1 := by
    rw [lt1, ls1, lv1, ← qPow1_sq]
    have hc1 := lc1_ne; field_simp
  have heq11 : (lt1 - 1) * (1 + lv1) = 3 * lv1 / ls1 := by
    have h := congrArg toLSQ (LN_p365_eq11 ℤ)
    simp only [map_mul, map_sub, map_add, map_one, map_pow, toLSQ_X, qPow1_sq,
      show toLSQ (3 : ℤ⟦X⟧) = 3 from map_ofNat toLSQ 3] at h
    change (lc3 - lc1 ^ 3) * (1 + lv1) = 3 * qPow 1 * lc1 ^ 2 * lc3 ^ 2 at h
    rw [lt1, ls1]
    conv_rhs => rw [lv1]
    have hc1 := lc1_ne; have hc3 := lc3_ne; have hq1 := qPow_ne_zero 1
    rw [← qPow1_sq]; field_simp; linear_combination h
  have hS : qPow 1 * (ls1⁻¹ - ls1) = lP p8_S15_s := q_S15_eq
  have hE1 := two_q2_one_add_v1
  have hE2 := E15_mul_invE15
  have hxi : lxi1 = (1 - lv1) / (1 + lv1) := rfl
  have hA : toLSQ e_2tv1A_s.eval = lP p8_E15_s - 3 * qPow 1 * lP p8_S15_s + 9 * qPow 2 := by
    simp only [e_2tv1A_s, P8Expr.sub, P8Expr.eval, lf_E15_s, lf_X, lf_S15_s, lf_X2, p8_X, p8_X2,
      mkT, map_add, map_mul, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      zpow_zero, mul_one, Nat.cast_one, Nat.cast_ofNat, lP, toLSQ_of_intCast]
    push_cast; ring
  have hB : toLSQ e_2tv1B_s.eval = -lP p8_E15_s + 3 * qPow 1 * lP p8_S15_s - 5 * qPow 2 +
      18 * qPow 2 * lP p8_invE15 := by
    simp only [e_2tv1B_s, P8Expr.sub, P8Expr.eval, lf_E15_s, lf_X, lf_S15_s, lf_X2, lf_invE15,
      p8_X, p8_X2, mkT, map_add, map_mul, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
      toLSQ_E30_eq, zpow_zero, mul_one, Nat.cast_one, Nat.cast_ofNat, lP, toLSQ_of_intCast]
    push_cast; ring
  have hq2 : qPow 1 ^ 2 = qPow 2 := by rw [sq, qPow_mul_qPow]; norm_num
  have hs0 : ls1 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 1) (pow_ne_zero 2 lc1_ne)) lc3_ne
  have hv0 : lv1 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 2) lc1_ne) (pow_ne_zero 3 lc3_ne)
  have ht0 : lt1 ≠ 0 := div_ne_zero lc3_ne (pow_ne_zero 3 lc1_ne)
  have hv1 : 1 + lv1 ≠ 0 := one_add_lv1_ne
  have hS_lin : (lv1 - lv1⁻¹) * ls1⁻¹ = 3 - (ls1⁻¹ - ls1) * (1 + lv1⁻¹) := by
    have h1 : (lv1 / ls1 ^ 2 - 1) * (1 + lv1) = 3 * lv1 / ls1 := by
      have : lv1 / ls1 ^ 2 = lt1 := by rw [← hts]; field_simp
      rwa [this]
    field_simp at h1 ⊢
    linear_combination h1
  have hqE : qPow 2 * (1 + lv1) ^ 2 = lP p8_E15_s * lv1 := by
    have h1 : lP p8_E15_s * (lv1 / (1 + lv1) ^ 2) = qPow 2 := by rw [lv1_div_sq]; exact hE2
    field_simp at h1 ⊢; exact h1.symm
  have hqinv : lP p8_invE15 * (1 + lv1) ^ 2 = lv1 := by
    rw [lP, ← lv1_div_sq]; field_simp
  -- Both identities are pure rational consequences of `heq11, hts, hS, hS_lin, hqE, hqinv, hxi`!
  have hmain1 : 2 * qPow 2 * lt1 * (1 + lv1) * lxi1 = toLSQ e_2tv1A_s.eval * lxi1 + toLSQ e_2tv1B_s.eval := by
    rw [hA, hB, ← hS, hxi]
    have ht_eq : lt1 = 1 + 3 * lv1 / (ls1 * (1 + lv1)) := by field_simp at heq11 ⊢; linear_combination heq11
    have hne2 : lv1 ^ 2 - 1 ≠ 0 := by
      have h : lv1 ^ 2 - 1 = (-(1 + lv1) ^ 2) * lxi1 := by rw [hxi]; field_simp; ring
      rw [h]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hv1)) lxi1_ne
    have hls1_eq : ls1⁻¹ = (3 * lv1 - (ls1⁻¹ - ls1) * (lv1 + 1)) / (lv1 ^ 2 - 1) := by
      rw [eq_div_iff hne2]
      have h1 := hS_lin
      field_simp at h1 ⊢; linear_combination h1
    have hinv_eq : lP p8_invE15 = lv1 / (1 + lv1) ^ 2 := lv1_div_sq.symm
    have hE_eq : lP p8_E15_s = qPow 2 * (1 + lv1) ^ 2 / lv1 := by rw [hqE]; field_simp
    rw [ht_eq, hinv_eq, hE_eq, show 3 * lv1 / (ls1 * (1 + lv1)) = 3 * lv1 * ls1⁻¹ / (1 + lv1) by field_simp]
    set S := ls1⁻¹ - ls1
    rw [hls1_eq, ← hq2]
    field_simp; ring
  have hmain2 : 2 * qPow 2 * ((1 + lv1) / (lv1 * lt1)) * (-lxi1) =
      toLSQ e_2tv1A_s.eval * (-lxi1) + toLSQ e_2tv1B_s.eval := by
    have hsum_t : qPow 2 * (lt1 * (1 + lv1) + (1 + lv1) / (lv1 * lt1)) =
        toLSQ e_2tv1A_s.eval := by
      rw [hA, ← hS]
      have hE_eq : lP p8_E15_s = qPow 2 * (1 + lv1) ^ 2 / lv1 := by rw [hqE]; field_simp
      rw [hE_eq, ← hq2]
      have h1' : (lt1 - 1) * (1 + lt1 * ls1 ^ 2) = 3 * lt1 * ls1 := by
        rw [← hts] at heq11; field_simp at heq11; linear_combination heq11
      rw [← hts]
      field_simp
      linear_combination qPow 1 ^ 2 * (ls1 ^ 2 * lt1 ^ 2 + 3 * ls1 * lt1 - 1) * h1'
    linear_combination hmain1 - 2 * lxi1 * hsum_t
  exact ⟨hmain1, hmain2⟩

/-- Same `2tv2` identities at `q²` via `lsExpand 2`. -/
lemma two_q4_t2_v2_both :
    2 * qPow 4 * lt2 * (1 + lv2) * lxi2 = toLSQ e_2tv2A_s.eval * lxi2 + toLSQ e_2tv2B_s.eval ∧
    2 * qPow 4 * ((1 + lv2) / (lv2 * lt2)) * (-lxi2) =
      toLSQ e_2tv2A_s.eval * (-lxi2) + toLSQ e_2tv2B_s.eval := by
  have hE : lsExpand 2 (by decide) (toLSQ (evalPoly8 p8_E15_s)) = toLSQ (evalPoly8 p8_E30_s) := by
    simp only [p8_E15_s, p8_E30_s, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
      qPow_nat0, Int.cast_one, one_mul, lsExpand2_E30_15]
  have hS : lsExpand 2 (by decide) (toLSQ (evalPoly8 p8_S15_s)) = toLSQ (evalPoly8 p8_S30_s) := by
    rw [← q_S15_eq, ← q2_S30_eq, map_mul, map_sub, map_inv₀, lsExpand_qPow, lsq_expand2_s1]
    norm_num
  have hI : lsExpand 2 (by decide) (toLSQ (evalPoly8 p8_invE15)) = toLSQ (evalPoly8 p8_invE30) := by
    rw [← lv1_div_sq, ← lv2_div_sq, map_div₀, map_pow, map_add, map_one, lsq_expand2_v1]
  have hA2 : lsExpand 2 (by decide) (toLSQ e_2tv1A_s.eval) = toLSQ e_2tv2A_s.eval := by
    simp only [e_2tv1A_s, e_2tv2A_s, P8Expr.sub, P8Expr.eval, lf_E15_s, lf_E30_s, lf_X, lf_X2,
      lf_X4, lf_S15_s, lf_S30_s, p8_X, p8_X2, p8_X4, mkT, map_add, map_mul,
      toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      zpow_zero, one_mul, mul_one, Int.cast_one, Int.cast_neg, Int.cast_ofNat, lsExpand_qPow,
      map_neg, map_ofNat, hE, hS]
    norm_num
  have hB2 : lsExpand 2 (by decide) (toLSQ e_2tv1B_s.eval) = toLSQ e_2tv2B_s.eval := by
    simp only [e_2tv1B_s, e_2tv2B_s, P8Expr.sub, P8Expr.eval, lf_E15_s, lf_E30_s, lf_X, lf_X2,
      lf_X4, lf_S15_s, lf_S30_s, lf_invE15, lf_invE30, p8_X, p8_X2, p8_X4, mkT, map_add, map_mul,
      toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      zpow_zero, one_mul, mul_one, Int.cast_one, Int.cast_neg, Int.cast_ofNat, lsExpand_qPow,
      map_neg, map_ofNat, hE, hS, hI]
    norm_num
  have h1 := congrArg (lsExpand 2 (by decide)) two_q2_t1_v1_both.1
  have h2 := congrArg (lsExpand 2 (by decide)) two_q2_t1_v1_both.2
  simp only [map_mul, map_add, map_neg, map_div₀, map_one, map_ofNat, lsExpand_qPow,
    lsq_expand2_t1, lsq_expand2_v1, lsq_expand2_xi1, hA2, hB2] at h1 h2
  exact ⟨by simpa only [Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] using h1,
         by simpa only [Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] using h2⟩

/-- Step 3: `t₁ / (1 + v₁)` and `v₁ / (t₁ (1 + v₁))` in terms of `NPt, NQt`. -/
lemma step3_PtQt :
    2 * lP p8_M4_15 * lxi1 * (lt1 / (1 + lv1)) = lP p8_NPt * lxi1 + lP p8_NQt ∧
    2 * lP p8_M4_15 * lxi1 * (lv1 / (lt1 * (1 + lv1))) = lP p8_NPt * lxi1 - lP p8_NQt := by
  have hA1 := two_q2_t1_v1_both.1
  have hA2 := two_q2_t1_v1_both.2
  have hstP := congrArg toLSQ sturm_NPt
  have hstQ := congrArg toLSQ sturm_NQt
  simp only [map_mul, map_add, map_pow, toLSQ_X,
    show toLSQ (2 : ℤ⟦X⟧) = 2 from map_ofNat toLSQ 2,
    show toLSQ (4 : ℤ⟦X⟧) = 4 from map_ofNat toLSQ 4] at hstP hstQ
  have h1px : toLSQ e_1px1.eval = 1 + lxi1 ^ 2 := by
    simp only [e_1px1, P8Expr.eval, lf_one, lf_xi1_sq, p8_one, mkT, map_add, toLSQ_evalPoly8_cons,
      toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq, qPow_nat0, zpow_zero, Int.cast_one,
      mul_one, ← lxi1_sq_eq]
  rw [h1px] at hstP
  rw [h1px, ← lxi1_sq_eq] at hstQ
  rw [qPow1_sq] at hstP hstQ
  have hv1 : (1 + lxi1) ^ 2 = 4 / (1 + lv1) ^ 2 := by
    rw [lxi1]; have hv := one_add_lv1_ne; field_simp; ring
  have hv2 : (1 - lxi1) ^ 2 = 4 * lv1 ^ 2 / (1 + lv1) ^ 2 := by
    rw [lxi1]; have hv := one_add_lv1_ne; field_simp; ring
  have hq2ne : (4 : LSQ) * qPow 2 ≠ 0 := mul_ne_zero (lsq_nat_ne 4 (by decide)) (qPow_ne_zero 2)
  have h1 : 2 * lP p8_M4_15 * lxi1 * (lt1 / (1 + lv1)) = lP p8_NPt * lxi1 + lP p8_NQt := by
    apply mul_left_cancel₀ hq2ne
    have hmul : 8 * qPow 2 * lxi1 * (lt1 / (1 + lv1)) =
        (toLSQ e_2tv1A_s.eval * lxi1 + toLSQ e_2tv1B_s.eval) * (1 + lxi1) ^ 2 := by
      calc 8 * qPow 2 * lxi1 * (lt1 / (1 + lv1))
          = 2 * qPow 2 * lt1 * (1 + lv1) * lxi1 * (4 / (1 + lv1) ^ 2) := by
              have hv := one_add_lv1_ne; field_simp; ring
        _ = 2 * qPow 2 * lt1 * (1 + lv1) * lxi1 * (1 + lxi1) ^ 2 := by rw [← hv1]
        _ = _ := by rw [hA1]
    dsimp only [lP] at hstP hstQ ⊢
    linear_combination toLSQ (evalPoly8 p8_M4_15) * hmul + lxi1 * hstP + hstQ
  have h2 : 2 * lP p8_M4_15 * lxi1 * (lv1 / (lt1 * (1 + lv1))) = lP p8_NPt * lxi1 - lP p8_NQt := by
    apply mul_left_cancel₀ hq2ne
    have hmul : -8 * qPow 2 * lxi1 * (lv1 / (lt1 * (1 + lv1))) =
        (toLSQ e_2tv1A_s.eval * (-lxi1) + toLSQ e_2tv1B_s.eval) * (1 - lxi1) ^ 2 := by
      calc -8 * qPow 2 * lxi1 * (lv1 / (lt1 * (1 + lv1)))
          = 2 * qPow 2 * ((1 + lv1) / (lv1 * lt1)) * (-lxi1) * (4 * lv1 ^ 2 / (1 + lv1) ^ 2) := by
              have hv := one_add_lv1_ne
              have hv0 : lv1 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 2) lc1_ne) (pow_ne_zero 3 lc3_ne)
              have ht0 : lt1 ≠ 0 := div_ne_zero lc3_ne (pow_ne_zero 3 lc1_ne)
              field_simp; ring
        _ = 2 * qPow 2 * ((1 + lv1) / (lv1 * lt1)) * (-lxi1) * (1 - lxi1) ^ 2 := by rw [← hv2]
        _ = _ := by rw [hA2]
    dsimp only [lP] at hstP hstQ ⊢
    linear_combination -toLSQ (evalPoly8 p8_M4_15) * hmul + lxi1 * hstP - hstQ
  exact ⟨h1, h2⟩

/-- Step 4: `F2_X = t₁ * (1-k₁)² / ((1+k₁)² (1+v₁))` and `F2_chi = v₁ (1+k₁)² / (t₁ (1-k₁)² (1+v₁))`. -/
noncomputable def lF2_X : LSQ := lt1 * ((1 - lk1) ^ 2 / (1 + lk1) ^ 2) / (1 + lv1)
noncomputable def lF2_chi : LSQ := lv1 * ((1 + lk1) ^ 2 / (1 - lk1) ^ 2) / (lt1 * (1 + lv1))

lemma step4_F2 :
    36 * lP p8_M2 * lxi2 * lF2_X = 3 * lP p8_NP2 * lxi2 + lP p8_ND2 ∧
    36 * lP p8_M2 * lxi2 * lF2_chi = 3 * lP p8_NP2 * lxi2 - lP p8_ND2 := by
  have hW_X : (lW + 2) * lF2_X = (lW - 2) * (lt1 / (1 + lv1)) := by
    rw [lW, lF2_X]
    have hk0 : lk1 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 1) lc1_ne) (pow_ne_zero 2 lc2_ne)
    have hkp := one_add_lk1_ne; have hv := one_add_lv1_ne
    field_simp; ring
  have hW_chi : (lW - 2) * lF2_chi = (lW + 2) * (lv1 / (lt1 * (1 + lv1))) := by
    rw [lW, lF2_chi]
    have hk0 : lk1 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 1) lc1_ne) (pow_ne_zero 2 lc2_ne)
    have hkm := one_sub_lk1_ne; have hv := one_add_lv1_ne
    have ht0 : lt1 ≠ 0 := div_ne_zero lc3_ne (pow_ne_zero 3 lc1_ne)
    field_simp; ring
  have hWne_p : lW + 2 ≠ 0 := by
    rw [lW]
    have hk0 : lk1 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 1) lc1_ne) (pow_ne_zero 2 lc2_ne)
    have heq : lk1⁻¹ + lk1 + 2 = (1 + lk1) ^ 2 / lk1 := by field_simp; ring
    rw [heq]; exact div_ne_zero (pow_ne_zero 2 one_add_lk1_ne) hk0
  have hWne_m : lW - 2 ≠ 0 := by
    rw [lW]
    have hk0 : lk1 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 1) lc1_ne) (pow_ne_zero 2 lc2_ne)
    have heq : lk1⁻¹ + lk1 - 2 = (1 - lk1) ^ 2 / lk1 := by field_simp; ring
    rw [heq]; exact div_ne_zero (pow_ne_zero 2 one_sub_lk1_ne) hk0
  -- Solve for `F2_X` and `F2_chi` by checking `(W + 2) * RHS_X = (W - 2) * PtQt_X` & same for `chi`!
  have hstA := congrArg toLSQ sturm_F2_a
  have hstB := congrArg toLSQ sturm_F2_b
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, toLSQ_X,
    show toLSQ (10 : ℤ⟦X⟧) = 10 from map_ofNat toLSQ 10,
    show toLSQ (60 : ℤ⟦X⟧) = 60 from map_ofNat toLSQ 60,
    show toLSQ (18 : ℤ⟦X⟧) = 18 from map_ofNat toLSQ 18,
    show toLSQ (3 : ℤ⟦X⟧) = 3 from map_ofNat toLSQ 3,
    show toLSQ (540 : ℤ⟦X⟧) = 540 from map_ofNat toLSQ 540] at hstA hstB
  change 10 * qPow 1 ^ 3 * lP p8_M4_15 * lP p8_NP2 * lP p8_Nxi +
      qPow 1 * lP p8_M4_15 * lP p8_M2 * lP p8_W_s * lP p8_xi1_s * lP p8_ND2 =
    -60 * qPow 1 ^ 3 * lP p8_M2 * lP p8_NPt * lP p8_Nxi +
      18 * lP p8_M2 ^ 2 * lP p8_NQt * lP p8_W_s * lP p8_xi2_s at hstA
  change 3 * lP p8_M4_15 * lP p8_W_s * lP p8_xi2_s * lP p8_NP2 * lP p8_Nxi +
      10 * qPow 1 ^ 3 * lP p8_M4_15 * lP p8_ND2 * lP p8_Nxi =
    18 * lP p8_M2 * lP p8_NPt * lP p8_Nxi * lP p8_W_s * lP p8_xi2_s -
      540 * qPow 1 ^ 3 * lP p8_M2 ^ 2 * lP p8_NQt * lP p8_xi2_sq at hstB
  have hq3 : qPow 1 * qPow 2 = qPow 1 ^ 3 := by rw [pow_three, qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; norm_num
  have hq2 : qPow 1 ^ 2 = qPow 2 := by rw [sq, qPow_mul_qPow]; norm_num
  have hW_e : lP p8_W_s = qPow 1 * lW := q_W_eq.symm
  have hx1_e : lP p8_xi1_s = 5 * qPow 1 * lxi1 := lxi1_eq_p8.symm
  have hx2_e : lP p8_xi2_s = 5 * qPow 2 * lxi2 := lxi2_eq_p8.symm
  have hx2sq_e : lP p8_xi2_sq = lxi2 ^ 2 := lxi2_sq_eq.symm
  rw [hW_e, hx1_e, hx2_e] at hstA
  rw [hW_e, hx2_e, hx2sq_e] at hstB
  -- Cancel `5 * qPow 1 ^ 3` from `hstA` and `hstB`!
  have hA : 2 * lP p8_M4_15 * lP p8_NP2 * lP p8_Nxi + lP p8_M4_15 * lP p8_M2 * lW * lxi1 * lP p8_ND2 =
      -12 * lP p8_M2 * lP p8_NPt * lP p8_Nxi + 18 * lP p8_M2 ^ 2 * lP p8_NQt * lW * lxi2 := by
    have hne : (5 : LSQ) * qPow 1 ^ 3 ≠ 0 :=
      mul_ne_zero (lsq_nat_ne 5 (by decide)) (pow_ne_zero 3 (qPow_ne_zero 1))
    apply mul_left_cancel₀ hne
    linear_combination hstA + 90 * lP p8_M2 ^ 2 * lP p8_NQt * lW * lxi2 * hq3
  have hB : 3 * lP p8_M4_15 * lW * lxi2 * lP p8_NP2 * lP p8_Nxi + 2 * lP p8_M4_15 * lP p8_ND2 * lP p8_Nxi =
      18 * lP p8_M2 * lP p8_NPt * lP p8_Nxi * lW * lxi2 - 108 * lP p8_M2 ^ 2 * lP p8_NQt * lxi2 ^ 2 := by
    have hne : (5 : LSQ) * qPow 1 ^ 3 ≠ 0 :=
      mul_ne_zero (lsq_nat_ne 5 (by decide)) (pow_ne_zero 3 (qPow_ne_zero 1))
    apply mul_left_cancel₀ hne
    linear_combination hstB - 15 * lP p8_M4_15 * lW * lxi2 * lP p8_NP2 * lP p8_Nxi * hq3 +
      90 * lP p8_M2 * lP p8_NPt * lP p8_Nxi * lW * lxi2 * hq3
  have h12 := step1_Nxi
  have hPt := step3_PtQt.1
  have hQt := step3_PtQt.2
  have hX : 36 * lP p8_M2 * lxi2 * lF2_X = 3 * lP p8_NP2 * lxi2 + lP p8_ND2 := by
    have hne : (lW + 2) * lP p8_M4_15 * lP p8_Nxi * lxi1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hWne_p lM4_15_ne) lNxi_ne) lxi1_ne
    apply mul_left_cancel₀ hne
    calc (lW + 2) * lP p8_M4_15 * lP p8_Nxi * lxi1 * (36 * lP p8_M2 * lxi2 * lF2_X)
        = 36 * lP p8_M4_15 * lP p8_Nxi * lxi1 * lP p8_M2 * lxi2 * ((lW + 2) * lF2_X) := by ring
      _ = 18 * lP p8_Nxi * lP p8_M2 * lxi2 * (lW - 2) * (2 * lP p8_M4_15 * lxi1 * (lt1 / (1 + lv1))) := by
            rw [hW_X]; ring
      _ = 18 * lP p8_Nxi * lP p8_M2 * lxi2 * (lW - 2) * (lP p8_NPt * lxi1 + lP p8_NQt) := by rw [hPt]
      _ = _ := by
            linear_combination -3 * lxi1 * lxi2 * hA - lxi1 * hB +
              (-18 * lP p8_M2 * lP p8_NQt * lW * lxi2 + 36 * lP p8_M2 * lP p8_NQt * lxi2 +
                lP p8_M4_15 * lP p8_ND2 * lW * lxi1) * h12
  have hchi : 36 * lP p8_M2 * lxi2 * lF2_chi = 3 * lP p8_NP2 * lxi2 - lP p8_ND2 := by
    have hne : (lW - 2) * lP p8_M4_15 * lP p8_Nxi * lxi1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hWne_m lM4_15_ne) lNxi_ne) lxi1_ne
    apply mul_left_cancel₀ hne
    calc (lW - 2) * lP p8_M4_15 * lP p8_Nxi * lxi1 * (36 * lP p8_M2 * lxi2 * lF2_chi)
        = 36 * lP p8_M4_15 * lP p8_Nxi * lxi1 * lP p8_M2 * lxi2 * ((lW - 2) * lF2_chi) := by ring
      _ = 18 * lP p8_Nxi * lP p8_M2 * lxi2 * (lW + 2) * (2 * lP p8_M4_15 * lxi1 * (lv1 / (lt1 * (1 + lv1)))) := by
            rw [hW_chi]; ring
      _ = 18 * lP p8_Nxi * lP p8_M2 * lxi2 * (lW + 2) * (lP p8_NPt * lxi1 - lP p8_NQt) := by rw [hQt]
      _ = _ := by
            linear_combination 3 * lxi1 * lxi2 * hA - lxi1 * hB +
              (18 * lP p8_M2 * lP p8_NQt * lW * lxi2 + 36 * lP p8_M2 * lP p8_NQt * lxi2 -
                lP p8_M4_15 * lP p8_ND2 * lW * lxi1) * h12
  exact ⟨hX, hchi⟩

/-- Step 5: `FE_X = -preE_J * (1 + v₂) * T1_X * F2_X` and `FE_chi = preE_J * ((1 + v₂)/v₂) * T1_chi * F2_chi`
equal `E₄ - (NPA / (150 M4) ± NQA / (450 M4 ξ₂))`. -/
noncomputable def lpreE_J : LSQ := toLSQ (E30 (-1) (-2) 1 4 1 (-4) (-1) 2)
noncomputable def lFE_X : LSQ := -lpreE_J * (1 + lv2) * lT1_X * lF2_X
noncomputable def lFE_chi : LSQ := lpreE_J * ((1 + lv2) / lv2) * lT1_chi * lF2_chi

lemma step5_FE :
    450 * lP p8_M4 * lxi2 * lFE_X = 450 * lP p8_E4 * lP p8_M4 * lxi2 - (3 * lP p8_NPA * lxi2 + lP p8_NQA) ∧
    450 * lP p8_M4 * lxi2 * lFE_chi = 450 * lP p8_E4 * lP p8_M4 * lxi2 - (3 * lP p8_NPA * lxi2 - lP p8_NQA) := by
  have hstA := congrArg toLSQ sturm_FE_a
  have hstB := congrArg toLSQ sturm_FE_b
  simp only [map_mul, map_sub, map_neg, map_pow, toLSQ_X,
    show toLSQ (5 : ℤ⟦X⟧) = 5 from map_ofNat toLSQ 5,
    show toLSQ (72 : ℤ⟦X⟧) = 72 from map_ofNat toLSQ 72,
    show toLSQ (150 : ℤ⟦X⟧) = 150 from map_ofNat toLSQ 150,
    show toLSQ (24 : ℤ⟦X⟧) = 24 from map_ofNat toLSQ 24] at hstA hstB
  have hq2 : qPow 1 ^ 2 = qPow 2 := by rw [sq, qPow_mul_qPow]; norm_num
  rw [hq2, ← lxi2_eq_p8, ← lxi2_sq_eq] at hstA hstB
  have hq2ne := qPow_ne_zero 2
  have h216A : toLSQ e_216A.eval = 3 * lP p8_NP1 * lP p8_NP2 * lxi2 ^ 2 + lP p8_ND1 * lP p8_ND2 := by
    simp only [e_216A, P8Expr.eval, lf_NP1, lf_NP2, lf_xi2_sq, lf_ND1, lf_ND2, map_add, map_mul,
      toLSQ_of_intCast, ← lxi2_sq_eq, lP]; ring
  have h216B : toLSQ e_216B.eval = lP p8_NP1 * lP p8_ND2 + 3 * lP p8_ND1 * lP p8_NP2 := by
    simp only [e_216B, P8Expr.eval, lf_NP1, lf_ND2, lf_ND1, lf_NP2, map_add, map_mul,
      toLSQ_of_intCast, lP]; ring
  have hPE : lpreE_J * lP p8_E30_s * lP p8_M4 =
      qPow 3 * toLSQ (E30 (-3) (-2) 3 8 3 3 (-2) (-2)) := by
    simp only [lpreE_J, lP, p8_E30_s, p8_M4, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil,
      add_zero, toLSQ_E30_eq, qPow_nat0, Int.cast_one, one_mul, zpow_zero, mul_one]
    have h1 := lJ_ne 1 (by decide); have h2 := lJ_ne 2 (by decide); have h3 := lJ_ne 3 (by decide)
    have h5 := lJ_ne 5 (by decide); have h6 := lJ_ne 6 (by decide); have h10 := lJ_ne 10 (by decide)
    have h15 := lJ_ne 15 (by decide); have h30 := lJ_ne 30 (by decide)
    dsimp only [lJ] at h1 h2 h3 h5 h6 h10 h15 h30
    simp only [Nat.cast_ofNat, zpow_neg, zpow_ofNat]; field_simp
  have hT1X := step2_T1.1; have hT1c := step2_T1.2
  have hF2X := step4_F2.1; have hF2c := step4_F2.2
  have hq13 : qPow 1 * qPow 3 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
  have hA' : -25 * toLSQ (E30 (-3) (-2) 3 8 3 3 (-2) (-2)) * lxi2 * (toLSQ e_216B.eval - toLSQ e_216A.eval) =
      72 * lP p8_MT1 * lP p8_M2 * (150 * lP p8_E4 * lP p8_M4 - lP p8_NPA) * lxi2 ^ 2 := by
    apply mul_left_cancel₀ hq2ne; dsimp only [lP] at hstA ⊢; linear_combination hstA
  have hB' : -25 * toLSQ (E30 (-3) (-2) 3 8 3 3 (-2) (-2)) * lxi2 * (toLSQ e_216A.eval - toLSQ e_216B.eval * lxi2 ^ 2) =
      -24 * lP p8_MT1 * lP p8_M2 * lP p8_NQA * lxi2 ^ 2 := by
    apply mul_left_cancel₀ hq2ne; dsimp only [lP] at hstB ⊢; linear_combination hstB
  have hne : 432 * qPow 4 * lP p8_MT1 * lP p8_M2 * lxi2 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (lsq_nat_ne 432 (by decide)) (qPow_ne_zero 4)) lMT1_ne) lM2_ne)
      (pow_ne_zero 2 lxi2_ne)
  have hprodX : (6 * lP p8_MT1 * lxi2 * lT1_X) * (36 * lP p8_M2 * lxi2 * lF2_X) =
      qPow 1 * (toLSQ e_216A.eval + toLSQ e_216B.eval * lxi2) := by
    rw [hT1X, hF2X, h216A, h216B]; ring
  have hprodC : (6 * lP p8_MT1 * lxi2 * lT1_chi) * (36 * lP p8_M2 * lxi2 * lF2_chi) =
      qPow 1 * (toLSQ e_216A.eval - toLSQ e_216B.eval * lxi2) := by
    rw [hT1c, hF2c, h216A, h216B]; ring
  exact step5_FE_alg hne hq13 hPE hA' hB'
    two_q4_one_add_v2 two_q4_one_add_v2_div_v2 hprodX hprodC


end LostNotebook.MockTheta.TenthOrder
