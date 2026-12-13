/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Dissect3M
public import LostNotebook.MockTheta.TenthOrder.Identities.Level15Eta
public import LostNotebook.MockTheta.TenthOrder.Identities.EtaPoly30

/-!
# Tenth-Order 3-Dissection Core for `X₁₀` and `χ₁₀` (`LN_p009_mt10_04`, `_03_corrected`)

1. Elementary `qPochhammerInf` factorizations:
   - `f(-q, -q⁵) = J₁ J₆² / (J₂ J₃)`, `f(q, q²) = J₂ J₃² / (J₁ J₆)`
   - `j(q; 10) j(q⁴; 10) = j(q; 5) ψ(q⁵)` and `j(q³; 10) j(q²; 10) = j(q²; 5) ψ(q⁵)`
2. Exact 3-dissections of `φ(-q)`, `ψ(q)`, `J₁ J₂`, and `J₅ J₁₀` (`m0_30, m1_30, m2_30`).
3. Exact 3-dissections and cubic norms of `j(q; 5)` and `j(q²; 5)`:
   - `(u₀³ - q u₁³) u₀ = j(q; 5) j(q²; 5)³`
   - `(v₀³ - q² v₂³) v₂ = j(q²; 5) j(q; 5)³`
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.BilateralTheta
open LostNotebook.Core.HickersonG LostNotebook.Core.ModularSturm LostNotebook.Wave3.Level5Dissections

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: Elementary `qPochhammerInf` & `fTheta` Factorizations -/

lemma qPochhammerInf_X_X2_mul_J2 (R : Type*) [CommRing R] :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2 = eulerProdPow R 1 := by
  have hm := qPochhammerInf_multisection (a := (X : R⟦X⟧)) (q := X)
    PowerSeries.constantCoeff_X (m := 2) (by decide)
  rw [show eulerProdPow R 1 = qPochhammerInf (X : R⟦X⟧) X by simp [eulerProdPow], hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
  have h2 : (X : R⟦X⟧) * X = X ^ 2 := (sq _).symm
  rw [h2]; rfl

lemma qPochhammerInf_negX_X_mul_J1 (R : Type*) [CommRing R] :
    qPochhammerInf (-X : R⟦X⟧) X * eulerProdPow R 1 = eulerProdPow R 2 := by
  have hdiff : ∀ (a : R⟦X⟧), a.constantCoeff = 0 →
      qPochhammerInf (-a) a * qPochhammerInf a a = qPochhammerInf (a ^ 2) (a ^ 2) := fun a ha ↦ by
    have hprod : ∀ n, qPochhammer (-a) a n * qPochhammer a a n = qPochhammer (a ^ 2) (a ^ 2) n := fun n ↦ by
      induction n with
      | zero => simp [qPochhammer]
      | succ n ih =>
        rw [qPochhammer_succ, qPochhammer_succ, qPochhammer_succ]
        calc (qPochhammer (-a) a n * (1 - -a * a ^ n)) * (qPochhammer a a n * (1 - a * a ^ n))
            = (qPochhammer (-a) a n * qPochhammer a a n) * (1 - (a * a ^ n) ^ 2) := by ring
          _ = qPochhammer (a ^ 2) (a ^ 2) n * (1 - a ^ 2 * (a ^ 2) ^ n) := by
                rw [ih, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
    ext d
    have hcc2 : (a ^ 2).constantCoeff = 0 := by simp [ha]
    have hN : (qPochhammerInf (-a) a * qPochhammerInf a a).coeff d =
        (qPochhammer (-a) a (d + 1) * qPochhammer a a (d + 1)).coeff d :=
      (coeff_mul_eq_of_forall_coeff_eq
        (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf ha (by omega))
        (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf ha (by omega))).symm
    rw [hN, hprod (d + 1), coeff_qPochhammer_eq_coeff_qPochhammerInf hcc2 (by omega)]
  simpa [eulerProdPow, pow_one] using hdiff (X : R⟦X⟧) PowerSeries.constantCoeff_X

lemma fTheta_neg_one_five_mul :
    fTheta (-X : ℤ⟦X⟧) (-(X ^ 5)) * eulerProdPow ℤ 2 * eulerProdPow ℤ 3 =
      eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 2 := by
  have hm := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧)) (q := X ^ 2)
    (by simp : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0) (m := 3) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one] at hm
  have h6 : ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 6 := by ring
  have h3 : (X : ℤ⟦X⟧) * X ^ 2 = X ^ 3 := by ring
  have h5 : (X : ℤ⟦X⟧) * (X ^ 2) ^ 2 = X ^ 5 := by ring
  rw [h6, h3, h5] at hm
  have h12 := qPochhammerInf_X_X2_mul_J2 ℤ
  have h36 : qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6) * eulerProdPow ℤ 6 = eulerProdPow ℤ 3 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) h12
    rw [map_mul, expand_qPochhammerInf (by decide) (by simp),
      PowerSeries.expand_X, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 1) (n := 3) (by decide) (by decide)] at h
    exact h
  unfold fTheta
  have hmul : (-X : ℤ⟦X⟧) * -(X ^ 5) = X ^ 6 := by ring
  rw [hmul, neg_neg, neg_neg, show qPochhammerInf ((X : ℤ⟦X⟧) ^ 6) (X ^ 6) = eulerProdPow ℤ 6 from rfl]
  calc qPochhammerInf X (X ^ 6) * qPochhammerInf (X ^ 5) (X ^ 6) * eulerProdPow ℤ 6 *
        eulerProdPow ℤ 2 * eulerProdPow ℤ 3
      = (qPochhammerInf X (X ^ 6) * qPochhammerInf (X ^ 3) (X ^ 6) * qPochhammerInf (X ^ 5) (X ^ 6)) *
          eulerProdPow ℤ 2 * eulerProdPow ℤ 6 ^ 2 := by rw [← h36]; ring
    _ = (qPochhammerInf X (X ^ 2) * eulerProdPow ℤ 2) * eulerProdPow ℤ 6 ^ 2 := by rw [← hm]
    _ = eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 2 := by rw [h12]

lemma fTheta_one_two_mul :
    fTheta (X : ℤ⟦X⟧) (X ^ 2) * eulerProdPow ℤ 1 * eulerProdPow ℤ 6 =
      eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 2 := by
  have hm := qPochhammerInf_multisection (a := (-X : ℤ⟦X⟧)) (q := X)
    PowerSeries.constantCoeff_X (m := 3) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one] at hm
  have h2 : (-X : ℤ⟦X⟧) * X = -(X ^ 2) := by ring
  have h3 : (-X : ℤ⟦X⟧) * X ^ 2 = -(X ^ 3) := by ring
  rw [h2, h3] at hm
  have h12 := qPochhammerInf_negX_X_mul_J1 ℤ
  have h36 : qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3) * eulerProdPow ℤ 3 = eulerProdPow ℤ 6 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) h12
    rw [map_mul, expand_qPochhammerInf (by decide) (by simp), map_neg, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (m := 1) (n := 3) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide)] at h
    exact h
  unfold fTheta
  have hmul : (X : ℤ⟦X⟧) * X ^ 2 = X ^ 3 := by ring
  rw [hmul, show qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 3) = eulerProdPow ℤ 3 from rfl]
  calc qPochhammerInf (-X) (X ^ 3) * qPochhammerInf (-(X ^ 2)) (X ^ 3) * eulerProdPow ℤ 3 *
        eulerProdPow ℤ 1 * eulerProdPow ℤ 6
      = (qPochhammerInf (-X) (X ^ 3) * qPochhammerInf (-(X ^ 2)) (X ^ 3) *
          qPochhammerInf (-(X ^ 3)) (X ^ 3)) * eulerProdPow ℤ 1 * eulerProdPow ℤ 3 ^ 2 := by
            rw [← h36]; ring
    _ = (qPochhammerInf (-X) X * eulerProdPow ℤ 1) * eulerProdPow ℤ 3 ^ 2 := by rw [← hm]
    _ = eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 2 := by rw [h12]

/-- `f(-q, -q⁹) * f(-q⁴, -q⁶) = f(-q, -q⁴) * ψ(q⁵)`. -/
lemma fTheta_1_10_mul_4_10 :
    fTheta (-X : ℤ⟦X⟧) (-(X ^ 9)) * fTheta (-(X ^ 4)) (-(X ^ 6)) =
      fTheta (-X) (-(X ^ 4)) * (ramanujanPsi ℤ).expand 5 (by decide) := by
  have hm1 := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧)) (q := X ^ 5)
    (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0) (m := 2) (by decide)
  have hm4 := qPochhammerInf_multisection (a := ((X : ℤ⟦X⟧) ^ 4)) (q := X ^ 5)
    (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0) (m := 2) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one] at hm1 hm4
  have h10 : ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 := by ring
  have h6 : (X : ℤ⟦X⟧) * X ^ 5 = X ^ 6 := by ring
  have h9 : (X : ℤ⟦X⟧) ^ 4 * X ^ 5 = X ^ 9 := by ring
  rw [h10, h6] at hm1; rw [h10, h9] at hm4
  have hpsi5 : eulerProdPow ℤ 5 * (ramanujanPsi ℤ).expand 5 (by decide) = eulerProdPow ℤ 10 ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] using h
  apply (isUnit_eulerProdPow ℤ (k := 5) (by decide)).mul_left_cancel
  unfold fTheta
  have he1 : (-X : ℤ⟦X⟧) * -(X ^ 9) = X ^ 10 := by ring
  have he4 : (-(X : ℤ⟦X⟧) ^ 4) * -(X ^ 6) = X ^ 10 := by ring
  have he5 : (-X : ℤ⟦X⟧) * -(X ^ 4) = X ^ 5 := by ring
  rw [he1, he4, he5]
  simp only [neg_neg]
  rw [show qPochhammerInf ((X : ℤ⟦X⟧) ^ 10) (X ^ 10) = eulerProdPow ℤ 10 from rfl,
    show qPochhammerInf ((X : ℤ⟦X⟧) ^ 5) (X ^ 5) = eulerProdPow ℤ 5 from rfl, hm1, hm4]
  calc eulerProdPow ℤ 5 *
        (qPochhammerInf X (X ^ 10) * qPochhammerInf (X ^ 9) (X ^ 10) * eulerProdPow ℤ 10 *
          (qPochhammerInf (X ^ 4) (X ^ 10) * qPochhammerInf (X ^ 6) (X ^ 10) * eulerProdPow ℤ 10))
      = qPochhammerInf X (X ^ 10) * qPochhammerInf (X ^ 6) (X ^ 10) *
          (qPochhammerInf (X ^ 4) (X ^ 10) * qPochhammerInf (X ^ 9) (X ^ 10)) *
          eulerProdPow ℤ 5 * eulerProdPow ℤ 10 ^ 2 := by ring
    _ = _ := by rw [← hpsi5]; ring

/-- `f(-q³, -q⁷) * f(-q², -q⁸) = f(-q², -q³) * ψ(q⁵)`. -/
lemma fTheta_3_10_mul_2_10 :
    fTheta (-(X ^ 3) : ℤ⟦X⟧) (-(X ^ 7)) * fTheta (-(X ^ 2)) (-(X ^ 8)) =
      fTheta (-(X ^ 2)) (-(X ^ 3)) * (ramanujanPsi ℤ).expand 5 (by decide) := by
  have hm2 := qPochhammerInf_multisection (a := ((X : ℤ⟦X⟧) ^ 2)) (q := X ^ 5)
    (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0) (m := 2) (by decide)
  have hm3 := qPochhammerInf_multisection (a := ((X : ℤ⟦X⟧) ^ 3)) (q := X ^ 5)
    (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0) (m := 2) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one] at hm2 hm3
  have h10 : ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 := by ring
  have h7 : (X : ℤ⟦X⟧) ^ 2 * X ^ 5 = X ^ 7 := by ring
  have h8 : (X : ℤ⟦X⟧) ^ 3 * X ^ 5 = X ^ 8 := by ring
  rw [h10, h7] at hm2; rw [h10, h8] at hm3
  have hpsi5 : eulerProdPow ℤ 5 * (ramanujanPsi ℤ).expand 5 (by decide) = eulerProdPow ℤ 10 ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] using h
  apply (isUnit_eulerProdPow ℤ (k := 5) (by decide)).mul_left_cancel
  unfold fTheta
  have he3 : (-(X : ℤ⟦X⟧) ^ 3) * -(X ^ 7) = X ^ 10 := by ring
  have he2 : (-(X : ℤ⟦X⟧) ^ 2) * -(X ^ 8) = X ^ 10 := by ring
  have he5 : (-(X : ℤ⟦X⟧) ^ 2) * -(X ^ 3) = X ^ 5 := by ring
  rw [he3, he2, he5]
  simp only [neg_neg]
  rw [show qPochhammerInf ((X : ℤ⟦X⟧) ^ 10) (X ^ 10) = eulerProdPow ℤ 10 from rfl,
    show qPochhammerInf ((X : ℤ⟦X⟧) ^ 5) (X ^ 5) = eulerProdPow ℤ 5 from rfl, hm2, hm3]
  calc eulerProdPow ℤ 5 *
        (qPochhammerInf (X ^ 3) (X ^ 10) * qPochhammerInf (X ^ 7) (X ^ 10) * eulerProdPow ℤ 10 *
          (qPochhammerInf (X ^ 2) (X ^ 10) * qPochhammerInf (X ^ 8) (X ^ 10) * eulerProdPow ℤ 10))
      = qPochhammerInf (X ^ 2) (X ^ 10) * qPochhammerInf (X ^ 7) (X ^ 10) *
          (qPochhammerInf (X ^ 3) (X ^ 10) * qPochhammerInf (X ^ 8) (X ^ 10)) *
          eulerProdPow ℤ 5 * eulerProdPow ℤ 10 ^ 2 := by ring
    _ = _ := by rw [← hpsi5]; ring

private lemma fTheta_eq_fo (a b : ℤ⟦X⟧) :
    LostNotebook.MockTheta.FifthOrderConjectures.fTheta a b = fTheta a b := rfl

lemma jTheta_1_10_mul_4_10 :
    2 * jTheta 1 1 10 (by omega) * jTheta 1 4 10 (by omega) =
      jTheta 1 1 5 (by omega) * jTheta (-1) 0 5 (by omega) := by
  have h := congrArg (fun f : ℤ⟦X⟧ ↦ (2 : LSQ) * toLSQ f) fTheta_1_10_mul_4_10
  simp only [map_mul] at h
  have h1 : jTheta 1 1 10 (by omega) = toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 9))) := by
    simpa [fTheta_eq_fo] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 10) (by decide) (by decide)
  have h4 : jTheta 1 4 10 (by omega) = toLSQ (fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 6))) := by
    simpa [fTheta_eq_fo] using jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
  have h15 : jTheta 1 1 5 (by omega) = toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))) := by
    simpa [fTheta_eq_fo] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
  have hpsi : jTheta (-1) 0 5 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 5 (by decide)) := by
    simpa using jTheta_psi (k := 5) (by decide)
  rw [h1, h4, h15, hpsi]; linear_combination h

lemma jTheta_3_10_mul_2_10 :
    2 * jTheta 1 3 10 (by omega) * jTheta 1 2 10 (by omega) =
      jTheta 1 2 5 (by omega) * jTheta (-1) 0 5 (by omega) := by
  have h := congrArg (fun f : ℤ⟦X⟧ ↦ (2 : LSQ) * toLSQ f) fTheta_3_10_mul_2_10
  simp only [map_mul] at h
  have h3 : jTheta 1 3 10 (by omega) = toLSQ (fTheta (-(X ^ 3) : ℤ⟦X⟧) (-(X ^ 7))) := by
    simpa [fTheta_eq_fo] using jTheta_one_eq_toLSQ_fTheta (a := 3) (Q := 10) (by decide) (by decide)
  have h2 : jTheta 1 2 10 (by omega) = toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 8))) := by
    simpa [fTheta_eq_fo] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
  have h25 : jTheta 1 2 5 (by omega) = toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3))) := by
    simpa [fTheta_eq_fo] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
  have hpsi : jTheta (-1) 0 5 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 5 (by decide)) := by
    simpa using jTheta_psi (k := 5) (by decide)
  rw [h3, h2, h25, hpsi]; linear_combination h

/-! ### Section 2: Exact 3-Dissections of `φ(-q)`, `ψ(q)`, `J₁ J₂`, and `J₅ J₁₀` -/

private lemma two_mul_jtpPowExp_eq {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    2 * (jtpPowExp k r m : ℤ) = (k : ℤ) * m ^ 2 + ((k : ℤ) - 2 * (r : ℤ)) * m := by
  rw [jtpPowExp_cast hr0 hrk m]
  have ht := two_mul_triInt m
  calc 2 * ((k : ℤ) * (triInt m : ℤ) - (r : ℤ) * m)
      = (k : ℤ) * (2 * (triInt m : ℤ)) - 2 * (r : ℤ) * m := by ring
    _ = (k : ℤ) * (m * (m + 1)) - 2 * (r : ℤ) * m := by rw [ht]
    _ = (k : ℤ) * m ^ 2 + ((k : ℤ) - 2 * (r : ℤ)) * m := by ring

private lemma int_negOnePow_eq_neg_one_pow_natAbs (m : ℤ) :
    (m.negOnePow : ℤ) = (-1 : ℤ) ^ m.natAbs := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k).natAbs := ⟨k.natAbs, by omega⟩
    rw [Int.negOnePow_even _ ⟨k, rfl⟩, hev.neg_one_pow]; rfl
  · have hodd : Odd (2 * k + 1).natAbs := ⟨(2 * k + 1).natAbs / 2, by omega⟩
    rw [Int.negOnePow_odd _ ⟨k, rfl⟩, hodd.neg_one_pow]; rfl

private lemma coeff_jtpPowSeries_finsum {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (d : ℕ) :
    (jtpPowSeries ℤ k r).coeff d =
      ∑ᶠ m : ℤ, if jtpPowExp k r m = d then (-1 : ℤ) ^ m.natAbs else 0 := by
  unfold jtpPowSeries; rw [PowerSeries.coeff_mk]
  have hsub : (fun m : ℤ ↦ if jtpPowExp k r m = d then (-1 : ℤ) ^ m.natAbs else 0).support ⊆
      (Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ) : Set ℤ) := by
    intro m hm; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hm
    simp only [Finset.coe_Icc, Set.mem_Icc]
    have hle : m.natAbs ≤ d + 1 := by
      by_contra hgt; have := jtpPowExp_gt_of_natAbs_gt hr0 hrk (d := d) (m := m) (by omega)
      exact absurd hm.1 (by omega)
    omega
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : jtpPowExp k r m = d
  · rw [ite_eq_left h, ite_eq_left h]; exact_mod_cast int_negOnePow_eq_neg_one_pow_natAbs m
  · rw [ite_eq_right h, ite_eq_right h]

private lemma coeff_jtpPosPowSeries_finsum {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (d : ℕ) :
    (jtpPosPowSeries ℤ k r).coeff d =
      ∑ᶠ m : ℤ, if jtpPowExp k r m = d then (1 : ℤ) else 0 := by
  have hf := congrArg (PowerSeries.coeff d) (fTheta_pos_eq_theta1D hr0 hrk)
  rw [jacobi_triple_product_pos_pow ℤ hr0 hrk] at hf
  rw [hf, LostNotebook.Core.BilateralTheta.theta1D, PowerSeries.coeff_mk]
  have hsub : (fun m : ℤ ↦ if jtpPowExp k r m = d then (1 : ℤ) else 0).support ⊆
      (Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ) : Set ℤ) := by
    intro m hm; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hm
    simp only [Finset.coe_Icc, Set.mem_Icc]
    have hle : m.natAbs ≤ d + 1 := by
      by_contra hgt; have := jtpPowExp_gt_of_natAbs_gt hr0 hrk (d := d) (m := m) (by omega)
      exact absurd hm.1 (by omega)
    omega
  rw [finsum_eq_sum_of_support_subset _ hsub]

private lemma expand_expand_ps {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (f : ℤ⟦X⟧) :
    (f.expand a ha).expand b hb = f.expand (a * b) (mul_ne_zero ha hb) := by
  ext n; by_cases h : (a * b) ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [show a * b * k = b * (a * k) by ring, PowerSeries.coeff_expand_mul b hb,
      PowerSeries.coeff_expand_mul a ha, show b * (a * k) = a * b * k by ring,
      PowerSeries.coeff_expand_mul (a * b) (mul_ne_zero ha hb)]
  · rw [PowerSeries.coeff_expand_of_not_dvd (a * b) (mul_ne_zero ha hb) _ h]
    by_cases hb' : b ∣ n
    · obtain ⟨m, rfl⟩ := hb'
      rw [PowerSeries.coeff_expand_mul b hb, PowerSeries.coeff_expand_of_not_dvd a ha _ fun ⟨k, hk⟩ ↦
        h ⟨k, by rw [hk]; ring⟩]
    · rw [PowerSeries.coeff_expand_of_not_dvd b hb _ hb']

private lemma finsum_neg_int (f : ℤ → ℤ) : (∑ᶠ k : ℤ, -f k) = -(∑ᶠ k : ℤ, f k) := by
  have hsupp : (fun k : ℤ ↦ -f k).support = f.support := by ext k; simp
  by_cases hf : f.support.Finite
  · have hfn : (fun k : ℤ ↦ -f k).support.Finite := by rwa [hsupp]
    rw [finsum_eq_sum _ hfn, finsum_eq_sum _ hf, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr (by ext k; simp [hsupp]) fun _ _ ↦ rfl
  · have hfn : ¬ (fun k : ℤ ↦ -f k).support.Finite := by rwa [hsupp]
    rw [finsum_of_infinite_support hfn, finsum_of_infinite_support hf, neg_zero]

private lemma finsum_comp_neg_int (f : ℤ → ℤ) : (∑ᶠ k : ℤ, f (-k)) = ∑ᶠ k : ℤ, f k := by
  have hsupp : (fun k : ℤ ↦ f (-k)).support = (Equiv.neg ℤ) ⁻¹' f.support := by ext k; simp
  by_cases hf : f.support.Finite
  · have hfn : (fun k : ℤ ↦ f (-k)).support.Finite := by
      rw [hsupp]; exact hf.preimage (Equiv.neg ℤ).injective.injOn
    rw [finsum_eq_sum _ hfn, finsum_eq_sum _ hf]
    exact Finset.sum_equiv (Equiv.neg ℤ) (fun x ↦ by simp [hsupp]) (fun _ _ ↦ rfl)
  · have hfn : ¬ (fun k : ℤ ↦ f (-k)).support.Finite := by
      intro h; apply hf
      have : f.support = (Equiv.neg ℤ) ⁻¹' (fun k : ℤ ↦ f (-k)).support := by ext k; simp
      rw [this]; exact h.preimage (Equiv.neg ℤ).injective.injOn
    rw [finsum_of_infinite_support hfn, finsum_of_infinite_support hf]

lemma ramanujanPhi_neg_dissect3 :
    negSubst ℤ (ramanujanPhi ℤ) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide) -
        2 * X * (fTheta (-X) (-(X ^ 5))).expand 3 (by decide) := by
  have hf : fTheta (-X : ℤ⟦X⟧) (-(X ^ 5)) = jtpPowSeries ℤ 6 1 := by
    simpa [pow_one] using jacobi_triple_product_neg_pow ℤ (k := 6) (r := 1) (by decide) (by decide)
  rw [hf]
  ext n
  rw [map_sub, coeff_negSubst, coeff_ramanujanPhi]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · -- n ≡ 0 (mod 3): second term is 0; square iff 9 ∣ n and (n/9) is square
    have hsec : (2 * (X : ℤ⟦X⟧) * (jtpPowSeries ℤ 6 1).expand 3 (by decide)).coeff n = 0 := by
      rw [show 2 * (X : ℤ⟦X⟧) * (jtpPowSeries ℤ 6 1).expand 3 (by decide) =
          X * (2 * (jtpPowSeries ℤ 6 1).expand 3 (by decide)) by ring]
      cases n with
      | zero => simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul,
          show (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) from rfl, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega), mul_zero]
    rw [hsec, sub_zero]
    by_cases h9 : 9 ∣ n
    · obtain ⟨k, rfl⟩ := h9
      rw [PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_ramanujanPhi]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hne9 : 9 * k ≠ 0 := by omega
        rw [ite_eq_right hne9, ite_eq_right hk0]
        have hiff : IsSquare (9 * k) ↔ IsSquare k := by
          constructor
          · rintro ⟨t, ht⟩
            have ht3 : 3 ∣ t :=
              Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) ⟨3 * k, by rw [sq]; linarith⟩
            obtain ⟨m, rfl⟩ := ht3
            exact ⟨m, by nlinarith⟩
          · rintro ⟨m, rfl⟩; exact ⟨3 * m, by ring⟩
        by_cases hsq : IsSquare k
        · rw [ite_eq_left (hiff.mpr hsq), ite_eq_left hsq]
          have hs : (-1 : ℤ) ^ (9 * k) = (-1 : ℤ) ^ k := by
            rw [show 9 * k = k + 2 * (4 * k) by ring, pow_add, pow_mul,
              show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one]
          rw [hs]
        · rw [ite_eq_right (fun hc ↦ hsq (hiff.mp hc)), ite_eq_right hsq, mul_zero, mul_zero]
    · rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ h9]
      have hne0 : n ≠ 0 := fun hc ↦ h9 (hc ▸ dvd_zero 9)
      have hnsq : ¬ IsSquare n := by
        rintro ⟨t, ht⟩
        have ht3 : 3 ∣ t :=
          Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) ⟨n / 3, by rw [sq, ← ht]; omega⟩
        obtain ⟨m, rfl⟩ := ht3
        exact h9 ⟨m * m, by nlinarith⟩
      rw [ite_eq_right hne0, ite_eq_right hnsq, mul_zero]
  · -- n = 3 * k + 1: first term is 0; square iff k = 3 m^2 + 2 m for some m : ℤ
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by omega), zero_sub,
      show 2 * (X : ℤ⟦X⟧) * (jtpPowSeries ℤ 6 1).expand 3 (by decide) =
        X * (2 * (jtpPowSeries ℤ 6 1).expand 3 (by decide)) by ring,
      PowerSeries.coeff_succ_X_mul,
      show (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) from rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_expand_mul, coeff_jtpPowSeries_finsum (by decide) (by decide),
      ite_eq_right (by omega : 3 * k + 1 ≠ 0)]
    have hiff : IsSquare (3 * k + 1) ↔ ∃ m : ℤ, jtpPowExp 6 1 m = k := by
      constructor
      · rintro ⟨t, ht⟩
        have ht3 : t % 3 = 1 ∨ t % 3 = 2 := by
          have hm3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
          have hsq : (t * t) % 3 = (t % 3 * (t % 3)) % 3 := Nat.mul_mod t t 3
          rw [← ht] at hsq
          rcases hm3 with h | h | h
          · rw [h] at hsq; omega
          · exact Or.inl h
          · exact Or.inr h
        rcases ht3 with h1' | h2'
        · set m : ℤ := ((t / 3 : ℕ) : ℤ)
          refine ⟨m, ?_⟩
          have hc := two_mul_jtpPowExp_eq (k := 6) (r := 1) (by decide) (by decide) m
          have hc' : 2 * (jtpPowExp 6 1 m : ℤ) = 6 * m ^ 2 + 4 * m := by push_cast at hc; linarith
          have ht_eq : (t : ℤ) = 3 * m + 1 := by omega
          have ht2 : (t : ℤ) * t = 3 * k + 1 := by exact_mod_cast ht.symm
          exact_mod_cast (show (jtpPowExp 6 1 m : ℤ) = k by nlinarith)
        · set m : ℤ := -((t / 3 + 1 : ℕ) : ℤ)
          refine ⟨m, ?_⟩
          have hc := two_mul_jtpPowExp_eq (k := 6) (r := 1) (by decide) (by decide) m
          have hc' : 2 * (jtpPowExp 6 1 m : ℤ) = 6 * m ^ 2 + 4 * m := by push_cast at hc; linarith
          have ht_eq : (t : ℤ) = -3 * m - 1 := by omega
          have ht2 : (t : ℤ) * t = 3 * k + 1 := by exact_mod_cast ht.symm
          exact_mod_cast (show (jtpPowExp 6 1 m : ℤ) = k by nlinarith)
      · rintro ⟨m, hm⟩
        have hc := two_mul_jtpPowExp_eq (k := 6) (r := 1) (by decide) (by decide) m
        norm_num [hm] at hc
        have hsqZ : (3 * m + 1) ^ 2 = 3 * (k : ℤ) + 1 := by linarith
        refine ⟨(3 * m + 1).natAbs, ?_⟩
        zify; rw [← sq, sq_abs]; linarith
    by_cases hex : ∃ m : ℤ, jtpPowExp 6 1 m = k
    · rw [ite_eq_left (hiff.mpr hex)]
      obtain ⟨m, hm⟩ := hex
      have huniq : ∀ m' : ℤ, jtpPowExp 6 1 m' = k → m' = m := fun m' hm' ↦ by
        have hc1 := two_mul_jtpPowExp_eq (k := 6) (r := 1) (by decide) (by decide) m
        have hc2 := two_mul_jtpPowExp_eq (k := 6) (r := 1) (by decide) (by decide) m'
        norm_num [hm] at hc1; norm_num [hm'] at hc2
        have hsq : (3 * m' + 1) ^ 2 = (3 * m + 1) ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> omega
      rw [finsum_eq_single _ m fun m' hm' ↦ ite_eq_right fun hc ↦ hm' (huniq m' hc), ite_eq_left hm]
      have hpar : (-1 : ℤ) ^ (3 * k + 1) = -(-1 : ℤ) ^ m.natAbs := by
        have hc := two_mul_jtpPowExp_eq (k := 6) (r := 1) (by decide) (by decide) m
        norm_num [hm] at hc
        have hk_eq : (k : ℤ) = 3 * m ^ 2 + 2 * m := by linarith
        have h1 : (3 * k + 1) % 2 = (m.natAbs + 1) % 2 := by
          have h2 : (m.natAbs : ℤ) % 2 = m % 2 := by
            cases Int.natAbs_eq m with
            | inl h => rw [← h]
            | inr h => omega
          have hev_diff : ∃ t : ℤ, 3 * m ^ 2 + 2 * m - m = 2 * t := by
            rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · exact ⟨r * (6 * r + 1), by ring⟩
            · exact ⟨(2 * r + 1) * (3 * r + 2), by ring⟩
          obtain ⟨t, ht⟩ := hev_diff
          have : ((3 * k + 1 : ℕ) : ℤ) % 2 = (m + 1) % 2 := by
            push_cast; rw [hk_eq]; omega
          omega
        rcases Nat.even_or_odd m.natAbs with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hodd : Odd (3 * k + 1) := ⟨(3 * k + 1) / 2, by omega⟩
          rw [hodd.neg_one_pow, show m.natAbs = 2 * r by omega, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]
        · have hev : Even (3 * k + 1) := ⟨(3 * k + 1) / 2, by omega⟩
          rw [hev.neg_one_pow, hr, pow_succ, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]; norm_num
      rw [hpar]; ring
    · rw [ite_eq_right (fun hc ↦ hex (hiff.mp hc)), mul_zero,
        finsum_eq_zero_of_forall_eq_zero fun m ↦ ite_eq_right fun hc ↦ hex ⟨m, hc⟩, mul_zero, neg_zero]
  · -- n ≡ 2 (mod 3): both sides are 0
    have hnsq : ¬ IsSquare n := by
      rintro ⟨t, ht⟩
      have hm3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      have hsq : (t * t) % 3 = (t % 3 * (t % 3)) % 3 := Nat.mul_mod t t 3
      rw [← ht] at hsq
      rcases hm3 with h | h | h <;> (rw [h] at hsq; omega)
    rw [ite_eq_right (by omega : n ≠ 0), ite_eq_right hnsq, mul_zero,
      PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by omega),
      show 2 * (X : ℤ⟦X⟧) * (jtpPowSeries ℤ 6 1).expand 3 (by decide) =
        X * (2 * (jtpPowSeries ℤ 6 1).expand 3 (by decide)) by ring]
    cases n with
    | zero => omega
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, show (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) from rfl,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
        mul_zero, sub_zero]

lemma ramanujanPsi_dissect3 :
    ramanujanPsi ℤ =
      (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide) +
        X * (ramanujanPsi ℤ).expand 9 (by decide) := by
  have hf : fTheta (X : ℤ⟦X⟧) (X ^ 2) = jtpPosPowSeries ℤ 3 1 := by
    simpa [pow_one] using jacobi_triple_product_pos_pow ℤ (k := 3) (r := 1) (by decide) (by decide)
  rw [hf]
  ext n
  rw [map_add, coeff_ramanujanPsi]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have hsec : ((X : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 9 (by decide)).coeff (3 * k) = 0 := by
      cases k with
      | zero => simp
      | succ k' =>
        rw [show 3 * (k' + 1) = (3 * k' + 2) + 1 by ring, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by omega)]
    rw [hsec, add_zero, PowerSeries.coeff_expand_mul, coeff_jtpPosPowSeries_finsum (by decide) (by decide)]
    have hiff : (∃ j : ℕ, triNat j = 3 * k) ↔ ∃ m : ℤ, jtpPowExp 3 1 m = k := by
      constructor
      · rintro ⟨j, hj⟩
        have h2j := Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd
        have hmul : j * (j + 1) = 6 * k := by unfold triNat at hj; omega
        have hj3 : j % 3 = 0 ∨ j % 3 = 2 := by
          have hm3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
          have hpr : (j * (j + 1)) % 3 = ((j % 3) * ((j + 1) % 3)) % 3 := Nat.mul_mod j (j + 1) 3
          rw [hmul] at hpr
          rcases hm3 with h | h | h
          · exact Or.inl h
          · rw [h, show (j + 1) % 3 = 2 by omega] at hpr; omega
          · exact Or.inr h
        rcases hj3 with h0' | h2'
        · set m : ℤ := ((j / 3 : ℕ) : ℤ)
          refine ⟨m, ?_⟩
          have hc := two_mul_jtpPowExp_eq (k := 3) (r := 1) (by decide) (by decide) m
          have hc' : 2 * (jtpPowExp 3 1 m : ℤ) = 3 * m ^ 2 + m := by push_cast at hc; linarith
          have hj_eq : (j : ℤ) = 3 * m := by omega
          have hmulZ : (j : ℤ) * (j + 1) = 6 * k := by exact_mod_cast hmul
          exact_mod_cast (show (jtpPowExp 3 1 m : ℤ) = k by nlinarith)
        · set m : ℤ := -((j / 3 + 1 : ℕ) : ℤ)
          refine ⟨m, ?_⟩
          have hc := two_mul_jtpPowExp_eq (k := 3) (r := 1) (by decide) (by decide) m
          have hc' : 2 * (jtpPowExp 3 1 m : ℤ) = 3 * m ^ 2 + m := by push_cast at hc; linarith
          have hj_eq : (j : ℤ) = -3 * m - 1 := by omega
          have hmulZ : (j : ℤ) * (j + 1) = 6 * k := by exact_mod_cast hmul
          exact_mod_cast (show (jtpPowExp 3 1 m : ℤ) = k by nlinarith)
      · rintro ⟨m, hm⟩
        have hc := two_mul_jtpPowExp_eq (k := 3) (r := 1) (by decide) (by decide) m
        norm_num [hm] at hc
        have hkZ : (3 * m) * (3 * m + 1) = 6 * (k : ℤ) := by linarith
        by_cases hm0 : 0 ≤ m
        · refine ⟨m.toNat * 3, ?_⟩
          have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
          unfold triNat
          have h2j := Nat.div_mul_cancel (Nat.even_mul_succ_self (m.toNat * 3)).two_dvd
          have hmulN : (m.toNat * 3) * (m.toNat * 3 + 1) = 6 * k := by
            exact_mod_cast (show ((m.toNat * 3 : ℕ) : ℤ) * ((m.toNat * 3 + 1 : ℕ) : ℤ) = 6 * k by
              push_cast; rw [hm_eq]; linarith)
          omega
        · refine ⟨((-m).toNat * 3 - 1), ?_⟩
          have hm_pos : 0 < (-m).toNat := by omega
          have hm_eq : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
          unfold triNat
          have h2j := Nat.div_mul_cancel (Nat.even_mul_succ_self ((-m).toNat * 3 - 1)).two_dvd
          have hcast : (((-m).toNat * 3 - 1 : ℕ) : ℤ) = -3 * m - 1 := by omega
          have hcast2 : (((-m).toNat * 3 - 1 + 1 : ℕ) : ℤ) = -3 * m := by omega
          have hmulN : ((-m).toNat * 3 - 1) * ((-m).toNat * 3 - 1 + 1) = 6 * k := by
            exact_mod_cast (show (((-m).toNat * 3 - 1 : ℕ) : ℤ) * (((-m).toNat * 3 - 1 + 1 : ℕ) : ℤ) = 6 * k by
              rw [hcast, hcast2]; linarith)
          omega
    by_cases hex : ∃ m : ℤ, jtpPowExp 3 1 m = k
    · rw [ite_eq_left (hiff.mpr hex)]
      obtain ⟨m, hm⟩ := hex
      have huniq : ∀ m' : ℤ, jtpPowExp 3 1 m' = k → m' = m := fun m' hm' ↦ by
        have hc1 := two_mul_jtpPowExp_eq (k := 3) (r := 1) (by decide) (by decide) m
        have hc2 := two_mul_jtpPowExp_eq (k := 3) (r := 1) (by decide) (by decide) m'
        norm_num [hm] at hc1; norm_num [hm'] at hc2
        have hsq : (6 * m' + 1) ^ 2 = (6 * m + 1) ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> omega
      rw [finsum_eq_single _ m fun m' hm' ↦ ite_eq_right fun hc ↦ hm' (huniq m' hc), ite_eq_left hm]
    · rw [ite_eq_right (fun hc ↦ hex (hiff.mp hc)),
        finsum_eq_zero_of_forall_eq_zero fun m ↦ ite_eq_right fun hc ↦ hex ⟨m, hc⟩]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega), zero_add,
      PowerSeries.coeff_succ_X_mul]
    by_cases h9 : 9 ∣ 3 * k
    · obtain ⟨j, hj⟩ := h9
      have hkj : k = 3 * j := by omega
      subst hkj
      rw [show 3 * (3 * j) = 9 * j by ring, PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
      have hiff : (∃ m : ℕ, triNat m = 9 * j + 1) ↔ ∃ r : ℕ, triNat r = j := by
        simp only [triNat]
        constructor
        · rintro ⟨m, hm⟩
          have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
          have hmul : m * (m + 1) = 18 * j + 2 := by omega
          have hm1 : m % 3 = 1 := by
            have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
            have hpr : (m * (m + 1)) % 3 = ((m % 3) * ((m + 1) % 3)) % 3 := Nat.mul_mod m (m + 1) 3
            rw [hmul] at hpr
            rcases hm3 with h | h | h
            · rw [h, show (m + 1) % 3 = 1 by omega] at hpr; omega
            · exact h
            · rw [h, show (m + 1) % 3 = 0 by omega] at hpr; omega
          refine ⟨m / 3, ?_⟩
          have h2' := Nat.div_mul_cancel (Nat.even_mul_succ_self (m / 3)).two_dvd
          have hm_eq : m = 3 * (m / 3) + 1 := by omega
          rw [hm_eq] at hmul
          have : (m / 3) * (m / 3 + 1) = 2 * j := by nlinarith
          omega
        · rintro ⟨r, hr⟩
          refine ⟨3 * r + 1, ?_⟩
          have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self r).two_dvd
          have h2' := Nat.div_mul_cancel (Nat.even_mul_succ_self (3 * r + 1)).two_dvd
          have : (3 * r + 1) * (3 * r + 1 + 1) = 9 * (r * (r + 1)) + 2 := by ring
          omega
      by_cases h : ∃ r : ℕ, triNat r = j
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hc ↦ h (hiff.mp hc)), ite_eq_right h]
    · rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ h9]
      have hne : ¬ ∃ m : ℕ, triNat m = 3 * k + 1 := by
        simp only [triNat]
        rintro ⟨m, hm⟩
        have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
        have hmul : m * (m + 1) = 6 * k + 2 := by omega
        have hm1 : m % 3 = 1 := by
          have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          have hpr : (m * (m + 1)) % 3 = ((m % 3) * ((m + 1) % 3)) % 3 := Nat.mul_mod m (m + 1) 3
          rw [hmul] at hpr
          rcases hm3 with h | h | h
          · rw [h, show (m + 1) % 3 = 1 by omega] at hpr; omega
          · exact h
          · rw [h, show (m + 1) % 3 = 0 by omega] at hpr; omega
        obtain ⟨r, rfl⟩ : ∃ r, m = 3 * r + 1 := ⟨m / 3, by omega⟩
        have h2' := Nat.div_mul_cancel (Nat.even_mul_succ_self r).two_dvd
        have : 9 * (r * (r + 1)) + 2 = 6 * k + 2 := by nlinarith
        exact h9 ⟨r * (r + 1) / 2, by omega⟩
      rw [ite_eq_right hne]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega), zero_add,
      PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by omega)]
    have hne : ¬ ∃ m : ℕ, triNat m = 3 * k + 2 := by
      simp only [triNat]
      rintro ⟨m, hm⟩
      have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
      have hmul : m * (m + 1) = 6 * k + 4 := by omega
      have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      have hpr : (m * (m + 1)) % 3 = ((m % 3) * ((m + 1) % 3)) % 3 := Nat.mul_mod m (m + 1) 3
      rw [hmul] at hpr
      rcases hm3 with h | h | h
      · rw [h, show (m + 1) % 3 = 1 by omega] at hpr; omega
      · rw [h, show (m + 1) % 3 = 2 by omega] at hpr; omega
      · rw [h, show (m + 1) % 3 = 0 by omega] at hpr; omega
    rw [ite_eq_right hne]

/-- Exact 3-dissection of `J₅ J₁₀` in `E30` form:
`J₅ J₁₀ = m₀(q³) + q m₁(q³) + q² m₂(q³)`. -/
noncomputable def m0_30 : ℤ⟦X⟧ := E30 0 0 0 (-1) 0 1 4 (-2)
noncomputable def m1_30 : ℤ⟦X⟧ := -2 * X ^ 3 * E30 0 0 0 1 0 (-1) (-2) 4
noncomputable def m2_30 : ℤ⟦X⟧ := -X * E30 0 0 0 0 0 0 1 1

lemma eulerProdPow_5_mul_10_dissect3 :
    eulerProdPow ℤ 5 * eulerProdPow ℤ 10 =
      m0_30.expand 3 (by decide) + X * m1_30.expand 3 (by decide) + X ^ 2 * m2_30.expand 3 (by decide) := by
  -- First prove the `J₁ J₂` 3-dissection!
  let d0 : ℤ⟦X⟧ := E30 (-1) 1 4 0 (-2) 0 0 0
  let d1 : ℤ⟦X⟧ := -E30 0 0 1 0 1 0 0 0
  let d2 : ℤ⟦X⟧ := -2 * E30 1 (-1) (-2) 0 4 0 0 0
  have h12 : eulerProdPow ℤ 1 * eulerProdPow ℤ 2 =
      d0.expand 3 (by decide) + X * d1.expand 3 (by decide) + X ^ 2 * d2.expand 3 (by decide) := by
    have hphi : negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2 = eulerProdPow ℤ 1 ^ 2 := by
      simpa [eulerProdPow_one] using negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ
    have hpsi : ramanujanPsi ℤ * eulerProdPow ℤ 1 = eulerProdPow ℤ 2 ^ 2 := by
      rw [mul_comm]; simpa [eulerProdPow_one] using ramanujanPsi_mul_eulerProd ℤ
    have hprod : negSubst ℤ (ramanujanPhi ℤ) * ramanujanPsi ℤ = eulerProdPow ℤ 1 * eulerProdPow ℤ 2 := by
      apply ((isUnit_eulerProdPow ℤ (k := 1) (by decide)).mul
        (isUnit_eulerProdPow ℤ (k := 2) (by decide))).mul_left_cancel
      calc eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * (negSubst ℤ (ramanujanPhi ℤ) * ramanujanPsi ℤ)
          = (negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2) * (ramanujanPsi ℤ * eulerProdPow ℤ 1) := by ring
        _ = eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 2 ^ 2 := by rw [hphi, hpsi]
        _ = _ := by ring
    have hphi3 : (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6 = eulerProdPow ℤ 3 ^ 2 := by
      have h := congrArg (PowerSeries.expand 3 (by decide)) hphi
      simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide),
        expand_eulerProdPow ℤ (m := 1) (n := 3) (by decide) (by decide)] using h
    have hpsi3 : (ramanujanPsi ℤ).expand 3 (by decide) * eulerProdPow ℤ 3 = eulerProdPow ℤ 6 ^ 2 := by
      have h := congrArg (PowerSeries.expand 3 (by decide)) hpsi
      simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 1) (n := 3) (by decide) (by decide),
        expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide)] using h
    have hJ : ∀ (a1 a2 a3 a6 : ℕ), E30 a1 a2 a3 0 a6 0 0 0 =
        eulerProdPow ℤ 1 ^ a1 * eulerProdPow ℤ 2 ^ a2 * eulerProdPow ℤ 3 ^ a3 * eulerProdPow ℤ 6 ^ a6 := by
      intro a1 a2 a3 a6
      simpa using E30_eq_eulerProdPow_nonneg (a1 := a1) (a2 := a2) (a3 := a3) (a5 := 0)
        (a6 := a6) (a10 := 0) (a15 := 0) (a30 := 0)
    have hd0 : (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * fTheta (X : ℤ⟦X⟧) (X ^ 2) = d0 := by
      apply (isUnit_E30 1 0 0 0 2 0 0 0).mul_left_cancel
      have hL : E30 1 0 0 0 2 0 0 0 = eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 2 := by
        simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, one_mul, mul_one] using hJ 1 0 0 2
      have hR : E30 1 0 0 0 2 0 0 0 * d0 = eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 4 := by
        dsimp only [d0]; rw [E30_mul]
        have h0140 : E30 0 1 4 0 0 0 0 0 = eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 4 := by
          simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, one_mul, mul_one] using hJ 0 1 4 0
        exact h0140
      rw [hR, hL]
      calc eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 2 * ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * fTheta X (X ^ 2))
          = ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) *
              (fTheta X (X ^ 2) * eulerProdPow ℤ 1 * eulerProdPow ℤ 6) := by ring
        _ = eulerProdPow ℤ 3 ^ 2 * (eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 2) := by rw [hphi3, fTheta_one_two_mul]
        _ = _ := by ring
    have hd1 : (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * (ramanujanPsi ℤ).expand 3 (by decide) -
        2 * fTheta (-X : ℤ⟦X⟧) (-(X ^ 5)) * fTheta X (X ^ 2) = d1 := by
      apply ((isUnit_eulerProdPow ℤ (k := 1) (by decide)).mul ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).mul
          ((isUnit_eulerProdPow ℤ (k := 3) (by decide)).mul (isUnit_eulerProdPow ℤ (k := 6) (by decide))))).mul_left_cancel
      have hR : d1 = -(eulerProdPow ℤ 3 * eulerProdPow ℤ 6) := by
        dsimp only [d1]
        simpa only [Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, one_mul, mul_one] using congrArg Neg.neg (hJ 0 0 1 1)
      rw [hR]
      calc eulerProdPow ℤ 1 * (eulerProdPow ℤ 2 * (eulerProdPow ℤ 3 * eulerProdPow ℤ 6)) *
            ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * (ramanujanPsi ℤ).expand 3 (by decide) -
              2 * fTheta (-X) (-(X ^ 5)) * fTheta X (X ^ 2))
          = eulerProdPow ℤ 1 * eulerProdPow ℤ 2 *
              ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) *
              ((ramanujanPsi ℤ).expand 3 (by decide) * eulerProdPow ℤ 3) -
            2 * (fTheta (-X) (-(X ^ 5)) * eulerProdPow ℤ 2 * eulerProdPow ℤ 3) *
              (fTheta X (X ^ 2) * eulerProdPow ℤ 1 * eulerProdPow ℤ 6) := by ring
        _ = eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 2 * eulerProdPow ℤ 6 ^ 2 -
            2 * (eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 2) * (eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 2) := by
              rw [hphi3, hpsi3, fTheta_neg_one_five_mul, fTheta_one_two_mul]
        _ = _ := by ring
    have hd2 : -2 * fTheta (-X : ℤ⟦X⟧) (-(X ^ 5)) * (ramanujanPsi ℤ).expand 3 (by decide) = d2 := by
      apply (isUnit_E30 0 1 2 0 0 0 0 0).mul_left_cancel
      have hL : E30 0 1 2 0 0 0 0 0 = eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 2 := by
        simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, one_mul, mul_one] using hJ 0 1 2 0
      have hR : E30 0 1 2 0 0 0 0 0 * d2 = -2 * (eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 4) := by
        dsimp only [d2]
        rw [show E30 0 1 2 0 0 0 0 0 * (-2 * E30 1 (-1) (-2) 0 4 0 0 0) =
            -2 * (E30 0 1 2 0 0 0 0 0 * E30 1 (-1) (-2) 0 4 0 0 0) by ring, E30_mul]
        have h1004 : E30 1 0 0 0 4 0 0 0 = eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 4 := by
          simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, one_mul, mul_one] using hJ 1 0 0 4
        rw [show E30 (0 + 1) (1 + -1) (2 + -2) (0 + 0) (0 + 4) (0 + 0) (0 + 0) (0 + 0) = E30 1 0 0 0 4 0 0 0 from rfl, h1004]
      rw [hR, hL]
      calc eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 2 * (-2 * fTheta (-X) (-(X ^ 5)) * (ramanujanPsi ℤ).expand 3 (by decide))
          = -2 * (fTheta (-X) (-(X ^ 5)) * eulerProdPow ℤ 2 * eulerProdPow ℤ 3) *
              ((ramanujanPsi ℤ).expand 3 (by decide) * eulerProdPow ℤ 3) := by ring
        _ = -2 * (eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 2) * eulerProdPow ℤ 6 ^ 2 := by rw [fTheta_neg_one_five_mul, hpsi3]
        _ = _ := by ring
    rw [← hprod, ramanujanPhi_neg_dissect3, ramanujanPsi_dissect3, ← hd0, ← hd1, ← hd2]
    have hexp9_phi : (negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide) =
        ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)).expand 3 (by decide) :=
      (expand_expand_ps (a := 3) (b := 3) (by decide) (by decide) _).symm
    have hexp9_psi : (ramanujanPsi ℤ).expand 9 (by decide) =
        ((ramanujanPsi ℤ).expand 3 (by decide)).expand 3 (by decide) :=
      (expand_expand_ps (a := 3) (b := 3) (by decide) (by decide) _).symm
    rw [hexp9_phi, hexp9_psi]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    ring
  -- Now expand `h12` by 5!
  have h5 := congrArg (PowerSeries.expand 5 (by decide)) h12
  have hexp_u : ∀ (d : ℕ) (hd : d ≠ 0) (e : ℤ),
      (((eulerProdUnit ℤ hd ^ e : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)).expand 5 (by decide) =
        (((eulerProdUnit ℤ (mul_ne_zero hd (by decide : (5 : ℕ) ≠ 0)) ^ e : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) := by
    intro d hd e
    let φ : ℤ⟦X⟧ →+* ℤ⟦X⟧ := (PowerSeries.expand 5 (by decide)).toRingHom
    change φ.toMonoidHom (((eulerProdUnit ℤ hd ^ e : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) = _
    have hmap : Units.map φ.toMonoidHom (eulerProdUnit ℤ hd) =
        eulerProdUnit ℤ (mul_ne_zero hd (by decide : (5 : ℕ) ≠ 0)) := by
      ext1; exact expand_eulerProdPow ℤ hd (by decide)
    rw [← Units.coe_map, map_zpow, hmap]
  have hexp_E30 : ∀ a1 a2 a3 a6 : ℤ,
      (E30 a1 a2 a3 0 a6 0 0 0).expand 5 (by decide) = E30 0 0 0 a1 0 a2 a3 a6 := by
    intro a1 a2 a3 a6
    unfold E30 etaFormalProd
    rw [show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide, map_prod]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceDIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, e30, ↓reduceIte, zpow_zero, Units.val_one, map_one, one_mul, mul_one]
    rw [hexp_u 1 (by decide), hexp_u 2 (by decide), hexp_u 3 (by decide), hexp_u 6 (by decide)]
  have hd0_5 : d0.expand 5 (by decide) = m0_30 := hexp_E30 (-1) 1 4 (-2)
  have hd1_5 : (X : ℤ⟦X⟧) * d1.expand 5 (by decide) = m2_30 := by
    dsimp only [d1, m2_30]; rw [map_neg, hexp_E30 0 0 1 1]; ring
  have hd2_5 : (X : ℤ⟦X⟧) ^ 3 * d2.expand 5 (by decide) = m1_30 := by
    dsimp only [d2, m1_30]; rw [map_mul, map_neg, map_ofNat, hexp_E30 1 (-1) (-2) 4]; ring
  have hcomm : ∀ f : ℤ⟦X⟧, (f.expand 3 (by decide)).expand 5 (by decide) =
      (f.expand 5 (by decide)).expand 3 (by decide) := fun f ↦ by
    rw [expand_expand_ps (a := 3) (b := 5), expand_expand_ps (a := 5) (b := 3)]
  simp only [map_mul, map_add, map_pow, PowerSeries.expand_X,
    expand_eulerProdPow ℤ (m := 1) (n := 5) (by decide) (by decide),
    expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide), hcomm] at h5
  rw [h5, ← hd0_5, ← hd1_5, ← hd2_5]
  simp only [map_mul, map_pow, PowerSeries.expand_X]
  ring

/-! ### Section 3: Exact 3-Dissections and Cubic Norms of `j(q; 5)` and `j(q²; 5)` -/

noncomputable def u0_15 : ℤ⟦X⟧ := fTheta (-(X ^ 6)) (-(X ^ 9))
noncomputable def u1_15 : ℤ⟦X⟧ := fTheta (-(X ^ 4)) (-(X ^ 11)) + X * fTheta (-X) (-(X ^ 14))
noncomputable def v0_15 : ℤ⟦X⟧ := fTheta (-(X ^ 7)) (-(X ^ 8)) - X * fTheta (-(X ^ 2)) (-(X ^ 13))
noncomputable def v2_15 : ℤ⟦X⟧ := fTheta (-(X ^ 3)) (-(X ^ 12))

private lemma finsum_split_mod3 (g : ℤ → ℤ) (N : ℕ)
    (hsupp : ∀ m : ℤ, g m ≠ 0 → -(N : ℤ) ≤ m ∧ m ≤ (N : ℤ)) :
    (∑ᶠ m : ℤ, g m) =
      (∑ᶠ k : ℤ, g (3 * k)) + (∑ᶠ k : ℤ, g (3 * k + 1)) + (∑ᶠ k : ℤ, g (3 * k - 1)) := by
  have hsub : g.support ⊆ (Finset.Icc (-3 * (N : ℤ) - 1) (3 * (N : ℤ) + 1) : Set ℤ) := by
    intro m hm
    have h := hsupp m (Function.mem_support.mp hm)
    simp only [Finset.coe_Icc, Set.mem_Icc]; omega
  have hsub0 : (fun k : ℤ ↦ g (3 * k)).support ⊆ (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := by
    intro k hk; have h := hsupp (3 * k) (Function.mem_support.mp hk)
    simp only [Finset.coe_Icc, Set.mem_Icc]; omega
  have hsub1 : (fun k : ℤ ↦ g (3 * k + 1)).support ⊆ (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := by
    intro k hk; have h := hsupp (3 * k + 1) (Function.mem_support.mp hk)
    simp only [Finset.coe_Icc, Set.mem_Icc]; omega
  have hsub2 : (fun k : ℤ ↦ g (3 * k - 1)).support ⊆ (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := by
    intro k hk; have h := hsupp (3 * k - 1) (Function.mem_support.mp hk)
    simp only [Finset.coe_Icc, Set.mem_Icc]; omega
  rw [finsum_eq_sum_of_support_subset g hsub,
    finsum_eq_sum_of_support_subset _ hsub0,
    finsum_eq_sum_of_support_subset _ hsub1,
    finsum_eq_sum_of_support_subset _ hsub2]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hind : ∀ M : ℕ, ∑ m ∈ Finset.Icc (-3 * (M : ℤ) - 1) (3 * (M : ℤ) + 1), g m =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (g (3 * k) + g (3 * k + 1) + g (3 * k - 1)) := by
    intro M
    induction M with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, neg_zero, zero_sub, zero_add, Finset.Icc_self,
        Finset.sum_singleton]
      rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    | succ M ih =>
      have hL : Finset.Icc (-3 * ((M + 1 : ℕ) : ℤ) - 1) (3 * ((M + 1 : ℕ) : ℤ) + 1) =
          insert (-3 * (M : ℤ) - 4) (insert (-3 * (M : ℤ) - 3) (insert (-3 * (M : ℤ) - 2)
            (insert (3 * (M : ℤ) + 2) (insert (3 * (M : ℤ) + 3) (insert (3 * (M : ℤ) + 4)
              (Finset.Icc (-3 * (M : ℤ) - 1) (3 * (M : ℤ) + 1))))))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
      have hR : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert (-(M : ℤ) - 1) (insert ((M : ℤ) + 1) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
      rw [hL, hR,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      have he1 : 3 * (-(M : ℤ) - 1) = -3 * (M : ℤ) - 3 := by ring
      have he2 : -3 * (M : ℤ) - 3 + 1 = -3 * (M : ℤ) - 2 := by ring
      have he3 : -3 * (M : ℤ) - 3 - 1 = -3 * (M : ℤ) - 4 := by ring
      have he4 : 3 * ((M : ℤ) + 1) = 3 * (M : ℤ) + 3 := by ring
      have he5 : 3 * (M : ℤ) + 3 + 1 = 3 * (M : ℤ) + 4 := by ring
      have he6 : 3 * (M : ℤ) + 3 - 1 = 3 * (M : ℤ) + 2 := by ring
      simp only [he1, he2, he3, he4, he5, he6]; ring
  exact hind N

private lemma neg_one_pow_natAbs_three_mul (m : ℤ) :
    (-1 : ℤ) ^ (3 * m).natAbs = (-1 : ℤ) ^ m.natAbs := by
  have h : (3 * m).natAbs = 3 * m.natAbs := by rw [Int.natAbs_mul]; rfl
  rw [h, show 3 * m.natAbs = m.natAbs + 2 * m.natAbs by ring, pow_add, pow_mul,
    show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one]

private lemma neg_one_pow_natAbs_three_mul_add_one (m : ℤ) :
    (-1 : ℤ) ^ (3 * m + 1).natAbs = -((-1 : ℤ) ^ m.natAbs) := by
  have h1 : (3 * m + 1).natAbs % 2 = (m.natAbs + 1) % 2 := by omega
  rcases Nat.even_or_odd m.natAbs with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hodd : Odd (3 * m + 1).natAbs := ⟨(3 * m + 1).natAbs / 2, by omega⟩
    rw [hodd.neg_one_pow, show m.natAbs = 2 * r by omega, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]
  · have hev : Even (3 * m + 1).natAbs := ⟨(3 * m + 1).natAbs / 2, by omega⟩
    rw [hev.neg_one_pow, hr, pow_succ, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]; norm_num

private lemma neg_one_pow_natAbs_three_mul_sub_one (m : ℤ) :
    (-1 : ℤ) ^ (3 * m - 1).natAbs = -((-1 : ℤ) ^ m.natAbs) := by
  have h1 : (3 * m - 1).natAbs % 2 = (m.natAbs + 1) % 2 := by omega
  rcases Nat.even_or_odd m.natAbs with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hodd : Odd (3 * m - 1).natAbs := ⟨(3 * m - 1).natAbs / 2, by omega⟩
    rw [hodd.neg_one_pow, show m.natAbs = 2 * r by omega, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]
  · have hev : Even (3 * m - 1).natAbs := ⟨(3 * m - 1).natAbs / 2, by omega⟩
    rw [hev.neg_one_pow, hr, pow_succ, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]; norm_num

lemma fTheta_1_5_dissect3 :
    fTheta (-X : ℤ⟦X⟧) (-(X ^ 4)) =
      u0_15.expand 3 (by decide) - X * u1_15.expand 3 (by decide) := by
  have hf5 : fTheta (-X : ℤ⟦X⟧) (-(X ^ 4)) = jtpPowSeries ℤ 5 1 := by
    simpa [pow_one] using jacobi_triple_product_neg_pow ℤ (k := 5) (r := 1) (by decide) (by decide)
  have hf6 : fTheta (-(X ^ 6) : ℤ⟦X⟧) (-(X ^ 9)) = jtpPowSeries ℤ 15 6 :=
    jacobi_triple_product_neg_pow ℤ (k := 15) (r := 6) (by decide) (by decide)
  have hf4 : fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 11)) = jtpPowSeries ℤ 15 4 :=
    jacobi_triple_product_neg_pow ℤ (k := 15) (r := 4) (by decide) (by decide)
  have hf1 : fTheta (-X : ℤ⟦X⟧) (-(X ^ 14)) = jtpPowSeries ℤ 15 1 := by
    simpa [pow_one] using jacobi_triple_product_neg_pow ℤ (k := 15) (r := 1) (by decide) (by decide)
  unfold u0_15 u1_15
  rw [hf5, hf6, hf4, hf1, map_add, map_mul, PowerSeries.expand_X]
  have he5 : ∀ m : ℤ, 2 * (jtpPowExp 5 1 m : ℤ) = 5 * m ^ 2 + 3 * m := fun m ↦ by
    have h := two_mul_jtpPowExp_eq (k := 5) (r := 1) (by decide) (by decide) m; norm_num at h; exact h
  have he15 : ∀ (r : ℕ) (hr0 : 0 < r) (hr15 : r < 15) (m : ℤ),
      2 * (jtpPowExp 15 r m : ℤ) = 15 * m ^ 2 + (15 - 2 * (r : ℤ)) * m := fun r hr0 hr15 m ↦
    two_mul_jtpPowExp_eq hr0 hr15 m
  have h0 : ∀ k : ℤ, jtpPowExp 5 1 (3 * k) = 3 * jtpPowExp 15 6 k := fun k ↦ by
    have h1 := he5 (3 * k); have h2 := he15 6 (by decide) (by decide) k; norm_num at h2
    exact_mod_cast (show (jtpPowExp 5 1 (3 * k) : ℤ) = 3 * jtpPowExp 15 6 k by nlinarith)
  have h1 : ∀ k : ℤ, jtpPowExp 5 1 (3 * k + 1) = 3 * jtpPowExp 15 1 k + 4 := fun k ↦ by
    have h1 := he5 (3 * k + 1); have h2 := he15 1 (by decide) (by decide) k; norm_num at h2
    exact_mod_cast (show (jtpPowExp 5 1 (3 * k + 1) : ℤ) = 3 * jtpPowExp 15 1 k + 4 by nlinarith)
  have h2 : ∀ k : ℤ, jtpPowExp 5 1 (3 * k - 1) = 3 * jtpPowExp 15 4 (-k) + 1 := fun k ↦ by
    have h1 := he5 (3 * k - 1); have h2 := he15 4 (by decide) (by decide) (-k); norm_num at h2
    exact_mod_cast (show (jtpPowExp 5 1 (3 * k - 1) : ℤ) = 3 * jtpPowExp 15 4 (-k) + 1 by nlinarith)
  ext n
  rw [coeff_jtpPowSeries_finsum (by decide) (by decide), map_sub]
  rw [finsum_split_mod3 _ (n + 2) fun m hm ↦ by
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hm
    have hle : m.natAbs ≤ n + 1 := by
      by_contra hgt
      have := jtpPowExp_gt_of_natAbs_gt (k := 5) (r := 1) (by decide) (by decide) (d := n) (m := m) (by omega)
      exact absurd hm.1 (by omega)
    omega]
  have hsum0 : (∑ᶠ k : ℤ, if jtpPowExp 5 1 (3 * k) = n then (-1 : ℤ) ^ (3 * k).natAbs else 0) =
      ((jtpPowSeries ℤ 15 6).expand 3 (by decide)).coeff n := by
    by_cases hd : 3 ∣ n
    · obtain ⟨j, rfl⟩ := hd
      rw [PowerSeries.coeff_expand_mul, coeff_jtpPowSeries_finsum (by decide) (by decide)]
      refine finsum_congr fun k ↦ ?_
      rw [h0 k, neg_one_pow_natAbs_three_mul]; simp only [Nat.mul_right_inj (by decide : 3 ≠ 0)]
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd]
      exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right fun hc ↦ hd ⟨jtpPowExp 15 6 k, by rw [← hc, h0 k]⟩
  have hsum1 : (∑ᶠ k : ℤ, if jtpPowExp 5 1 (3 * k + 1) = n then (-1 : ℤ) ^ (3 * k + 1).natAbs else 0) =
      -((X : ℤ⟦X⟧) ^ 4 * (jtpPowSeries ℤ 15 1).expand 3 (by decide)).coeff n := by
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hge : 4 ≤ n
    · rw [ite_eq_left hge]
      by_cases hd : 3 ∣ (n - 4)
      · obtain ⟨j, hj⟩ := hd
        rw [hj, PowerSeries.coeff_expand_mul, coeff_jtpPowSeries_finsum (by decide) (by decide), ← finsum_neg_int]
        refine finsum_congr fun k ↦ ?_
        rw [h1 k, neg_one_pow_natAbs_three_mul_add_one]
        by_cases heq : jtpPowExp 15 1 k = j
        · rw [ite_eq_left (by omega), ite_eq_left heq]
        · rw [ite_eq_right (by omega), ite_eq_right heq, neg_zero]
      · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd, neg_zero]
        exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right fun hc ↦
          hd ⟨jtpPowExp 15 1 k, by have := h1 k; omega⟩
    · rw [ite_eq_right hge, neg_zero]
      exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right fun hc ↦ by have := h1 k; omega
  have hsum2 : (∑ᶠ k : ℤ, if jtpPowExp 5 1 (3 * k - 1) = n then (-1 : ℤ) ^ (3 * k - 1).natAbs else 0) =
      -((X : ℤ⟦X⟧) * (jtpPowSeries ℤ 15 4).expand 3 (by decide)).coeff n := by
    have hbij : (∑ᶠ k : ℤ, if jtpPowExp 5 1 (3 * k - 1) = n then (-1 : ℤ) ^ (3 * k - 1).natAbs else 0) =
        ∑ᶠ k : ℤ, if 3 * jtpPowExp 15 4 k + 1 = n then -((-1 : ℤ) ^ k.natAbs) else 0 := by
      rw [← finsum_comp_neg_int]
      refine finsum_congr fun k ↦ ?_
      simp only [h2 (-k), neg_neg, neg_one_pow_natAbs_three_mul_sub_one, Int.natAbs_neg]
    rw [hbij]
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul, neg_zero]
      exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right (by omega)
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul]
      by_cases hd : 3 ∣ m
      · obtain ⟨j, rfl⟩ := hd
        rw [PowerSeries.coeff_expand_mul, coeff_jtpPowSeries_finsum (by decide) (by decide), ← finsum_neg_int]
        refine finsum_congr fun k ↦ ?_
        by_cases heq : jtpPowExp 15 4 k = j
        · rw [ite_eq_left (by omega), ite_eq_left heq]
        · rw [ite_eq_right (by omega), ite_eq_right heq, neg_zero]
      · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd, neg_zero]
        exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right fun hc ↦
          hd ⟨jtpPowExp 15 4 k, by omega⟩
  rw [hsum0, hsum1, hsum2, show (X : ℤ⟦X⟧) * ((jtpPowSeries ℤ 15 4).expand 3 (by decide) +
      X ^ 3 * (jtpPowSeries ℤ 15 1).expand 3 (by decide)) =
      X * (jtpPowSeries ℤ 15 4).expand 3 (by decide) +
        X ^ 4 * (jtpPowSeries ℤ 15 1).expand 3 (by decide) by ring, map_add]
  ring

lemma fTheta_2_5_dissect3 :
    fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3)) =
      v0_15.expand 3 (by decide) - X ^ 2 * v2_15.expand 3 (by decide) := by
  have hf5 : fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3)) = jtpPowSeries ℤ 5 2 :=
    jacobi_triple_product_neg_pow ℤ (k := 5) (r := 2) (by decide) (by decide)
  have hf7 : fTheta (-(X ^ 7) : ℤ⟦X⟧) (-(X ^ 8)) = jtpPowSeries ℤ 15 7 :=
    jacobi_triple_product_neg_pow ℤ (k := 15) (r := 7) (by decide) (by decide)
  have hf2 : fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 13)) = jtpPowSeries ℤ 15 2 :=
    jacobi_triple_product_neg_pow ℤ (k := 15) (r := 2) (by decide) (by decide)
  have hf3 : fTheta (-(X ^ 3) : ℤ⟦X⟧) (-(X ^ 12)) = jtpPowSeries ℤ 15 3 :=
    jacobi_triple_product_neg_pow ℤ (k := 15) (r := 3) (by decide) (by decide)
  unfold v0_15 v2_15
  rw [hf5, hf7, hf2, hf3, map_sub, map_mul, PowerSeries.expand_X]
  have he5 : ∀ m : ℤ, 2 * (jtpPowExp 5 2 m : ℤ) = 5 * m ^ 2 + m := fun m ↦ by
    have h := two_mul_jtpPowExp_eq (k := 5) (r := 2) (by decide) (by decide) m; norm_num at h; exact h
  have he15 : ∀ (r : ℕ) (hr0 : 0 < r) (hr15 : r < 15) (m : ℤ),
      2 * (jtpPowExp 15 r m : ℤ) = 15 * m ^ 2 + (15 - 2 * (r : ℤ)) * m := fun r hr0 hr15 m ↦
    two_mul_jtpPowExp_eq hr0 hr15 m
  have h0 : ∀ k : ℤ, jtpPowExp 5 2 (3 * k) = 3 * jtpPowExp 15 7 k := fun k ↦ by
    have h1 := he5 (3 * k); have h2 := he15 7 (by decide) (by decide) k; norm_num at h2
    exact_mod_cast (show (jtpPowExp 5 2 (3 * k) : ℤ) = 3 * jtpPowExp 15 7 k by nlinarith)
  have h1 : ∀ k : ℤ, jtpPowExp 5 2 (3 * k + 1) = 3 * jtpPowExp 15 2 k + 3 := fun k ↦ by
    have h1 := he5 (3 * k + 1); have h2 := he15 2 (by decide) (by decide) k; norm_num at h2
    exact_mod_cast (show (jtpPowExp 5 2 (3 * k + 1) : ℤ) = 3 * jtpPowExp 15 2 k + 3 by nlinarith)
  have h2 : ∀ k : ℤ, jtpPowExp 5 2 (3 * k - 1) = 3 * jtpPowExp 15 3 (-k) + 2 := fun k ↦ by
    have h1 := he5 (3 * k - 1); have h2 := he15 3 (by decide) (by decide) (-k); norm_num at h2
    exact_mod_cast (show (jtpPowExp 5 2 (3 * k - 1) : ℤ) = 3 * jtpPowExp 15 3 (-k) + 2 by nlinarith)
  ext n
  rw [coeff_jtpPowSeries_finsum (by decide) (by decide), map_sub, map_sub]
  rw [finsum_split_mod3 _ (n + 2) fun m hm ↦ by
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hm
    have hle : m.natAbs ≤ n + 1 := by
      by_contra hgt
      have := jtpPowExp_gt_of_natAbs_gt (k := 5) (r := 2) (by decide) (by decide) (d := n) (m := m) (by omega)
      exact absurd hm.1 (by omega)
    omega]
  have hsum0 : (∑ᶠ k : ℤ, if jtpPowExp 5 2 (3 * k) = n then (-1 : ℤ) ^ (3 * k).natAbs else 0) =
      ((jtpPowSeries ℤ 15 7).expand 3 (by decide)).coeff n := by
    by_cases hd : 3 ∣ n
    · obtain ⟨j, rfl⟩ := hd
      rw [PowerSeries.coeff_expand_mul, coeff_jtpPowSeries_finsum (by decide) (by decide)]
      refine finsum_congr fun k ↦ ?_
      rw [h0 k, neg_one_pow_natAbs_three_mul]; simp only [Nat.mul_right_inj (by decide : 3 ≠ 0)]
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd]
      exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right fun hc ↦ hd ⟨jtpPowExp 15 7 k, by rw [← hc, h0 k]⟩
  have hsum1 : (∑ᶠ k : ℤ, if jtpPowExp 5 2 (3 * k + 1) = n then (-1 : ℤ) ^ (3 * k + 1).natAbs else 0) =
      -((X : ℤ⟦X⟧) ^ 3 * (jtpPowSeries ℤ 15 2).expand 3 (by decide)).coeff n := by
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hge : 3 ≤ n
    · rw [ite_eq_left hge]
      by_cases hd : 3 ∣ (n - 3)
      · obtain ⟨j, hj⟩ := hd
        rw [hj, PowerSeries.coeff_expand_mul, coeff_jtpPowSeries_finsum (by decide) (by decide), ← finsum_neg_int]
        refine finsum_congr fun k ↦ ?_
        rw [h1 k, neg_one_pow_natAbs_three_mul_add_one]
        by_cases heq : jtpPowExp 15 2 k = j
        · rw [ite_eq_left (by omega), ite_eq_left heq]
        · rw [ite_eq_right (by omega), ite_eq_right heq, neg_zero]
      · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd, neg_zero]
        exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right fun hc ↦
          hd ⟨jtpPowExp 15 2 k, by have := h1 k; omega⟩
    · rw [ite_eq_right hge, neg_zero]
      exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right fun hc ↦ by have := h1 k; omega
  have hsum2 : (∑ᶠ k : ℤ, if jtpPowExp 5 2 (3 * k - 1) = n then (-1 : ℤ) ^ (3 * k - 1).natAbs else 0) =
      -((X : ℤ⟦X⟧) ^ 2 * (jtpPowSeries ℤ 15 3).expand 3 (by decide)).coeff n := by
    have hbij : (∑ᶠ k : ℤ, if jtpPowExp 5 2 (3 * k - 1) = n then (-1 : ℤ) ^ (3 * k - 1).natAbs else 0) =
        ∑ᶠ k : ℤ, if 3 * jtpPowExp 15 3 k + 2 = n then -((-1 : ℤ) ^ k.natAbs) else 0 := by
      rw [← finsum_comp_neg_int]
      refine finsum_congr fun k ↦ ?_
      simp only [h2 (-k), neg_neg, neg_one_pow_natAbs_three_mul_sub_one, Int.natAbs_neg]
    rw [hbij, PowerSeries.coeff_X_pow_mul']
    by_cases hge : 2 ≤ n
    · rw [ite_eq_left hge]
      by_cases hd : 3 ∣ (n - 2)
      · obtain ⟨j, hj⟩ := hd
        rw [hj, PowerSeries.coeff_expand_mul, coeff_jtpPowSeries_finsum (by decide) (by decide), ← finsum_neg_int]
        refine finsum_congr fun k ↦ ?_
        by_cases heq : jtpPowExp 15 3 k = j
        · rw [ite_eq_left (by omega), ite_eq_left heq]
        · rw [ite_eq_right (by omega), ite_eq_right heq, neg_zero]
      · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd, neg_zero]
        exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right fun hc ↦
          hd ⟨jtpPowExp 15 3 k, by omega⟩
    · rw [ite_eq_right hge, neg_zero]
      exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right (by omega)
  rw [hsum0, hsum1, hsum2]; ring

end LostNotebook.MockTheta.TenthOrder
