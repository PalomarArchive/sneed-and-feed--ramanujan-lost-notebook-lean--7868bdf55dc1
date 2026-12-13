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
  rw [show (X : R⟦X⟧) * X = X ^ 2 from (sq _).symm]; rfl

lemma qPochhammerInf_negX_X_mul_J1 (R : Type*) [CommRing R] :
    qPochhammerInf (-X : R⟦X⟧) X * eulerProdPow R 1 = eulerProdPow R 2 := by
  have hprod : ∀ n, qPochhammer (-X : R⟦X⟧) X n * qPochhammer X X n =
      qPochhammer (X ^ 2) (X ^ 2) n := fun n ↦ by
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih =>
      simp only [qPochhammer_succ]
      calc (qPochhammer (-X : R⟦X⟧) X n * (1 - -X * X ^ n)) * (qPochhammer X X n * (1 - X * X ^ n))
          = (qPochhammer (-X) X n * qPochhammer X X n) * (1 - (X * X ^ n) ^ 2) := by ring
        _ = qPochhammer (X ^ 2) (X ^ 2) n * (1 - X ^ 2 * (X ^ 2) ^ n) := by
              rw [ih, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
  have hcc : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hcc2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  ext d
  change (qPochhammerInf (-X : R⟦X⟧) X * qPochhammerInf (X ^ 1) (X ^ 1)).coeff d =
    (qPochhammerInf (X ^ 2) (X ^ 2)).coeff d
  have hN : (qPochhammerInf (-X : R⟦X⟧) X * qPochhammerInf X X).coeff d =
      (qPochhammer (-X : R⟦X⟧) X (d + 1) * qPochhammer X X (d + 1)).coeff d :=
    (coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hcc (by omega))
      (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hcc (by omega))).symm
  rw [pow_one, hN, hprod (d + 1), coeff_qPochhammer_eq_coeff_qPochhammerInf hcc2 (by omega)]

lemma fTheta_neg_one_five_mul :
    fTheta (-X : ℤ⟦X⟧) (-(X ^ 5)) * eulerProdPow ℤ 2 * eulerProdPow ℤ 3 =
      eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 2 := by
  have hm := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧)) (q := X ^ 2)
    (by simp : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0) (m := 3) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one] at hm
  rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring, show (X : ℤ⟦X⟧) * X ^ 2 = X ^ 3 by ring,
    show (X : ℤ⟦X⟧) * (X ^ 2) ^ 2 = X ^ 5 by ring] at hm
  have h12 := qPochhammerInf_X_X2_mul_J2 ℤ
  have h36 : qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6) * eulerProdPow ℤ 6 = eulerProdPow ℤ 3 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) h12
    rw [map_mul, expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X,
      map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 1) (n := 3) (by decide) (by decide)] at h
    exact h
  unfold fTheta
  rw [show (-X : ℤ⟦X⟧) * -(X ^ 5) = X ^ 6 by ring, neg_neg, neg_neg,
    show qPochhammerInf ((X : ℤ⟦X⟧) ^ 6) (X ^ 6) = eulerProdPow ℤ 6 from rfl]
  calc _ = (qPochhammerInf X (X ^ 6) * qPochhammerInf (X ^ 3) (X ^ 6) * qPochhammerInf (X ^ 5) (X ^ 6)) *
            eulerProdPow ℤ 2 * eulerProdPow ℤ 6 ^ 2 := by rw [← h36]; ring
    _ = (qPochhammerInf X (X ^ 2) * eulerProdPow ℤ 2) * eulerProdPow ℤ 6 ^ 2 := by rw [← hm]
    _ = _ := by rw [h12]

lemma fTheta_one_two_mul :
    fTheta (X : ℤ⟦X⟧) (X ^ 2) * eulerProdPow ℤ 1 * eulerProdPow ℤ 6 =
      eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 2 := by
  have hm := qPochhammerInf_multisection (a := (-X : ℤ⟦X⟧)) (q := X)
    PowerSeries.constantCoeff_X (m := 3) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one] at hm
  rw [show (-X : ℤ⟦X⟧) * X = -(X ^ 2) by ring, show (-X : ℤ⟦X⟧) * X ^ 2 = -(X ^ 3) by ring] at hm
  have h12 := qPochhammerInf_negX_X_mul_J1 ℤ
  have h36 : qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3) * eulerProdPow ℤ 3 = eulerProdPow ℤ 6 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) h12
    rw [map_mul, expand_qPochhammerInf (by decide) (by simp), map_neg, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (m := 1) (n := 3) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide)] at h
    exact h
  unfold fTheta
  rw [show (X : ℤ⟦X⟧) * X ^ 2 = X ^ 3 by ring,
    show qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 3) = eulerProdPow ℤ 3 from rfl]
  calc _ = (qPochhammerInf (-X) (X ^ 3) * qPochhammerInf (-(X ^ 2)) (X ^ 3) *
            qPochhammerInf (-(X ^ 3)) (X ^ 3)) * eulerProdPow ℤ 1 * eulerProdPow ℤ 3 ^ 2 := by
            rw [← h36]; ring
    _ = (qPochhammerInf (-X) X * eulerProdPow ℤ 1) * eulerProdPow ℤ 3 ^ 2 := by rw [← hm]
    _ = _ := by rw [h12]

private lemma fTheta_10_mul_eq_5 (a b : ℕ) (hab : a + b = 5) :
    fTheta (-(X ^ a) : ℤ⟦X⟧) (-(X ^ (b + 5))) * fTheta (-(X ^ b)) (-(X ^ (a + 5))) =
      fTheta (-(X ^ a)) (-(X ^ b)) * (ramanujanPsi ℤ).expand 5 (by decide) := by
  have hm := fun c : ℕ ↦ by
    have h := qPochhammerInf_multisection (a := ((X : ℤ⟦X⟧) ^ c)) (q := X ^ 5)
      (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0) (m := 2) (by decide)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one] at h
    rwa [show ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring, ← pow_add] at h
  have hpsi5 : eulerProdPow ℤ 5 * (ramanujanPsi ℤ).expand 5 (by decide) = eulerProdPow ℤ 10 ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] using h
  apply (isUnit_eulerProdPow ℤ (k := 5) (by decide)).mul_left_cancel
  unfold fTheta
  have he1 : (-(X : ℤ⟦X⟧) ^ a) * -(X ^ (b + 5)) = X ^ 10 := by rw [neg_mul_neg, ← pow_add, show a + (b + 5) = 10 by omega]
  have he2 : (-(X : ℤ⟦X⟧) ^ b) * -(X ^ (a + 5)) = X ^ 10 := by rw [neg_mul_neg, ← pow_add, show b + (a + 5) = 10 by omega]
  have he3 : (-(X : ℤ⟦X⟧) ^ a) * -(X ^ b) = X ^ 5 := by rw [neg_mul_neg, ← pow_add, hab]
  rw [he1, he2, he3]; simp only [neg_neg]
  rw [show qPochhammerInf ((X : ℤ⟦X⟧) ^ 10) (X ^ 10) = eulerProdPow ℤ 10 from rfl,
    show qPochhammerInf ((X : ℤ⟦X⟧) ^ 5) (X ^ 5) = eulerProdPow ℤ 5 from rfl, hm a, hm b]
  calc _ = qPochhammerInf (X ^ a) (X ^ 10) * qPochhammerInf (X ^ (a + 5)) (X ^ 10) *
            (qPochhammerInf (X ^ b) (X ^ 10) * qPochhammerInf (X ^ (b + 5)) (X ^ 10)) *
            eulerProdPow ℤ 5 * eulerProdPow ℤ 10 ^ 2 := by ring
    _ = _ := by rw [← hpsi5]; ring

/-- `f(-q, -q⁹) * f(-q⁴, -q⁶) = f(-q, -q⁴) * ψ(q⁵)`. -/
lemma fTheta_1_10_mul_4_10 :
    fTheta (-X : ℤ⟦X⟧) (-(X ^ 9)) * fTheta (-(X ^ 4)) (-(X ^ 6)) =
      fTheta (-X) (-(X ^ 4)) * (ramanujanPsi ℤ).expand 5 (by decide) := by
  simpa only [pow_one] using fTheta_10_mul_eq_5 1 4 rfl

/-- `f(-q³, -q⁷) * f(-q², -q⁸) = f(-q², -q³) * ψ(q⁵)`. -/
lemma fTheta_3_10_mul_2_10 :
    fTheta (-(X ^ 3) : ℤ⟦X⟧) (-(X ^ 7)) * fTheta (-(X ^ 2)) (-(X ^ 8)) =
      fTheta (-(X ^ 2)) (-(X ^ 3)) * (ramanujanPsi ℤ).expand 5 (by decide) := by
  rw [mul_comm (fTheta (-(X ^ 3) : ℤ⟦X⟧) _)]
  exact fTheta_10_mul_eq_5 2 3 rfl

private lemma fTheta_eq_fo (a b : ℤ⟦X⟧) :
    LostNotebook.MockTheta.FifthOrderConjectures.fTheta a b = fTheta a b := rfl

lemma jTheta_1_10_mul_4_10 :
    2 * jTheta 1 1 10 (by omega) * jTheta 1 4 10 (by omega) =
      jTheta 1 1 5 (by omega) * jTheta (-1) 0 5 (by omega) := by
  have h := congrArg (fun f : ℤ⟦X⟧ ↦ (2 : LSQ) * toLSQ f) fTheta_1_10_mul_4_10
  simp only [map_mul] at h
  rw [show jTheta 1 1 10 (by omega) = toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 9))) by
        simpa [fTheta_eq_fo] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 10) (by decide) (by decide),
    show jTheta 1 4 10 (by omega) = toLSQ (fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 6))) by
        simpa [fTheta_eq_fo] using jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide),
    show jTheta 1 1 5 (by omega) = toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))) by
        simpa [fTheta_eq_fo] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide),
    show jTheta (-1) 0 5 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 5 (by decide)) by
        simpa using jTheta_psi (k := 5) (by decide)]
  linear_combination h

lemma jTheta_3_10_mul_2_10 :
    2 * jTheta 1 3 10 (by omega) * jTheta 1 2 10 (by omega) =
      jTheta 1 2 5 (by omega) * jTheta (-1) 0 5 (by omega) := by
  have h := congrArg (fun f : ℤ⟦X⟧ ↦ (2 : LSQ) * toLSQ f) fTheta_3_10_mul_2_10
  simp only [map_mul] at h
  rw [show jTheta 1 3 10 (by omega) = toLSQ (fTheta (-(X ^ 3) : ℤ⟦X⟧) (-(X ^ 7))) by
        simpa [fTheta_eq_fo] using jTheta_one_eq_toLSQ_fTheta (a := 3) (Q := 10) (by decide) (by decide),
    show jTheta 1 2 10 (by omega) = toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 8))) by
        simpa [fTheta_eq_fo] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide),
    show jTheta 1 2 5 (by omega) = toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3))) by
        simpa [fTheta_eq_fo] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide),
    show jTheta (-1) 0 5 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 5 (by decide)) by
        simpa using jTheta_psi (k := 5) (by decide)]
  linear_combination h

/-! ### Section 2: Exact 3-Dissections of `φ(-q)`, `ψ(q)`, `J₁ J₂`, and `J₅ J₁₀` -/

private lemma two_mul_jtpPowExp_eq {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    2 * (jtpPowExp k r m : ℤ) = (k : ℤ) * m ^ 2 + ((k : ℤ) - 2 * (r : ℤ)) * m := by
  rw [jtpPowExp_cast hr0 hrk m]
  linear_combination (k : ℤ) * two_mul_triInt m

private lemma int_negOnePow_eq_neg_one_pow_natAbs (m : ℤ) :
    (m.negOnePow : ℤ) = (-1 : ℤ) ^ m.natAbs := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : Even (k + k).natAbs := ⟨k.natAbs, by omega⟩
    rw [Int.negOnePow_even _ ⟨k, rfl⟩, h.neg_one_pow]; rfl
  · have h : Odd (2 * k + 1).natAbs := ⟨(2 * k + 1).natAbs / 2, by omega⟩
    rw [Int.negOnePow_odd _ ⟨k, rfl⟩, h.neg_one_pow]; rfl

private lemma jtpPowExp_support_Icc {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (d : ℕ) (v : ℤ → ℤ) :
    (fun m : ℤ ↦ if jtpPowExp k r m = d then v m else 0).support ⊆
      (Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ) : Set ℤ) := by
  intro m hm
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hm
  simp only [Finset.coe_Icc, Set.mem_Icc]
  have : m.natAbs ≤ d + 1 := by
    by_contra hgt
    exact absurd hm.1 (by have := jtpPowExp_gt_of_natAbs_gt hr0 hrk (d := d) (m := m) (by omega); omega)
  omega

private lemma coeff_jtpPowSeries_finsum {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (d : ℕ) :
    (jtpPowSeries ℤ k r).coeff d =
      ∑ᶠ m : ℤ, if jtpPowExp k r m = d then (-1 : ℤ) ^ m.natAbs else 0 := by
  unfold jtpPowSeries; rw [PowerSeries.coeff_mk, finsum_eq_sum_of_support_subset _ (jtpPowExp_support_Icc hr0 hrk d _)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs; · exact_mod_cast int_negOnePow_eq_neg_one_pow_natAbs m
  · rfl

private lemma coeff_jtpPosPowSeries_finsum {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (d : ℕ) :
    (jtpPosPowSeries ℤ k r).coeff d =
      ∑ᶠ m : ℤ, if jtpPowExp k r m = d then (1 : ℤ) else 0 := by
  have hf := congrArg (PowerSeries.coeff d) (fTheta_pos_eq_theta1D hr0 hrk)
  rw [jacobi_triple_product_pos_pow ℤ hr0 hrk] at hf
  rw [hf, LostNotebook.Core.BilateralTheta.theta1D, PowerSeries.coeff_mk,
    finsum_eq_sum_of_support_subset _ (jtpPowExp_support_Icc hr0 hrk d _)]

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
      rw [PowerSeries.coeff_expand_mul b hb,
        PowerSeries.coeff_expand_of_not_dvd a ha _ fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk]; ring⟩]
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
    exact Finset.sum_equiv (Equiv.neg ℤ) (fun _ ↦ by simp [hsupp]) (fun _ _ ↦ rfl)
  · have hfn : ¬ (fun k : ℤ ↦ f (-k)).support.Finite := fun h ↦ hf <| by
      have : f.support = (Equiv.neg ℤ) ⁻¹' (fun k : ℤ ↦ f (-k)).support := by ext k; simp
      rw [this]; exact h.preimage (Equiv.neg ℤ).injective.injOn
    rw [finsum_of_infinite_support hfn, finsum_of_infinite_support hf]

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

private lemma neg_one_pow_eq_neg_of_mod_two {a b : ℕ} (h : a % 2 = (b + 1) % 2) :
    (-1 : ℤ) ^ a = -((-1 : ℤ) ^ b) := by
  rw [neg_one_pow_eq_of_mod_two h, pow_succ]; ring

lemma ramanujanPhi_neg_dissect3 :
    negSubst ℤ (ramanujanPhi ℤ) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide) -
        2 * X * (fTheta (-X) (-(X ^ 5))).expand 3 (by decide) := by
  have hf : fTheta (-X : ℤ⟦X⟧) (-(X ^ 5)) = jtpPowSeries ℤ 6 1 := by
    simpa [pow_one] using jacobi_triple_product_neg_pow ℤ (k := 6) (r := 1) (by decide) (by decide)
  rw [hf, show 2 * (X : ℤ⟦X⟧) * (jtpPowSeries ℤ 6 1).expand 3 (by decide) =
    X * (PowerSeries.C (2 : ℤ) * (jtpPowSeries ℤ 6 1).expand 3 (by decide)) by
      change _ = X * (2 * _); ring]
  ext n
  rw [map_sub, coeff_negSubst, coeff_ramanujanPhi]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · have hsec : ((X : ℤ⟦X⟧) * (PowerSeries.C (2 : ℤ) * (jtpPowSeries ℤ 6 1).expand 3 (by decide))).coeff n = 0 := by
      cases n with
      | zero => simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega), mul_zero]
    rw [hsec, sub_zero]
    by_cases h9 : 9 ∣ n
    · obtain ⟨k, rfl⟩ := h9
      rw [PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_ramanujanPhi]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hiff : IsSquare (9 * k) ↔ IsSquare k := by
          constructor
          · rintro ⟨t, ht⟩
            obtain ⟨m, rfl⟩ : 3 ∣ t :=
              Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) ⟨3 * k, by rw [sq]; linarith⟩
            exact ⟨m, by nlinarith⟩
          · rintro ⟨m, rfl⟩; exact ⟨3 * m, by ring⟩
        simp only [show 9 * k ≠ 0 by omega, hk0, ↓reduceIte, hiff]
        split_ifs
        · rw [neg_one_pow_eq_of_mod_two (by omega : (9 * k) % 2 = k % 2)]
        · simp
    · rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ h9]
      have hnsq : ¬ IsSquare n := by
        rintro ⟨t, ht⟩
        obtain ⟨m, rfl⟩ : 3 ∣ t :=
          Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) ⟨n / 3, by rw [sq, ← ht]; omega⟩
        exact h9 ⟨m * m, by nlinarith⟩
      simp [show n ≠ 0 by omega, hnsq]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by omega), zero_sub,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_expand_mul,
      coeff_jtpPowSeries_finsum (by decide) (by decide), ite_eq_right (by omega : 3 * k + 1 ≠ 0)]
    have he6 : ∀ m : ℤ, 2 * (jtpPowExp 6 1 m : ℤ) = 6 * m ^ 2 + 4 * m := fun m ↦ by
      have h := two_mul_jtpPowExp_eq (k := 6) (r := 1) (by decide) (by decide) m; norm_num at h; exact h
    have hiff : IsSquare (3 * k + 1) ↔ ∃ m : ℤ, jtpPowExp 6 1 m = k := by
      constructor
      · rintro ⟨t, ht⟩
        have ht2 : (t : ℤ) * t = 3 * k + 1 := by exact_mod_cast ht.symm
        have hsq : (t * t) % 3 = (t % 3 * (t % 3)) % 3 := Nat.mul_mod t t 3
        rw [← ht] at hsq
        have ht3 : t % 3 = 1 ∨ t % 3 = 2 := by
          rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h | h | h
          · rw [h] at hsq; omega
          · exact Or.inl h
          · exact Or.inr h
        rcases ht3 with h1' | h2'
        · refine ⟨((t / 3 : ℕ) : ℤ), ?_⟩
          have hc := he6 ((t / 3 : ℕ) : ℤ)
          exact_mod_cast (show (jtpPowExp 6 1 ((t / 3 : ℕ) : ℤ) : ℤ) = k by nlinarith [show (t : ℤ) = 3 * ((t / 3 : ℕ) : ℤ) + 1 by omega])
        · refine ⟨-((t / 3 + 1 : ℕ) : ℤ), ?_⟩
          have hc := he6 (-((t / 3 + 1 : ℕ) : ℤ))
          exact_mod_cast (show (jtpPowExp 6 1 (-((t / 3 + 1 : ℕ) : ℤ)) : ℤ) = k by nlinarith [show (t : ℤ) = -3 * (-((t / 3 + 1 : ℕ) : ℤ)) - 1 by omega])
      · rintro ⟨m, hm⟩
        have hc := he6 m; rw [hm] at hc
        refine ⟨(3 * m + 1).natAbs, ?_⟩
        zify; rw [← sq, sq_abs]; linarith
    by_cases hex : ∃ m : ℤ, jtpPowExp 6 1 m = k
    · rw [ite_eq_left (hiff.mpr hex)]
      obtain ⟨m, hm⟩ := hex
      have huniq : ∀ m' : ℤ, jtpPowExp 6 1 m' = k → m' = m := fun m' hm' ↦ by
        have h1 := he6 m; have h2 := he6 m'; rw [hm] at h1; rw [hm'] at h2
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (3 * m' + 1) ^ 2 = (3 * m + 1) ^ 2 by linarith) with h | h <;> omega
      rw [finsum_eq_single _ m fun m' hm' ↦ ite_eq_right fun hc ↦ hm' (huniq m' hc), ite_eq_left hm]
      have hpar : (-1 : ℤ) ^ (3 * k + 1) = -((-1 : ℤ) ^ m.natAbs) := by
        have hc := he6 m; rw [hm] at hc
        have hm2 : (3 * m ^ 2 + 2 * m - m) % 2 = 0 := by
          rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> ring_nf <;> omega
        exact neg_one_pow_eq_neg_of_mod_two (by
          have : (m.natAbs : ℤ) % 2 = m % 2 := by rcases Int.natAbs_eq m with h | h <;> omega
          omega)
      rw [hpar]; ring
    · rw [ite_eq_right (fun hc ↦ hex (hiff.mp hc)), mul_zero,
        finsum_eq_zero_of_forall_eq_zero fun m ↦ ite_eq_right fun hc ↦ hex ⟨m, hc⟩, mul_zero, neg_zero]
  · have hnsq : ¬ IsSquare n := by
      rintro ⟨t, ht⟩
      have hsq : (t * t) % 3 = (t % 3 * (t % 3)) % 3 := Nat.mul_mod t t 3
      rw [← ht] at hsq
      rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h | h | h <;> (rw [h] at hsq; omega)
    rw [ite_eq_right (by omega : n ≠ 0), ite_eq_right hnsq, mul_zero,
      PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by omega)]
    cases n with
    | zero => omega
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega), mul_zero, sub_zero]

lemma ramanujanPsi_dissect3 :
    ramanujanPsi ℤ =
      (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide) +
        X * (ramanujanPsi ℤ).expand 9 (by decide) := by
  have hf : fTheta (X : ℤ⟦X⟧) (X ^ 2) = jtpPosPowSeries ℤ 3 1 := by
    simpa [pow_one] using jacobi_triple_product_pos_pow ℤ (k := 3) (r := 1) (by decide) (by decide)
  have htri : ∀ j n : ℕ, triNat j = n ↔ j * (j + 1) = 2 * n := fun j n ↦ by
    unfold triNat; have := Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd; omega
  have hmod3 : ∀ j : ℕ, (j * (j + 1)) % 3 = 0 ∨ (j * (j + 1)) % 3 = 2 := fun j ↦ by
    have hpr := Nat.mul_mod j (j + 1) 3
    rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h <;>
      simp [h, show (j + 1) % 3 = (j % 3 + 1) % 3 by omega] at hpr <;> omega
  rw [hf]; ext n
  rw [map_add, coeff_ramanujanPsi]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have hsec : ((X : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 9 (by decide)).coeff (3 * k) = 0 := by
      cases k with
      | zero => simp
      | succ k' =>
        rw [show 3 * (k' + 1) = (3 * k' + 2) + 1 by ring, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by omega)]
    rw [hsec, add_zero, PowerSeries.coeff_expand_mul, coeff_jtpPosPowSeries_finsum (by decide) (by decide)]
    have he3 : ∀ m : ℤ, 2 * (jtpPowExp 3 1 m : ℤ) = 3 * m ^ 2 + m := fun m ↦ by
      have h := two_mul_jtpPowExp_eq (k := 3) (r := 1) (by decide) (by decide) m; norm_num at h; exact h
    have hiff : (∃ j : ℕ, triNat j = 3 * k) ↔ ∃ m : ℤ, jtpPowExp 3 1 m = k := by
      simp only [htri]; constructor
      · rintro ⟨j, hmul⟩
        have hmulZ : (j : ℤ) * (j + 1) = 6 * k := by
          have : (j : ℤ) * (j + 1) = 2 * (3 * (k : ℤ)) := by exact_mod_cast hmul
          linarith
        have hpr := Nat.mul_mod j (j + 1) 3; rw [hmul] at hpr
        have hj3 : j % 3 = 0 ∨ j % 3 = 2 := by
          rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h
          · exact Or.inl h
          · rw [h, show (j + 1) % 3 = 2 by omega] at hpr; omega
          · exact Or.inr h
        rcases hj3 with h0' | h2'
        · refine ⟨((j / 3 : ℕ) : ℤ), ?_⟩
          have hc := he3 ((j / 3 : ℕ) : ℤ)
          exact_mod_cast (show (jtpPowExp 3 1 ((j / 3 : ℕ) : ℤ) : ℤ) = k by nlinarith [show (j : ℤ) = 3 * ((j / 3 : ℕ) : ℤ) by omega])
        · refine ⟨-((j / 3 + 1 : ℕ) : ℤ), ?_⟩
          have hc := he3 (-((j / 3 + 1 : ℕ) : ℤ))
          exact_mod_cast (show (jtpPowExp 3 1 (-((j / 3 + 1 : ℕ) : ℤ)) : ℤ) = k by nlinarith [show (j : ℤ) = -3 * (-((j / 3 + 1 : ℕ) : ℤ)) - 1 by omega])
      · rintro ⟨m, hm⟩
        have hc := he3 m; rw [hm] at hc
        by_cases hm0 : 0 ≤ m
        · refine ⟨m.toNat * 3, ?_⟩
          exact_mod_cast (show ((m.toNat * 3 : ℕ) : ℤ) * ((m.toNat * 3 + 1 : ℕ) : ℤ) = 2 * (3 * (k : ℤ)) by
            push_cast; rw [Int.toNat_of_nonneg hm0]; linarith)
        · refine ⟨(-m).toNat * 3 - 1, ?_⟩
          have h1 : (((-m).toNat * 3 - 1 : ℕ) : ℤ) = -3 * m - 1 := by omega
          have h2 : (((-m).toNat * 3 - 1 + 1 : ℕ) : ℤ) = -3 * m := by omega
          exact_mod_cast (show (((-m).toNat * 3 - 1 : ℕ) : ℤ) * (((-m).toNat * 3 - 1 + 1 : ℕ) : ℤ) = 2 * (3 * (k : ℤ)) by
            rw [h1, h2]; linarith)
    by_cases hex : ∃ m : ℤ, jtpPowExp 3 1 m = k
    · rw [ite_eq_left (hiff.mpr hex)]
      obtain ⟨m, hm⟩ := hex
      have huniq : ∀ m' : ℤ, jtpPowExp 3 1 m' = k → m' = m := fun m' hm' ↦ by
        have h1 := he3 m; have h2 := he3 m'; rw [hm] at h1; rw [hm'] at h2
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (6 * m' + 1) ^ 2 = (6 * m + 1) ^ 2 by linarith) with h | h <;> omega
      rw [finsum_eq_single _ m fun m' hm' ↦ ite_eq_right fun hc ↦ hm' (huniq m' hc), ite_eq_left hm]
    · rw [ite_eq_right (fun hc ↦ hex (hiff.mp hc)),
        finsum_eq_zero_of_forall_eq_zero fun m ↦ ite_eq_right fun hc ↦ hex ⟨m, hc⟩]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega), zero_add, PowerSeries.coeff_succ_X_mul]
    have hm1 : ∀ m : ℕ, m * (m + 1) = 6 * k + 2 → m % 3 = 1 := fun m hm ↦ by
      have hpr := Nat.mul_mod m (m + 1) 3; rw [hm] at hpr
      rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
      · rw [h, show (m + 1) % 3 = 1 by omega] at hpr; omega
      · exact h
      · rw [h, show (m + 1) % 3 = 0 by omega] at hpr; omega
    by_cases h9 : 9 ∣ 3 * k
    · obtain ⟨j, hj⟩ := h9
      obtain rfl : k = 3 * j := by omega
      rw [show 3 * (3 * j) = 9 * j by ring, PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
      have hiff : (∃ m : ℕ, triNat m = 9 * j + 1) ↔ ∃ r : ℕ, triNat r = j := by
        simp only [htri]; constructor
        · rintro ⟨m, hmul⟩
          have h1 := hm1 m (by omega)
          refine ⟨m / 3, ?_⟩
          have : m = 3 * (m / 3) + 1 := by omega
          rw [this] at hmul; nlinarith
        · rintro ⟨r, hr⟩; exact ⟨3 * r + 1, by nlinarith⟩
      by_cases h : ∃ r : ℕ, triNat r = j
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hc ↦ h (hiff.mp hc)), ite_eq_right h]
    · rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ h9]
      refine ite_eq_right fun ⟨m, hm⟩ ↦ ?_
      rw [htri] at hm
      have h1 := hm1 m (by omega)
      obtain ⟨r, rfl⟩ : ∃ r, m = 3 * r + 1 := ⟨m / 3, by omega⟩
      have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self r).two_dvd
      exact h9 ⟨r * (r + 1) / 2, by nlinarith⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega), zero_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by omega)]
    refine ite_eq_right fun ⟨m, hm⟩ ↦ ?_
    rw [htri] at hm; have := hmod3 m; omega

/-- Exact 3-dissection of `J₅ J₁₀` in `E30` form:
`J₅ J₁₀ = m₀(q³) + q m₁(q³) + q² m₂(q³)`. -/
noncomputable def m0_30 : ℤ⟦X⟧ := E30 0 0 0 (-1) 0 1 4 (-2)
noncomputable def m1_30 : ℤ⟦X⟧ := -2 * X ^ 3 * E30 0 0 0 1 0 (-1) (-2) 4
noncomputable def m2_30 : ℤ⟦X⟧ := -X * E30 0 0 0 0 0 0 1 1

lemma eulerProdPow_5_mul_10_dissect3 :
    eulerProdPow ℤ 5 * eulerProdPow ℤ 10 =
      m0_30.expand 3 (by decide) + X * m1_30.expand 3 (by decide) + X ^ 2 * m2_30.expand 3 (by decide) := by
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
      calc _ = (negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2) * (ramanujanPsi ℤ * eulerProdPow ℤ 1) := by ring
        _ = eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 2 ^ 2 := by rw [hphi, hpsi]
        _ = _ := by ring
    have hphi3 : (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6 = eulerProdPow ℤ 3 ^ 2 := by
      simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide),
        expand_eulerProdPow ℤ (m := 1) (n := 3) (by decide) (by decide)] using
        congrArg (PowerSeries.expand 3 (by decide)) hphi
    have hpsi3 : (ramanujanPsi ℤ).expand 3 (by decide) * eulerProdPow ℤ 3 = eulerProdPow ℤ 6 ^ 2 := by
      simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 1) (n := 3) (by decide) (by decide),
        expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide)] using
        congrArg (PowerSeries.expand 3 (by decide)) hpsi
    have hJ : ∀ (a1 a2 a3 a6 : ℕ), E30 a1 a2 a3 0 a6 0 0 0 =
        eulerProdPow ℤ 1 ^ a1 * eulerProdPow ℤ 2 ^ a2 * eulerProdPow ℤ 3 ^ a3 * eulerProdPow ℤ 6 ^ a6 := by
      intro a1 a2 a3 a6
      simpa using E30_eq_eulerProdPow_nonneg (a1 := a1) (a2 := a2) (a3 := a3)
        (a5 := 0) (a6 := a6) (a10 := 0) (a15 := 0) (a30 := 0)
    have hd0 : (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * fTheta (X : ℤ⟦X⟧) (X ^ 2) = d0 := by
      apply (isUnit_E30 1 0 0 0 2 0 0 0).mul_left_cancel
      have hR : E30 1 0 0 0 2 0 0 0 * d0 = eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 4 := by
        dsimp only [d0]; rw [E30_mul]; simpa using hJ 0 1 4 0
      rw [hR, show E30 1 0 0 0 2 0 0 0 = eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 2 by simpa using hJ 1 0 0 2]
      calc _ = ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) *
                (fTheta X (X ^ 2) * eulerProdPow ℤ 1 * eulerProdPow ℤ 6) := by ring
        _ = eulerProdPow ℤ 3 ^ 2 * (eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 2) := by rw [hphi3, fTheta_one_two_mul]
        _ = _ := by ring
    have hd1 : (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * (ramanujanPsi ℤ).expand 3 (by decide) -
        2 * fTheta (-X : ℤ⟦X⟧) (-(X ^ 5)) * fTheta X (X ^ 2) = d1 := by
      apply ((isUnit_eulerProdPow ℤ (k := 1) (by decide)).mul ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).mul
          ((isUnit_eulerProdPow ℤ (k := 3) (by decide)).mul (isUnit_eulerProdPow ℤ (k := 6) (by decide))))).mul_left_cancel
      rw [show d1 = -(eulerProdPow ℤ 3 * eulerProdPow ℤ 6) by dsimp only [d1]; simpa using congrArg Neg.neg (hJ 0 0 1 1)]
      calc _ = eulerProdPow ℤ 1 * eulerProdPow ℤ 2 *
                ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) *
                ((ramanujanPsi ℤ).expand 3 (by decide) * eulerProdPow ℤ 3) -
              2 * (fTheta (-X) (-(X ^ 5)) * eulerProdPow ℤ 2 * eulerProdPow ℤ 3) *
                (fTheta X (X ^ 2) * eulerProdPow ℤ 1 * eulerProdPow ℤ 6) := by ring
        _ = _ := by rw [hphi3, hpsi3, fTheta_neg_one_five_mul, fTheta_one_two_mul]; ring
    have hd2 : -2 * fTheta (-X : ℤ⟦X⟧) (-(X ^ 5)) * (ramanujanPsi ℤ).expand 3 (by decide) = d2 := by
      apply (isUnit_E30 0 1 2 0 0 0 0 0).mul_left_cancel
      have hR : E30 0 1 2 0 0 0 0 0 * d2 = -2 * (eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 4) := by
        dsimp only [d2]
        rw [show E30 0 1 2 0 0 0 0 0 * (-2 * E30 1 (-1) (-2) 0 4 0 0 0) =
            -2 * (E30 0 1 2 0 0 0 0 0 * E30 1 (-1) (-2) 0 4 0 0 0) by ring, E30_mul]
        have h1004 : E30 1 0 0 0 4 0 0 0 = eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 4 := by simpa using hJ 1 0 0 4
        rw [show E30 (0 + 1) (1 + -1) (2 + -2) (0 + 0) (0 + 4) (0 + 0) (0 + 0) (0 + 0) = E30 1 0 0 0 4 0 0 0 from rfl, h1004]
      rw [hR, show E30 0 1 2 0 0 0 0 0 = eulerProdPow ℤ 2 * eulerProdPow ℤ 3 ^ 2 by simpa using hJ 0 1 2 0]
      calc _ = -2 * (fTheta (-X) (-(X ^ 5)) * eulerProdPow ℤ 2 * eulerProdPow ℤ 3) *
                ((ramanujanPsi ℤ).expand 3 (by decide) * eulerProdPow ℤ 3) := by ring
        _ = _ := by rw [fTheta_neg_one_five_mul, hpsi3]; ring
    rw [← hprod, ramanujanPhi_neg_dissect3, ramanujanPsi_dissect3, ← hd0, ← hd1, ← hd2,
      (expand_expand_ps (a := 3) (b := 3) (by decide) (by decide) _).symm,
      (expand_expand_ps (a := 3) (b := 3) (by decide) (by decide) _).symm]
    simp only [map_sub, map_mul, map_neg, map_ofNat]; ring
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
  simp only [map_mul, map_pow, PowerSeries.expand_X]; ring

/-! ### Section 3: Exact 3-Dissections and Cubic Norms of `j(q; 5)` and `j(q²; 5)` -/

noncomputable def u0_15 : ℤ⟦X⟧ := fTheta (-(X ^ 6)) (-(X ^ 9))
noncomputable def u1_15 : ℤ⟦X⟧ := fTheta (-(X ^ 4)) (-(X ^ 11)) + X * fTheta (-X) (-(X ^ 14))
noncomputable def v0_15 : ℤ⟦X⟧ := fTheta (-(X ^ 7)) (-(X ^ 8)) - X * fTheta (-(X ^ 2)) (-(X ^ 13))
noncomputable def v2_15 : ℤ⟦X⟧ := fTheta (-(X ^ 3)) (-(X ^ 12))

private lemma finsum_split_mod3 (g : ℤ → ℤ) (N : ℕ)
    (hsupp : ∀ m : ℤ, g m ≠ 0 → -(N : ℤ) ≤ m ∧ m ≤ (N : ℤ)) :
    (∑ᶠ m : ℤ, g m) =
      (∑ᶠ k : ℤ, g (3 * k)) + (∑ᶠ k : ℤ, g (3 * k + 1)) + (∑ᶠ k : ℤ, g (3 * k - 1)) := by
  have hsub : g.support ⊆ (Finset.Icc (-3 * (N : ℤ) - 1) (3 * (N : ℤ) + 1) : Set ℤ) := fun m hm ↦ by
    have := hsupp m (Function.mem_support.mp hm); simp only [Finset.coe_Icc, Set.mem_Icc]; omega
  have hsub' : ∀ c : ℤ, (-1 ≤ c ∧ c ≤ 1) →
      (fun k : ℤ ↦ g (3 * k + c)).support ⊆ (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := fun c hc k hk ↦ by
    have := hsupp (3 * k + c) (Function.mem_support.mp hk); simp only [Finset.coe_Icc, Set.mem_Icc]; omega
  rw [finsum_eq_sum_of_support_subset g hsub,
    finsum_eq_sum_of_support_subset _ (by simpa only [add_zero] using hsub' 0 (by omega)),
    finsum_eq_sum_of_support_subset _ (hsub' 1 (by omega)),
    finsum_eq_sum_of_support_subset _ (by simpa only [← sub_eq_add_neg] using hsub' (-1) (by omega)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  clear hsupp hsub hsub'
  induction N with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, neg_zero, zero_sub, zero_add, Finset.Icc_self, Finset.sum_singleton]
    rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
    simp [Finset.sum_insert, Finset.sum_singleton]; ring
  | succ M ih =>
    have hL : Finset.Icc (-3 * ((M + 1 : ℕ) : ℤ) - 1) (3 * ((M + 1 : ℕ) : ℤ) + 1) =
        insert (-3 * (M : ℤ) - 4) (insert (-3 * (M : ℤ) - 3) (insert (-3 * (M : ℤ) - 2)
          (insert (3 * (M : ℤ) + 2) (insert (3 * (M : ℤ) + 3) (insert (3 * (M : ℤ) + 4)
            (Finset.Icc (-3 * (M : ℤ) - 1) (3 * (M : ℤ) + 1))))))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have hR : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-(M : ℤ) - 1) (insert ((M : ℤ) + 1) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [hL, hR]
    repeat rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
    rw [ih]
    have h1 : 3 * (-(M : ℤ) - 1) = -3 * (M : ℤ) - 3 := by ring
    have h2 : -3 * (M : ℤ) - 3 + 1 = -3 * (M : ℤ) - 2 := by ring
    have h3 : -3 * (M : ℤ) - 3 - 1 = -3 * (M : ℤ) - 4 := by ring
    have h4 : 3 * ((M : ℤ) + 1) = 3 * (M : ℤ) + 3 := by ring
    have h5 : 3 * (M : ℤ) + 3 + 1 = 3 * (M : ℤ) + 4 := by ring
    have h6 : 3 * (M : ℤ) + 3 - 1 = 3 * (M : ℤ) + 2 := by ring
    simp only [h1, h2, h3, h4, h5, h6]; ring

private lemma finsum_jtp_coeff_shift {r : ℕ} (hr0 : 0 < r) (hr15 : r < 15) (c n : ℕ)
    (e : ℤ → ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (he : ∀ k : ℤ, e k = 3 * jtpPowExp 15 r k + c) :
    (∑ᶠ k : ℤ, if e k = n then s * (-1 : ℤ) ^ k.natAbs else 0) =
      s * ((X : ℤ⟦X⟧) ^ c * (jtpPowSeries ℤ 15 r).expand 3 (by decide)).coeff n := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hge : c ≤ n
  · rw [ite_eq_left hge]
    by_cases hd : 3 ∣ (n - c)
    · obtain ⟨j, hj⟩ := hd
      rw [hj, PowerSeries.coeff_expand_mul, coeff_jtpPowSeries_finsum hr0 hr15]
      have hmul : s * (∑ᶠ k : ℤ, if jtpPowExp 15 r k = j then (-1 : ℤ) ^ k.natAbs else 0) =
          ∑ᶠ k : ℤ, if jtpPowExp 15 r k = j then s * (-1 : ℤ) ^ k.natAbs else 0 := by
        rcases hs with rfl | rfl
        · simp
        · simp only [neg_one_mul]; rw [← finsum_neg_int]; refine finsum_congr fun k ↦ by split_ifs <;> ring
      rw [hmul]
      refine finsum_congr fun k ↦ ?_
      have hk := he k
      by_cases hkj : jtpPowExp 15 r k = j <;> simp [hkj, show e k = n ↔ jtpPowExp 15 r k = j by omega]
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd, mul_zero]
      exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right fun hc ↦
        hd ⟨jtpPowExp 15 r k, by have := he k; omega⟩
  · rw [ite_eq_right hge, mul_zero]
    exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right fun hc ↦ by have := he k; omega

private lemma jtp5_dissect3 {r r0 r1 r2 : ℕ} (hr0 : 0 < r) (hr5 : r < 5)
    (h0p : 0 < r0 ∧ r0 < 15) (h1p : 0 < r1 ∧ r1 < 15) (h2p : 0 < r2 ∧ r2 < 15)
    (c1 c2 : ℕ)
    (he0 : ∀ k : ℤ, jtpPowExp 5 r (3 * k) = 3 * jtpPowExp 15 r0 k)
    (he1 : ∀ k : ℤ, jtpPowExp 5 r (3 * k + 1) = 3 * jtpPowExp 15 r1 k + c1)
    (he2 : ∀ k : ℤ, jtpPowExp 5 r (3 * k - 1) = 3 * jtpPowExp 15 r2 (-k) + c2) :
    jtpPowSeries ℤ 5 r =
      (jtpPowSeries ℤ 15 r0).expand 3 (by decide) -
        X ^ c1 * (jtpPowSeries ℤ 15 r1).expand 3 (by decide) -
        X ^ c2 * (jtpPowSeries ℤ 15 r2).expand 3 (by decide) := by
  ext n
  rw [coeff_jtpPowSeries_finsum hr0 hr5, map_sub, map_sub]
  rw [finsum_split_mod3 _ (n + 2) fun m hm ↦ by
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hm
    have : m.natAbs ≤ n + 1 := by
      by_contra hgt
      exact absurd hm.1 (by have := jtpPowExp_gt_of_natAbs_gt hr0 hr5 (d := n) (m := m) (by omega); omega)
    omega]
  have hsum0 : (∑ᶠ k : ℤ, if jtpPowExp 5 r (3 * k) = n then (-1 : ℤ) ^ (3 * k).natAbs else 0) =
      ((jtpPowSeries ℤ 15 r0).expand 3 (by decide)).coeff n := by
    have h := finsum_jtp_coeff_shift h0p.1 h0p.2 0 n (fun k ↦ jtpPowExp 5 r (3 * k)) 1 (Or.inl rfl)
      (fun k ↦ by simpa using he0 k)
    simp only [one_mul, pow_zero] at h
    rw [← h]; refine finsum_congr fun k ↦ ?_
    split_ifs; · exact neg_one_pow_eq_of_mod_two (by rw [Int.natAbs_mul]; change (3 * k.natAbs) % 2 = k.natAbs % 2; omega)
    · rfl
  have hsum1 : (∑ᶠ k : ℤ, if jtpPowExp 5 r (3 * k + 1) = n then (-1 : ℤ) ^ (3 * k + 1).natAbs else 0) =
      -((X : ℤ⟦X⟧) ^ c1 * (jtpPowSeries ℤ 15 r1).expand 3 (by decide)).coeff n := by
    have h := finsum_jtp_coeff_shift h1p.1 h1p.2 c1 n (fun k ↦ jtpPowExp 5 r (3 * k + 1)) (-1) (Or.inr rfl) he1
    simp only [neg_one_mul] at h
    rw [← h]; refine finsum_congr fun k ↦ ?_
    split_ifs; · exact neg_one_pow_eq_neg_of_mod_two (by omega)
    · rfl
  have hsum2 : (∑ᶠ k : ℤ, if jtpPowExp 5 r (3 * k - 1) = n then (-1 : ℤ) ^ (3 * k - 1).natAbs else 0) =
      -((X : ℤ⟦X⟧) ^ c2 * (jtpPowSeries ℤ 15 r2).expand 3 (by decide)).coeff n := by
    have h := finsum_jtp_coeff_shift h2p.1 h2p.2 c2 n (fun k ↦ jtpPowExp 5 r (3 * (-k) - 1)) (-1) (Or.inr rfl)
      (fun k ↦ by simpa using he2 (-k))
    simp only [neg_one_mul] at h
    rw [← finsum_comp_neg_int, ← h]; refine finsum_congr fun k ↦ ?_
    split_ifs; · exact neg_one_pow_eq_neg_of_mod_two (by omega)
    · rfl
  rw [hsum0, hsum1, hsum2]; ring

lemma fTheta_1_5_dissect3 :
    fTheta (-X : ℤ⟦X⟧) (-(X ^ 4)) =
      u0_15.expand 3 (by decide) - X * u1_15.expand 3 (by decide) := by
  unfold u0_15 u1_15
  rw [show fTheta (-X : ℤ⟦X⟧) (-(X ^ 4)) = jtpPowSeries ℤ 5 1 by
        simpa [pow_one] using jacobi_triple_product_neg_pow ℤ (k := 5) (r := 1) (by decide) (by decide),
    show fTheta (-(X ^ 6) : ℤ⟦X⟧) (-(X ^ 9)) = jtpPowSeries ℤ 15 6 from
        jacobi_triple_product_neg_pow ℤ (k := 15) (r := 6) (by decide) (by decide),
    show fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 11)) = jtpPowSeries ℤ 15 4 from
        jacobi_triple_product_neg_pow ℤ (k := 15) (r := 4) (by decide) (by decide),
    show fTheta (-X : ℤ⟦X⟧) (-(X ^ 14)) = jtpPowSeries ℤ 15 1 by
        simpa [pow_one] using jacobi_triple_product_neg_pow ℤ (k := 15) (r := 1) (by decide) (by decide),
    jtp5_dissect3 (r := 1) (r0 := 6) (r1 := 1) (r2 := 4) (by decide) (by decide)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ 4 1
      (fun k ↦ by
        have h1 := two_mul_jtpPowExp_eq (k := 5) (r := 1) (by decide) (by decide) (3 * k)
        have h2 := two_mul_jtpPowExp_eq (k := 15) (r := 6) (by decide) (by decide) k
        norm_num at h1 h2; exact_mod_cast (show (jtpPowExp 5 1 (3 * k) : ℤ) = 3 * jtpPowExp 15 6 k by nlinarith))
      (fun k ↦ by
        have h1 := two_mul_jtpPowExp_eq (k := 5) (r := 1) (by decide) (by decide) (3 * k + 1)
        have h2 := two_mul_jtpPowExp_eq (k := 15) (r := 1) (by decide) (by decide) k
        norm_num at h1 h2; exact_mod_cast (show (jtpPowExp 5 1 (3 * k + 1) : ℤ) = 3 * jtpPowExp 15 1 k + 4 by nlinarith))
      (fun k ↦ by
        have h1 := two_mul_jtpPowExp_eq (k := 5) (r := 1) (by decide) (by decide) (3 * k - 1)
        have h2 := two_mul_jtpPowExp_eq (k := 15) (r := 4) (by decide) (by decide) (-k)
        norm_num at h1 h2; exact_mod_cast (show (jtpPowExp 5 1 (3 * k - 1) : ℤ) = 3 * jtpPowExp 15 4 (-k) + 1 by nlinarith))]
  simp only [map_add, map_mul, PowerSeries.expand_X]; ring

lemma fTheta_2_5_dissect3 :
    fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3)) =
      v0_15.expand 3 (by decide) - X ^ 2 * v2_15.expand 3 (by decide) := by
  unfold v0_15 v2_15
  rw [show fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3)) = jtpPowSeries ℤ 5 2 from
        jacobi_triple_product_neg_pow ℤ (k := 5) (r := 2) (by decide) (by decide),
    show fTheta (-(X ^ 7) : ℤ⟦X⟧) (-(X ^ 8)) = jtpPowSeries ℤ 15 7 from
        jacobi_triple_product_neg_pow ℤ (k := 15) (r := 7) (by decide) (by decide),
    show fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 13)) = jtpPowSeries ℤ 15 2 from
        jacobi_triple_product_neg_pow ℤ (k := 15) (r := 2) (by decide) (by decide),
    show fTheta (-(X ^ 3) : ℤ⟦X⟧) (-(X ^ 12)) = jtpPowSeries ℤ 15 3 from
        jacobi_triple_product_neg_pow ℤ (k := 15) (r := 3) (by decide) (by decide),
    jtp5_dissect3 (r := 2) (r0 := 7) (r1 := 2) (r2 := 3) (by decide) (by decide)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ 3 2
      (fun k ↦ by
        have h1 := two_mul_jtpPowExp_eq (k := 5) (r := 2) (by decide) (by decide) (3 * k)
        have h2 := two_mul_jtpPowExp_eq (k := 15) (r := 7) (by decide) (by decide) k
        norm_num at h1 h2; exact_mod_cast (show (jtpPowExp 5 2 (3 * k) : ℤ) = 3 * jtpPowExp 15 7 k by nlinarith))
      (fun k ↦ by
        have h1 := two_mul_jtpPowExp_eq (k := 5) (r := 2) (by decide) (by decide) (3 * k + 1)
        have h2 := two_mul_jtpPowExp_eq (k := 15) (r := 2) (by decide) (by decide) k
        norm_num at h1 h2; exact_mod_cast (show (jtpPowExp 5 2 (3 * k + 1) : ℤ) = 3 * jtpPowExp 15 2 k + 3 by nlinarith))
      (fun k ↦ by
        have h1 := two_mul_jtpPowExp_eq (k := 5) (r := 2) (by decide) (by decide) (3 * k - 1)
        have h2 := two_mul_jtpPowExp_eq (k := 15) (r := 3) (by decide) (by decide) (-k)
        norm_num at h1 h2; exact_mod_cast (show (jtpPowExp 5 2 (3 * k - 1) : ℤ) = 3 * jtpPowExp 15 3 (-k) + 2 by nlinarith))]
  simp only [map_sub, map_mul, PowerSeries.expand_X]

end LostNotebook.MockTheta.TenthOrder
