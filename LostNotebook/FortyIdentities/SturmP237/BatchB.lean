/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP237.BatchA

/-!
# Book p. 237 Forty Identities — Batch B (`LN_p237_id13, 15, 16, 17, 19`)

Completes the remaining five Book p. 237 Rogers–Ramanujan identities (closing `forty_identities.json`
to 42/42 = 100%):
* `LN_p237_id13` (level 46, `k = 4`, `B = 24`):
  `(G(x²) G(x²³) + x⁵ H(x²) H(x²³)) (G(x⁴⁶) H(x) - x⁹ G(x) H(x⁴⁶)) = χ(-x) χ(-x²³) + x + 2 x² / (χ(-x) χ(-x²³))`
* `LN_p237_id15` (level 66, `k = 4`, `B = 48`):
  `(G(x²) G(x³³) + x⁷ H(x²) H(x³³)) / (G(x⁶⁶) H(x) - x¹³ H(x⁶⁶) G(x)) = χ(-x³) / χ(-x¹¹)`
* `LN_p237_id16` (level 66, `k = 4`, `B = 48`):
  `(G(x³) G(x²²) + x⁵ H(x³) H(x²²)) / (G(x¹¹) H(x⁶) - x G(x⁶) H(x¹¹)) = χ(-x³³) / χ(-x)`
* `LN_p237_id17` (level 54, `k = 4`, `B = 36`):
  `(G(x) G(x⁵⁴) + x¹¹ H(x) H(x⁵⁴)) / (G(x²⁷) H(x²) - x⁵ G(x²) H(x²⁷)) = χ(-x³) χ(-x²⁷) / (χ(-x) χ(-x⁹))`
* `LN_p237_id19` (level 94, `k = 4`, `B = 48`, nested radical):
  `(G(x) G(x⁹⁴) + x¹⁹ H(x) H(x⁹⁴)) (G(x⁴⁷) H(x²) - x⁹ G(x²) H(x⁴⁷))`
  `= χ(-x) χ(-x⁴⁷) + 2 x² + 2 x⁴ / (χ(-x) χ(-x⁴⁷)) + x √(4 χ(-x) χ(-x⁴⁷) + 9 x² + 8 x⁴ / (χ(-x) χ(-x⁴⁷)))`
-/

@[expose] public section

open Finset PowerSeries LostNotebook LostNotebook.Core.ModularSturm

namespace LostNotebook.FortyIdentities.SturmP237

/-! ### Section 1: `LN_p237_id13` (Level 46, Weight 4, Sturm Bound `B = 24`) -/

section ID13

private def facA46 : RRFactor 46 :=
  RRFactor.mkA 2 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def facB46 : RRFactor 46 :=
  RRFactor.mkB 46 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def m13_base : ℕ → ℤ
  | 1 => 2 | 23 => 2 | _ => 0

private def m13_C2 : ℕ → ℤ
  | 1 => 3 | 2 => -1 | 23 => 3 | 46 => -1 | _ => 0

private def m13_Cm2 : ℕ → ℤ
  | 1 => 1 | 2 => 1 | 23 => 1 | 46 => 1 | _ => 0

private noncomputable def piece13 : RRModPiece 46 4 :=
  let p0 := rrMonomialPiece 46 4 2 [facA46, facA46, facB46, facB46] m13_base
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p1 := rrMonomialPiece 46 4 3 [facA46, facB46] m13_base
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p2 := rrMonomialPiece 46 4 4 [] m13_base
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p3 := rrMonomialPiece 46 4 2 [] m13_C2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p4 := rrMonomialPiece 46 4 6 [] m13_Cm2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (((p0.sub (p1.smulInt 2)).sub (p2.smulInt 3)).sub p3).sub (p4.smulInt 4)

private lemma id13_cleared_int :
    (facA46.formalSeries * facB46.formalSeries - X) *
      (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 23 (by decide)) =
    (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 23 (by decide)) ^ 2 +
      2 * X ^ 2 := by
  set P := facA46.formalSeries * facB46.formalSeries
  set c1 : ℤ⟦X⟧ := negSubst ℤ (ramanujanChi ℤ)
  set c23 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 23 (by decide)
  set C := c1 * c23
  have hc1_eq : c1 = etaFormalProd ℤ 46 (fun δ ↦ (if δ = 1 then 1 else 0) + (if δ = 2 then -1 else 0)) := by
    simpa [c1, PowerSeries.expand_one] using
      chiNeg_expand_eq_etaFormalProd (N := 46) (d := 1) (by decide) (by decide) (by decide)
  have hc23_eq : c23 = etaFormalProd ℤ 46 (fun δ ↦ (if δ = 23 then 1 else 0) + (if δ = 46 then -1 else 0)) :=
    chiNeg_expand_eq_etaFormalProd (N := 46) (d := 23) (by decide) (by decide) (by decide)
  have hC_eq : C = etaFormalProd ℤ 46 (fun δ ↦ (if δ = 1 then 1 else 0) + (if δ = 2 then -1 else 0) +
      (if δ = 23 then 1 else 0) + (if δ = 46 then -1 else 0)) := by
    rw [show C = c1 * c23 from rfl, hc1_eq, hc23_eq, ← etaFormalProd_add]
    congr 1; ext δ; ring
  have he_base : etaFormalProd ℤ 46 (fun δ ↦ 2 * m13_base δ) =
      C ^ 2 * etaFormalProd ℤ 46 (fun δ ↦ 2 * m13_Cm2 δ) := by
    rw [hC_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h23 : δ = 23 <;> by_cases h46 : δ = 46 <;>
      simp [m13_base, m13_Cm2, h1, h2, h23, h46]
  have he_C2 : etaFormalProd ℤ 46 (fun δ ↦ 2 * m13_C2 δ) =
      C ^ 4 * etaFormalProd ℤ 46 (fun δ ↦ 2 * m13_Cm2 δ) := by
    rw [hC_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h23 : δ = 23 <;> by_cases h46 : δ = 46 <;>
      simp [m13_C2, m13_Cm2, h1, h2, h23, h46]
  have hser : piece13.series =
      X ^ 2 * (((P - X) * C - (C ^ 2 + 2 * X ^ 2)) * ((P - X) * C + (C ^ 2 + 2 * X ^ 2))) *
        etaFormalProd ℤ 46 (fun δ ↦ 2 * m13_Cm2 δ) := by
    simp only [piece13, RRModPiece.sub, RRModPiece.smulInt, rrMonomialPiece,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_ofNat]
    rw [he_base, he_C2]
    simp only [P]
    ring
  let lA46 : List ℤ := [1, 0, 1, 0, 1, 1, 1, 0, 2, 1, 2, 1, 3, 1, 3, 1, 4, 2, 5, 2, 6, 3, 7]
  let lB46 : List ℤ := [1, 0, 1, 1, 1, 1, 2, 2, 3, 2, 3, 3, 5, 4, 6, 6, 8, 8, 10, 10, 13, 13, 16]
  let lP13 : List ℤ := [1, 0, 2, 1, 3, 3, 5, 5, 10, 8, 14, 14, 23, 21, 33, 32, 49, 49, 69, 70, 99, 100, 136]
  let lC13 : List ℤ := [1, -1, 0, -1, 1, -1, 1, -1, 2, -2, 2, -2, 3, -3, 3, -4, 5, -5, 5, -6, 7, -8, 8]
  have hA_m : Matches 22 facA46.formalSeries lA46 :=
    (Matches.rrFactor (B := 22) (by decide) facA46).of_lEq rfl
  have hB_m : Matches 22 facB46.formalSeries lB46 :=
    (Matches.rrFactor (B := 22) (by decide) facB46).of_lEq rfl
  have hP_m : Matches 22 P lP13 := (hA_m.mul hB_m).of_lEq rfl
  have hc1_m := matches_NChi48.mono (by decide : 22 ≤ 48)
  have hc23_m := (matches_NChi48.mono (by decide : 22 ≤ 48)).expand (k := 23) (by decide)
  have hC_m : Matches 22 C lC13 := (hc1_m.mul hc23_m).of_lEq rfl
  have hX_m : Matches 22 (X : ℤ⟦X⟧) (lShift 22 1 (lOne 22)) := by
    simpa using (matches_one 22).X_pow_mul 1
  have h2X2_m : Matches 22 (PowerSeries.C (2 : ℤ) * (X : ℤ⟦X⟧) ^ 2)
      (lScale 2 (lShift 22 2 (lOne 22))) := by
    simpa using ((matches_one 22).X_pow_mul 2).C_mul 2
  have hdiff_m := ((hP_m.sub hX_m).mul hC_m).sub ((hC_m.pow 2).add h2X2_m)
  have hdiff_zero : ∀ i ≤ 22, ((P - X) * C - (C ^ 2 + 2 * X ^ 2)).coeff i = 0 := by
    simpa [map_ofNat] using hdiff_m.coeff_eq_zero_of_lEq_zero rfl
  have hP0 : piece13.series = 0 := by
    refine piece13.eq_zero_of_sturm fun i hi ↦ ?_
    rw [dedekindPsi_fortySix] at hi
    rw [hser, mul_assoc]
    exact coeff_X_pow_mul_eq_zero_le (B := 24) (v := 2)
      (coeff_mul_eq_zero_of_left_le (coeff_mul_eq_zero_of_left_le hdiff_zero)) i hi
  rw [hser] at hP0
  have h1 : X ^ 2 * (((P - X) * C - (C ^ 2 + 2 * X ^ 2)) * ((P - X) * C + (C ^ 2 + 2 * X ^ 2))) = 0 :=
    (isUnit_etaFormalProd ℤ 46 _).mul_right_cancel (by simpa using hP0)
  have h2 := eq_zero_of_X_pow_mul_eq_zero h1
  have hsq : ((P - X) * C) ^ 2 = (C ^ 2 + 2 * X ^ 2) ^ 2 := by linear_combination h2
  have hP0_c : PowerSeries.constantCoeff P = 1 := by
    rw [show P = facA46.formalSeries * facB46.formalSeries from rfl, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_RRFactor facA46 (by decide), coeff_zero_RRFactor facB46 (by decide), mul_one]
  have hC0_c : PowerSeries.constantCoeff C = 1 := by
    simp only [C, c1, c23, map_mul, constantCoeff_negSubst, constantCoeff_ramanujanChi,
      PowerSeries.constantCoeff_expand, mul_one]
  refine eq_of_sq_eq_of_coeff_zero hsq ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_add, map_pow,
      map_ofNat, hP0_c, hC0_c, PowerSeries.constantCoeff_X, sub_zero, mul_one, one_pow,
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, hP0_c, hC0_c,
      PowerSeries.constantCoeff_X, sub_zero, mul_one, ne_eq, one_ne_zero, not_false_eq_true]

/-- Catalog ID: LN_p237_id13
Book p. 237, lines 14–15 (Berndt et al. Entry 3.29), cleared-denominator form over any commutative
ring `R`:
`(G(x²) G(x²³) + x⁵ H(x²) H(x²³)) (G(x⁴⁶) H(x) - x⁹ G(x) H(x⁴⁶)) χ(-x) χ(-x²³)`
`= (χ(-x) χ(-x²³))² + x χ(-x) χ(-x²³) + 2 x²`. -/
theorem LN_p237_id13_cleared (R : Type*) [CommRing R] :
    ((rogersG R).expand 2 (by decide) * (rogersG R).expand 23 (by decide) +
      X ^ 5 * ((rogersH R).expand 2 (by decide) * (rogersH R).expand 23 (by decide))) *
    ((rogersG R).expand 46 (by decide) * rogersH R -
      X ^ 9 * (rogersG R * (rogersH R).expand 46 (by decide))) *
    (negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 23 (by decide)) =
    (negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 23 (by decide)) ^ 2 +
    X * (negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 23 (by decide)) +
    2 * X ^ 2 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id13_cleared_int
  simp only [facA46, facB46, RRFactor.mkA, RRFactor.mkB, RRFactor.formalSeries, Bool.false_eq_true,
    ↓reduceIte, map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_expand,
    map_negSubst, map_rogersG, map_rogersH, map_ramanujanChi, PowerSeries.expand_one,
    AlgHom.id_apply, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv] at h
  linear_combination h

/-- Catalog ID: LN_p237_id13
Book p. 237, lines 14–15 (Berndt et al. Entry 3.29) over any field `K`:
`(G(x²) G(x²³) + x⁵ H(x²) H(x²³)) (G(x⁴⁶) H(x) - x⁹ G(x) H(x⁴⁶))`
`= χ(-x) χ(-x²³) + x + 2 x² / (χ(-x) χ(-x²³))`. -/
theorem LN_p237_id13 {K : Type*} [Field K] :
    ((rogersG K).expand 2 (by decide) * (rogersG K).expand 23 (by decide) +
      X ^ 5 * ((rogersH K).expand 2 (by decide) * (rogersH K).expand 23 (by decide))) *
    ((rogersG K).expand 46 (by decide) * rogersH K -
      X ^ 9 * (rogersG K * (rogersH K).expand 46 (by decide))) =
    negSubst K (ramanujanChi K) * (negSubst K (ramanujanChi K)).expand 23 (by decide) + X +
      2 * X ^ 2 * (negSubst K (ramanujanChi K) *
        (negSubst K (ramanujanChi K)).expand 23 (by decide))⁻¹ := by
  set C : K⟦X⟧ := negSubst K (ramanujanChi K) * (negSubst K (ramanujanChi K)).expand 23 (by decide)
  have hC : IsUnit C :=
    ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)).mul
      ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)))
  apply hC.mul_right_cancel
  have h1 : C⁻¹ * C = 1 := by rw [mul_comm]; exact (eq_mul_inv_of_mul_eq hC (one_mul C)).symm
  rw [LN_p237_id13_cleared K]
  calc C ^ 2 + X * C + 2 * X ^ 2
      = C ^ 2 + X * C + 2 * X ^ 2 * (C⁻¹ * C) := by rw [h1, mul_one]
    _ = (C + X + 2 * X ^ 2 * C⁻¹) * C := by ring

end ID13

/-! ### Section 2: `LN_p237_id15` (Level 66, Weight 4, Sturm Bound `B = 48`) -/

section ID15

private def facA15 : RRFactor 66 :=
  RRFactor.mkA 2 33 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def facB15 : RRFactor 66 :=
  RRFactor.mkB 66 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def m15_0 : ℕ → ℤ
  | 3 => 1 | 6 => 2 | 11 => 1 | _ => 0

private def m15_1 : ℕ → ℤ
  | 3 => 2 | 6 => 1 | 22 => 1 | _ => 0

private def rBase15 : ℕ → ℤ
  | 3 => 2 | 6 => 4 | 22 => 2 | _ => 0

private noncomputable def piece15 : RRModPiece 66 4 :=
  (rrMonomialPiece 66 4 1 [facA15, facA15] m15_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).sub
  (rrMonomialPiece 66 4 1 [facB15, facB15] m15_1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private lemma id15_cleared_int :
    facA15.formalSeries * (negSubst ℤ (ramanujanChi ℤ)).expand 11 (by decide) =
      facB15.formalSeries * (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) := by
  set A := facA15.formalSeries
  set B := facB15.formalSeries
  set c3 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide)
  set c11 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 11 (by decide)
  have hc3_eq : c3 = etaFormalProd ℤ 66 (fun δ ↦ (if δ = 3 then 1 else 0) + (if δ = 6 then -1 else 0)) :=
    chiNeg_expand_eq_etaFormalProd (N := 66) (d := 3) (by decide) (by decide) (by decide)
  have hc11_eq : c11 = etaFormalProd ℤ 66 (fun δ ↦ (if δ = 11 then 1 else 0) + (if δ = 22 then -1 else 0)) :=
    chiNeg_expand_eq_etaFormalProd (N := 66) (d := 11) (by decide) (by decide) (by decide)
  have he0 : etaFormalProd ℤ 66 (fun δ ↦ 2 * m15_0 δ) = c11 ^ 2 * etaFormalProd ℤ 66 rBase15 := by
    rw [hc11_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h3 : δ = 3 <;> by_cases h6 : δ = 6 <;> by_cases h11 : δ = 11 <;> by_cases h22 : δ = 22 <;>
      simp [m15_0, rBase15, h3, h6, h11, h22]
  have he1 : etaFormalProd ℤ 66 (fun δ ↦ 2 * m15_1 δ) = c3 ^ 2 * etaFormalProd ℤ 66 rBase15 := by
    rw [hc3_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h3 : δ = 3 <;> by_cases h6 : δ = 6 <;> by_cases h11 : δ = 11 <;> by_cases h22 : δ = 22 <;>
      simp [m15_1, rBase15, h3, h6, h11, h22]
  have hser : piece15.series =
      X ^ 1 * ((A * c11 - B * c3) * (A * c11 + B * c3)) * etaFormalProd ℤ 66 rBase15 := by
    simp only [piece15, RRModPiece.sub, rrMonomialPiece, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [he0, he1]; ring
  let lA15 : List ℤ :=
    [1, 0, 1, 0, 1, 0, 1, 1, 2, 0, 2, 1, 3, 1, 3, 1, 4, 1, 5, 2, 6, 2, 7, 3, 9, 3, 10, 4, 12, 4,
     14, 6, 17, 7, 19, 9, 23, 10, 26, 12, 31, 14, 35, 17, 41, 19, 46, 23]
  let lB15 : List ℤ :=
    [1, 0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 6, 5, 7, 8, 10, 10, 13, 13, 17, 18, 21, 23, 28, 29, 35,
     38, 44, 47, 56, 59, 69, 74, 85, 92, 106, 113, 129, 140, 158, 170, 193, 207, 233, 252, 281, 304]
  have hA_m : Matches 47 A lA15 := (Matches.rrFactor (B := 47) (by decide) facA15).of_lEq rfl
  have hB_m : Matches 47 B lB15 := (Matches.rrFactor (B := 47) (by decide) facB15).of_lEq rfl
  have hc3_m := (matches_NChi48.mono (by decide : 47 ≤ 48)).expand (k := 3) (by decide)
  have hc11_m := (matches_NChi48.mono (by decide : 47 ≤ 48)).expand (k := 11) (by decide)
  have hdiff_zero : ∀ i ≤ 47, (A * c11 - B * c3).coeff i = 0 :=
    ((hA_m.mul hc11_m).sub (hB_m.mul hc3_m)).coeff_eq_zero_of_lEq_zero rfl
  have hP0 : piece15.series = 0 := by
    refine piece15.eq_zero_of_sturm fun i hi ↦ ?_
    rw [dedekindPsi_sixtySix] at hi
    rw [hser, mul_assoc]
    exact coeff_X_pow_mul_eq_zero_le (B := 48) (v := 1)
      (coeff_mul_eq_zero_of_left_le (coeff_mul_eq_zero_of_left_le hdiff_zero)) i hi
  rw [hser] at hP0
  have h1 : X ^ 1 * ((A * c11 - B * c3) * (A * c11 + B * c3)) = 0 :=
    (isUnit_etaFormalProd ℤ 66 rBase15).mul_right_cancel (by simpa using hP0)
  have hsq : (A * c11) ^ 2 = (B * c3) ^ 2 := by linear_combination eq_zero_of_X_pow_mul_eq_zero h1
  have hA0 : PowerSeries.constantCoeff A = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_RRFactor facA15 (by decide)
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_RRFactor facB15 (by decide)
  refine eq_of_sq_eq_of_coeff_zero hsq ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hA0, hB0, c3, c11,
      PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanChi]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hA0, c11,
      PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanChi,
      mul_one, ne_eq, one_ne_zero, not_false_eq_true]

/-- Catalog ID: LN_p237_id15
Book p. 237, line 17 (Berndt et al. Entry 3.31), cleared-denominator form over any commutative
ring `R`:
`(G(x²) G(x³³) + x⁷ H(x²) H(x³³)) χ(-x¹¹) = (G(x⁶⁶) H(x) - x¹³ H(x⁶⁶) G(x)) χ(-x³)`. -/
theorem LN_p237_id15_cleared (R : Type*) [CommRing R] :
    ((rogersG R).expand 2 (by decide) * (rogersG R).expand 33 (by decide) +
      X ^ 7 * ((rogersH R).expand 2 (by decide) * (rogersH R).expand 33 (by decide))) *
        (negSubst R (ramanujanChi R)).expand 11 (by decide) =
      ((rogersG R).expand 66 (by decide) * rogersH R -
        X ^ 13 * ((rogersH R).expand 66 (by decide) * rogersG R)) *
          (negSubst R (ramanujanChi R)).expand 3 (by decide) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id15_cleared_int
  simp only [facA15, facB15, RRFactor.mkA, RRFactor.mkB, RRFactor.formalSeries, Bool.false_eq_true,
    ↓reduceIte, map_add, map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_negSubst,
    map_rogersG, map_rogersH, map_ramanujanChi, PowerSeries.expand_one, AlgHom.id_apply,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv] at h
  exact h

/-- Catalog ID: LN_p237_id15
Book p. 237, line 17 (Berndt et al. Entry 3.31) over any field `K`:
`(G(x²) G(x³³) + x⁷ H(x²) H(x³³)) / (G(x⁶⁶) H(x) - x¹³ H(x⁶⁶) G(x)) = χ(-x³) / χ(-x¹¹)`. -/
theorem LN_p237_id15 {K : Type*} [Field K] :
    ((rogersG K).expand 2 (by decide) * (rogersG K).expand 33 (by decide) +
      X ^ 7 * ((rogersH K).expand 2 (by decide) * (rogersH K).expand 33 (by decide))) *
    ((rogersG K).expand 66 (by decide) * rogersH K -
      X ^ 13 * ((rogersH K).expand 66 (by decide) * rogersG K))⁻¹ =
    (negSubst K (ramanujanChi K)).expand 3 (by decide) *
      ((negSubst K (ramanujanChi K)).expand 11 (by decide))⁻¹ := by
  set A : K⟦X⟧ := (rogersG K).expand 2 (by decide) * (rogersG K).expand 33 (by decide) +
    X ^ 7 * ((rogersH K).expand 2 (by decide) * (rogersH K).expand 33 (by decide))
  set B : K⟦X⟧ := (rogersG K).expand 66 (by decide) * rogersH K -
    X ^ 13 * ((rogersH K).expand 66 (by decide) * rogersG K)
  set c3 : K⟦X⟧ := (negSubst K (ramanujanChi K)).expand 3 (by decide)
  set c11 : K⟦X⟧ := (negSubst K (ramanujanChi K)).expand 11 (by decide)
  have hB : IsUnit B := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [B, constantCoeff_rogersG, constantCoeff_rogersH, PowerSeries.constantCoeff_expand]
  have hc11 : IsUnit c11 :=
    (isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))
  apply (hB.mul hc11).mul_right_cancel
  have hB1 : B⁻¹ * B = 1 := by rw [mul_comm]; exact (eq_mul_inv_of_mul_eq hB (one_mul B)).symm
  have hc11_1 : c11⁻¹ * c11 = 1 := by
    rw [mul_comm]; exact (eq_mul_inv_of_mul_eq hc11 (one_mul c11)).symm
  calc A * B⁻¹ * (B * c11) = A * (B⁻¹ * B) * c11 := by ring
    _ = A * c11 := by rw [hB1, mul_one]
    _ = B * c3 := LN_p237_id15_cleared K
    _ = B * c3 * (c11⁻¹ * c11) := by rw [hc11_1, mul_one]
    _ = c3 * c11⁻¹ * (B * c11) := by ring

end ID15

/-! ### Section 3: `LN_p237_id16` (Level 66, Weight 4, Sturm Bound `B = 48`) -/

section ID16

private def facA16 : RRFactor 66 :=
  RRFactor.mkA 3 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def facB16 : RRFactor 66 :=
  RRFactor.mkB 11 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def m16_0 : ℕ → ℤ
  | 1 => 2 | 2 => 1 | 66 => 1 | _ => 0

private def m16_1 : ℕ → ℤ
  | 1 => 1 | 2 => 2 | 33 => 1 | _ => 0

private def rBase16 : ℕ → ℤ
  | 1 => 2 | 2 => 4 | 66 => 2 | _ => 0

private noncomputable def piece16 : RRModPiece 66 4 :=
  (rrMonomialPiece 66 4 5 [facA16, facA16] m16_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).sub
  (rrMonomialPiece 66 4 5 [facB16, facB16] m16_1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private lemma id16_cleared_int :
    facA16.formalSeries * negSubst ℤ (ramanujanChi ℤ) =
      facB16.formalSeries * (negSubst ℤ (ramanujanChi ℤ)).expand 33 (by decide) := by
  set A := facA16.formalSeries
  set B := facB16.formalSeries
  set c1 : ℤ⟦X⟧ := negSubst ℤ (ramanujanChi ℤ)
  set c33 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 33 (by decide)
  have hc1_eq : c1 = etaFormalProd ℤ 66 (fun δ ↦ (if δ = 1 then 1 else 0) + (if δ = 2 then -1 else 0)) := by
    simpa [c1, PowerSeries.expand_one] using
      chiNeg_expand_eq_etaFormalProd (N := 66) (d := 1) (by decide) (by decide) (by decide)
  have hc33_eq : c33 = etaFormalProd ℤ 66 (fun δ ↦ (if δ = 33 then 1 else 0) + (if δ = 66 then -1 else 0)) :=
    chiNeg_expand_eq_etaFormalProd (N := 66) (d := 33) (by decide) (by decide) (by decide)
  have he0 : etaFormalProd ℤ 66 (fun δ ↦ 2 * m16_0 δ) = c1 ^ 2 * etaFormalProd ℤ 66 rBase16 := by
    rw [hc1_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h33 : δ = 33 <;> by_cases h66 : δ = 66 <;>
      simp [m16_0, rBase16, h1, h2, h33, h66]
  have he1 : etaFormalProd ℤ 66 (fun δ ↦ 2 * m16_1 δ) = c33 ^ 2 * etaFormalProd ℤ 66 rBase16 := by
    rw [hc33_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h33 : δ = 33 <;> by_cases h66 : δ = 66 <;>
      simp [m16_1, rBase16, h1, h2, h33, h66]
  have hser : piece16.series =
      X ^ 5 * ((A * c1 - B * c33) * (A * c1 + B * c33)) * etaFormalProd ℤ 66 rBase16 := by
    simp only [piece16, RRModPiece.sub, rrMonomialPiece, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [he0, he1]; ring
  let lA16 : List ℤ :=
    [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 3, 1, 2, 4, 1, 2, 5, 1, 3, 6,
     1, 3, 7, 2, 4, 9, 2, 4, 10, 3, 6, 12, 3]
  let lB16 : List ℤ :=
    [1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0, 1, -2, 0, 0, 0,
     0, 1, -2, 0, 1, 0, 0, 2, -3, 0, 0, 0, 0, 2, -3]
  have hA_m : Matches 43 A lA16 := (Matches.rrFactor (B := 43) (by decide) facA16).of_lEq rfl
  have hB_m : Matches 43 B lB16 := (Matches.rrFactor (B := 43) (by decide) facB16).of_lEq rfl
  have hc1_m := matches_NChi48.mono (by decide : 43 ≤ 48)
  have hc33_m := (matches_NChi48.mono (by decide : 43 ≤ 48)).expand (k := 33) (by decide)
  have hdiff_zero : ∀ i ≤ 43, (A * c1 - B * c33).coeff i = 0 :=
    ((hA_m.mul hc1_m).sub (hB_m.mul hc33_m)).coeff_eq_zero_of_lEq_zero rfl
  have hP0 : piece16.series = 0 := by
    refine piece16.eq_zero_of_sturm fun i hi ↦ ?_
    rw [dedekindPsi_sixtySix] at hi
    rw [hser, mul_assoc]
    exact coeff_X_pow_mul_eq_zero_le (B := 48) (v := 5)
      (coeff_mul_eq_zero_of_left_le (coeff_mul_eq_zero_of_left_le hdiff_zero)) i hi
  rw [hser] at hP0
  have h1 : X ^ 5 * ((A * c1 - B * c33) * (A * c1 + B * c33)) = 0 :=
    (isUnit_etaFormalProd ℤ 66 rBase16).mul_right_cancel (by simpa using hP0)
  have hsq : (A * c1) ^ 2 = (B * c33) ^ 2 := by linear_combination eq_zero_of_X_pow_mul_eq_zero h1
  have hA0 : PowerSeries.constantCoeff A = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_RRFactor facA16 (by decide)
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_RRFactor facB16 (by decide)
  refine eq_of_sq_eq_of_coeff_zero hsq ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hA0, hB0, c1, c33,
      PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanChi]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hA0, c1,
      constantCoeff_negSubst, constantCoeff_ramanujanChi, mul_one, ne_eq, one_ne_zero,
      not_false_eq_true]

/-- Catalog ID: LN_p237_id16
Book p. 237, line 18 (Berndt et al. Entry 3.32), cleared-denominator form over any commutative
ring `R`:
`(G(x³) G(x²²) + x⁵ H(x³) H(x²²)) χ(-x) = (G(x¹¹) H(x⁶) - x G(x⁶) H(x¹¹)) χ(-x³³)`. -/
theorem LN_p237_id16_cleared (R : Type*) [CommRing R] :
    ((rogersG R).expand 3 (by decide) * (rogersG R).expand 22 (by decide) +
      X ^ 5 * ((rogersH R).expand 3 (by decide) * (rogersH R).expand 22 (by decide))) *
        negSubst R (ramanujanChi R) =
      ((rogersG R).expand 11 (by decide) * (rogersH R).expand 6 (by decide) -
        X * ((rogersG R).expand 6 (by decide) * (rogersH R).expand 11 (by decide))) *
          (negSubst R (ramanujanChi R)).expand 33 (by decide) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id16_cleared_int
  simp only [facA16, facB16, RRFactor.mkA, RRFactor.mkB, RRFactor.formalSeries, Bool.false_eq_true,
    ↓reduceIte, map_add, map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_negSubst,
    map_rogersG, map_rogersH, map_ramanujanChi, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv,
    pow_one] at h
  linear_combination h

/-- Catalog ID: LN_p237_id16
Book p. 237, line 18 (Berndt et al. Entry 3.32) over any field `K`:
`(G(x³) G(x²²) + x⁵ H(x³) H(x²²)) / (G(x¹¹) H(x⁶) - x G(x⁶) H(x¹¹)) = χ(-x³³) / χ(-x)`. -/
theorem LN_p237_id16 {K : Type*} [Field K] :
    ((rogersG K).expand 3 (by decide) * (rogersG K).expand 22 (by decide) +
      X ^ 5 * ((rogersH K).expand 3 (by decide) * (rogersH K).expand 22 (by decide))) *
    ((rogersG K).expand 11 (by decide) * (rogersH K).expand 6 (by decide) -
      X * ((rogersG K).expand 6 (by decide) * (rogersH K).expand 11 (by decide)))⁻¹ =
    (negSubst K (ramanujanChi K)).expand 33 (by decide) * (negSubst K (ramanujanChi K))⁻¹ := by
  set A : K⟦X⟧ := (rogersG K).expand 3 (by decide) * (rogersG K).expand 22 (by decide) +
    X ^ 5 * ((rogersH K).expand 3 (by decide) * (rogersH K).expand 22 (by decide))
  set B : K⟦X⟧ := (rogersG K).expand 11 (by decide) * (rogersH K).expand 6 (by decide) -
    X * ((rogersG K).expand 6 (by decide) * (rogersH K).expand 11 (by decide))
  set c1 : K⟦X⟧ := negSubst K (ramanujanChi K)
  set c33 : K⟦X⟧ := (negSubst K (ramanujanChi K)).expand 33 (by decide)
  have hB : IsUnit B := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [B, constantCoeff_rogersG, constantCoeff_rogersH, PowerSeries.constantCoeff_expand]
  have hc1 : IsUnit c1 := (isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)
  apply (hB.mul hc1).mul_right_cancel
  have hB1 : B⁻¹ * B = 1 := by rw [mul_comm]; exact (eq_mul_inv_of_mul_eq hB (one_mul B)).symm
  have hc1_1 : c1⁻¹ * c1 = 1 := by rw [mul_comm]; exact (eq_mul_inv_of_mul_eq hc1 (one_mul c1)).symm
  calc A * B⁻¹ * (B * c1) = A * (B⁻¹ * B) * c1 := by ring
    _ = A * c1 := by rw [hB1, mul_one]
    _ = B * c33 := LN_p237_id16_cleared K
    _ = B * c33 * (c1⁻¹ * c1) := by rw [hc1_1, mul_one]
    _ = c33 * c1⁻¹ * (B * c1) := by ring

end ID16

/-! ### Section 4: `LN_p237_id17` (Level 54, Weight 4, Sturm Bound `B = 36`) -/

section ID17

private def facA17 : RRFactor 54 :=
  RRFactor.mkA 1 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def facB17 : RRFactor 54 :=
  RRFactor.mkB 27 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def m17_0 : ℕ → ℤ
  | 1 => 1 | 3 => 1 | 9 => 2 | 18 => -1 | 54 => 1 | _ => 0

private def m17_1 : ℕ → ℤ
  | 2 => 1 | 3 => 2 | 6 => -1 | 9 => 1 | 27 => 1 | _ => 0

private def rBase17 : ℕ → ℤ
  | 2 => 2 | 3 => 2 | 9 => 2 | 54 => 2 | _ => 0

private noncomputable def piece17 : RRModPiece 54 4 :=
  (rrMonomialPiece 54 4 3 [facA17, facA17] m17_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).sub
  (rrMonomialPiece 54 4 3 [facB17, facB17] m17_1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private lemma id17_cleared_int :
    facA17.formalSeries *
      (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 9 (by decide)) =
    facB17.formalSeries *
      ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
        (negSubst ℤ (ramanujanChi ℤ)).expand 27 (by decide)) := by
  set A := facA17.formalSeries
  set B := facB17.formalSeries
  set c1 : ℤ⟦X⟧ := negSubst ℤ (ramanujanChi ℤ)
  set c3 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide)
  set c9 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 9 (by decide)
  set c27 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 27 (by decide)
  have hc1_eq : c1 = etaFormalProd ℤ 54 (fun δ ↦ (if δ = 1 then 1 else 0) + (if δ = 2 then -1 else 0)) := by
    simpa [c1, PowerSeries.expand_one] using
      chiNeg_expand_eq_etaFormalProd (N := 54) (d := 1) (by decide) (by decide) (by decide)
  have hc3_eq : c3 = etaFormalProd ℤ 54 (fun δ ↦ (if δ = 3 then 1 else 0) + (if δ = 6 then -1 else 0)) :=
    chiNeg_expand_eq_etaFormalProd (N := 54) (d := 3) (by decide) (by decide) (by decide)
  have hc9_eq : c9 = etaFormalProd ℤ 54 (fun δ ↦ (if δ = 9 then 1 else 0) + (if δ = 18 then -1 else 0)) :=
    chiNeg_expand_eq_etaFormalProd (N := 54) (d := 9) (by decide) (by decide) (by decide)
  have hc27_eq : c27 = etaFormalProd ℤ 54 (fun δ ↦ (if δ = 27 then 1 else 0) + (if δ = 54 then -1 else 0)) :=
    chiNeg_expand_eq_etaFormalProd (N := 54) (d := 27) (by decide) (by decide) (by decide)
  have he0 : etaFormalProd ℤ 54 (fun δ ↦ 2 * m17_0 δ) =
      c1 ^ 2 * c9 ^ 2 * etaFormalProd ℤ 54 rBase17 := by
    rw [hc1_eq, hc9_eq, etaFormalProd_pow, etaFormalProd_pow, ← etaFormalProd_add, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h3 : δ = 3 <;>
      by_cases h9 : δ = 9 <;> by_cases h18 : δ = 18 <;> by_cases h54 : δ = 54 <;>
      simp [m17_0, rBase17, h1, h2, h3, h9, h18, h54]
  have he1 : etaFormalProd ℤ 54 (fun δ ↦ 2 * m17_1 δ) =
      c3 ^ 2 * c27 ^ 2 * etaFormalProd ℤ 54 rBase17 := by
    rw [hc3_eq, hc27_eq, etaFormalProd_pow, etaFormalProd_pow, ← etaFormalProd_add, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h2 : δ = 2 <;> by_cases h3 : δ = 3 <;> by_cases h6 : δ = 6 <;>
      by_cases h9 : δ = 9 <;> by_cases h27 : δ = 27 <;> by_cases h54 : δ = 54 <;>
      simp [m17_1, rBase17, h2, h3, h6, h9, h27, h54]
  have hser : piece17.series =
      X ^ 3 * ((A * (c1 * c9) - B * (c3 * c27)) * (A * (c1 * c9) + B * (c3 * c27))) *
        etaFormalProd ℤ 54 rBase17 := by
    simp only [piece17, RRModPiece.sub, rrMonomialPiece, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [he0, he1]; ring
  let lA17 : List ℤ :=
    [1, 1, 1, 1, 2, 2, 3, 3, 4, 5, 6, 8, 9, 11, 13, 15, 18, 21, 25, 29, 34, 39, 45, 52, 60, 69,
     79, 90, 103, 117, 133, 151, 171, 193]
  let lB17 : List ℤ :=
    [1, 0, 0, 0, 1, -1, 1, -1, 1, -1, 1, -1, 2, -2, 2, -2, 3, -3, 3, -3, 4, -4, 4, -5, 6, -6, 6,
     -6, 8, -9, 9, -9, 11, -11]
  have hA_m : Matches 33 A lA17 := (Matches.rrFactor (B := 33) (by decide) facA17).of_lEq rfl
  have hB_m : Matches 33 B lB17 := (Matches.rrFactor (B := 33) (by decide) facB17).of_lEq rfl
  have hc1_m := matches_NChi48.mono (by decide : 33 ≤ 48)
  have hc3_m := (matches_NChi48.mono (by decide : 33 ≤ 48)).expand (k := 3) (by decide)
  have hc9_m := (matches_NChi48.mono (by decide : 33 ≤ 48)).expand (k := 9) (by decide)
  have hc27_m := (matches_NChi48.mono (by decide : 33 ≤ 48)).expand (k := 27) (by decide)
  have hdiff_zero : ∀ i ≤ 33, (A * (c1 * c9) - B * (c3 * c27)).coeff i = 0 :=
    ((hA_m.mul (hc1_m.mul hc9_m)).sub (hB_m.mul (hc3_m.mul hc27_m))).coeff_eq_zero_of_lEq_zero rfl
  have hP0 : piece17.series = 0 := by
    refine piece17.eq_zero_of_sturm fun i hi ↦ ?_
    rw [dedekindPsi_fiftyFour] at hi
    rw [hser, mul_assoc]
    exact coeff_X_pow_mul_eq_zero_le (B := 36) (v := 3)
      (coeff_mul_eq_zero_of_left_le (coeff_mul_eq_zero_of_left_le hdiff_zero)) i hi
  rw [hser] at hP0
  have h1 : X ^ 3 * ((A * (c1 * c9) - B * (c3 * c27)) * (A * (c1 * c9) + B * (c3 * c27))) = 0 :=
    (isUnit_etaFormalProd ℤ 54 rBase17).mul_right_cancel (by simpa using hP0)
  have hsq : (A * (c1 * c9)) ^ 2 = (B * (c3 * c27)) ^ 2 := by
    linear_combination eq_zero_of_X_pow_mul_eq_zero h1
  have hA0 : PowerSeries.constantCoeff A = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_RRFactor facA17 (by decide)
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_RRFactor facB17 (by decide)
  refine eq_of_sq_eq_of_coeff_zero hsq ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hA0, hB0, c1, c3, c9, c27,
      PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanChi]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hA0, c1, c9,
      PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanChi,
      mul_one, ne_eq, one_ne_zero, not_false_eq_true]

/-- Catalog ID: LN_p237_id17
Book p. 237, line 19 (Berndt et al. Entry 3.33), cleared-denominator form over any commutative
ring `R`:
`(G(x) G(x⁵⁴) + x¹¹ H(x) H(x⁵⁴)) (χ(-x) χ(-x⁹)) = (G(x²⁷) H(x²) - x⁵ G(x²) H(x²⁷)) (χ(-x³) χ(-x²⁷))`. -/
theorem LN_p237_id17_cleared (R : Type*) [CommRing R] :
    (rogersG R * (rogersG R).expand 54 (by decide) +
      X ^ 11 * (rogersH R * (rogersH R).expand 54 (by decide))) *
        (negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 9 (by decide)) =
      ((rogersG R).expand 27 (by decide) * (rogersH R).expand 2 (by decide) -
        X ^ 5 * ((rogersG R).expand 2 (by decide) * (rogersH R).expand 27 (by decide))) *
          ((negSubst R (ramanujanChi R)).expand 3 (by decide) *
            (negSubst R (ramanujanChi R)).expand 27 (by decide)) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id17_cleared_int
  simp only [facA17, facB17, RRFactor.mkA, RRFactor.mkB, RRFactor.formalSeries, Bool.false_eq_true,
    ↓reduceIte, map_add, map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_negSubst,
    map_rogersG, map_rogersH, map_ramanujanChi, PowerSeries.expand_one, AlgHom.id_apply,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv] at h
  linear_combination h

/-- Catalog ID: LN_p237_id17
Book p. 237, line 19 (Berndt et al. Entry 3.33) over any field `K`:
`(G(x) G(x⁵⁴) + x¹¹ H(x) H(x⁵⁴)) / (G(x²⁷) H(x²) - x⁵ G(x²) H(x²⁷)) = (χ(-x³) χ(-x²⁷)) / (χ(-x) χ(-x⁹))`. -/
theorem LN_p237_id17 {K : Type*} [Field K] :
    (rogersG K * (rogersG K).expand 54 (by decide) +
      X ^ 11 * (rogersH K * (rogersH K).expand 54 (by decide))) *
    ((rogersG K).expand 27 (by decide) * (rogersH K).expand 2 (by decide) -
      X ^ 5 * ((rogersG K).expand 2 (by decide) * (rogersH K).expand 27 (by decide)))⁻¹ =
    ((negSubst K (ramanujanChi K)).expand 3 (by decide) *
      (negSubst K (ramanujanChi K)).expand 27 (by decide)) *
    (negSubst K (ramanujanChi K) * (negSubst K (ramanujanChi K)).expand 9 (by decide))⁻¹ := by
  set A : K⟦X⟧ := rogersG K * (rogersG K).expand 54 (by decide) +
    X ^ 11 * (rogersH K * (rogersH K).expand 54 (by decide))
  set B : K⟦X⟧ := (rogersG K).expand 27 (by decide) * (rogersH K).expand 2 (by decide) -
    X ^ 5 * ((rogersG K).expand 2 (by decide) * (rogersH K).expand 27 (by decide))
  set num : K⟦X⟧ := (negSubst K (ramanujanChi K)).expand 3 (by decide) *
    (negSubst K (ramanujanChi K)).expand 27 (by decide)
  set den : K⟦X⟧ := negSubst K (ramanujanChi K) *
    (negSubst K (ramanujanChi K)).expand 9 (by decide)
  have hB : IsUnit B := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [B, constantCoeff_rogersG, constantCoeff_rogersH, PowerSeries.constantCoeff_expand]
  have hden : IsUnit den :=
    ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)).mul
      ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)))
  apply (hB.mul hden).mul_right_cancel
  have hB1 : B⁻¹ * B = 1 := by rw [mul_comm]; exact (eq_mul_inv_of_mul_eq hB (one_mul B)).symm
  have hden1 : den⁻¹ * den = 1 := by
    rw [mul_comm]; exact (eq_mul_inv_of_mul_eq hden (one_mul den)).symm
  calc A * B⁻¹ * (B * den) = A * (B⁻¹ * B) * den := by ring
    _ = A * den := by rw [hB1, mul_one]
    _ = B * num := LN_p237_id17_cleared K
    _ = B * num * (den⁻¹ * den) := by rw [hden1, mul_one]
    _ = num * den⁻¹ * (B * den) := by ring

end ID17

/-! ### Section 5: `LN_p237_id19` (Level 94, Weight 4, Sturm Bound `B = 48`, Nested Radical) -/

section ID19

private def facA94 : RRFactor 94 :=
  RRFactor.mkA 1 94 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def facB94 : RRFactor 94 :=
  RRFactor.mkB 47 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def m19_base : ℕ → ℤ
  | 1 => 1 | 2 => 1 | 47 => 1 | 94 => 1 | _ => 0

private def m19_C2 : ℕ → ℤ
  | 1 => 2 | 47 => 2 | _ => 0

private def m19_C4 : ℕ → ℤ
  | 1 => 3 | 2 => -1 | 47 => 3 | 94 => -1 | _ => 0

private def m19_Cm2 : ℕ → ℤ
  | 2 => 2 | 94 => 2 | _ => 0

private def m19_Cm4 : ℕ → ℤ
  | 1 => -1 | 2 => 3 | 47 => -1 | 94 => 3 | _ => 0

private noncomputable def piece19 : RRModPiece 94 4 :=
  let p0 := rrMonomialPiece 94 4 4 [facA94, facB94, facA94, facB94, facA94, facB94, facA94, facB94]
    m19_base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p1 := rrMonomialPiece 94 4 6 [facA94, facB94, facA94, facB94, facA94, facB94]
    m19_base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p2 := rrMonomialPiece 94 4 8 [facA94, facB94, facA94, facB94]
    m19_base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p3 := rrMonomialPiece 94 4 10 [facA94, facB94]
    m19_base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p4 := rrMonomialPiece 94 4 12 []
    m19_base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p5 := rrMonomialPiece 94 4 4 [facA94, facB94, facA94, facB94]
    m19_C2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p6 := rrMonomialPiece 94 4 6 [facA94, facB94]
    m19_C2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p7 := rrMonomialPiece 94 4 8 []
    m19_C2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p8 := rrMonomialPiece 94 4 4 []
    m19_C4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p9 := rrMonomialPiece 94 4 12 [facA94, facB94, facA94, facB94]
    m19_Cm2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p10 := rrMonomialPiece 94 4 14 [facA94, facB94]
    m19_Cm2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p11 := rrMonomialPiece 94 4 16 []
    m19_Cm2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p12 := rrMonomialPiece 94 4 20 []
    m19_Cm4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let qBase := (((p0.sub (p1.smulInt 8)).sub (p2.smulInt 2)).add (p3.smulInt 8)).add (p4.smulInt 9)
  let qC2 := ((p5.smulInt (-2)).sub (p6.smulInt 8)).sub (p7.smulInt 2)
  let qCm2 := ((p9.smulInt (-8)).sub (p10.smulInt 32)).sub (p11.smulInt 8)
  (((qBase.add qC2).add p8).add qCm2).add (p12.smulInt 16)

private lemma id19_cleared_int :
    let P := facA94.formalSeries * facB94.formalSeries
    let C := negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 47 (by decide)
    (P * C - (C ^ 2 + 2 * X ^ 2 * C + 2 * X ^ 4)) ^ 2 =
      X ^ 2 * C * (4 * C ^ 2 + 9 * X ^ 2 * C + 8 * X ^ 4) := by
  intro P C
  set c1 : ℤ⟦X⟧ := negSubst ℤ (ramanujanChi ℤ)
  set c47 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 47 (by decide)
  have hc1_eq : c1 = etaFormalProd ℤ 94 (fun δ ↦ (if δ = 1 then 1 else 0) + (if δ = 2 then -1 else 0)) := by
    simpa [c1, PowerSeries.expand_one] using
      chiNeg_expand_eq_etaFormalProd (N := 94) (d := 1) (by decide) (by decide) (by decide)
  have hc47_eq : c47 = etaFormalProd ℤ 94 (fun δ ↦ (if δ = 47 then 1 else 0) + (if δ = 94 then -1 else 0)) :=
    chiNeg_expand_eq_etaFormalProd (N := 94) (d := 47) (by decide) (by decide) (by decide)
  have hC_eq : C = etaFormalProd ℤ 94 (fun δ ↦ (if δ = 1 then 1 else 0) + (if δ = 2 then -1 else 0) +
      (if δ = 47 then 1 else 0) + (if δ = 94 then -1 else 0)) := by
    rw [show C = c1 * c47 from rfl, hc1_eq, hc47_eq, ← etaFormalProd_add]
    congr 1; ext δ; ring
  have he_Cm2 : etaFormalProd ℤ 94 (fun δ ↦ 2 * m19_Cm2 δ) =
      C ^ 2 * etaFormalProd ℤ 94 (fun δ ↦ 2 * m19_Cm4 δ) := by
    rw [hC_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h47 : δ = 47 <;> by_cases h94 : δ = 94 <;>
      simp [m19_Cm2, m19_Cm4, h1, h2, h47, h94]
  have he_base : etaFormalProd ℤ 94 (fun δ ↦ 2 * m19_base δ) =
      C ^ 4 * etaFormalProd ℤ 94 (fun δ ↦ 2 * m19_Cm4 δ) := by
    rw [hC_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h47 : δ = 47 <;> by_cases h94 : δ = 94 <;>
      simp [m19_base, m19_Cm4, h1, h2, h47, h94]
  have he_C2 : etaFormalProd ℤ 94 (fun δ ↦ 2 * m19_C2 δ) =
      C ^ 6 * etaFormalProd ℤ 94 (fun δ ↦ 2 * m19_Cm4 δ) := by
    rw [hC_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h47 : δ = 47 <;> by_cases h94 : δ = 94 <;>
      simp [m19_C2, m19_Cm4, h1, h2, h47, h94]
  have he_C4 : etaFormalProd ℤ 94 (fun δ ↦ 2 * m19_C4 δ) =
      C ^ 8 * etaFormalProd ℤ 94 (fun δ ↦ 2 * m19_Cm4 δ) := by
    rw [hC_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h47 : δ = 47 <;> by_cases h94 : δ = 94 <;>
      simp [m19_C4, m19_Cm4, h1, h2, h47, h94]
  set Lc : ℤ⟦X⟧ := C ^ 2 * (P ^ 2 - 4 * X ^ 2 * P - X ^ 4) + C ^ 4 + 4 * X ^ 8
  set Mc : ℤ⟦X⟧ := 2 * P * C * (C ^ 2 + 2 * X ^ 4)
  have hser : piece19.series =
      X ^ 4 * ((Lc - Mc) * (Lc + Mc)) * etaFormalProd ℤ 94 (fun δ ↦ 2 * m19_Cm4 δ) := by
    simp only [piece19, RRModPiece.add, RRModPiece.sub, RRModPiece.smulInt, rrMonomialPiece,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_neg, map_ofNat]
    rw [he_Cm2, he_base, he_C2, he_C4]
    simp only [Lc, Mc, P]
    ring
  let lA94 : List ℤ :=
    [1, 1, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 9, 10, 12, 14, 17, 19, 23, 27, 31, 36, 42, 47, 55, 63,
     72, 82, 94, 106, 121, 137, 155, 175, 198, 222, 251, 281, 315, 353, 396, 441, 494, 550, 613]
  let lB94 : List ℤ :=
    [1, 0, 0, 0, 1, 0, 1, 0, 1, -1, 1, -1, 2, -1, 2, -1, 3, -2, 3, -2, 4, -3, 4, -3, 6, -4, 6,
     -5, 8, -6, 9, -7, 11, -9, 12, -10, 15, -12, 16, -14, 20, -17, 22, -19, 26]
  let lP19 : List ℤ :=
    [1, 1, 1, 1, 3, 3, 5, 5, 8, 8, 12, 12, 19, 19, 27, 28, 41, 41, 57, 60, 81, 84, 112, 117, 155,
     164, 210, 222, 284, 301, 378, 404, 503, 537, 662, 709, 867, 931, 1125, 1211, 1458, 1569,
     1872, 2021, 2397]
  let lC19 : List ℤ :=
    [1, -1, 0, -1, 1, -1, 1, -1, 2, -2, 2, -2, 3, -3, 3, -4, 5, -5, 5, -6, 7, -8, 8, -9, 11, -12,
     12, -14, 16, -17, 18, -20, 23, -25, 26, -29, 33, -35, 37, -41, 46, -49, 52, -57, 63]
  let lC19_2 : List ℤ :=
    [1, -2, 1, -2, 4, -4, 5, -6, 9, -12, 13, -16, 21, -26, 29, -36, 46, -54, 62, -74, 90, -106,
     122, -142, 171, -200, 227, -264, 311, -358, 408, -470, 545, -626, 709, -810, 933, -1062,
     1198, -1362, 1555, -1760, 1980, -2238, 2536]
  let lP19_2 : List ℤ :=
    [1, 2, 3, 4, 9, 14, 23, 32, 51, 70, 105, 140, 205, 270, 379, 490, 680, 870, 1176, 1492, 1992,
     2502, 3288, 4102, 5331, 6610, 8489, 10456, 13311, 16314, 20576, 25096, 31417, 38138, 47395,
     57300, 70753, 85208, 104576, 125472, 153169, 183154, 222416, 265096, 320440]
  have hA_m : Matches 44 facA94.formalSeries lA94 :=
    (Matches.rrFactor (B := 44) (by decide) facA94).of_lEq rfl
  have hB_m : Matches 44 facB94.formalSeries lB94 :=
    (Matches.rrFactor (B := 44) (by decide) facB94).of_lEq rfl
  have hP_m : Matches 44 P lP19 := (hA_m.mul hB_m).of_lEq rfl
  have hc1_m := matches_NChi48.mono (by decide : 44 ≤ 48)
  have hc47_m := (matches_NChi48.mono (by decide : 44 ≤ 48)).expand (k := 47) (by decide)
  have hC_m : Matches 44 C lC19 := (hc1_m.mul hc47_m).of_lEq rfl
  have hC2_m : Matches 44 (C ^ 2) lC19_2 := (hC_m.pow 2).of_lEq rfl
  have hP2_m : Matches 44 (P ^ 2) lP19_2 := (hP_m.pow 2).of_lEq rfl
  have hdiff_zero : ∀ i ≤ 44, (Lc - Mc).coeff i = 0 := by
    have hX4_m : Matches 44 ((X : ℤ⟦X⟧) ^ 4) (lShift 44 4 (lOne 44)) := by
      simpa using (matches_one 44).X_pow_mul 4
    have hX8_m : Matches 44 (PowerSeries.C (4 : ℤ) * (X : ℤ⟦X⟧) ^ 8)
        (lScale 4 (lShift 44 8 (lOne 44))) := by
      simpa using ((matches_one 44).X_pow_mul 8).C_mul 4
    have h2X4_m : Matches 44 (PowerSeries.C (2 : ℤ) * (X : ℤ⟦X⟧) ^ 4)
        (lScale 2 (lShift 44 4 (lOne 44))) := by
      simpa using ((matches_one 44).X_pow_mul 4).C_mul 2
    have hLc_m := ((hC2_m.mul ((hP2_m.sub ((hP_m.X_pow_mul 2).C_mul 4)).sub hX4_m)).add
      (hC2_m.mul hC2_m)).add hX8_m
    have hMc_m := (((hP_m.C_mul 2).mul hC_m).mul (hC2_m.add h2X4_m))
    have hEq : (C ^ 2 * (P ^ 2 - PowerSeries.C (4 : ℤ) * (X ^ 2 * P) - X ^ 4) + C ^ 2 * C ^ 2 +
        PowerSeries.C (4 : ℤ) * X ^ 8) -
        PowerSeries.C (2 : ℤ) * P * C * (C ^ 2 + PowerSeries.C (2 : ℤ) * X ^ 4) = Lc - Mc := by
      simp only [Lc, Mc, map_ofNat]; ring
    rw [← hEq]
    exact (hLc_m.sub hMc_m).coeff_eq_zero_of_lEq_zero rfl
  have hP0 : piece19.series = 0 := by
    refine piece19.eq_zero_of_sturm fun i hi ↦ ?_
    rw [dedekindPsi_ninetyFour] at hi
    rw [hser, mul_assoc]
    exact coeff_X_pow_mul_eq_zero_le (B := 48) (v := 4)
      (coeff_mul_eq_zero_of_left_le (coeff_mul_eq_zero_of_left_le hdiff_zero)) i hi
  rw [hser] at hP0
  have h1 : X ^ 4 * ((Lc - Mc) * (Lc + Mc)) = 0 :=
    (isUnit_etaFormalProd ℤ 94 _).mul_right_cancel (by simpa using hP0)
  have hsq : Lc ^ 2 = Mc ^ 2 := by linear_combination eq_zero_of_X_pow_mul_eq_zero h1
  have hP0_c : PowerSeries.constantCoeff P = 1 := by
    rw [show P = facA94.formalSeries * facB94.formalSeries from rfl, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_RRFactor facA94 (by decide), coeff_zero_RRFactor facB94 (by decide), mul_one]
  have hC0_c : PowerSeries.constantCoeff C = 1 := by
    simp only [C, map_mul, constantCoeff_negSubst, constantCoeff_ramanujanChi,
      PowerSeries.constantCoeff_expand, mul_one]
  have hLM : Lc = Mc := by
    refine eq_of_sq_eq_of_coeff_zero hsq ?_ ?_
    · simp only [Lc, Mc, PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_sub, map_mul,
        map_pow, map_ofNat, hP0_c, hC0_c, PowerSeries.constantCoeff_X, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 8 ≠ 0), mul_zero, sub_zero,
        add_zero, one_pow, mul_one]
      decide
    · simp only [Lc, PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_sub, map_mul, map_pow,
        map_ofNat, hP0_c, hC0_c, PowerSeries.constantCoeff_X, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 8 ≠ 0), mul_zero, sub_zero,
        add_zero, one_pow, mul_one]
      decide
  simp only [Lc, Mc] at hLM
  linear_combination hLM

/-- Catalog ID: LN_p237_id19
Book p. 237, lines 22–23 (Berndt et al. Entry 3.35, level 94), cleared-denominator quadratic form
over any commutative ring `R`:
`(P C - (C² + 2 x² C + 2 x⁴))² = x² C (4 C² + 9 x² C + 8 x⁴)`,
where `P = (G(x) G(x⁹⁴) + x¹⁹ H(x) H(x⁹⁴)) (G(x⁴⁷) H(x²) - x⁹ G(x²) H(x⁴⁷))` and
`C = χ(-x) χ(-x⁴⁷)`. -/
theorem LN_p237_id19_cleared (R : Type*) [CommRing R] :
    let P : R⟦X⟧ :=
      (rogersG R * (rogersG R).expand 94 (by decide) +
        X ^ 19 * (rogersH R * (rogersH R).expand 94 (by decide))) *
      ((rogersG R).expand 47 (by decide) * (rogersH R).expand 2 (by decide) -
        X ^ 9 * ((rogersG R).expand 2 (by decide) * (rogersH R).expand 47 (by decide)))
    let C : R⟦X⟧ :=
      negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 47 (by decide)
    (P * C - (C ^ 2 + 2 * X ^ 2 * C + 2 * X ^ 4)) ^ 2 =
      X ^ 2 * C * (4 * C ^ 2 + 9 * X ^ 2 * C + 8 * X ^ 4) := by
  intro P C
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id19_cleared_int
  simp only [facA94, facB94, RRFactor.mkA, RRFactor.mkB, RRFactor.formalSeries, Bool.false_eq_true,
    ↓reduceIte, map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_expand,
    map_negSubst, map_rogersG, map_rogersH, map_ramanujanChi, PowerSeries.expand_one,
    AlgHom.id_apply, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv] at h
  simp only [P, C]
  linear_combination h

private lemma id19_coeff_one_int :
    (facA94.formalSeries * facB94.formalSeries -
      negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 47 (by decide)).coeff 1 = 2 := by
  have hA_m := Matches.rrFactor (B := 2) (by decide) facA94
  have hB_m := Matches.rrFactor (B := 2) (by decide) facB94
  have hc1_m := matches_NChi48.mono (by decide : 2 ≤ 48)
  have hc47_m := (matches_NChi48.mono (by decide : 2 ≤ 48)).expand (k := 47) (by decide)
  have hm := (hA_m.mul hB_m).sub (hc1_m.mul hc47_m)
  exact (hm 1 (by decide)).trans rfl

/-- Catalog ID: LN_p237_id19
Book p. 237, lines 22–23 (Berndt et al. Entry 3.35, level 94 with nested radical) over any
field `K`: there exists a formal power series `s ∈ K⟦X⟧` (the unique square root with constant
term `2`) satisfying
`s² = 4 χ(-x) χ(-x⁴⁷) + 9 x² + 8 x⁴ / (χ(-x) χ(-x⁴⁷))` and
`(G(x) G(x⁹⁴) + x¹⁹ H(x) H(x⁹⁴)) (G(x⁴⁷) H(x²) - x⁹ G(x²) H(x⁴⁷))`
`= χ(-x) χ(-x⁴⁷) + 2 x² + 2 x⁴ / (χ(-x) χ(-x⁴⁷)) + x s`. -/
theorem LN_p237_id19 {K : Type*} [Field K] :
    let P : K⟦X⟧ :=
      (rogersG K * (rogersG K).expand 94 (by decide) +
        X ^ 19 * (rogersH K * (rogersH K).expand 94 (by decide))) *
      ((rogersG K).expand 47 (by decide) * (rogersH K).expand 2 (by decide) -
        X ^ 9 * ((rogersG K).expand 2 (by decide) * (rogersH K).expand 47 (by decide)))
    let C : K⟦X⟧ :=
      negSubst K (ramanujanChi K) * (negSubst K (ramanujanChi K)).expand 47 (by decide)
    ∃ s : K⟦X⟧,
      s ^ 2 = 4 * C + 9 * X ^ 2 + 8 * X ^ 4 * C⁻¹ ∧
      s.coeff 0 = 2 ∧
      P = C + 2 * X ^ 2 + 2 * X ^ 4 * C⁻¹ + X * s := by
  intro P C
  have hC : IsUnit C :=
    ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)).mul
      ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)))
  have hC1 : C⁻¹ * C = 1 := by rw [mul_comm]; exact (eq_mul_inv_of_mul_eq hC (one_mul C)).symm
  set D : K⟦X⟧ := P - (C + 2 * X ^ 2 + 2 * X ^ 4 * C⁻¹)
  let s : K⟦X⟧ := PowerSeries.mk fun n ↦ D.coeff (n + 1)
  have hD0 : D.coeff 0 = 0 := by
    have hP0 : PowerSeries.constantCoeff P = 1 := by
      simp [P, constantCoeff_rogersG, constantCoeff_rogersH, PowerSeries.constantCoeff_expand]
    have hC0 : PowerSeries.constantCoeff C = 1 := by
      simp [C, constantCoeff_negSubst, constantCoeff_ramanujanChi, PowerSeries.constantCoeff_expand]
    simp [D, PowerSeries.coeff_zero_eq_constantCoeff, hP0, hC0]
  have hDX : D = X * s := by
    ext n
    cases n with
    | zero =>
      rw [hD0, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
        zero_mul]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have hs0 : s.coeff 0 = 2 := by
    rw [PowerSeries.coeff_mk, zero_add]
    have hmap1 : (P - C).coeff 1 = 2 := by
      have h1 : (PowerSeries.map (Int.castRingHom K)
          (facA94.formalSeries * facB94.formalSeries -
            negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 47 (by decide))).coeff 1 =
          (2 : K) := by
        rw [PowerSeries.coeff_map, id19_coeff_one_int]; simp
      have heq : PowerSeries.map (Int.castRingHom K)
          (facA94.formalSeries * facB94.formalSeries -
            negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 47 (by decide)) =
          P - C := by
        simp only [P, C, facA94, facB94, RRFactor.mkA, RRFactor.mkB, RRFactor.formalSeries,
          Bool.false_eq_true, ↓reduceIte, map_add, map_sub, map_mul, map_pow, PowerSeries.map_X,
          map_expand, map_negSubst, map_rogersG, map_rogersH, map_ramanujanChi,
          PowerSeries.expand_one, AlgHom.id_apply, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv]
        ring
      rwa [heq] at h1
    have hD_eq : D = (P - C) - (2 * X ^ 2 + 2 * X ^ 4 * C⁻¹) := by simp only [D]; ring
    have h2 : (2 * (X : K⟦X⟧) ^ 2 + 2 * X ^ 4 * C⁻¹).coeff 1 = 0 := by
      have hx2 : ((X : K⟦X⟧) ^ 2 * (2 : K⟦X⟧)).coeff 1 = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']; simp
      have hx4 : ((X : K⟦X⟧) ^ 4 * (2 * C⁻¹)).coeff 1 = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']; simp
      rw [show (2 : K⟦X⟧) * X ^ 2 + 2 * X ^ 4 * C⁻¹ = X ^ 2 * 2 + X ^ 4 * (2 * C⁻¹) by ring,
        map_add, hx2, hx4, add_zero]
    rw [hD_eq, map_sub, hmap1, h2, sub_zero]
  have hDsq : D ^ 2 = X ^ 2 * (4 * C + 9 * X ^ 2 + 8 * X ^ 4 * C⁻¹) := by
    apply (hC.pow 2).mul_right_cancel
    have hDC : D * C = P * C - (C ^ 2 + 2 * X ^ 2 * C + 2 * X ^ 4) := by
      calc D * C = P * C - (C ^ 2 + 2 * X ^ 2 * C + 2 * X ^ 4 * (C⁻¹ * C)) := by simp only [D]; ring
        _ = P * C - (C ^ 2 + 2 * X ^ 2 * C + 2 * X ^ 4) := by rw [hC1, mul_one]
    calc D ^ 2 * C ^ 2 = (D * C) ^ 2 := by ring
      _ = (P * C - (C ^ 2 + 2 * X ^ 2 * C + 2 * X ^ 4)) ^ 2 := by rw [hDC]
      _ = X ^ 2 * C * (4 * C ^ 2 + 9 * X ^ 2 * C + 8 * X ^ 4) := LN_p237_id19_cleared K
      _ = X ^ 2 * C * (4 * C ^ 2 + 9 * X ^ 2 * C + 8 * X ^ 4 * (C⁻¹ * C)) := by rw [hC1, mul_one]
      _ = X ^ 2 * (4 * C + 9 * X ^ 2 + 8 * X ^ 4 * C⁻¹) * C ^ 2 := by ring
  have hs_sq : s ^ 2 = 4 * C + 9 * X ^ 2 + 8 * X ^ 4 * C⁻¹ := by
    have hX2 : (X : K⟦X⟧) ^ 2 * (s ^ 2 - (4 * C + 9 * X ^ 2 + 8 * X ^ 4 * C⁻¹)) = 0 := by
      have h1 : (X * s) ^ 2 = X ^ 2 * (4 * C + 9 * X ^ 2 + 8 * X ^ 4 * C⁻¹) := by
        rw [← hDX]; exact hDsq
      linear_combination h1
    ext n
    have hn := congrArg (PowerSeries.coeff (2 + n)) hX2
    simp only [PowerSeries.coeff_X_pow_mul', le_add_iff_nonneg_right, zero_le, ↓reduceIte,
      add_tsub_cancel_left, map_sub, map_zero] at hn
    exact sub_eq_zero.mp hn
  refine ⟨s, hs_sq, hs0, ?_⟩
  simp only [D] at hDX
  linear_combination hDX

end ID19

end LostNotebook.FortyIdentities.SturmP237
