/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP236.Bridge

/-!
# Book p. 236 Forty Identities: Low and Medium Levels (`SturmP236`)

Proves 8 of the remaining Book p. 236 identities using the `SturmP236` modular-Sturm engine:
* `LN_p236_id05` (level 11): `G(x¹¹) H(x) - x² G(x) H(x¹¹) = 1`
* `LN_p236_id10` (level 14): `G(x⁷) H(x²) - x G(x²) H(x⁷) = χ(-x) / χ(-x⁷)`
* `LN_p236_id11` (level 14): `G(x) G(x¹⁴) + x³ H(x) H(x¹⁴) = χ(-x⁷) / χ(-x)`
* `LN_p236_id14` (level 36): `G(x⁹) H(x⁴) - x G(x⁴) H(x⁹) = χ(-x) χ(-x⁶) / (χ(-x³) χ(-x¹⁸))`
* `LN_p236_id15` (level 36): `G(x³⁶) H(x) - x⁷ G(x) H(x³⁶) = χ(-x⁶) χ(-x⁹) / (χ(-x³) χ(-x²))`
* `LN_p236_id16` (level 21): `G(x³) G(x⁷) + x² H(x³) H(x⁷) = G(x²¹) H(x) - x⁴ G(x) H(x²¹)`
* `LN_p236_id18` (level 26): `G(x²) G(x¹³) + x³ H(x²) H(x¹³) = G(x²⁶) H(x) - x⁵ G(x) H(x²⁶)`
* `LN_p236_id19` (level 26): `(G(x²) G(x¹³) + x³ H(x²) H(x¹³))² = χ(-x¹³)/χ(-x) - x χ(-x)/χ(-x¹³)`
-/

@[expose] public section

open Finset PowerSeries LostNotebook LostNotebook.Core.ModularSturm

namespace LostNotebook.FortyIdentities.SturmP236

/-! ### Common Helpers -/

lemma etaFormalProd_of_nonneg {N : ℕ} [NeZero N] (r : ℕ → ℤ)
    (hnn : ∀ δ ∈ N.divisors, 0 ≤ r δ) :
    etaFormalProd ℤ N r = ∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ (r δ).toNat := by
  have h := etaFormalProd_mul_prod_eulerProdPow ℤ (N := N) r (fun _ ↦ 0) (by simpa using hnn)
  simpa using h

lemma dedekindPsi_14 : dedekindPsi 14 = 24 := by
  rw [show (14 : ℕ) = 2 * 7 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_two, dedekindPsi_seven]

lemma dedekindPsi_21 : dedekindPsi 21 = 32 := by
  rw [show (21 : ℕ) = 3 * 7 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_three, dedekindPsi_seven]

lemma dedekindPsi_26 : dedekindPsi 26 = 42 := by
  rw [show (26 : ℕ) = 2 * 13 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_two, dedekindPsi_thirteen]

lemma dedekindPsi_36 : dedekindPsi 36 = 72 := by
  rw [show (36 : ℕ) = 4 * 9 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_four, dedekindPsi_nine]

lemma constantCoeff_formalU (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (h5 : 0 < (a + b) / 5) :
    PowerSeries.constantCoeff (formalU a b ha hb) = 1 := by
  rw [formalU, map_add, map_mul, map_mul,
    PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_expand,
    constantCoeff_rogersG, map_pow, PowerSeries.constantCoeff_X, zero_pow h5.ne']
  ring

lemma constantCoeff_formalV (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (h5 : 0 < (a - b) / 5) :
    PowerSeries.constantCoeff (formalV a b ha hb) = 1 := by
  rw [formalV, map_sub, map_mul, map_mul,
    PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_expand,
    constantCoeff_rogersG, constantCoeff_rogersH, map_pow, PowerSeries.constantCoeff_X,
    zero_pow h5.ne']
  ring

lemma constantCoeff_negSubst_chi_expand {d : ℕ} (hd : d ≠ 0) :
    PowerSeries.constantCoeff ((negSubst ℤ (ramanujanChi ℤ)).expand d hd) = 1 := by
  rw [PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanChi]

lemma constantCoeff_negSubst_chi :
    PowerSeries.constantCoeff (negSubst ℤ (ramanujanChi ℤ)) = 1 := by
  rw [constantCoeff_negSubst, constantCoeff_ramanujanChi]

lemma constantCoeff_chi_expand {d : ℕ} (hd : d ≠ 0) :
    PowerSeries.constantCoeff ((ramanujanChi ℤ).expand d hd) = 1 := by
  rw [PowerSeries.constantCoeff_expand, constantCoeff_ramanujanChi]

/-! ### `LN_p236_id05` (Level 11): `G(x¹¹) H(x) - x² G(x) H(x¹¹) = 1` -/

section ID05

private def m05 : ℕ → ℤ
  | 1 => 1
  | 11 => 1
  | _ => 0

private def mRef05 : ℕ → ℤ
  | 1 => -4
  | 11 => -4
  | _ => 0

private def t05_0 : SturmTerm 11 2 mRef05 where
  kind := .v; coeff := 1; a := 11; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 1; m := m05; v := 1
  hkind := by decide
  hk := by decide
  hv := by decide
  hcusp := by decide
  hchar_even := by decide
  hchar_1 := by decide
  hchar_2 := by decide

private def t05_1 : SturmTerm 11 2 mRef05 where
  kind := .v; coeff := -1; a := 11; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m05; v := 1
  hkind := by decide
  hk := by decide
  hv := by decide
  hcusp := by decide
  hchar_even := by decide
  hchar_1 := by decide
  hchar_2 := by decide

private lemma id05_int : formalV 11 1 (by decide) (by decide) = 1 := by
  have hsum := powerSeries_sum_eq_zero_of_rr_sturm_trunc (N := 11) (k := 2) (m_ref := mRef05)
    (by decide) (M := 3) (by decide)
    (by rw [dedekindPsi_eleven]; decide)
    (ds := [1, 11]) (by decide) (by decide)
    [t05_0, t05_1] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    SturmTerm.formal, t05_0, t05_1, pow_one, pow_zero, mul_one, map_one, one_mul, map_neg] at hsum
  have hX : (X : ℤ⟦X⟧) * (formalV 11 1 (by decide) (by decide) - 1) *
      etaFormalProd ℤ 11 (fun δ ↦ 2 * m05 δ) = 0 := by
    linear_combination hsum
  have heta : etaFormalProd ℤ 11 (fun δ ↦ 2 * m05 δ) =
      eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 11 ^ 2 := by
    rw [etaFormalProd_of_nonneg _ (by decide), show (11 : ℕ).divisors = {1, 11} by decide]
    simp [m05]
  rw [heta] at hX
  have hu : IsUnit (eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 11 ^ 2) :=
    ((isUnit_eulerProdPow ℤ (by decide)).pow 2).mul ((isUnit_eulerProdPow ℤ (by decide)).pow 2)
  have hX' : (X : ℤ⟦X⟧) * (formalV 11 1 (by decide) (by decide) - 1) = 0 :=
    hu.mul_right_cancel (by simpa using hX)
  have hsub : formalV 11 1 (by decide) (by decide) - 1 = 0 :=
    (mul_eq_zero.mp hX').resolve_left X_ne_zero
  exact sub_eq_zero.mp hsub

/-- Catalog ID: LN_p236_id05
`G(x¹¹) H(x) - x² G(x) H(x¹¹) = 1` over any commutative ring `R`. -/
theorem LN_p236_id05 (R : Type*) [CommRing R] :
    (rogersG R).expand 11 (by decide) * rogersH R -
      X ^ 2 * (rogersG R * (rogersH R).expand 11 (by decide)) = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id05_int
  rw [map_formalV, map_one] at h
  simpa [PowerSeries.expand_one] using h

end ID05

/-! ### `LN_p236_id10` (Level 14): `G(x⁷) H(x²) - x G(x²) H(x⁷) = χ(-x) / χ(-x⁷)` -/

section ID10

private def m10_0 : ℕ → ℤ
  | 2 => 2
  | 7 => 2
  | _ => 0

private def m10_1 : ℕ → ℤ
  | 1 => 1
  | 2 => 1
  | 7 => 1
  | 14 => 1
  | _ => 0

private def mRef10 : ℕ → ℤ
  | 2 => -8
  | 7 => -8
  | _ => 0

private def t10_0 : SturmTerm 14 4 mRef10 where
  kind := .v; coeff := 1; a := 7; b := 2
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 2; m := m10_0; v := 2
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private def t10_1 : SturmTerm 14 4 mRef10 where
  kind := .v; coeff := -1; a := 7; b := 2
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m10_1; v := 2
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private lemma id10_cleared_int :
    (negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) *
      formalV 7 2 (by decide) (by decide) =
    negSubst ℤ (ramanujanChi ℤ) := by
  have hsum := powerSeries_sum_eq_zero_of_rr_sturm_trunc (N := 14) (k := 4) (m_ref := mRef10)
    (by decide) (M := 9) (by decide)
    (by rw [dedekindPsi_14]; decide)
    (ds := [1, 2, 7, 14]) (by decide) (by decide)
    [t10_0, t10_1] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    SturmTerm.formal, t10_0, t10_1, pow_zero, mul_one, map_one, one_mul, map_neg] at hsum
  have heta0 : etaFormalProd ℤ 14 (fun δ ↦ 2 * m10_0 δ) =
      eulerProdPow ℤ 2 ^ 4 * eulerProdPow ℤ 7 ^ 4 := by
    rw [etaFormalProd_of_nonneg _ (by decide), show (14 : ℕ).divisors = {1, 2, 7, 14} by decide]
    simp [m10_0]
  have heta1 : etaFormalProd ℤ 14 (fun δ ↦ 2 * m10_1 δ) =
      eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 7 ^ 2 * eulerProdPow ℤ 14 ^ 2 := by
    rw [etaFormalProd_of_nonneg _ (by decide), show (14 : ℕ).divisors = {1, 2, 7, 14} by decide]
    simp [m10_1, mul_assoc]
  rw [heta0, heta1] at hsum
  have hX2 : (X : ℤ⟦X⟧) ^ 2 * (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 7 ^ 2) *
      (formalV 7 2 (by decide) (by decide) ^ 2 * eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 7 ^ 2 -
        eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 14 ^ 2) = 0 := by
    linear_combination hsum
  have hmul_zero : formalV 7 2 (by decide) (by decide) ^ 2 * eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 7 ^ 2 -
      eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 14 ^ 2 = 0 := by
    have hu : IsUnit (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 7 ^ 2) :=
      ((isUnit_eulerProdPow ℤ (by decide)).pow 2).mul ((isUnit_eulerProdPow ℤ (by decide)).pow 2)
    have h1 := (mul_eq_zero.mp (by linear_combination hX2 :
      (X : ℤ⟦X⟧) ^ 2 * ((eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 7 ^ 2) *
        (formalV 7 2 (by decide) (by decide) ^ 2 * eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 7 ^ 2 -
          eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 14 ^ 2)) = 0)).resolve_left (pow_ne_zero 2 X_ne_zero)
    exact hu.mul_left_cancel (by simpa using h1)
  have hsq_eta : (formalV 7 2 (by decide) (by decide) * eulerProdPow ℤ 2 * eulerProdPow ℤ 7) ^ 2 =
      (eulerProdPow ℤ 1 * eulerProdPow ℤ 14) ^ 2 := by
    linear_combination hmul_zero
  have hchi1 : negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2 = eulerProdPow ℤ 1 := by
    simpa [eulerProdPow_one] using negSubst_ramanujanChi_mul_eulerProdPow_two ℤ
  have hchi7 : (negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) * eulerProdPow ℤ 14 =
      eulerProdPow ℤ 7 := negSubst_ramanujanChi_expand_mul ℤ (d := 7) (by decide)
  have hsq_chi : ((negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) *
      formalV 7 2 (by decide) (by decide)) ^ 2 = (negSubst ℤ (ramanujanChi ℤ)) ^ 2 := by
    have hu : IsUnit (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 14 ^ 2) :=
      ((isUnit_eulerProdPow ℤ (by decide)).pow 2).mul ((isUnit_eulerProdPow ℤ (by decide)).pow 2)
    apply hu.mul_right_cancel
    calc ((negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) *
            formalV 7 2 (by decide) (by decide)) ^ 2 *
            (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 14 ^ 2)
        = (formalV 7 2 (by decide) (by decide) * eulerProdPow ℤ 2 *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) * eulerProdPow ℤ 14)) ^ 2 := by ring
      _ = (formalV 7 2 (by decide) (by decide) * eulerProdPow ℤ 2 * eulerProdPow ℤ 7) ^ 2 := by
            rw [hchi7]
      _ = (eulerProdPow ℤ 1 * eulerProdPow ℤ 14) ^ 2 := hsq_eta
      _ = ((negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) * eulerProdPow ℤ 14) ^ 2 := by
            rw [hchi1]
      _ = (negSubst ℤ (ramanujanChi ℤ)) ^ 2 * (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 14 ^ 2) := by
            ring
  refine eq_of_sq_eq_of_coeff_zero hsq_chi ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_negSubst_chi_expand,
      constantCoeff_formalV 7 2 _ _ (by decide), constantCoeff_negSubst_chi, mul_one]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_negSubst_chi_expand,
      constantCoeff_formalV 7 2 _ _ (by decide)]
    decide

/-- Catalog ID: LN_p236_id10
`G(x⁷) H(x²) - x G(x²) H(x⁷) = χ(-x) / χ(-x⁷)` (cleared-denominator form over any commutative
ring `R`: `χ(-x⁷) * (G(x⁷) H(x²) - x G(x²) H(x⁷)) = χ(-x)`). -/
theorem LN_p236_id10_cleared (R : Type*) [CommRing R] :
    (negSubst R (ramanujanChi R)).expand 7 (by decide) *
      ((rogersG R).expand 7 (by decide) * (rogersH R).expand 2 (by decide) -
        X * ((rogersG R).expand 2 (by decide) * (rogersH R).expand 7 (by decide))) =
    negSubst R (ramanujanChi R) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id10_cleared_int
  rw [map_mul, map_formalV] at h
  simpa [map_expand, map_negSubst, map_ramanujanChi] using h

/-- Catalog ID: LN_p236_id10
`G(x⁷) H(x²) - x G(x²) H(x⁷) = χ(-x) / χ(-x⁷)` over any field `K`. -/
theorem LN_p236_id10 {K : Type*} [Field K] :
    (rogersG K).expand 7 (by decide) * (rogersH K).expand 2 (by decide) -
      X * ((rogersG K).expand 2 (by decide) * (rogersH K).expand 7 (by decide)) =
    negSubst K (ramanujanChi K) * ((negSubst K (ramanujanChi K)).expand 7 (by decide))⁻¹ :=
  eq_mul_inv_of_mul_eq
    ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)))
    (by rw [mul_comm]; exact LN_p236_id10_cleared K)

end ID10

/-! ### `LN_p236_id11` (Level 14): `G(x) G(x¹⁴) + x³ H(x) H(x¹⁴) = χ(-x⁷) / χ(-x)` -/

section ID11

private def m11_0 : ℕ → ℤ
  | 1 => 2
  | 2 => 1
  | 14 => 1
  | _ => 0

private def m11_1 : ℕ → ℤ
  | 1 => 1
  | 2 => 2
  | 7 => 1
  | _ => 0

private def mRef11 : ℕ → ℤ
  | 1 => -8
  | 2 => 1
  | 14 => -9
  | _ => 0

private def t11_0 : SturmTerm 14 4 mRef11 where
  kind := .u; coeff := 1; a := 1; b := 14
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 2; m := m11_0; v := 1
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private def t11_1 : SturmTerm 14 4 mRef11 where
  kind := .u; coeff := -1; a := 1; b := 14
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m11_1; v := 1
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private lemma id11_cleared_int :
    negSubst ℤ (ramanujanChi ℤ) * formalU 1 14 (by decide) (by decide) =
    (negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) := by
  have hsum := powerSeries_sum_eq_zero_of_rr_sturm_trunc (N := 14) (k := 4) (m_ref := mRef11)
    (by decide) (M := 9) (by decide)
    (by rw [dedekindPsi_14]; decide)
    (ds := [1, 2, 7, 14]) (by decide) (by decide)
    [t11_0, t11_1] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    SturmTerm.formal, t11_0, t11_1, pow_one, pow_zero, mul_one, map_one, one_mul, map_neg] at hsum
  have heta0 : etaFormalProd ℤ 14 (fun δ ↦ 2 * m11_0 δ) =
      eulerProdPow ℤ 1 ^ 4 * eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 14 ^ 2 := by
    rw [etaFormalProd_of_nonneg _ (by decide), show (14 : ℕ).divisors = {1, 2, 7, 14} by decide]
    simp [m11_0, mul_assoc]
  have heta1 : etaFormalProd ℤ 14 (fun δ ↦ 2 * m11_1 δ) =
      eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 2 ^ 4 * eulerProdPow ℤ 7 ^ 2 := by
    rw [etaFormalProd_of_nonneg _ (by decide), show (14 : ℕ).divisors = {1, 2, 7, 14} by decide]
    simp [m11_1, mul_assoc]
  rw [heta0, heta1] at hsum
  have hmul_zero : formalU 1 14 (by decide) (by decide) ^ 2 * eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 14 ^ 2 -
      eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 7 ^ 2 = 0 := by
    have hX : (X : ℤ⟦X⟧) * ((eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 2 ^ 2) *
        (formalU 1 14 (by decide) (by decide) ^ 2 * eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 14 ^ 2 -
          eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 7 ^ 2)) = 0 := by
      linear_combination hsum
    have hu : IsUnit (eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 2 ^ 2) :=
      ((isUnit_eulerProdPow ℤ (by decide)).pow 2).mul ((isUnit_eulerProdPow ℤ (by decide)).pow 2)
    exact hu.mul_left_cancel (by simpa using (mul_eq_zero.mp hX).resolve_left X_ne_zero)
  have hsq_eta : (formalU 1 14 (by decide) (by decide) * eulerProdPow ℤ 1 * eulerProdPow ℤ 14) ^ 2 =
      (eulerProdPow ℤ 2 * eulerProdPow ℤ 7) ^ 2 := by
    linear_combination hmul_zero
  have hchi1 : negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2 = eulerProdPow ℤ 1 := by
    simpa [eulerProdPow_one] using negSubst_ramanujanChi_mul_eulerProdPow_two ℤ
  have hchi7 : (negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) * eulerProdPow ℤ 14 =
      eulerProdPow ℤ 7 := negSubst_ramanujanChi_expand_mul ℤ (d := 7) (by decide)
  have hsq_chi : (negSubst ℤ (ramanujanChi ℤ) * formalU 1 14 (by decide) (by decide)) ^ 2 =
      ((negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide)) ^ 2 := by
    have hu : IsUnit (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 14 ^ 2) :=
      ((isUnit_eulerProdPow ℤ (by decide)).pow 2).mul ((isUnit_eulerProdPow ℤ (by decide)).pow 2)
    apply hu.mul_right_cancel
    calc (negSubst ℤ (ramanujanChi ℤ) * formalU 1 14 (by decide) (by decide)) ^ 2 *
            (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 14 ^ 2)
        = (formalU 1 14 (by decide) (by decide) *
            (negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) * eulerProdPow ℤ 14) ^ 2 := by ring
      _ = (formalU 1 14 (by decide) (by decide) * eulerProdPow ℤ 1 * eulerProdPow ℤ 14) ^ 2 := by
            rw [hchi1]
      _ = (eulerProdPow ℤ 2 * eulerProdPow ℤ 7) ^ 2 := hsq_eta
      _ = (eulerProdPow ℤ 2 * ((negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) *
            eulerProdPow ℤ 14)) ^ 2 := by rw [hchi7]
      _ = ((negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide)) ^ 2 *
            (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 14 ^ 2) := by ring
  refine eq_of_sq_eq_of_coeff_zero hsq_chi ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_negSubst_chi,
      constantCoeff_formalU 1 14 _ _ (by decide), constantCoeff_negSubst_chi_expand, mul_one]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_negSubst_chi,
      constantCoeff_formalU 1 14 _ _ (by decide)]
    decide

/-- Catalog ID: LN_p236_id11
`G(x) G(x¹⁴) + x³ H(x) H(x¹⁴) = χ(-x⁷) / χ(-x)` (cleared-denominator form over any commutative
ring `R`: `χ(-x) * (G(x) G(x¹⁴) + x³ H(x) H(x¹⁴)) = χ(-x⁷)`). -/
theorem LN_p236_id11_cleared (R : Type*) [CommRing R] :
    negSubst R (ramanujanChi R) *
      (rogersG R * (rogersG R).expand 14 (by decide) +
        X ^ 3 * (rogersH R * (rogersH R).expand 14 (by decide))) =
    (negSubst R (ramanujanChi R)).expand 7 (by decide) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id11_cleared_int
  rw [map_mul, map_formalU] at h
  simpa [PowerSeries.expand_one, map_expand, map_negSubst, map_ramanujanChi] using h

/-- Catalog ID: LN_p236_id11
`G(x) G(x¹⁴) + x³ H(x) H(x¹⁴) = χ(-x⁷) / χ(-x)` over any field `K`. -/
theorem LN_p236_id11 {K : Type*} [Field K] :
    rogersG K * (rogersG K).expand 14 (by decide) +
      X ^ 3 * (rogersH K * (rogersH K).expand 14 (by decide)) =
    (negSubst K (ramanujanChi K)).expand 7 (by decide) * (negSubst K (ramanujanChi K))⁻¹ :=
  eq_mul_inv_of_mul_eq ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))
    (by rw [mul_comm]; exact LN_p236_id11_cleared K)

end ID11

/-! ### `LN_p236_id14` (Level 36): `G(x⁹) H(x⁴) - x G(x⁴) H(x⁹) = χ(-x) χ(-x⁶) / (χ(-x³) χ(-x¹⁸))` -/

section ID14

private def m14_0 : ℕ → ℤ
  | 2 => 2
  | 3 => 1
  | 9 => 1
  | 12 => 1
  | 18 => 1
  | _ => 0

private def m14_1 : ℕ → ℤ
  | 1 => 1
  | 2 => 1
  | 6 => 2
  | 9 => 1
  | 36 => 1
  | _ => 0

private def mRef14 : ℕ → ℤ
  | 2 => 2
  | 3 => 1
  | 4 => -10
  | 9 => -9
  | 12 => 1
  | 18 => 1
  | _ => 0

private def t14_0 : SturmTerm 36 6 mRef14 where
  kind := .v; coeff := 1; a := 9; b := 4
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 2; m := m14_0; v := 5
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private def t14_1 : SturmTerm 36 6 mRef14 where
  kind := .v; coeff := -1; a := 9; b := 4
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m14_1; v := 5
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private lemma id14_cleared_int :
    ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
      (negSubst ℤ (ramanujanChi ℤ)).expand 18 (by decide)) *
      formalV 9 4 (by decide) (by decide) =
    negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 6 (by decide) := by
  have hsum := powerSeries_sum_eq_zero_of_rr_sturm_trunc (N := 36) (k := 6) (m_ref := mRef14)
    (by decide) (M := 37) (by decide)
    (by rw [dedekindPsi_36]; decide)
    (ds := [1, 2, 3, 4, 6, 9, 12, 18, 36]) (by decide) (by decide)
    [t14_0, t14_1] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    SturmTerm.formal, t14_0, t14_1, pow_zero, mul_one, map_one, one_mul, map_neg] at hsum
  have heta0 : etaFormalProd ℤ 36 (fun δ ↦ 2 * m14_0 δ) =
      eulerProdPow ℤ 2 ^ 4 * eulerProdPow ℤ 3 ^ 2 * eulerProdPow ℤ 9 ^ 2 *
        eulerProdPow ℤ 12 ^ 2 * eulerProdPow ℤ 18 ^ 2 := by
    rw [etaFormalProd_of_nonneg _ (by decide),
      show (36 : ℕ).divisors = {1, 2, 3, 4, 6, 9, 12, 18, 36} by decide]
    simp [m14_0, mul_assoc]
  have heta1 : etaFormalProd ℤ 36 (fun δ ↦ 2 * m14_1 δ) =
      eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 6 ^ 4 *
        eulerProdPow ℤ 9 ^ 2 * eulerProdPow ℤ 36 ^ 2 := by
    rw [etaFormalProd_of_nonneg _ (by decide),
      show (36 : ℕ).divisors = {1, 2, 3, 4, 6, 9, 12, 18, 36} by decide]
    simp [m14_1, mul_assoc]
  rw [heta0, heta1] at hsum
  have hmul_zero :
      formalV 9 4 (by decide) (by decide) ^ 2 *
          (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 3 ^ 2 * eulerProdPow ℤ 12 ^ 2 * eulerProdPow ℤ 18 ^ 2) -
        eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 6 ^ 4 * eulerProdPow ℤ 36 ^ 2 = 0 := by
    have hX : (X : ℤ⟦X⟧) ^ 5 * ((eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 9 ^ 2) *
        (formalV 9 4 (by decide) (by decide) ^ 2 *
            (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 3 ^ 2 * eulerProdPow ℤ 12 ^ 2 * eulerProdPow ℤ 18 ^ 2) -
          eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 6 ^ 4 * eulerProdPow ℤ 36 ^ 2)) = 0 := by
      linear_combination hsum
    have hu : IsUnit (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 9 ^ 2) :=
      ((isUnit_eulerProdPow ℤ (by decide)).pow 2).mul ((isUnit_eulerProdPow ℤ (by decide)).pow 2)
    exact hu.mul_left_cancel (by simpa using (mul_eq_zero.mp hX).resolve_left (pow_ne_zero 5 X_ne_zero))
  have hsq_eta :
      (formalV 9 4 (by decide) (by decide) * eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
          eulerProdPow ℤ 12 * eulerProdPow ℤ 18) ^ 2 =
        (eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 2 * eulerProdPow ℤ 36) ^ 2 := by
    linear_combination hmul_zero
  have hchi1 : negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2 = eulerProdPow ℤ 1 := by
    simpa [eulerProdPow_one] using negSubst_ramanujanChi_mul_eulerProdPow_two ℤ
  have hchi3 : (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6 =
      eulerProdPow ℤ 3 := negSubst_ramanujanChi_expand_mul ℤ (d := 3) (by decide)
  have hchi6 : (negSubst ℤ (ramanujanChi ℤ)).expand 6 (by decide) * eulerProdPow ℤ 12 =
      eulerProdPow ℤ 6 := negSubst_ramanujanChi_expand_mul ℤ (d := 6) (by decide)
  have hchi18 : (negSubst ℤ (ramanujanChi ℤ)).expand 18 (by decide) * eulerProdPow ℤ 36 =
      eulerProdPow ℤ 18 := negSubst_ramanujanChi_expand_mul ℤ (d := 18) (by decide)
  have hsq_chi :
      (((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
        (negSubst ℤ (ramanujanChi ℤ)).expand 18 (by decide)) *
        formalV 9 4 (by decide) (by decide)) ^ 2 =
      (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 6 (by decide)) ^ 2 := by
    have hu : IsUnit (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 6 ^ 2 *
        eulerProdPow ℤ 12 ^ 2 * eulerProdPow ℤ 36 ^ 2) :=
      ((((isUnit_eulerProdPow ℤ (by decide)).pow 2).mul
        ((isUnit_eulerProdPow ℤ (by decide)).pow 2)).mul
        ((isUnit_eulerProdPow ℤ (by decide)).pow 2)).mul
        ((isUnit_eulerProdPow ℤ (by decide)).pow 2)
    apply hu.mul_right_cancel
    calc (((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
            (negSubst ℤ (ramanujanChi ℤ)).expand 18 (by decide)) *
            formalV 9 4 (by decide) (by decide)) ^ 2 *
            (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 6 ^ 2 *
              eulerProdPow ℤ 12 ^ 2 * eulerProdPow ℤ 36 ^ 2)
        = (formalV 9 4 (by decide) (by decide) * eulerProdPow ℤ 2 *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) *
            eulerProdPow ℤ 12 *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 18 (by decide) * eulerProdPow ℤ 36)) ^ 2 := by ring
      _ = (formalV 9 4 (by decide) (by decide) * eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
            eulerProdPow ℤ 12 * eulerProdPow ℤ 18) ^ 2 := by rw [hchi3, hchi18]
      _ = (eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 2 * eulerProdPow ℤ 36) ^ 2 := hsq_eta
      _ = ((negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 6 (by decide) * eulerProdPow ℤ 12) *
            eulerProdPow ℤ 6 * eulerProdPow ℤ 36) ^ 2 := by rw [hchi1, hchi6]; ring
      _ = (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 6 (by decide)) ^ 2 *
            (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 6 ^ 2 *
              eulerProdPow ℤ 12 ^ 2 * eulerProdPow ℤ 36 ^ 2) := by ring
  refine eq_of_sq_eq_of_coeff_zero hsq_chi ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_negSubst_chi_expand,
      constantCoeff_formalV 9 4 _ _ (by decide), constantCoeff_negSubst_chi, mul_one]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_negSubst_chi_expand,
      constantCoeff_formalV 9 4 _ _ (by decide)]
    decide

/-- Catalog ID: LN_p236_id14
`G(x⁹) H(x⁴) - x G(x⁴) H(x⁹) = χ(-x) χ(-x⁶) / (χ(-x³) χ(-x¹⁸))` (cleared-denominator form
over any commutative ring `R`). -/
theorem LN_p236_id14_cleared (R : Type*) [CommRing R] :
    ((negSubst R (ramanujanChi R)).expand 3 (by decide) *
      (negSubst R (ramanujanChi R)).expand 18 (by decide)) *
      ((rogersG R).expand 9 (by decide) * (rogersH R).expand 4 (by decide) -
        X * ((rogersG R).expand 4 (by decide) * (rogersH R).expand 9 (by decide))) =
    negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 6 (by decide) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id14_cleared_int
  rw [map_mul, map_mul, map_formalV] at h
  simpa [map_mul, map_expand, map_negSubst, map_ramanujanChi] using h

/-- Catalog ID: LN_p236_id14
`G(x⁹) H(x⁴) - x G(x⁴) H(x⁹) = χ(-x) χ(-x⁶) / (χ(-x³) χ(-x¹⁸))` over any field `K`. -/
theorem LN_p236_id14 {K : Type*} [Field K] :
    (rogersG K).expand 9 (by decide) * (rogersH K).expand 4 (by decide) -
      X * ((rogersG K).expand 4 (by decide) * (rogersH K).expand 9 (by decide)) =
    (negSubst K (ramanujanChi K) * (negSubst K (ramanujanChi K)).expand 6 (by decide)) *
      ((negSubst K (ramanujanChi K)).expand 3 (by decide) *
        (negSubst K (ramanujanChi K)).expand 18 (by decide))⁻¹ :=
  eq_mul_inv_of_mul_eq
    (((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))).mul
      ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))))
    (by rw [mul_comm]; exact LN_p236_id14_cleared K)

end ID14

/-! ### `LN_p236_id15` (Level 36): `G(x³⁶) H(x) - x⁷ G(x) H(x³⁶) = χ(-x⁶) χ(-x⁹) / (χ(-x³) χ(-x²))` -/

section ID15

private def m15_0 : ℕ → ℤ
  | 2 => 2
  | 3 => 1
  | 9 => 1
  | 12 => 1
  | 18 => 1
  | _ => 0

private def m15_1 : ℕ → ℤ
  | 2 => 1
  | 4 => 1
  | 6 => 2
  | 9 => 2
  | _ => 0

private def mRef15 : ℕ → ℤ
  | 1 => -10
  | 2 => 2
  | 3 => 1
  | 9 => 1
  | 12 => 1
  | 18 => 1
  | 36 => -10
  | _ => 0

private def t15_0 : SturmTerm 36 6 mRef15 where
  kind := .v; coeff := 1; a := 36; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 2; m := m15_0; v := 3
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private def t15_1 : SturmTerm 36 6 mRef15 where
  kind := .v; coeff := -1; a := 36; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m15_1; v := 3
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private lemma id15_cleared_int :
    ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
      (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) *
      formalV 36 1 (by decide) (by decide) =
    (negSubst ℤ (ramanujanChi ℤ)).expand 6 (by decide) *
      (negSubst ℤ (ramanujanChi ℤ)).expand 9 (by decide) := by
  have hsum := powerSeries_sum_eq_zero_of_rr_sturm_trunc (N := 36) (k := 6) (m_ref := mRef15)
    (by decide) (M := 37) (by decide)
    (by rw [dedekindPsi_36]; decide)
    (ds := [1, 2, 3, 4, 6, 9, 12, 18, 36]) (by decide) (by decide)
    [t15_0, t15_1] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    SturmTerm.formal, t15_0, t15_1, pow_zero, mul_one, map_one, one_mul, map_neg] at hsum
  have heta0 : etaFormalProd ℤ 36 (fun δ ↦ 2 * m15_0 δ) =
      eulerProdPow ℤ 2 ^ 4 * eulerProdPow ℤ 3 ^ 2 * eulerProdPow ℤ 9 ^ 2 *
        eulerProdPow ℤ 12 ^ 2 * eulerProdPow ℤ 18 ^ 2 := by
    rw [etaFormalProd_of_nonneg _ (by decide),
      show (36 : ℕ).divisors = {1, 2, 3, 4, 6, 9, 12, 18, 36} by decide]
    simp [m15_0, mul_assoc]
  have heta1 : etaFormalProd ℤ 36 (fun δ ↦ 2 * m15_1 δ) =
      eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 4 ^ 2 * eulerProdPow ℤ 6 ^ 4 *
        eulerProdPow ℤ 9 ^ 4 := by
    rw [etaFormalProd_of_nonneg _ (by decide),
      show (36 : ℕ).divisors = {1, 2, 3, 4, 6, 9, 12, 18, 36} by decide]
    simp [m15_1, mul_assoc]
  rw [heta0, heta1] at hsum
  have hmul_zero :
      formalV 36 1 (by decide) (by decide) ^ 2 *
          (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 3 ^ 2 * eulerProdPow ℤ 12 ^ 2 * eulerProdPow ℤ 18 ^ 2) -
        eulerProdPow ℤ 4 ^ 2 * eulerProdPow ℤ 6 ^ 4 * eulerProdPow ℤ 9 ^ 2 = 0 := by
    have hX : (X : ℤ⟦X⟧) ^ 3 * ((eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 9 ^ 2) *
        (formalV 36 1 (by decide) (by decide) ^ 2 *
            (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 3 ^ 2 * eulerProdPow ℤ 12 ^ 2 * eulerProdPow ℤ 18 ^ 2) -
          eulerProdPow ℤ 4 ^ 2 * eulerProdPow ℤ 6 ^ 4 * eulerProdPow ℤ 9 ^ 2)) = 0 := by
      linear_combination hsum
    have hu : IsUnit (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 9 ^ 2) :=
      ((isUnit_eulerProdPow ℤ (by decide)).pow 2).mul ((isUnit_eulerProdPow ℤ (by decide)).pow 2)
    exact hu.mul_left_cancel (by simpa using (mul_eq_zero.mp hX).resolve_left (pow_ne_zero 3 X_ne_zero))
  have hsq_eta :
      (formalV 36 1 (by decide) (by decide) * eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
          eulerProdPow ℤ 12 * eulerProdPow ℤ 18) ^ 2 =
        (eulerProdPow ℤ 4 * eulerProdPow ℤ 6 ^ 2 * eulerProdPow ℤ 9) ^ 2 := by
    linear_combination hmul_zero
  have hchi2 : (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4 =
      eulerProdPow ℤ 2 := negSubst_ramanujanChi_expand_mul ℤ (d := 2) (by decide)
  have hchi3 : (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6 =
      eulerProdPow ℤ 3 := negSubst_ramanujanChi_expand_mul ℤ (d := 3) (by decide)
  have hchi6 : (negSubst ℤ (ramanujanChi ℤ)).expand 6 (by decide) * eulerProdPow ℤ 12 =
      eulerProdPow ℤ 6 := negSubst_ramanujanChi_expand_mul ℤ (d := 6) (by decide)
  have hchi9 : (negSubst ℤ (ramanujanChi ℤ)).expand 9 (by decide) * eulerProdPow ℤ 18 =
      eulerProdPow ℤ 9 := negSubst_ramanujanChi_expand_mul ℤ (d := 9) (by decide)
  have hsq_chi :
      (((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
        (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) *
        formalV 36 1 (by decide) (by decide)) ^ 2 =
      ((negSubst ℤ (ramanujanChi ℤ)).expand 6 (by decide) *
        (negSubst ℤ (ramanujanChi ℤ)).expand 9 (by decide)) ^ 2 := by
    have hu : IsUnit (eulerProdPow ℤ 4 ^ 2 * eulerProdPow ℤ 6 ^ 2 *
        eulerProdPow ℤ 12 ^ 2 * eulerProdPow ℤ 18 ^ 2) :=
      ((((isUnit_eulerProdPow ℤ (by decide)).pow 2).mul
        ((isUnit_eulerProdPow ℤ (by decide)).pow 2)).mul
        ((isUnit_eulerProdPow ℤ (by decide)).pow 2)).mul
        ((isUnit_eulerProdPow ℤ (by decide)).pow 2)
    apply hu.mul_right_cancel
    calc (((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
            (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) *
            formalV 36 1 (by decide) (by decide)) ^ 2 *
            (eulerProdPow ℤ 4 ^ 2 * eulerProdPow ℤ 6 ^ 2 *
              eulerProdPow ℤ 12 ^ 2 * eulerProdPow ℤ 18 ^ 2)
        = (formalV 36 1 (by decide) (by decide) *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4) *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) *
            eulerProdPow ℤ 12 * eulerProdPow ℤ 18) ^ 2 := by ring
      _ = (formalV 36 1 (by decide) (by decide) * eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
            eulerProdPow ℤ 12 * eulerProdPow ℤ 18) ^ 2 := by rw [hchi2, hchi3]
      _ = (eulerProdPow ℤ 4 * eulerProdPow ℤ 6 ^ 2 * eulerProdPow ℤ 9) ^ 2 := hsq_eta
      _ = (eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 6 (by decide) * eulerProdPow ℤ 12) *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 9 (by decide) * eulerProdPow ℤ 18)) ^ 2 := by
            rw [hchi6, hchi9]; ring
      _ = ((negSubst ℤ (ramanujanChi ℤ)).expand 6 (by decide) *
            (negSubst ℤ (ramanujanChi ℤ)).expand 9 (by decide)) ^ 2 *
            (eulerProdPow ℤ 4 ^ 2 * eulerProdPow ℤ 6 ^ 2 *
              eulerProdPow ℤ 12 ^ 2 * eulerProdPow ℤ 18 ^ 2) := by ring
  refine eq_of_sq_eq_of_coeff_zero hsq_chi ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_negSubst_chi_expand,
      constantCoeff_formalV 36 1 _ _ (by decide), mul_one]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_negSubst_chi_expand,
      constantCoeff_formalV 36 1 _ _ (by decide)]
    decide

/-- Catalog ID: LN_p236_id15
`G(x³⁶) H(x) - x⁷ G(x) H(x³⁶) = χ(-x⁶) χ(-x⁹) / (χ(-x³) χ(-x²))` (cleared-denominator form
over any commutative ring `R`). -/
theorem LN_p236_id15_cleared (R : Type*) [CommRing R] :
    ((negSubst R (ramanujanChi R)).expand 3 (by decide) *
      (negSubst R (ramanujanChi R)).expand 2 (by decide)) *
      ((rogersG R).expand 36 (by decide) * rogersH R -
        X ^ 7 * (rogersG R * (rogersH R).expand 36 (by decide))) =
    (negSubst R (ramanujanChi R)).expand 6 (by decide) *
      (negSubst R (ramanujanChi R)).expand 9 (by decide) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id15_cleared_int
  rw [map_mul, map_mul, map_formalV] at h
  simpa [PowerSeries.expand_one, map_mul, map_expand, map_negSubst, map_ramanujanChi] using h

/-- Catalog ID: LN_p236_id15
`G(x³⁶) H(x) - x⁷ G(x) H(x³⁶) = χ(-x⁶) χ(-x⁹) / (χ(-x³) χ(-x²))` over any field `K`. -/
theorem LN_p236_id15 {K : Type*} [Field K] :
    (rogersG K).expand 36 (by decide) * rogersH K -
      X ^ 7 * (rogersG K * (rogersH K).expand 36 (by decide)) =
    ((negSubst K (ramanujanChi K)).expand 6 (by decide) *
      (negSubst K (ramanujanChi K)).expand 9 (by decide)) *
      ((negSubst K (ramanujanChi K)).expand 3 (by decide) *
        (negSubst K (ramanujanChi K)).expand 2 (by decide))⁻¹ :=
  eq_mul_inv_of_mul_eq
    (((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))).mul
      ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))))
    (by rw [mul_comm]; exact LN_p236_id15_cleared K)

end ID15

/-! ### `LN_p236_id16` (Level 21): `G(x³) G(x⁷) + x² H(x³) H(x⁷) = G(x²¹) H(x) - x⁴ G(x) H(x²¹)` -/

section ID16

private def m16 : ℕ → ℤ
  | 1 => 1
  | 3 => 2
  | 7 => 1
  | _ => 0

private def mRef16 : ℕ → ℤ
  | 1 => 1
  | 3 => -3
  | 7 => -4
  | _ => 0

private def t16_0 : SturmTerm 21 4 mRef16 where
  kind := .u; coeff := 1; a := 3; b := 7
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 1; m := m16; v := 1
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private def t16_1 : SturmTerm 21 4 mRef16 where
  kind := .v; coeff := -1; a := 21; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 1; m := m16; v := 1
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private lemma id16_int :
    formalU 3 7 (by decide) (by decide) = formalV 21 1 (by decide) (by decide) := by
  have hsum := powerSeries_sum_eq_zero_of_rr_sturm_trunc (N := 21) (k := 4) (m_ref := mRef16)
    (by decide) (M := 11) (by decide)
    (by rw [dedekindPsi_21]; decide)
    (ds := [1, 3, 7, 21]) (by decide) (by decide)
    [t16_0, t16_1] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    SturmTerm.formal, t16_0, t16_1, pow_one, map_one, one_mul, map_neg] at hsum
  have heta : etaFormalProd ℤ 21 (fun δ ↦ 2 * m16 δ) =
      eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 3 ^ 4 * eulerProdPow ℤ 7 ^ 2 := by
    rw [etaFormalProd_of_nonneg _ (by decide), show (21 : ℕ).divisors = {1, 3, 7, 21} by decide]
    simp [m16, mul_assoc]
  rw [heta] at hsum
  have hX : (X : ℤ⟦X⟧) * ((eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 3 ^ 4 * eulerProdPow ℤ 7 ^ 2) *
      (formalU 3 7 (by decide) (by decide) - formalV 21 1 (by decide) (by decide))) = 0 := by
    linear_combination hsum
  have hu : IsUnit (eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 3 ^ 4 * eulerProdPow ℤ 7 ^ 2) :=
    (((isUnit_eulerProdPow ℤ (by decide)).pow 2).mul ((isUnit_eulerProdPow ℤ (by decide)).pow 4)).mul
      ((isUnit_eulerProdPow ℤ (by decide)).pow 2)
  exact sub_eq_zero.mp (hu.mul_left_cancel (by simpa using (mul_eq_zero.mp hX).resolve_left X_ne_zero))

/-- Catalog ID: LN_p236_id16
`G(x³) G(x⁷) + x² H(x³) H(x⁷) = G(x²¹) H(x) - x⁴ G(x) H(x²¹)` over any commutative ring `R`. -/
theorem LN_p236_id16 (R : Type*) [CommRing R] :
    (rogersG R).expand 3 (by decide) * (rogersG R).expand 7 (by decide) +
      X ^ 2 * ((rogersH R).expand 3 (by decide) * (rogersH R).expand 7 (by decide)) =
    (rogersG R).expand 21 (by decide) * rogersH R -
      X ^ 4 * (rogersG R * (rogersH R).expand 21 (by decide)) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id16_int
  rw [map_formalU, map_formalV] at h
  simpa [PowerSeries.expand_one] using h

end ID16

/-! ### `LN_p236_id18` (Level 26): `G(x²) G(x¹³) + x³ H(x²) H(x¹³) = G(x²⁶) H(x) - x⁵ G(x) H(x²⁶)` -/

section ID18

private def m18 : ℕ → ℤ
  | 2 => 1
  | 13 => 1
  | _ => 0

private def mRef18 : ℕ → ℤ
  | 2 => -4
  | 13 => -4
  | _ => 0

private def t18_0 : SturmTerm 26 2 mRef18 where
  kind := .u; coeff := 1; a := 2; b := 13
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 1; m := m18; v := 1
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private def t18_1 : SturmTerm 26 2 mRef18 where
  kind := .v; coeff := -1; a := 26; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 1; m := m18; v := 1
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private lemma id18_int :
    formalU 2 13 (by decide) (by decide) = formalV 26 1 (by decide) (by decide) := by
  have hsum := powerSeries_sum_eq_zero_of_rr_sturm_trunc (N := 26) (k := 2) (m_ref := mRef18)
    (by decide) (M := 8) (by decide)
    (by rw [dedekindPsi_26]; decide)
    (ds := [1, 2, 13, 26]) (by decide) (by decide)
    [t18_0, t18_1] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    SturmTerm.formal, t18_0, t18_1, pow_one, map_one, one_mul, map_neg] at hsum
  have heta : etaFormalProd ℤ 26 (fun δ ↦ 2 * m18 δ) =
      eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 13 ^ 2 := by
    rw [etaFormalProd_of_nonneg _ (by decide), show (26 : ℕ).divisors = {1, 2, 13, 26} by decide]
    simp [m18]
  rw [heta] at hsum
  have hX : (X : ℤ⟦X⟧) * ((eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 13 ^ 2) *
      (formalU 2 13 (by decide) (by decide) - formalV 26 1 (by decide) (by decide))) = 0 := by
    linear_combination hsum
  have hu : IsUnit (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 13 ^ 2) :=
    ((isUnit_eulerProdPow ℤ (by decide)).pow 2).mul ((isUnit_eulerProdPow ℤ (by decide)).pow 2)
  exact sub_eq_zero.mp (hu.mul_left_cancel (by simpa using (mul_eq_zero.mp hX).resolve_left X_ne_zero))

/-- Catalog ID: LN_p236_id18
`G(x²) G(x¹³) + x³ H(x²) H(x¹³) = G(x²⁶) H(x) - x⁵ G(x) H(x²⁶)` over any commutative ring `R`. -/
theorem LN_p236_id18 (R : Type*) [CommRing R] :
    (rogersG R).expand 2 (by decide) * (rogersG R).expand 13 (by decide) +
      X ^ 3 * ((rogersH R).expand 2 (by decide) * (rogersH R).expand 13 (by decide)) =
    (rogersG R).expand 26 (by decide) * rogersH R -
      X ^ 5 * (rogersG R * (rogersH R).expand 26 (by decide)) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id18_int
  rw [map_formalU, map_formalV] at h
  simpa [PowerSeries.expand_one] using h

end ID18

/-! ### `LN_p236_id19` (Level 26): `(G(x²) G(x¹³) + x³ H(x²) H(x¹³))² = χ(-x¹³)/χ(-x) - x χ(-x)/χ(-x¹³)` -/

section ID19

private def m19_0 : ℕ → ℤ
  | 1 => 1
  | 2 => 4
  | 13 => 1
  | 26 => 1
  | _ => 0

private def m19_1 : ℕ → ℤ
  | 2 => 5
  | 13 => 2
  | _ => 0

private def m19_2 : ℕ → ℤ
  | 1 => 2
  | 2 => 3
  | 26 => 2
  | _ => 0

private def mRef19 : ℕ → ℤ
  | 1 => 1
  | 2 => -16
  | 13 => -19
  | 26 => 1
  | _ => 0

private def t19_0 : SturmTerm 26 7 mRef19 where
  kind := .u; coeff := 1; a := 2; b := 13
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 4; m := m19_0; v := 3
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private def t19_1 : SturmTerm 26 7 mRef19 where
  kind := .u; coeff := -1; a := 2; b := 13
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m19_1; v := 3
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private def t19_2 : SturmTerm 26 7 mRef19 where
  kind := .u; coeff := -1; a := 2; b := 13
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m19_2; v := 5
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private def t19_3 : SturmTerm 26 7 mRef19 where
  kind := .u; coeff := 2; a := 2; b := 13
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m19_0; v := 4
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private lemma id19_cleared_int :
    negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 13 (by decide) *
      formalU 2 13 (by decide) (by decide) ^ 2 =
    ((negSubst ℤ (ramanujanChi ℤ)).expand 13 (by decide)) ^ 2 -
      X * (negSubst ℤ (ramanujanChi ℤ)) ^ 2 := by
  have hsum := powerSeries_sum_eq_zero_of_rr_sturm_trunc (N := 26) (k := 7) (m_ref := mRef19)
    (by decide) (M := 25) (by decide)
    (by rw [dedekindPsi_26]; decide)
    (ds := [1, 2, 13, 26]) (by decide) (by decide)
    [t19_0, t19_1, t19_2, t19_3] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    SturmTerm.formal, t19_0, t19_1, t19_2, t19_3, pow_zero, mul_one, map_one, one_mul,
    map_neg, map_ofNat] at hsum
  have heta0 : etaFormalProd ℤ 26 (fun δ ↦ 2 * m19_0 δ) =
      eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 2 ^ 8 * eulerProdPow ℤ 13 ^ 2 * eulerProdPow ℤ 26 ^ 2 := by
    rw [etaFormalProd_of_nonneg _ (by decide), show (26 : ℕ).divisors = {1, 2, 13, 26} by decide]
    simp [m19_0, mul_assoc]
  have heta1 : etaFormalProd ℤ 26 (fun δ ↦ 2 * m19_1 δ) =
      eulerProdPow ℤ 2 ^ 10 * eulerProdPow ℤ 13 ^ 4 := by
    rw [etaFormalProd_of_nonneg _ (by decide), show (26 : ℕ).divisors = {1, 2, 13, 26} by decide]
    simp [m19_1]
  have heta2 : etaFormalProd ℤ 26 (fun δ ↦ 2 * m19_2 δ) =
      eulerProdPow ℤ 1 ^ 4 * eulerProdPow ℤ 2 ^ 6 * eulerProdPow ℤ 26 ^ 4 := by
    rw [etaFormalProd_of_nonneg _ (by decide), show (26 : ℕ).divisors = {1, 2, 13, 26} by decide]
    simp [m19_2, mul_assoc]
  rw [heta0, heta1, heta2] at hsum
  have hmul_zero :
      (eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 13 * eulerProdPow ℤ 26 *
          formalU 2 13 (by decide) (by decide) ^ 2) ^ 2 -
        (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 13 ^ 2 -
          X * (eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 26 ^ 2)) ^ 2 = 0 := by
    have hX : (X : ℤ⟦X⟧) ^ 3 * (eulerProdPow ℤ 2 ^ 6 *
        ((eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 13 * eulerProdPow ℤ 26 *
            formalU 2 13 (by decide) (by decide) ^ 2) ^ 2 -
          (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 13 ^ 2 -
            X * (eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 26 ^ 2)) ^ 2)) = 0 := by
      linear_combination hsum
    have hu : IsUnit (eulerProdPow ℤ 2 ^ 6) := (isUnit_eulerProdPow ℤ (by decide)).pow 6
    exact hu.mul_left_cancel (by simpa using (mul_eq_zero.mp hX).resolve_left (pow_ne_zero 3 X_ne_zero))
  have hsq_eta :
      (eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 13 * eulerProdPow ℤ 26 *
          formalU 2 13 (by decide) (by decide) ^ 2) ^ 2 =
        (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 13 ^ 2 -
          X * (eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 26 ^ 2)) ^ 2 := by
    linear_combination hmul_zero
  have hchi1 : negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2 = eulerProdPow ℤ 1 := by
    simpa [eulerProdPow_one] using negSubst_ramanujanChi_mul_eulerProdPow_two ℤ
  have hchi13 : (negSubst ℤ (ramanujanChi ℤ)).expand 13 (by decide) * eulerProdPow ℤ 26 =
      eulerProdPow ℤ 13 := negSubst_ramanujanChi_expand_mul ℤ (d := 13) (by decide)
  have hsq_chi :
      (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 13 (by decide) *
        formalU 2 13 (by decide) (by decide) ^ 2) ^ 2 =
      (((negSubst ℤ (ramanujanChi ℤ)).expand 13 (by decide)) ^ 2 -
        X * (negSubst ℤ (ramanujanChi ℤ)) ^ 2) ^ 2 := by
    have hu : IsUnit (eulerProdPow ℤ 2 ^ 4 * eulerProdPow ℤ 26 ^ 4) :=
      ((isUnit_eulerProdPow ℤ (by decide)).pow 4).mul ((isUnit_eulerProdPow ℤ (by decide)).pow 4)
    apply hu.mul_right_cancel
    calc (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 13 (by decide) *
            formalU 2 13 (by decide) (by decide) ^ 2) ^ 2 *
            (eulerProdPow ℤ 2 ^ 4 * eulerProdPow ℤ 26 ^ 4)
        = ((negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) * eulerProdPow ℤ 2 *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 13 (by decide) * eulerProdPow ℤ 26) *
            eulerProdPow ℤ 26 * formalU 2 13 (by decide) (by decide) ^ 2) ^ 2 := by ring
      _ = (eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 13 * eulerProdPow ℤ 26 *
            formalU 2 13 (by decide) (by decide) ^ 2) ^ 2 := by rw [hchi1, hchi13]
      _ = (eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 13 ^ 2 -
            X * (eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 26 ^ 2)) ^ 2 := hsq_eta
      _ = (eulerProdPow ℤ 2 ^ 2 * ((negSubst ℤ (ramanujanChi ℤ)).expand 13 (by decide) *
            eulerProdPow ℤ 26) ^ 2 -
            X * ((negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) ^ 2 *
              eulerProdPow ℤ 26 ^ 2)) ^ 2 := by rw [hchi1, hchi13]
      _ = (((negSubst ℤ (ramanujanChi ℤ)).expand 13 (by decide)) ^ 2 -
            X * (negSubst ℤ (ramanujanChi ℤ)) ^ 2) ^ 2 *
            (eulerProdPow ℤ 2 ^ 4 * eulerProdPow ℤ 26 ^ 4) := by ring
  refine eq_of_sq_eq_of_coeff_zero hsq_chi ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_pow,
      PowerSeries.constantCoeff_X, sub_zero, constantCoeff_negSubst_chi,
      constantCoeff_negSubst_chi_expand, constantCoeff_formalU 2 13 _ _ (by decide),
      one_pow, mul_one]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
      constantCoeff_negSubst_chi, constantCoeff_negSubst_chi_expand,
      constantCoeff_formalU 2 13 _ _ (by decide)]
    decide

/-- Catalog ID: LN_p236_id19
`G(x²) G(x¹³) + x³ H(x²) H(x¹³) = √(χ(-x¹³)/χ(-x) - x χ(-x)/χ(-x¹³))` (squared
cleared-denominator form over any commutative ring `R`, where the LHS has constant term `1`). -/
theorem LN_p236_id19_cleared (R : Type*) [CommRing R] :
    negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 13 (by decide) *
      ((rogersG R).expand 2 (by decide) * (rogersG R).expand 13 (by decide) +
        X ^ 3 * ((rogersH R).expand 2 (by decide) * (rogersH R).expand 13 (by decide))) ^ 2 =
    ((negSubst R (ramanujanChi R)).expand 13 (by decide)) ^ 2 -
      X * (negSubst R (ramanujanChi R)) ^ 2 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id19_cleared_int
  rw [map_mul, map_mul, map_pow, map_formalU, map_sub, map_pow, map_mul, map_pow] at h
  simpa [PowerSeries.map_X, map_expand, map_negSubst, map_ramanujanChi] using h

/-- Catalog ID: LN_p236_id19
`(G(x²) G(x¹³) + x³ H(x²) H(x¹³))² = χ(-x¹³)/χ(-x) - x χ(-x)/χ(-x¹³)` over any field `K`
(unique square root with constant term `1` gives Ramanujan's radical identity). -/
theorem LN_p236_id19 {K : Type*} [Field K] :
    ((rogersG K).expand 2 (by decide) * (rogersG K).expand 13 (by decide) +
        X ^ 3 * ((rogersH K).expand 2 (by decide) * (rogersH K).expand 13 (by decide))) ^ 2 =
    (negSubst K (ramanujanChi K)).expand 13 (by decide) * (negSubst K (ramanujanChi K))⁻¹ -
      X * (negSubst K (ramanujanChi K) *
        ((negSubst K (ramanujanChi K)).expand 13 (by decide))⁻¹) := by
  set c1 : K⟦X⟧ := negSubst K (ramanujanChi K)
  set c13 : K⟦X⟧ := (negSubst K (ramanujanChi K)).expand 13 (by decide)
  have hc1 : IsUnit c1 := (isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)
  have hc13 : IsUnit c13 := (isUnit_expand_iff K (by decide)).mpr hc1
  apply (hc1.mul hc13).mul_left_cancel
  have hcleared := LN_p236_id19_cleared K
  have h1 : c1 * c1⁻¹ = 1 := (eq_mul_inv_of_mul_eq hc1 (one_mul c1)).symm
  have h13 : c13 * c13⁻¹ = 1 := (eq_mul_inv_of_mul_eq hc13 (one_mul c13)).symm
  calc (c1 * c13) *
        ((rogersG K).expand 2 (by decide) * (rogersG K).expand 13 (by decide) +
          X ^ 3 * ((rogersH K).expand 2 (by decide) * (rogersH K).expand 13 (by decide))) ^ 2
      = c13 ^ 2 - X * c1 ^ 2 := hcleared
    _ = c13 ^ 2 * (c1 * c1⁻¹) - X * c1 ^ 2 * (c13 * c13⁻¹) := by rw [h1, h13]; ring
    _ = (c1 * c13) * (c13 * c1⁻¹ - X * (c1 * c13⁻¹)) := by ring

end ID19

end LostNotebook.FortyIdentities.SturmP236
