/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.FortyIdentities.Basic
public import LostNotebook.ContinuedFractions.RogersRamanujanCF
public import LostNotebook.Wave3.Level5Dissections

/-!
# Wave 3A: Book p. 55 Icosahedral & Schläfli Level-5 Modular Equations

Formal proofs of the Klein-icosahedral Rogers–Ramanujan identity and 10 Schläfli-type
level-5 / level-25 eta-quotient modular equations on Book p. 55 of Ramanujan's Lost Notebook
(11 catalog IDs total, covering all degree `n ∈ {2, 3, 4, 5}` entries on p. 55):

* **Icosahedral core**:
  - `LN_p055_mod_rr_icos`: `G¹¹(q) H(q) = 1 + 11 q G⁶(q) H⁶(q) + q² G(q) H¹¹(q)`.
* **Degree `n = 2` (level 10)**:
  - `LN_p055_mod_b1_n2`: `u v + 5 / (u v) = (v / u)³ + (u / v)³` (`f₁, f₂, f₅, f₁₀`).
  - `LN_p055_mod_b4_n2`: `(u v)² + (2 / (u v))² = (v / u)³ - (u / v)³` (`f₁, f₂, f₅, f₁₀`).
  - `LN_p055_mod_b5_n2`: `u v - 5 / (u v) = (v / u)² - (2 u / v)²` (`f₁, f₂, f₅, f₁₀`).
* **Degree `n = 5` & Block 2 `n = 2` (levels 25 & 50)**:
  - `LN_p055_mod_b1_n5`: `(u v)² + (5/(u v))² + 5(u v + 5/(u v)) + 15 = (v / u)³` (`f₁, f₅, f₂₅`).
  - `LN_p055_mod_b2_n2`: squared cleared form of `u v + 5/(u v) = (v/u)³ + (u/v)³ - 2(v/u + u/v)` (`f₁, f₂, f₂₅, f₅₀`).
* **Degree `n = 4` (level 20)**:
  - `LN_p055_mod_b4_n4`: `(u v)² + (4/(u v))² = (v/u)³ + (u/v)³ - 5(v/u + u/v)` (`f₁, f₄, f₅, f₂₀`).
  - `LN_p055_mod_b1_n4`: `(u v)³ + (5/(u v))³ = (v/u)⁵ + (u/v)⁵ - 8((v/u)³ + (u/v)³) + 4(v/u + u/v) + 4/(v/u + u/v)`.
* **Degree `n = 3` (level 15)**:
  - `LN_p055_mod_b4_n3`: `(u v)² + (3/(u v))² + 5 = (v/u)³ - (u/v)³` (`f₁, f₃, f₅, f₁₅`).
  - `LN_p055_mod_b1_n3`: `(u v)³ + (5/(u v))³ = -((u/v)⁶ - (v/u)⁶) - 9((u/v)³ + (v/u)³)`.
  - `LN_p055_mod_b5_n3`: `(u v)³ - (5/(u v))³ = (v/u)⁴ - (3 u/v)⁴ + (v/u)² - (3 u/v)²`.
-/

@[expose] public section

open PowerSeries
open LostNotebook
open LostNotebook.Wave3.Level5Dissections

namespace LostNotebook.Wave3.SchlafliCore

/-! ### Shared Private Helpers -/

private lemma cancel_cc1 {R : Type*} [CommRing R] {u a b : R⟦X⟧}
    (hu : u.constantCoeff = 1) (h : u * a = u * b) : a = b :=
  (isUnit_of_constantCoeff_eq_one hu).mul_left_cancel h

private lemma cancel_cc1_right {R : Type*} [CommRing R] {u a b : R⟦X⟧}
    (hu : u.constantCoeff = 1) (h : a * u = b * u) : a = b :=
  (isUnit_of_constantCoeff_eq_one hu).mul_right_cancel h

private lemma cancel_eq_X_cc1 {R : Type*} [CommRing R] {k : ℕ} {u v a b : R⟦X⟧}
    (hu : u.constantCoeff = 1) (huv : X ^ k * u = v) (h : v * a = v * b) : a = b :=
  cancel_cc1 hu (mul_X_pow_cancel (k := k) (by simpa only [← mul_assoc, huv] using h))

/-! ### Section 1: Book p. 55 Icosahedral Rogers–Ramanujan Equation (`LN_p055_mod_rr_icos`) -/

section IcosahedralCore

/-- Catalog ID: LN_p055_mod_rr_icos
**Book p. 55 Klein-Icosahedral Rogers–Ramanujan Equation** over any commutative ring `R`:
`G¹¹(q) H(q) = 1 + 11 q G⁶(q) H⁶(q) + q² G(q) H¹¹(q)`. -/
theorem LN_p055_mod_rr_icos (R : Type*) [CommRing R] :
    (rogersG R) ^ 11 * rogersH R =
      1 + 11 * X * (rogersG R) ^ 6 * (rogersH R) ^ 6 + X ^ 2 * rogersG R * (rogersH R) ^ 11 := by
  linear_combination LN_p236_id01 R

end IcosahedralCore

/-! ### Section 2: Level-10 Degree-2 Schläfli Modular Equations (`b1_n2`, `b4_n2`, `b5_n2`) -/

section Level10Degree2

/-- Extracted `κ`-identities for level-10 eta quotients in `ℤ⟦X⟧`. -/
private lemma level10_kappa_relations :
    let f1 : ℤ⟦X⟧ := eulerProd ℤ
    let f2 : ℤ⟦X⟧ := eulerProdPow ℤ 2
    let f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5
    let f10 : ℤ⟦X⟧ := eulerProdPow ℤ 10
    let κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
    let κ : ℤ⟦X⟧ := X * κ₁
    κ₁ * (f2 * f5 ^ 5) = f1 * f10 ^ 5 ∧
    f1 ^ 4 * f10 ^ 2 = (1 - 4 * κ) * f2 ^ 2 * f5 ^ 4 ∧
    κ₁ * (1 - 4 * κ) * (f2 * f5) ^ 6 = (1 + κ) * (f1 * f10) ^ 6 ∧
    κ₁.constantCoeff = 1 := by
  intro f1 f2 f5 f10 κ₁ κ
  have hb := level5_kappa_bundle_int
  have hκ₁0 : κ₁.constantCoeff = 1 := by simp [κ₁, f1, f2, f5, f10]
  have hκ_def : κ₁ * (f2 * f5 ^ 5) = f1 * f10 ^ 5 := by
    calc κ₁ * (f2 * f5 ^ 5)
        = f1 * f10 ^ 5 * (PowerSeries.invOfUnit f5 1 * f5) ^ 5 *
            (PowerSeries.invOfUnit f2 1 * f2) := by dsimp [κ₁]; ring
      _ = f1 * f10 ^ 5 := by
            rw [PowerSeries.invOfUnit_mul f5 1 (by simp [f5]),
              PowerSeries.invOfUnit_mul f2 1 (by simp [f2])]; ring
  have hφ5 : (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * f10 = f5 ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide), ← negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩] using h
  have hC : f1 ^ 4 * f10 ^ 2 = (1 - 4 * κ) * f2 ^ 2 * f5 ^ 4 := by
    calc f1 ^ 4 * f10 ^ 2 = (negSubst ℤ (ramanujanPhi ℤ) * f2) ^ 2 * f10 ^ 2 := by
            rw [negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ]; ring
      _ = (1 - 4 * κ) * f2 ^ 2 * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * f10) ^ 2 := by
            rw [mul_pow, hb.2.1]; ring
      _ = (1 - 4 * κ) * f2 ^ 2 * f5 ^ 4 := by rw [hφ5]; ring
  have hB2 : κ₁ * (1 - 4 * κ) * (f2 * f5) ^ 6 = (1 + κ) * (f1 * f10) ^ 6 :=
    cancel_cc1 (u := κ₁ * (1 + κ) * (1 - 4 * κ)) (by simp [hκ₁0, κ]) <| by
      calc κ₁ * (1 + κ) * (1 - 4 * κ) * (κ₁ * (1 - 4 * κ) * (f2 * f5) ^ 6)
          = (κ₁ ^ 2 * f2 ^ 6) * ((1 + κ) * (1 - 4 * κ) ^ 2 * f5 ^ 6) := by ring
        _ = ((1 + κ) ^ 2 * (1 - 4 * κ) * f10 ^ 6) * (κ₁ * f1 ^ 6) := by rw [hb.2.2.2, ← hb.2.2.1]
        _ = κ₁ * (1 + κ) * (1 - 4 * κ) * ((1 + κ) * (f1 * f10) ^ 6) := by ring
  exact ⟨hκ_def, hC, hB2, hκ₁0⟩

/-- Catalog ID: LN_p055_mod_b1_n2
**Book p. 55, Block 1, `n = 2` Schläfli Level-5 Modular Equation** (cleared form over any
commutative ring `R`):
with `u = f(-q)/(q^{1/6} f(-q⁵))`, `v = f(-q²)/(q^{1/3} f(-q¹⁰))`, clearing denominators in
`u v + 5/(u v) = (v/u)³ + (u/v)³` yields
`((f₁ f₂)² + 5 q (f₅ f₁₀)²) (f₁ f₂ f₅ f₁₀)² = (f₂ f₅)⁶ + q (f₁ f₁₀)⁶`. -/
theorem LN_p055_mod_b1_n2 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f2 : R⟦X⟧ := eulerProdPow R 2
    let f5 : R⟦X⟧ := eulerProdPow R 5
    let f10 : R⟦X⟧ := eulerProdPow R 10
    ((f1 * f2) ^ 2 + 5 * X * (f5 * f10) ^ 2) * (f1 * f2 * f5 * f10) ^ 2 =
      (f2 * f5) ^ 6 + X * (f1 * f10) ^ 6 := by
  dsimp only
  simp only [← map_eulerProd ℤ (Int.castRingHom R), ← map_eulerProdPow ℤ (Int.castRingHom R),
    ← PowerSeries.map_X (Int.castRingHom R), ← map_ofNat (PowerSeries.map (Int.castRingHom R)),
    ← map_pow, ← map_mul, ← map_add]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  have ⟨_, hC, hB2, hκ₁0⟩ := level10_kappa_relations
  set f1 := eulerProd ℤ; set f2 := eulerProdPow ℤ 2; set f5 := eulerProdPow ℤ 5; set f10 := eulerProdPow ℤ 10
  set κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
  refine cancel_cc1 (u := κ₁ * (1 - 4 * (X * κ₁))) (by simp [hκ₁0]) ?_
  linear_combination (κ₁ * (1 - 4 * (X * κ₁)) * f2 ^ 4 * f5 ^ 2 - 5 * (X * κ₁) * f1 ^ 2 * f10 ^ 4) * hC -
    4 * (X * κ₁) * hB2

/-- Catalog ID: LN_p055_mod_b4_n2
**Book p. 55, Block 4, `n = 2` Weber–Schläfli Level-5 Modular Equation** (cleared form over any
commutative ring `R`):
with `u = f(-q)/(q^{1/24} f(-q²))`, `v = f(-q⁵)/(q^{5/24} f(-q¹⁰))`, clearing denominators in
`(u v)² + (2/(u v))² = (v/u)³ - (u/v)³` yields
`((f₁ f₅)⁴ + 4 q (f₂ f₁₀)⁴) (f₁ f₂ f₅ f₁₀) = (f₂ f₅)⁶ - q (f₁ f₁₀)⁶`. -/
theorem LN_p055_mod_b4_n2 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f2 : R⟦X⟧ := eulerProdPow R 2
    let f5 : R⟦X⟧ := eulerProdPow R 5
    let f10 : R⟦X⟧ := eulerProdPow R 10
    ((f1 * f5) ^ 4 + 4 * X * (f2 * f10) ^ 4) * (f1 * f2 * f5 * f10) =
      (f2 * f5) ^ 6 - X * (f1 * f10) ^ 6 := by
  dsimp only
  simp only [← map_eulerProd ℤ (Int.castRingHom R), ← map_eulerProdPow ℤ (Int.castRingHom R),
    ← PowerSeries.map_X (Int.castRingHom R), ← map_ofNat (PowerSeries.map (Int.castRingHom R)),
    ← map_pow, ← map_mul, ← map_add, ← map_sub]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  have ⟨hκ, _, hB2, hκ₁0⟩ := level10_kappa_relations
  set f1 := eulerProd ℤ; set f2 := eulerProdPow ℤ 2; set f5 := eulerProdPow ℤ 5; set f10 := eulerProdPow ℤ 10
  set κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
  refine cancel_cc1 (u := κ₁ * (1 - 4 * (X * κ₁))) (by simp [hκ₁0]) ?_
  linear_combination (1 - 4 * (X * κ₁)) * (f1 ^ 5 * f10 - 4 * (X * κ₁) * f2 ^ 5 * f5) * hκ +
    (4 * (X * κ₁) - 1) * hB2

/-- Catalog ID: LN_p055_mod_b5_n2
**Book p. 55, Block 5, `n = 2` Cross-Level 2–5 Modular Equation** (cleared form over any
commutative ring `R`):
with `u = f(-q²)/(q^{1/8} f(-q⁵))`, `v = f(-q)/(q^{3/8} f(-q¹⁰))`, clearing denominators in
`u v - 5/(u v) = (v/u)² - (2 u/v)²` yields
`((f₁ f₂)² - 5 q (f₅ f₁₀)²) (f₁ f₂ f₅ f₁₀) = (f₁ f₅)⁴ - 4 q (f₂ f₁₀)⁴`. -/
theorem LN_p055_mod_b5_n2 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f2 : R⟦X⟧ := eulerProdPow R 2
    let f5 : R⟦X⟧ := eulerProdPow R 5
    let f10 : R⟦X⟧ := eulerProdPow R 10
    ((f1 * f2) ^ 2 - 5 * X * (f5 * f10) ^ 2) * (f1 * f2 * f5 * f10) =
      (f1 * f5) ^ 4 - 4 * X * (f2 * f10) ^ 4 := by
  dsimp only
  simp only [← map_eulerProd ℤ (Int.castRingHom R), ← map_eulerProdPow ℤ (Int.castRingHom R),
    ← PowerSeries.map_X (Int.castRingHom R), ← map_ofNat (PowerSeries.map (Int.castRingHom R)),
    ← map_pow, ← map_mul, ← map_sub]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  have ⟨hκ, hC, hB2, hκ₁0⟩ := level10_kappa_relations
  set f1 := eulerProd ℤ; set f2 := eulerProdPow ℤ 2; set f5 := eulerProdPow ℤ 5; set f10 := eulerProdPow ℤ 10
  set κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
  refine cancel_cc1 (u := κ₁ * (1 - 4 * (X * κ₁)) * (f1 * f2 * f5 * f10)) (by simp [hκ₁0, f1, f2, f5, f10]) ?_
  linear_combination (κ₁ * (1 - 4 * (X * κ₁)) * f2 ^ 4 * f5 ^ 2 + 5 * (X * κ₁) * f1 ^ 2 * f10 ^ 4) * hC -
    (1 - 4 * (X * κ₁)) * (f1 ^ 5 * f10 + 4 * (X * κ₁) * f2 ^ 5 * f5) * hκ + hB2

end Level10Degree2

/-! ### Section 3: Level-25 & Level-50 Modular Equations (`b1_n5`, `b2_n2`) -/

section Level25And50

/-- Catalog ID: LN_p055_mod_b1_n5
**Book p. 55, Block 1, `n = 5` Level-25 Eta-Quotient Modular Equation** (cleared form over any
commutative ring `R`):
with `u = f(-q)/(q^{1/6} f(-q⁵))`, `v = f(-q⁵)/(q^{5/6} f(-q²⁵))`, clearing denominators in
`(u v)² + (5/(u v))² + 5(u v + 5/(u v)) + 15 = (v/u)³` yields
`f₁ f₂₅ (f₁⁴ + 5 q f₁³ f₂₅ + 15 q² f₁² f₂₅² + 25 q³ f₁ f₂₅³ + 25 q⁴ f₂₅⁴) = f₅⁶`. -/
theorem LN_p055_mod_b1_n5 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f5 : R⟦X⟧ := eulerProdPow R 5
    let f25 : R⟦X⟧ := eulerProdPow R 25
    f1 * f25 * (f1 ^ 4 + 5 * X * f1 ^ 3 * f25 + 15 * X ^ 2 * f1 ^ 2 * f25 ^ 2 +
      25 * X ^ 3 * f1 * f25 ^ 3 + 25 * X ^ 4 * f25 ^ 4) = f5 ^ 6 := by
  intro f1 f5 f25
  set R5 : R⟦X⟧ := (rogersCF R).expand 5 (by decide); set w : R⟦X⟧ := X * R5
  have h7a : f1 * R5 = f25 * (1 - w - w ^ 2) := by
    simpa [f1, f25, R5, w, mul_pow, mul_assoc] using LN_p364_eq7a_corrected_cleared R
  have h7b5 : (1 - 11 * w ^ 5 - w ^ 10) * f25 ^ 6 = R5 ^ 5 * f5 ^ 6 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (LN_p364_eq7b_cleared R)
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      expand_eulerProdPow R (m := 5) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand R (k := 5) (by decide)] at h
    dsimp [w]; linear_combination h
  refine cancel_cc1 (u := R5 ^ 5) (by simp [R5]) ?_
  calc R5 ^ 5 * (f1 * f25 * (f1 ^ 4 + 5 * X * f1 ^ 3 * f25 + 15 * X ^ 2 * f1 ^ 2 * f25 ^ 2 +
          25 * X ^ 3 * f1 * f25 ^ 3 + 25 * X ^ 4 * f25 ^ 4))
      = f25 * ((f1 * R5) ^ 5 + 5 * w * (f1 * R5) ^ 4 * f25 + 15 * w ^ 2 * (f1 * R5) ^ 3 * f25 ^ 2 +
          25 * w ^ 3 * (f1 * R5) ^ 2 * f25 ^ 3 + 25 * w ^ 4 * (f1 * R5) * f25 ^ 4) := by dsimp [w]; ring
    _ = (1 - 11 * w ^ 5 - w ^ 10) * f25 ^ 6 := by rw [h7a]; ring
    _ = R5 ^ 5 * f5 ^ 6 := h7b5

private lemma ring_b2_n2 {A : Type*} [CommRing A] {w1 w2 : A}
    (hrel : w2 - w1 ^ 2 - w1 * w2 ^ 2 * (w2 + w1 ^ 2) = 0) :
    let A1 := 1 - w1 - w1 ^ 2; let A2 := 1 - w2 - w2 ^ 2
    (A1 ^ 2 * A2 ^ 2 + 10 * A1 * A2 * w1 * w2 + 25 * w1 ^ 2 * w2 ^ 2) *
        A1 ^ 2 * A2 ^ 2 * w1 ^ 2 * w2 ^ 2 =
      (A2 * w1 + A1 * w2) ^ 2 * (A2 ^ 2 * w1 ^ 2 - 3 * A1 * A2 * w1 * w2 + A1 ^ 2 * w2 ^ 2) ^ 2 := by
  intro A1 A2; dsimp [A1, A2]
  linear_combination (w1 ^ 3 * w2 + w1 ^ 2 * w2 ^ 3 - w1 + w2 ^ 2) *
    (w1 ^ 6 * w2 ^ 3 - w1 ^ 5 * w2 ^ 5 - 4 * w1 ^ 5 * w2 ^ 4 + 2 * w1 ^ 5 * w2 ^ 3 +
      4 * w1 ^ 5 * w2 ^ 2 - w1 ^ 5 * w2 - 4 * w1 ^ 4 * w2 ^ 5 - 17 * w1 ^ 4 * w2 ^ 4 -
      5 * w1 ^ 4 * w2 ^ 3 + 17 * w1 ^ 4 * w2 ^ 2 - 4 * w1 ^ 4 * w2 + w1 ^ 3 * w2 ^ 6 +
      2 * w1 ^ 3 * w2 ^ 5 - 5 * w1 ^ 3 * w2 ^ 4 - 12 * w1 ^ 3 * w2 ^ 3 + 5 * w1 ^ 3 * w2 ^ 2 +
      2 * w1 ^ 3 * w2 - w1 ^ 3 + 4 * w1 ^ 2 * w2 ^ 5 + 17 * w1 ^ 2 * w2 ^ 4 +
      5 * w1 ^ 2 * w2 ^ 3 - 17 * w1 ^ 2 * w2 ^ 2 + 4 * w1 ^ 2 * w2 - w1 * w2 ^ 5 -
      4 * w1 * w2 ^ 4 + 2 * w1 * w2 ^ 3 + 4 * w1 * w2 ^ 2 - w1 * w2 - w2 ^ 3) * hrel

private lemma ring_b2_n2_subst {A : Type*} [CommRing A] {x R5 R10 f1 f2 f25 f50 A1 A2 : A}
    (h1 : f1 * R5 = f25 * A1) (h2 : f2 * R10 = f50 * A2)
    (hpoly : (A1 ^ 2 * A2 ^ 2 + 10 * A1 * A2 * (x * R5) * (x ^ 2 * R10) +
        25 * (x * R5) ^ 2 * (x ^ 2 * R10) ^ 2) * A1 ^ 2 * A2 ^ 2 * (x * R5) ^ 2 * (x ^ 2 * R10) ^ 2 =
      (A2 * (x * R5) + A1 * (x ^ 2 * R10)) ^ 2 *
        (A2 ^ 2 * (x * R5) ^ 2 - 3 * A1 * A2 * (x * R5) * (x ^ 2 * R10) +
          A1 ^ 2 * (x ^ 2 * R10) ^ 2) ^ 2) :
    x ^ 6 * (R5 ^ 6 * R10 ^ 6) *
      (((f1 * f2) ^ 2 + 10 * x ^ 3 * f1 * f2 * f25 * f50 + 25 * x ^ 6 * (f25 * f50) ^ 2) *
        (f1 * f2 * f25 * f50) ^ 2) =
    x ^ 6 * (R5 ^ 6 * R10 ^ 6) *
      ((f2 * f25 + x * f1 * f50) ^ 2 *
        ((f2 * f25) ^ 2 - 3 * x * f1 * f2 * f25 * f50 + x ^ 2 * (f1 * f50) ^ 2) ^ 2) := by
  calc _ = ((f1 * R5) ^ 2 * (f2 * R10) ^ 2 +
            10 * (f1 * R5) * (f2 * R10) * (x * R5) * (x ^ 2 * R10) * f25 * f50 +
            25 * (x * R5) ^ 2 * (x ^ 2 * R10) ^ 2 * f25 ^ 2 * f50 ^ 2) *
            (f1 * R5) ^ 2 * (f2 * R10) ^ 2 * (x * R5) ^ 2 * (x ^ 2 * R10) ^ 2 * f25 ^ 2 * f50 ^ 2 := by ring
    _ = f25 ^ 6 * f50 ^ 6 * ((A2 * (x * R5) + A1 * (x ^ 2 * R10)) ^ 2 *
          (A2 ^ 2 * (x * R5) ^ 2 - 3 * A1 * A2 * (x * R5) * (x ^ 2 * R10) +
            A1 ^ 2 * (x ^ 2 * R10) ^ 2) ^ 2) := by rw [h1, h2, ← hpoly]; ring
    _ = (f25 * (f50 * A2) * (x * R5) + f50 * (f25 * A1) * (x ^ 2 * R10)) ^ 2 *
          ((f25 * (f50 * A2) * (x * R5)) ^ 2 - 3 * (f25 * A1) * (f50 * A2) * (x * R5) * (x ^ 2 * R10) * f25 * f50 +
            (f50 * (f25 * A1) * (x ^ 2 * R10)) ^ 2) ^ 2 := by ring
    _ = _ := by rw [← h1, ← h2]; ring

/-- Catalog ID: LN_p055_mod_b2_n2
**Book p. 55, Block 2, `n = 2` Level-25/50 Square-Root Eta-Quotient Modular Equation**
(squared cleared form under `x ↦ q⁵`, over any commutative ring `R`):
with `u² = f(-q)/(q f(-q²⁵))`, `v² = f(-q²)/(q² f(-q⁵⁰))`, squaring and clearing denominators in
`u v + 5/(u v) = (v/u)³ + (u/v)³ - 2(v/u + u/v) = (v/u + u/v)((v/u)² - 3 + (u/v)²)` yields
`((f₁ f₂)² + 10 q³ f₁ f₂ f₂₅ f₅₀ + 25 q⁶ (f₂₅ f₅₀)²) (f₁ f₂ f₂₅ f₅₀)² =
  (f₂ f₂₅ + q f₁ f₅₀)² ((f₂ f₂₅)² - 3 q f₁ f₂ f₂₅ f₅₀ + q² (f₁ f₅₀)²)²`. -/
theorem LN_p055_mod_b2_n2 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f2 : R⟦X⟧ := eulerProdPow R 2
    let f25 : R⟦X⟧ := eulerProdPow R 25
    let f50 : R⟦X⟧ := eulerProdPow R 50
    ((f1 * f2) ^ 2 + 10 * X ^ 3 * f1 * f2 * f25 * f50 + 25 * X ^ 6 * (f25 * f50) ^ 2) *
        (f1 * f2 * f25 * f50) ^ 2 =
      (f2 * f25 + X * f1 * f50) ^ 2 *
        ((f2 * f25) ^ 2 - 3 * X * f1 * f2 * f25 * f50 + X ^ 2 * (f1 * f50) ^ 2) ^ 2 := by
  intro f1 f2 f25 f50
  set R5 : R⟦X⟧ := (rogersCF R).expand 5 (by decide); set R10 : R⟦X⟧ := (rogersCF R).expand 10 (by decide)
  set w1 : R⟦X⟧ := X * R5; set w2 : R⟦X⟧ := X ^ 2 * R10
  have h1 : f1 * R5 = f25 * (1 - w1 - w1 ^ 2) := by
    simpa [f1, f25, R5, w1, mul_pow, mul_assoc] using LN_p364_eq7a_corrected_cleared R
  have h2 : f2 * R10 = f50 * (1 - w2 - w2 ^ 2) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (LN_p364_eq7a_corrected_cleared R)
    have hR10 : ((rogersCF R).expand 5 (by decide)).expand 2 (by decide) = R10 :=
      expand_expand_eq R (by decide) (by decide) _
    simp only [map_sub, map_mul, map_pow, map_one, PowerSeries.expand_X, hR10,
      expand_eulerProdPow R (m := 25) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand R (k := 2) (by decide)] at h
    simpa [f2, f50, R10, w2, mul_pow, mul_assoc, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] using h
  have hrel : w2 - w1 ^ 2 - w1 * w2 ^ 2 * (w2 + w1 ^ 2) = 0 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (LN_p365_eq10a_cleared R)
    have hR10 : ((rogersCF R).expand 2 (by decide)).expand 5 (by decide) = R10 :=
      expand_expand_eq R (by decide) (by decide) _
    simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.expand_X, hR10] at h
    dsimp [w1, w2, R5, R10]; linear_combination X ^ 2 * h
  exact cancel_eq_X_cc1 (k := 6) (u := R5 ^ 6 * R10 ^ 6) (by simp [R5, R10]) rfl
    (ring_b2_n2_subst h1 h2 (ring_b2_n2 hrel))

end Level25And50

/-! ### Section 4: Level-20 Degree-4 Schläfli Modular Equations (`b4_n4`, `b1_n4`) -/

section Level20Degree4

private lemma ring_b1_n4_poly {A : Type*} [CommRing A] {K1 K2 : A}
    (hrel : K1 ^ 2 + 4 * K1 * K2 ^ 2 + 2 * K1 * K2 - K2 = 0) :
    let B2n := 1 + K1; let B2d := K1 * (1 - 4 * K2)
    let AoBn := (1 - 4 * K1) * (1 + K2) * (1 - 4 * K2); let AoBd := K2
    (B2n + B2d) * (B2n * AoBn ^ 2 + 125 * B2d * AoBd ^ 2) * B2n ^ 2 * B2d ^ 2 =
      AoBn * AoBd * ((B2n + B2d) *
        (B2n ^ 5 + B2d ^ 5 - 8 * B2n ^ 4 * B2d - 8 * B2n * B2d ^ 4 +
          4 * B2n ^ 3 * B2d ^ 2 + 4 * B2n ^ 2 * B2d ^ 3) + 4 * B2n ^ 3 * B2d ^ 3) := by
  intro B2n B2d AoBn AoBd; dsimp [B2n, B2d, AoBn, AoBd]
  linear_combination (K1 ^ 6 * (-16384 * K2 ^ 7 - 8192 * K2 ^ 6 + 18432 * K2 ^ 5 -
      6720 * K2 ^ 3 + 2976 * K2 ^ 2 - 512 * K2 + 32) +
    K1 ^ 5 * (4096 * K2 ^ 7 - 30720 * K2 ^ 6 + 23040 * K2 ^ 5 + 20288 * K2 ^ 4 -
      26016 * K2 ^ 3 + 9856 * K2 ^ 2 - 1600 * K2 + 96) +
    K1 ^ 4 * (8192 * K2 ^ 6 - 12032 * K2 ^ 5 + 32384 * K2 ^ 4 - 29056 * K2 ^ 3 +
      10388 * K2 ^ 2 - 1608 * K2 + 90) +
    K1 ^ 3 * (2304 * K2 ^ 5 + 5184 * K2 ^ 4 - 8912 * K2 ^ 3 + 3380 * K2 ^ 2 - 438 * K2 + 15) +
    K1 ^ 2 * (-256 * K2 ^ 5 - 512 * K2 ^ 4 - 480 * K2 ^ 3 - 88 * K2 ^ 2 + 121 * K2 - 15) +
    K1 * (-128 * K2 ^ 3 - 84 * K2 ^ 2 + 41 * K2 - 3) - 4 * K2 ^ 2 - 3 * K2 + 1) * hrel

private lemma level20_kappa_relations :
    let f1 : ℤ⟦X⟧ := eulerProd ℤ; let f2 : ℤ⟦X⟧ := eulerProdPow ℤ 2; let f4 : ℤ⟦X⟧ := eulerProdPow ℤ 4
    let f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5; let f10 : ℤ⟦X⟧ := eulerProdPow ℤ 10; let f20 : ℤ⟦X⟧ := eulerProdPow ℤ 20
    let κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
    let κ₂ : ℤ⟦X⟧ := κ₁.expand 2 (by decide)
    let K1 : ℤ⟦X⟧ := X * κ₁; let K2 : ℤ⟦X⟧ := X ^ 2 * κ₂
    K1 ^ 2 + 4 * K1 * K2 ^ 2 + 2 * K1 * K2 - K2 = 0 ∧
    κ₁ * κ₂ * (f4 * f5 ^ 5) = f1 * f20 ^ 5 ∧
    κ₁ * (1 - 4 * K2) * (f4 * f5) ^ 2 = (1 + K1) * (f1 * f20) ^ 2 ∧
    κ₂ * (f1 ^ 4 * f4 ^ 2) = (1 - 4 * K1) * (1 + K2) * (1 - 4 * K2) * (f5 ^ 4 * f20 ^ 2) ∧
    κ₁.constantCoeff = 1 ∧ κ₂.constantCoeff = 1 := by
  intro f1 f2 f4 f5 f10 f20 κ₁ κ₂ K1 K2
  have hb1 := level5_kappa_bundle_int
  have hr1 := level10_kappa_relations
  have hκ₁0 : κ₁.constantCoeff = 1 := hr1.2.2.2
  have hκ₂0 : κ₂.constantCoeff = 1 := by simp [κ₂, hκ₁0]
  have hκ₁_def : κ₁ * (f2 * f5 ^ 5) = f1 * f10 ^ 5 := hr1.1
  have hB2_1 : κ₁ * (1 - 4 * K1) * (f2 * f5) ^ 6 = (1 + K1) * (f1 * f10) ^ 6 := hr1.2.2.1
  have hf1_6 : κ₁ * f1 ^ 6 = (1 + K1) * (1 - 4 * K1) ^ 2 * f5 ^ 6 := hb1.2.2.1
  have hf2_6_a : κ₁ ^ 2 * f2 ^ 6 = (1 + K1) ^ 2 * (1 - 4 * K1) * f10 ^ 6 := hb1.2.2.2
  have hκ₂_def : κ₂ * (f4 * f10 ^ 5) = f2 * f20 ^ 5 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) hκ₁_def
    simpa only [map_mul, map_pow, f1, f2, f4, f5, f10, f20, κ₂,
      expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 10) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hκ12_def : κ₁ * κ₂ * (f4 * f5 ^ 5) = f1 * f20 ^ 5 :=
    cancel_cc1_right (u := f2 * f10 ^ 5) (by simp [f2, f10]) <| by
      calc κ₁ * κ₂ * (f4 * f5 ^ 5) * (f2 * f10 ^ 5) = (κ₁ * (f2 * f5 ^ 5)) * (κ₂ * (f4 * f10 ^ 5)) := by ring
        _ = f1 * f20 ^ 5 * (f2 * f10 ^ 5) := by rw [hκ₁_def, hκ₂_def]; ring
  have hf2_6_b : κ₂ * f2 ^ 6 = (1 + K2) * (1 - 4 * K2) ^ 2 * f10 ^ 6 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) hf1_6
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      f1, f2, f5, f10, κ₂, K1, K2, expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hf4_6 : κ₂ ^ 2 * f4 ^ 6 = (1 + K2) ^ 2 * (1 - 4 * K2) * f20 ^ 6 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) hf2_6_a
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      f2, f4, f10, f20, κ₂, K1, K2, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 10) (n := 2) (by decide) (by decide)] using h
  have hrelK : K1 ^ 2 + 4 * K1 * K2 ^ 2 + 2 * K1 * K2 - K2 = 0 := by
    have hcomp : (1 + K1) ^ 2 * (1 - 4 * K1) * K2 = (1 + K2) * (1 - 4 * K2) ^ 2 * K1 ^ 2 :=
      cancel_cc1_right (u := f10 ^ 6) (by simp [f10]) <| by
        calc (1 + K1) ^ 2 * (1 - 4 * K1) * K2 * f10 ^ 6
            = X ^ 2 * κ₂ * ((1 + K1) ^ 2 * (1 - 4 * K1) * f10 ^ 6) := by dsimp [K2]; ring
          _ = K1 ^ 2 * (κ₂ * f2 ^ 6) := by rw [← hf2_6_a]; dsimp [K1]; ring
          _ = (1 + K2) * (1 - 4 * K2) ^ 2 * K1 ^ 2 * f10 ^ 6 := by rw [hf2_6_b]; ring
    exact cancel_cc1 (u := 4 * K1 * K2 + 1) (by simp [K1, K2]) (by linear_combination -hcomp)
  have hB2_2 : κ₂ * (1 - 4 * K2) * (f4 * f10) ^ 6 = (1 + K2) * (f2 * f20) ^ 6 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) hB2_1
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      f1, f2, f4, f5, f10, f20, κ₂, K1, K2,
      expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 10) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hB2 : κ₁ * (1 - 4 * K2) * (f4 * f5) ^ 2 = (1 + K1) * (f1 * f20) ^ 2 := by
    refine eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (3 : ℕ) ≠ 0)
      (by simp [hκ₁0, K2, f4, f5]) (by simp [K1, f1, f20])
      (cancel_cc1 (u := κ₂ * (1 - 4 * K1) * (f2 * f10) ^ 6) (by simp [hκ₂0, K1, f2, f10]) ?_)
    have hpoly : (1 + K1) * (1 + K2) * κ₁ ^ 2 * (1 - 4 * K2) ^ 2 = (1 + K1) ^ 3 * κ₂ * (1 - 4 * K1) :=
      mul_X_pow_cancel (k := 2) (by dsimp [K1, K2] at hrelK ⊢; linear_combination (1 + X * κ₁) * (4 * (X * κ₁) * (X ^ 2 * κ₂) + 1) * hrelK)
    calc κ₂ * (1 - 4 * K1) * (f2 * f10) ^ 6 * (κ₁ * (1 - 4 * K2) * (f4 * f5) ^ 2) ^ 3
        = (κ₁ * (1 - 4 * K1) * (f2 * f5) ^ 6) * (κ₂ * (1 - 4 * K2) * (f4 * f10) ^ 6) * (κ₁ ^ 2 * (1 - 4 * K2) ^ 2) := by ring
      _ = ((1 + K1) * (1 + K2) * κ₁ ^ 2 * (1 - 4 * K2) ^ 2) * (f1 * f20) ^ 6 * (f2 * f10) ^ 6 := by rw [hB2_1, hB2_2]; ring
      _ = κ₂ * (1 - 4 * K1) * (f2 * f10) ^ 6 * ((1 + K1) * (f1 * f20) ^ 2) ^ 3 := by rw [hpoly]; ring
  have hAoB : κ₂ * (f1 ^ 4 * f4 ^ 2) = (1 - 4 * K1) * (1 + K2) * (1 - 4 * K2) * (f5 ^ 4 * f20 ^ 2) := by
    refine eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (2 : ℕ) ≠ 0)
      (by simp [hκ₂0, f1, f4]) (by simp [K1, K2, f5, f20])
      (cancel_cc1 (u := κ₁ * (1 + K1) * (f4 * f5) ^ 2) (by simp [hκ₁0, K1, f4, f5]) ?_)
    calc κ₁ * (1 + K1) * (f4 * f5) ^ 2 * (κ₂ * (f1 ^ 4 * f4 ^ 2)) ^ 2
        = (κ₁ * f1 ^ 6) * (κ₂ ^ 2 * f4 ^ 6) * (1 + K1) * f1 ^ 2 * f5 ^ 2 := by ring
      _ = (1 + K1) * (1 - 4 * K2) * ((1 - 4 * K1) * (1 + K2) * (f5 ^ 4 * f20 ^ 2)) ^ 2 *
            ((1 + K1) * (f1 * f20) ^ 2) := by rw [hf1_6, hf4_6]; ring
      _ = κ₁ * (1 + K1) * (f4 * f5) ^ 2 *
            ((1 - 4 * K1) * (1 + K2) * (1 - 4 * K2) * (f5 ^ 4 * f20 ^ 2)) ^ 2 := by rw [← hB2]; ring
  exact ⟨hrelK, hκ12_def, hB2, hAoB, hκ₁0, hκ₂0⟩

private lemma ring_b4_n4_subst {A : Type*} [CommRing A]
    {x κ₁ κ₂ f1 f4 f5 f20 B2n B2d : A}
    (hκ12 : κ₁ * κ₂ * (f4 * f5 ^ 5) = f1 * f20 ^ 5)
    (hB2 : B2d * (f4 * f5) ^ 2 = x * B2n * (f1 * f20) ^ 2)
    (hpoly : B2d ^ 3 + 16 * (x * κ₁) ^ 2 * (x ^ 2 * κ₂) ^ 2 * B2n ^ 3 =
      (x * κ₁) * (x ^ 2 * κ₂) * (B2n ^ 3 + B2d ^ 3 - 5 * B2n ^ 2 * B2d - 5 * B2n * B2d ^ 2)) :
    (x * κ₁) * (x ^ 2 * κ₂) * B2d ^ 3 *
      (((f1 * f5) ^ 4 + 16 * x ^ 3 * (f4 * f20) ^ 4) * (f1 * f4 * f5 * f20)) =
    (x * κ₁) * (x ^ 2 * κ₂) * B2d ^ 3 *
      ((f4 * f5) ^ 6 + x ^ 3 * (f1 * f20) ^ 6 - 5 * x * (f4 * f5) ^ 4 * (f1 * f20) ^ 2 -
        5 * x ^ 2 * (f4 * f5) ^ 2 * (f1 * f20) ^ 4) := by
  set P := f4 * f5; set Q := f1 * f20; set K1 := x * κ₁; set K2 := x ^ 2 * κ₂
  calc _ = B2d ^ 3 * x ^ 3 * Q ^ 6 + 16 * K1 ^ 2 * K2 ^ 2 * (B2d * P ^ 2) ^ 3 := by
          dsimp [P, Q, K1, K2]
          linear_combination (B2d ^ 3 * x ^ 3 * f1 ^ 5 * f20 - 16 * (x * κ₁) * (x ^ 2 * κ₂) * x ^ 3 * f4 ^ 5 * f5 * B2d ^ 3) * hκ12
    _ = x ^ 3 * Q ^ 6 * (K1 * K2 * (B2n ^ 3 + B2d ^ 3 - 5 * B2n ^ 2 * B2d - 5 * B2n * B2d ^ 2)) := by
          rw [hB2, ← hpoly]; ring
    _ = K1 * K2 * ((x * B2n * Q ^ 2) ^ 3 + x ^ 3 * B2d ^ 3 * Q ^ 6 -
          5 * x * B2d * (x * B2n * Q ^ 2) ^ 2 * Q ^ 2 - 5 * x ^ 2 * B2d ^ 2 * (x * B2n * Q ^ 2) * Q ^ 4) := by ring
    _ = _ := by rw [← hB2]; ring

private lemma ring_b1_n4_subst {A : Type*} [CommRing A]
    {x P Q A4 B4 B2n B2d AoBn AoBd : A}
    (hB2 : B2d * P ^ 2 = x * B2n * Q ^ 2) (hAoB : AoBd * (A4 * Q) = x ^ 2 * AoBn * (B4 * P))
    (hpoly : (B2n + B2d) * (B2n * AoBn ^ 2 + 125 * B2d * AoBd ^ 2) * B2n ^ 2 * B2d ^ 2 =
      AoBn * AoBd * ((B2n + B2d) *
        (B2n ^ 5 + B2d ^ 5 - 8 * B2n ^ 4 * B2d - 8 * B2n * B2d ^ 4 +
          4 * B2n ^ 3 * B2d ^ 2 + 4 * B2n ^ 2 * B2d ^ 3) + 4 * B2n ^ 3 * B2d ^ 3)) :
    AoBd ^ 2 * B2d ^ 6 * Q ^ 2 * ((P ^ 2 + x * Q ^ 2) * (A4 ^ 2 + 125 * x ^ 5 * B4 ^ 2) * P ^ 5 * Q ^ 5) =
    AoBd ^ 2 * B2d ^ 6 * Q ^ 2 * (A4 * B4 * ((P ^ 2 + x * Q ^ 2) *
        (P ^ 10 + x ^ 5 * Q ^ 10 - 8 * x * P ^ 8 * Q ^ 2 - 8 * x ^ 4 * P ^ 2 * Q ^ 8 +
          4 * x ^ 2 * P ^ 6 * Q ^ 4 + 4 * x ^ 3 * P ^ 4 * Q ^ 6) + 4 * x ^ 3 * P ^ 6 * Q ^ 6)) := by
  have hB2s : B2d * (P ^ 2 + x * Q ^ 2) = x * (B2n + B2d) * Q ^ 2 := by linear_combination hB2
  have hA2 : AoBd ^ 2 * B2d * (A4 ^ 2 + 125 * x ^ 5 * B4 ^ 2) * Q ^ 2 =
      x ^ 5 * (B2n * AoBn ^ 2 + 125 * B2d * AoBd ^ 2) * B4 ^ 2 * Q ^ 2 := by
    calc _ = B2d * (AoBd * (A4 * Q)) ^ 2 + 125 * x ^ 5 * B2d * AoBd ^ 2 * B4 ^ 2 * Q ^ 2 := by ring
      _ = x ^ 4 * AoBn ^ 2 * B4 ^ 2 * (B2d * P ^ 2) + 125 * x ^ 5 * B2d * AoBd ^ 2 * B4 ^ 2 * Q ^ 2 := by rw [hAoB]; ring
      _ = _ := by rw [hB2]; ring
  calc _ = (B2d * (P ^ 2 + x * Q ^ 2)) * (AoBd ^ 2 * B2d * (A4 ^ 2 + 125 * x ^ 5 * B4 ^ 2) * Q ^ 2) *
            (B2d * P ^ 2) ^ 2 * B2d ^ 2 * P * Q ^ 5 := by ring
    _ = x ^ 8 * B4 ^ 2 * P * Q ^ 13 * ((B2n + B2d) * (B2n * AoBn ^ 2 + 125 * B2d * AoBd ^ 2) * B2n ^ 2 * B2d ^ 2) := by
          rw [hB2s, hA2, hB2]; ring
    _ = AoBd * (x ^ 2 * AoBn * (B4 * P)) * B4 * Q * ((x * (B2n + B2d) * Q ^ 2) *
          ((x * B2n * Q ^ 2) ^ 5 + x ^ 5 * B2d ^ 5 * Q ^ 10 - 8 * x * B2d * (x * B2n * Q ^ 2) ^ 4 * Q ^ 2 -
            8 * x ^ 4 * B2d ^ 4 * (x * B2n * Q ^ 2) * Q ^ 8 + 4 * x ^ 2 * B2d ^ 2 * (x * B2n * Q ^ 2) ^ 3 * Q ^ 4 +
            4 * x ^ 3 * B2d ^ 3 * (x * B2n * Q ^ 2) ^ 2 * Q ^ 6) +
          4 * x ^ 3 * B2d ^ 3 * (x * B2n * Q ^ 2) ^ 3 * Q ^ 6) := by rw [hpoly]; ring
    _ = _ := by rw [← hAoB, ← hB2s, ← hB2]; ring

/-- Catalog ID: LN_p055_mod_b4_n4
**Book p. 55, Block 4, `n = 4` Level-20 Eta-Quotient Modular Equation** (cleared form over any
commutative ring `R`):
with `u = f(-q)/(q^{1/8} f(-q⁴))`, `v = f(-q⁵)/(q^{5/8} f(-q²⁰))`, clearing denominators in
`(u v)² + (4/(u v))² = (v/u)³ + (u/v)³ - 5(v/u + u/v)` yields
`((f₁ f₅)⁴ + 16 q³ (f₄ f₂₀)⁴) (f₁ f₄ f₅ f₂₀) =
  (f₄ f₅)⁶ + q³ (f₁ f₂₀)⁶ - 5 q (f₄ f₅)⁴ (f₁ f₂₀)² - 5 q² (f₄ f₅)² (f₁ f₂₀)⁴`. -/
theorem LN_p055_mod_b4_n4 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f4 : R⟦X⟧ := eulerProdPow R 4
    let f5 : R⟦X⟧ := eulerProdPow R 5
    let f20 : R⟦X⟧ := eulerProdPow R 20
    ((f1 * f5) ^ 4 + 16 * X ^ 3 * (f4 * f20) ^ 4) * (f1 * f4 * f5 * f20) =
      (f4 * f5) ^ 6 + X ^ 3 * (f1 * f20) ^ 6 - 5 * X * (f4 * f5) ^ 4 * (f1 * f20) ^ 2 -
        5 * X ^ 2 * (f4 * f5) ^ 2 * (f1 * f20) ^ 4 := by
  dsimp only
  simp only [← map_eulerProd ℤ (Int.castRingHom R), ← map_eulerProdPow ℤ (Int.castRingHom R),
    ← PowerSeries.map_X (Int.castRingHom R), ← map_ofNat (PowerSeries.map (Int.castRingHom R)),
    ← map_pow, ← map_mul, ← map_add, ← map_sub]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  have hr := level20_kappa_relations
  set f1 := eulerProd ℤ; set f2 := eulerProdPow ℤ 2; set f4 := eulerProdPow ℤ 4
  set f5 := eulerProdPow ℤ 5; set f10 := eulerProdPow ℤ 10; set f20 := eulerProdPow ℤ 20
  set κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
  set κ₂ : ℤ⟦X⟧ := κ₁.expand 2 (by decide); set K1 : ℤ⟦X⟧ := X * κ₁; set K2 : ℤ⟦X⟧ := X ^ 2 * κ₂
  set B2n := 1 + K1; set B2d := K1 * (1 - 4 * K2)
  have hB2' : B2d * (f4 * f5) ^ 2 = X * B2n * (f1 * f20) ^ 2 := by
    have h := hr.2.2.1; dsimp [B2n, B2d, K1]; linear_combination X * h
  have hpoly : B2d ^ 3 + 16 * K1 ^ 2 * K2 ^ 2 * B2n ^ 3 =
      K1 * K2 * (B2n ^ 3 + B2d ^ 3 - 5 * B2n ^ 2 * B2d - 5 * B2n * B2d ^ 2) := by
    have h := hr.1; dsimp [B2n, B2d]; linear_combination K1 * (4 * K1 * K2 + 1) ^ 2 * h
  exact cancel_eq_X_cc1 (k := 6) (u := κ₁ * κ₂ * (κ₁ * (1 - 4 * K2)) ^ 3)
    (by simp [κ₁, κ₂, K2, f1, f2, f5, f10]) (by dsimp [B2d, K1]; ring)
    (ring_b4_n4_subst hr.2.1 hB2' hpoly)

/-- Catalog ID: LN_p055_mod_b1_n4
**Book p. 55, Block 1, `n = 4` Level-20 Eta-Quotient Modular Equation** (cleared form over any
commutative ring `R`):
with `u = f(-q)/(q^{1/6} f(-q⁵))`, `v = f(-q⁴)/(q^{2/3} f(-q²⁰))`, `P = f₄ f₅`, `Q = f₁ f₂₀`,
`A = (f₁ f₄)³`, `B = (f₅ f₂₀)³`, clearing denominators in
`(u v)³ + (5/(u v))³ = (v/u)⁵ + (u/v)⁵ - 8((v/u)³ + (u/v)³) + 4(v/u + u/v) + 4/(v/u + u/v)` yields
`(P² + q Q²)(A² + 125 q⁵ B²) P⁵ Q⁵ = A B ((P² + q Q²)(P¹⁰ + q⁵ Q¹⁰ - 8 q P⁸ Q² - 8 q⁴ P² Q⁸ +
  4 q² P⁶ Q⁴ + 4 q³ P⁴ Q⁶) + 4 q³ P⁶ Q⁶)`. -/
theorem LN_p055_mod_b1_n4 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f4 : R⟦X⟧ := eulerProdPow R 4
    let f5 : R⟦X⟧ := eulerProdPow R 5
    let f20 : R⟦X⟧ := eulerProdPow R 20
    let P := f4 * f5
    let Q := f1 * f20
    let A := (f1 * f4) ^ 3
    let B := (f5 * f20) ^ 3
    (P ^ 2 + X * Q ^ 2) * (A ^ 2 + 125 * X ^ 5 * B ^ 2) * P ^ 5 * Q ^ 5 =
      A * B * ((P ^ 2 + X * Q ^ 2) *
        (P ^ 10 + X ^ 5 * Q ^ 10 - 8 * X * P ^ 8 * Q ^ 2 - 8 * X ^ 4 * P ^ 2 * Q ^ 8 +
          4 * X ^ 2 * P ^ 6 * Q ^ 4 + 4 * X ^ 3 * P ^ 4 * Q ^ 6) + 4 * X ^ 3 * P ^ 6 * Q ^ 6) := by
  dsimp only
  simp only [← map_eulerProd ℤ (Int.castRingHom R), ← map_eulerProdPow ℤ (Int.castRingHom R),
    ← PowerSeries.map_X (Int.castRingHom R), ← map_ofNat (PowerSeries.map (Int.castRingHom R)),
    ← map_pow, ← map_mul, ← map_add, ← map_sub]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  have hr := level20_kappa_relations
  set f1 := eulerProd ℤ; set f2 := eulerProdPow ℤ 2; set f4 := eulerProdPow ℤ 4
  set f5 := eulerProdPow ℤ 5; set f10 := eulerProdPow ℤ 10; set f20 := eulerProdPow ℤ 20
  set P := f4 * f5; set Q := f1 * f20; set A4 := (f1 * f4) ^ 3; set B4 := (f5 * f20) ^ 3
  set κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
  set κ₂ : ℤ⟦X⟧ := κ₁.expand 2 (by decide); set K1 : ℤ⟦X⟧ := X * κ₁; set K2 : ℤ⟦X⟧ := X ^ 2 * κ₂
  set B2n := 1 + K1; set B2d := K1 * (1 - 4 * K2)
  set AoBn := (1 - 4 * K1) * (1 + K2) * (1 - 4 * K2); set AoBd := K2
  have hB2' : B2d * P ^ 2 = X * B2n * Q ^ 2 := by
    have h := hr.2.2.1; dsimp [B2n, B2d, K1, P, Q]; linear_combination X * h
  have hAoB' : AoBd * (A4 * Q) = X ^ 2 * AoBn * (B4 * P) := by
    have h := hr.2.2.2.1; dsimp [AoBn, AoBd, K2, A4, B4, P, Q]; linear_combination X ^ 2 * f4 * f20 * h
  exact cancel_eq_X_cc1 (k := 10) (u := κ₂ ^ 2 * (κ₁ * (1 - 4 * K2)) ^ 6 * Q ^ 2)
    (by simp [κ₁, κ₂, K2, Q, f1, f2, f5, f10, f20]) (by dsimp [AoBd, B2d, K1, K2]; ring)
    (ring_b1_n4_subst hB2' hAoB' (ring_b1_n4_poly hr.1))

end Level20Degree4

/-! ### Section 5: Level-15 Degree-3 Schläfli Modular Equations (`b4_n3`, `b1_n3`, `b5_n3`) -/

section Level15Degree3

private lemma ring_wt_Ysq {A : Type*} [CommRing A] {w t : A}
    (hrel : w ^ 2 * (1 + t) + 3 * t * w - t * (1 + t) = 0) :
    ((t + 1) * (w * (1 - t ^ 2) + t * (t + 4))) ^ 2 * t * (t ^ 2 - 11 * t * w ^ 3 - w ^ 6) =
      (t * (t ^ 2 - 7 * t + 1)) ^ 2 * w ^ 2 * (w ^ 2 - 11 * w * t ^ 2 - t ^ 4) := by
  linear_combination (-t ^ 7 - 9 * t ^ 6 - 24 * t ^ 5 - 16 * t ^ 4 +
    w ^ 6 * (-t ^ 6 - t ^ 5 + 2 * t ^ 4 + 2 * t ^ 3 - t ^ 2 - t) +
    w ^ 5 * (5 * t ^ 6 + 10 * t ^ 5 - 10 * t ^ 3 - 5 * t ^ 2) +
    w ^ 4 * (-t ^ 7 - 17 * t ^ 6 - 22 * t ^ 5 - 7 * t ^ 4 - 2 * t ^ 3 - t ^ 2) +
    w ^ 3 * (-3 * t ^ 7 + 47 * t ^ 6 + 40 * t ^ 5 + 15 * t ^ 4 - 13 * t ^ 3 - 11 * t ^ 2) +
    w ^ 2 * (-t ^ 8 + 14 * t ^ 7 - 62 * t ^ 6 + 88 * t ^ 5 - 172 * t ^ 4 - 41 * t ^ 3 - t ^ 2) +
    w * (2 * t ^ 7 + 7 * t ^ 6 - 18 * t ^ 5 - 58 * t ^ 4 - 8 * t ^ 3)) * hrel

private lemma ring_wt_Xsq {A : Type*} [CommRing A] {w t : A}
    (hrel : w ^ 2 * (1 + t) + 3 * t * w - t * (1 + t) = 0) :
    (t ^ 4 + 4 * t ^ 3 * w + 10 * t ^ 3 + 4 * t ^ 2 * w + 15 * t ^ 2 - 4 * t * w - 2 * t - 4 * w + 1) ^ 2 *
        w ^ 4 * t ^ 3 =
      (t * (t + 1) ^ 2) ^ 2 * (t ^ 2 - 11 * t * w ^ 3 - w ^ 6) * (w ^ 2 - 11 * w * t ^ 2 - t ^ 4) := by
  linear_combination (-t ^ 10 - 3 * t ^ 9 - 3 * t ^ 8 - t ^ 7 +
    w ^ 6 * (t ^ 5 + 3 * t ^ 4 + 3 * t ^ 3 + t ^ 2) +
    w ^ 5 * (-11 * t ^ 7 - 33 * t ^ 6 - 36 * t ^ 5 - 17 * t ^ 4 - 3 * t ^ 3) +
    w ^ 4 * (-t ^ 9 + 13 * t ^ 8 + 46 * t ^ 7 + 34 * t ^ 6 + 13 * t ^ 5 + 28 * t ^ 4 + 17 * t ^ 3) +
    w ^ 3 * (11 * t ^ 9 + 27 * t ^ 8 - 17 * t ^ 7 - 127 * t ^ 6 - 129 * t ^ 5 - 5 * t ^ 4 + 3 * t ^ 3) +
    w ^ 2 * (-t ^ 9 - 12 * t ^ 8 - 45 * t ^ 7 - 66 * t ^ 6 - 30 * t ^ 5 + 3 * t ^ 4 + t ^ 3) +
    w * (-3 * t ^ 9 - 17 * t ^ 8 - 36 * t ^ 7 - 33 * t ^ 6 - 11 * t ^ 5)) * hrel

private lemma ring_wt_b4_n3 {A : Type*} [CommRing A] {w t : A}
    (hrel : w ^ 2 * (1 + t) + 3 * t * w - t * (1 + t) = 0) :
    let Yn := (t + 1) * (w * (1 - t ^ 2) + t * (t + 4)); let Yd := t * (t ^ 2 - 7 * t + 1)
    let Zn := (t + 1) * (w * (1 - t ^ 2) - t * (4 * t + 1)); let Zd := t * (t ^ 2 + 3 * t + 1)
    (Zn ^ 2 + 5 * Zn * Zd + 9 * Zd ^ 2) * Yn * Yd = Zn * Zd * (Yn ^ 2 - Yd ^ 2) := by
  intro Yn Yd Zn Zd; dsimp [Yn, Yd, Zn, Zd]
  linear_combination 5 * t ^ 2 * (t - 1) ^ 2 * (t + 1) ^ 3 *
    (2 * t ^ 3 * w - t ^ 3 + 2 * t ^ 2 * w - 17 * t ^ 2 - 2 * t * w - 7 * t - 2 * w) * hrel

private lemma ring_wt_b1_n3 {A : Type*} [CommRing A] {w t : A}
    (hrel : w ^ 2 * (1 + t) + 3 * t * w - t * (1 + t) = 0) :
    let Yn := (t + 1) * (w * (1 - t ^ 2) + t * (t + 4)); let Yd := t * (t ^ 2 - 7 * t + 1)
    let Yin := w * (1 - t ^ 2) - t * (4 * t + 1); let Yid := (t + 1) * (t ^ 2 + 3 * t + 1)
    let Xn := t ^ 4 + 4 * t ^ 3 * w + 10 * t ^ 3 + 4 * t ^ 2 * w + 15 * t ^ 2 - 4 * t * w - 2 * t - 4 * w + 1
    let Xd := t * (t + 1) ^ 2
    (Xn ^ 2 + 125 * Xd ^ 2) * Yd ^ 2 * Yid ^ 2 =
      Xn * Xd * (Yn ^ 2 * Yid ^ 2 - Yin ^ 2 * Yd ^ 2 - 9 * Yn * Yd * Yid ^ 2 - 9 * Yin * Yid * Yd ^ 2) := by
  intro Yn Yd Yin Yid Xn Xd; dsimp [Yn, Yd, Yin, Yid, Xn, Xd]
  linear_combination (-t ^ 18 - 21 * t ^ 17 - 173 * t ^ 16 + 1235 * t ^ 15 + 12011 * t ^ 14 +
    35663 * t ^ 13 + 42370 * t ^ 12 - 8778 * t ^ 11 - 80578 * t ^ 10 - 81010 * t ^ 9 -
    11346 * t ^ 8 + 39610 * t ^ 7 + 35927 * t ^ 6 + 13343 * t ^ 5 + 1799 * t ^ 4 -
    41 * t ^ 3 - 9 * t ^ 2 - t +
    w * (-4 * t ^ 17 - 48 * t ^ 16 - 232 * t ^ 15 - 632 * t ^ 14 - 532 * t ^ 13 + 832 * t ^ 12 +
      1776 * t ^ 11 + 1000 * t ^ 10 - 1000 * t ^ 8 - 1776 * t ^ 7 - 832 * t ^ 6 + 532 * t ^ 5 +
      632 * t ^ 4 + 232 * t ^ 3 + 48 * t ^ 2 + 4 * t)) * hrel

private lemma level15_wt_relations :
    let f1 : ℤ⟦X⟧ := eulerProd ℤ; let f3 : ℤ⟦X⟧ := eulerProdPow ℤ 3
    let f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5; let f15 : ℤ⟦X⟧ := eulerProdPow ℤ 15
    let R1 : ℤ⟦X⟧ := rogersCF ℤ; let R3 : ℤ⟦X⟧ := R1.expand 3 (by decide)
    let w : ℤ⟦X⟧ := X * R1 ^ 2 * R3; let t : ℤ⟦X⟧ := X ^ 2 * R1 * R3 ^ 3
    let Yn := (t + 1) * (w * (1 - t ^ 2) + t * (t + 4)); let Yd := t * (t ^ 2 - 7 * t + 1)
    let Yin := w * (1 - t ^ 2) - t * (4 * t + 1); let Yid := (t + 1) * (t ^ 2 + 3 * t + 1)
    let Xn := t ^ 4 + 4 * t ^ 3 * w + 10 * t ^ 3 + 4 * t ^ 2 * w + 15 * t ^ 2 - 4 * t * w - 2 * t - 4 * w + 1
    let Xd := t * (t + 1) ^ 2; let Zn := (t + 1) * Yin; let Zd := t * (t ^ 2 + 3 * t + 1)
    w ^ 2 * (1 + t) + 3 * t * w - t * (1 + t) = 0 ∧
    Yd * (f3 * f5) ^ 3 = Yn * (X * (f1 * f15) ^ 3) ∧
    Yid * (X * (f1 * f15) ^ 3) = Yin * (f3 * f5) ^ 3 ∧
    Xd * (f1 * f3) ^ 3 = Xn * (X ^ 2 * (f5 * f15) ^ 3) ∧
    Zd * (f1 * f5) ^ 2 = Zn * (X * (f3 * f15) ^ 2) := by
  intro f1 f3 f5 f15 R1 R3 w t Yn Yd Yin Yid Xn Xd Zn Zd
  have hrel : w ^ 2 * (1 + t) + 3 * t * w - t * (1 + t) = 0 := by
    dsimp [w, t, R1, R3]; linear_combination -(X ^ 2 * rogersCF ℤ * ((rogersCF ℤ).expand 3 (by decide)) ^ 2) * LN_p365_eq11 ℤ
  set E1n := 1 - 11 * X * R1 ^ 5 - X ^ 2 * R1 ^ 10; set E3n := 1 - 11 * X ^ 3 * R3 ^ 5 - X ^ 6 * R3 ^ 10
  have h7b1 : E1n * f5 ^ 6 = R1 ^ 5 * f1 ^ 6 := LN_p364_eq7b_cleared ℤ
  have h7b3 : E3n * f15 ^ 6 = R3 ^ 5 * f3 ^ 6 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (LN_p364_eq7b_cleared ℤ)
    simpa only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X, E3n,
      expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide), show ((X : ℤ⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring] using h
  have hE1_wt : t ^ 2 * E1n = t ^ 2 - 11 * t * w ^ 3 - w ^ 6 := by dsimp [E1n, w, t]; ring
  have hE3_wt : w ^ 2 * E3n = w ^ 2 - 11 * w * t ^ 2 - t ^ 4 := by dsimp [E3n, w, t]; ring
  set P := (f3 * f5) ^ 3; set Q := (f1 * f15) ^ 3; set A3 := (f1 * f3) ^ 3
  set B3 := (f5 * f15) ^ 3; set M := (f1 * f5) ^ 2; set N := (f3 * f15) ^ 2
  have hY : Yd * P = Yn * (X * Q) := by
    set Yn1 : ℤ⟦X⟧ := (t + 1) * (R1 ^ 2 * R3 * (1 - t ^ 2) + X * R1 * R3 ^ 3 * (t + 4))
    set Yd2 : ℤ⟦X⟧ := R1 * R3 ^ 3 * (t ^ 2 - 7 * t + 1)
    have hYn_eq : Yn = X * Yn1 := by dsimp [Yn, Yn1, w, t]; ring
    have hYd_eq : Yd = X ^ 2 * Yd2 := by dsimp [Yd, Yd2, t]; ring
    have hY1 : Yd2 * P = Yn1 * Q := eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (2 : ℕ) ≠ 0)
      (by simp [Yd2, P, f3, f5, R1, R3, t]) (by simp [Yn1, Q, f1, f15, R1, R3, t]) <|
      cancel_eq_X_cc1 (k := 8) (u := R1 ^ 3 * R3 ^ 9 * E1n) (by simp [R1, R3, E1n]) rfl <| by
        have hYsq := ring_wt_Ysq hrel; rw [← hE1_wt, ← hE3_wt] at hYsq
        calc X ^ 8 * (R1 ^ 3 * R3 ^ 9 * E1n) * (Yd2 * P) ^ 2
            = X ^ 4 * R1 ^ 3 * R3 ^ 4 * (X ^ 2 * Yd2) ^ 2 * ((R3 ^ 5 * f3 ^ 6) * (E1n * f5 ^ 6)) := by dsimp [P]; ring
          _ = Yd ^ 2 * w ^ 2 * (w ^ 2 * E3n) * Q ^ 2 := by rw [← hYd_eq, ← h7b3, h7b1]; dsimp [w, Q]; ring
          _ = Yn ^ 2 * t * (t ^ 2 * E1n) * Q ^ 2 := by linear_combination -Q ^ 2 * hYsq
          _ = X ^ 8 * (R1 ^ 3 * R3 ^ 9 * E1n) * (Yn1 * Q) ^ 2 := by rw [hYn_eq]; dsimp [t]; ring
    rw [hYd_eq, hYn_eq]; linear_combination X ^ 2 * hY1
  have hYi : Yid * (X * Q) = Yin * P :=
    cancel_eq_X_cc1 (k := 2) (u := R1 * R3 ^ 3 * (t ^ 2 - 7 * t + 1)) (v := Yd) (by simp [R1, R3, t])
      (by dsimp [Yd, t]; ring) <| by
        have hYYi : Yn * Yin = Yd * Yid := by dsimp [Yn, Yin, Yd, Yid]; linear_combination (t - 1) ^ 2 * (t + 1) ^ 2 * hrel
        calc Yd * (Yid * (X * Q)) = (Yn * Yin) * (X * Q) := by rw [← mul_assoc, ← hYYi]
          _ = Yin * (Yd * P) := by rw [mul_right_comm, ← hY]; ring
          _ = Yd * (Yin * P) := by ring
  have hX : Xd * A3 = Xn * (X ^ 2 * B3) := by
    set Xd2 : ℤ⟦X⟧ := R1 * R3 ^ 3 * (t + 1) ^ 2
    have hXd_eq : Xd = X ^ 2 * Xd2 := by dsimp [Xd, Xd2, t]; ring
    have hX1 : Xd2 * A3 = Xn * B3 := eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (2 : ℕ) ≠ 0)
      (by simp [Xd2, A3, f1, f3, R1, R3, t]) (by simp [Xn, B3, f5, f15, w, t]) <|
      cancel_eq_X_cc1 (k := 10) (u := R1 ^ 11 * R3 ^ 13) (by simp [R1, R3]) rfl <| by
        have hXsq := ring_wt_Xsq hrel; rw [← hE1_wt, ← hE3_wt] at hXsq
        calc X ^ 10 * (R1 ^ 11 * R3 ^ 13) * (Xd2 * A3) ^ 2
            = X ^ 6 * R1 ^ 6 * R3 ^ 8 * (X ^ 2 * Xd2) ^ 2 * ((R1 ^ 5 * f1 ^ 6) * (R3 ^ 5 * f3 ^ 6)) := by dsimp [A3]; ring
          _ = Xd ^ 2 * (t ^ 2 * E1n) * (w ^ 2 * E3n) * B3 ^ 2 := by rw [← hXd_eq, ← h7b1, ← h7b3]; dsimp [w, t, B3]; ring
          _ = Xn ^ 2 * w ^ 4 * t ^ 3 * B3 ^ 2 := by linear_combination -B3 ^ 2 * hXsq
          _ = X ^ 10 * (R1 ^ 11 * R3 ^ 13) * (Xn * B3) ^ 2 := by dsimp [w, t]; ring
    rw [hXd_eq]; linear_combination X ^ 2 * hX1
  have hZ : Zd * M = Zn * (X * N) := cancel_cc1 (u := (t + 1) * P) (by simp [t, P, f3, f5]) <| by
    have hw : f5 ^ 5 * f3 * (R1 * R3 ^ 3) = f1 * f15 ^ 5 * (1 + t) ^ 2 := by
      simpa only [t, mul_assoc] using level15_eta_W ℤ
    calc (t + 1) * P * (Zd * M)
        = (t ^ 2 + 3 * t + 1) * (t + 1) * (X ^ 2 * f1 ^ 2 * f3 ^ 2 * (f5 ^ 5 * f3 * (R1 * R3 ^ 3))) := by
            dsimp [Zd, t, P, M]; ring
      _ = (t + 1) ^ 2 * X * N * (Yid * (X * Q)) := by rw [hw]; dsimp [Yid, Q, N]; ring
      _ = (t + 1) * P * (Zn * (X * N)) := by rw [hYi]; dsimp [Zn]; ring
  exact ⟨hrel, hY, hYi, hX, hZ⟩

private lemma ring_b4_n3_subst {A : Type*} [CommRing A] {x P Q M N Yn Yd Zn Zd : A}
    (hY : Yd * P = Yn * (x * Q)) (hZ : Zd * M = Zn * (x * N))
    (hpoly : (Zn ^ 2 + 5 * Zn * Zd + 9 * Zd ^ 2) * Yn * Yd = Zn * Zd * (Yn ^ 2 - Yd ^ 2)) :
    Yd ^ 2 * Zd ^ 2 * ((M ^ 2 + 5 * x * M * N + 9 * x ^ 2 * N ^ 2) * P * Q) =
      Yd ^ 2 * Zd ^ 2 * (M * N * (P ^ 2 - x ^ 2 * Q ^ 2)) := by
  calc _ = ((Zd * M) ^ 2 + 5 * x * (Zd * M) * Zd * N + 9 * x ^ 2 * Zd ^ 2 * N ^ 2) * (Yd * P) * Yd * Q := by ring
    _ = (Zn * (x * N)) * Zd * N * ((Yn * (x * Q)) ^ 2 - x ^ 2 * Yd ^ 2 * Q ^ 2) := by
          rw [hZ, hY]; linear_combination x ^ 3 * N ^ 2 * Q ^ 2 * hpoly
    _ = _ := by rw [← hZ, ← hY]; ring

private lemma ring_b1_n3_subst {A : Type*} [CommRing A] {x P Q A3 B3 Yn Yd Yin Yid Xn Xd : A}
    (hY : Yd * P = Yn * (x * Q)) (hYi : Yid * (x * Q) = Yin * P) (hX : Xd * A3 = Xn * (x ^ 2 * B3))
    (hpoly : (Xn ^ 2 + 125 * Xd ^ 2) * Yd ^ 2 * Yid ^ 2 =
      Xn * Xd * (Yn ^ 2 * Yid ^ 2 - Yin ^ 2 * Yd ^ 2 - 9 * Yn * Yd * Yid ^ 2 - 9 * Yin * Yid * Yd ^ 2)) :
    Xd ^ 2 * Yd ^ 2 * Yid ^ 2 * ((A3 ^ 2 + 125 * x ^ 4 * B3 ^ 2) * P ^ 2 * Q ^ 2) =
      Xd ^ 2 * Yd ^ 2 * Yid ^ 2 * (A3 * B3 * (P ^ 4 - x ^ 4 * Q ^ 4 - 9 * x * P ^ 3 * Q - 9 * x ^ 3 * P * Q ^ 3)) := by
  calc _ = ((Xd * A3) ^ 2 + 125 * x ^ 4 * Xd ^ 2 * B3 ^ 2) * Yd ^ 2 * Yid ^ 2 * P ^ 2 * Q ^ 2 := by ring
    _ = (Xn * (x ^ 2 * B3)) * Xd * B3 *
          ((Yn * (x * Q)) ^ 2 * Yid ^ 2 * P ^ 2 - (Yin * P) ^ 2 * Yd ^ 2 * x ^ 2 * Q ^ 2 -
            9 * x * (Yn * (x * Q)) * Yd * Yid ^ 2 * P ^ 2 * Q -
            9 * x ^ 2 * (Yin * P) * Yd ^ 2 * Yid * P * Q ^ 2) := by
          rw [hX]; linear_combination x ^ 4 * B3 ^ 2 * P ^ 2 * Q ^ 2 * hpoly
    _ = _ := by rw [← hX, ← hY, ← hYi]; ring

private lemma ring_b5_n3_sq {A : Type*} [CommRing A] {x P Q M N A3 B3 : A}
    (hb4 : (M ^ 2 + 5 * x * M * N + 9 * x ^ 2 * N ^ 2) * P * Q = M * N * (P ^ 2 - x ^ 2 * Q ^ 2))
    (hb1 : (A3 ^ 2 + 125 * x ^ 4 * B3 ^ 2) * P ^ 2 * Q ^ 2 =
      A3 * B3 * (P ^ 4 - x ^ 4 * Q ^ 4 - 9 * x * P ^ 3 * Q - 9 * x ^ 3 * P * Q ^ 3)) :
    (P * Q) ^ 4 * (((A3 ^ 2 - 125 * x ^ 4 * B3 ^ 2) * M ^ 2 * N ^ 2) ^ 2) =
      (P * Q) ^ 4 * ((A3 * B3 * (M ^ 4 - 81 * x ^ 4 * N ^ 4 + x * M ^ 3 * N - 9 * x ^ 3 * M * N ^ 3)) ^ 2) := by
  have h1 : (P * Q) ^ 4 * ((A3 ^ 2 - 125 * x ^ 4 * B3 ^ 2) * M ^ 2 * N ^ 2) ^ 2 =
      ((A3 ^ 2 + 125 * x ^ 4 * B3 ^ 2) * P ^ 2 * Q ^ 2) ^ 2 * (M * N) ^ 4 -
        500 * x ^ 4 * A3 ^ 2 * B3 ^ 2 * (P * Q) ^ 4 * (M * N) ^ 4 := by ring
  have h3 : (M * N) ^ 4 * (P ^ 4 - x ^ 4 * Q ^ 4 - 9 * x * P ^ 3 * Q - 9 * x ^ 3 * P * Q ^ 3) ^ 2 =
      ((M * N * (P ^ 2 - x ^ 2 * Q ^ 2)) ^ 2 + 4 * x ^ 2 * (M * N * P * Q) ^ 2) *
        (M * N * (P ^ 2 - x ^ 2 * Q ^ 2) - 9 * x * M * N * P * Q) ^ 2 := by ring
  rw [hb1] at h1; rw [← hb4] at h3
  linear_combination h1 + (A3 * B3) ^ 2 * h3

/-- Catalog ID: LN_p055_mod_b4_n3
**Book p. 55, Block 4, `n = 3` Level-15 Weber–Schläfli Modular Equation** (cleared form over any
commutative ring `R`):
with `u = f(-q)/(q^{1/12} f(-q³))`, `v = f(-q⁵)/(q^{5/12} f(-q¹⁵))`, `M = (f₁ f₅)²`,
`N = (f₃ f₁₅)²`, `P = (f₃ f₅)³`, `Q = (f₁ f₁₅)³`, clearing denominators in
`(u v)² + (3/(u v))² + 5 = (v/u)³ - (u/v)³` yields
`(M² + 5 q M N + 9 q² N²) P Q = M N (P² - q² Q²)`. -/
theorem LN_p055_mod_b4_n3 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f3 : R⟦X⟧ := eulerProdPow R 3
    let f5 : R⟦X⟧ := eulerProdPow R 5
    let f15 : R⟦X⟧ := eulerProdPow R 15
    let M := (f1 * f5) ^ 2
    let N := (f3 * f15) ^ 2
    let P := (f3 * f5) ^ 3
    let Q := (f1 * f15) ^ 3
    (M ^ 2 + 5 * X * M * N + 9 * X ^ 2 * N ^ 2) * P * Q = M * N * (P ^ 2 - X ^ 2 * Q ^ 2) := by
  dsimp only
  simp only [← map_eulerProd ℤ (Int.castRingHom R), ← map_eulerProdPow ℤ (Int.castRingHom R),
    ← PowerSeries.map_X (Int.castRingHom R), ← map_ofNat (PowerSeries.map (Int.castRingHom R)),
    ← map_pow, ← map_mul, ← map_add, ← map_sub]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  have hr := level15_wt_relations
  set R1 := rogersCF ℤ; set R3 := R1.expand 3 (by decide); set t := X ^ 2 * R1 * R3 ^ 3
  exact cancel_eq_X_cc1 (k := 8)
    (u := (R1 * R3 ^ 3 * (t ^ 2 - 7 * t + 1)) ^ 2 * (R1 * R3 ^ 3 * (t ^ 2 + 3 * t + 1)) ^ 2)
    (by simp [R1, R3, t]) (by dsimp [t]; ring) (ring_b4_n3_subst hr.2.1 hr.2.2.2.2 (ring_wt_b4_n3 hr.1))

/-- Catalog ID: LN_p055_mod_b1_n3
**Book p. 55, Block 1, `n = 3` Level-15 Eta-Quotient Modular Equation** (cleared form over any
commutative ring `R`):
with `u = f(-q)/(q^{1/6} f(-q⁵))`, `v = f(-q³)/(q^{1/2} f(-q¹⁵))`, `A = (f₁ f₃)³`,
`B = (f₅ f₁₅)³`, `P = (f₃ f₅)³`, `Q = (f₁ f₁₅)³`, clearing denominators in
`(u v)³ + (5/(u v))³ = -((u/v)⁶ - (v/u)⁶) - 9((u/v)³ + (v/u)³)` yields
`(A² + 125 q⁴ B²) P² Q² = A B (P⁴ - q⁴ Q⁴ - 9 q P³ Q - 9 q³ P Q³)`. -/
theorem LN_p055_mod_b1_n3 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f3 : R⟦X⟧ := eulerProdPow R 3
    let f5 : R⟦X⟧ := eulerProdPow R 5
    let f15 : R⟦X⟧ := eulerProdPow R 15
    let A := (f1 * f3) ^ 3
    let B := (f5 * f15) ^ 3
    let P := (f3 * f5) ^ 3
    let Q := (f1 * f15) ^ 3
    (A ^ 2 + 125 * X ^ 4 * B ^ 2) * P ^ 2 * Q ^ 2 =
      A * B * (P ^ 4 - X ^ 4 * Q ^ 4 - 9 * X * P ^ 3 * Q - 9 * X ^ 3 * P * Q ^ 3) := by
  dsimp only
  simp only [← map_eulerProd ℤ (Int.castRingHom R), ← map_eulerProdPow ℤ (Int.castRingHom R),
    ← PowerSeries.map_X (Int.castRingHom R), ← map_ofNat (PowerSeries.map (Int.castRingHom R)),
    ← map_pow, ← map_mul, ← map_add, ← map_sub]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  have hr := level15_wt_relations
  set R1 := rogersCF ℤ; set R3 := R1.expand 3 (by decide); set t := X ^ 2 * R1 * R3 ^ 3
  exact cancel_eq_X_cc1 (k := 8)
    (u := (R1 * R3 ^ 3 * (t + 1) ^ 2) ^ 2 * (R1 * R3 ^ 3 * (t ^ 2 - 7 * t + 1)) ^ 2 *
      ((t + 1) * (t ^ 2 + 3 * t + 1)) ^ 2)
    (by simp [R1, R3, t]) (by dsimp [t]; ring) (ring_b1_n3_subst hr.2.1 hr.2.2.1 hr.2.2.2.1 (ring_wt_b1_n3 hr.1))

/-- Catalog ID: LN_p055_mod_b5_n3
**Book p. 55, Block 5, `n = 3` Cross-Level 3–5 Eta-Quotient Modular Equation** (cleared form over
any commutative ring `R`):
with `u = f(-q³)/(q^{1/12} f(-q⁵))`, `v = f(-q)/(q^{7/12} f(-q¹⁵))`, `A = (f₁ f₃)³`,
`B = (f₅ f₁₅)³`, `M = (f₁ f₅)²`, `N = (f₃ f₁₅)²`, clearing denominators in
`(u v)³ - (5/(u v))³ = (v/u)⁴ - (3 u/v)⁴ + (v/u)² - (3 u/v)²` yields
`(A² - 125 q⁴ B²) M² N² = A B (M⁴ - 81 q⁴ N⁴ + q M³ N - 9 q³ M N³)`. -/
theorem LN_p055_mod_b5_n3 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f3 : R⟦X⟧ := eulerProdPow R 3
    let f5 : R⟦X⟧ := eulerProdPow R 5
    let f15 : R⟦X⟧ := eulerProdPow R 15
    let A := (f1 * f3) ^ 3
    let B := (f5 * f15) ^ 3
    let M := (f1 * f5) ^ 2
    let N := (f3 * f15) ^ 2
    (A ^ 2 - 125 * X ^ 4 * B ^ 2) * M ^ 2 * N ^ 2 =
      A * B * (M ^ 4 - 81 * X ^ 4 * N ^ 4 + X * M ^ 3 * N - 9 * X ^ 3 * M * N ^ 3) := by
  dsimp only
  simp only [← map_eulerProd ℤ (Int.castRingHom R), ← map_eulerProdPow ℤ (Int.castRingHom R),
    ← PowerSeries.map_X (Int.castRingHom R), ← map_ofNat (PowerSeries.map (Int.castRingHom R)),
    ← map_pow, ← map_mul, ← map_add, ← map_sub]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  refine eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (2 : ℕ) ≠ 0) (by simp) (by simp) ?_
  exact cancel_cc1 (u := ((eulerProdPow ℤ 3 * eulerProdPow ℤ 5) ^ 3 * (eulerProd ℤ * eulerProdPow ℤ 15) ^ 3) ^ 4)
    (by simp) (ring_b5_n3_sq (LN_p055_mod_b4_n3 ℤ) (LN_p055_mod_b1_n3 ℤ))

end Level15Degree3

end LostNotebook.Wave3.SchlafliCore
