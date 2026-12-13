/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.FortyIdentities.Basic
public import LostNotebook.FortyIdentities.ThetaDissection
public import LostNotebook.ContinuedFractions.RogersRamanujanCF

/-!
# Wave 3A: Book pp. 54 & 56 Level-5 Theta Dissections and Factorizations

Formal proofs of all 9 target catalog identities on Book pp. 54 and 56 of Ramanujan's Lost Notebook:

* **Book p. 54 linear & cubic 5-dissections (`LN_p054_mod_cub1`–`LN_p054_mod_cub4`)**:
  - `LN_p054_mod_cub1`: `f(-q⁷, -q⁸) + q f(-q², -q¹³) = (f(-q², -q³) / f(-q, -q⁴)) f(-q⁵)`.
  - `LN_p054_mod_cub3`: `f(-q⁴, -q¹¹) - q f(-q, -q¹⁴) = (f(-q, -q⁴) / f(-q², -q³)) f(-q⁵)`.
  - `level15_eta_W` & `level15_rogersG_cube_identity`:
    `(G(q) G(q³)³ + q² H(q) H(q³)³) f(-q) f(-q³) f(-q¹⁵) = f(-q⁵)³`,
    proved via the symmetric resolvent `u = -r₉ / (r₁ r₃)` of `LN_p365_eq11` + `LN_p236_id07` +
    `LN_p364_eq7b` + `eq_one_of_eq_expand`.
  - `LN_p054_mod_cub2`: `f³(-q⁷, -q⁸) + q³ f³(-q², -q¹³) = (f(-q⁶, -q⁹) / f(-q³, -q¹²)) f³(-q⁵)`.
  - `LN_p054_mod_cub4`: `f³(-q⁴, -q¹¹) - q³ f³(-q, -q¹⁴) = (f(-q³, -q¹²) / f(-q⁶, -q⁹)) f³(-q⁵)`.

* **Book p. 56 level-5 theta factorizations (`LN_p056_mod_01`–`LN_p056_mod_05`)**:
  - `LN_p056_mod_01`: `f⁶(-q) / (q f⁶(-q⁵)) = (φ⁴(-q) / φ⁴(-q⁵)) * (5 φ²(-q⁵) - φ²(-q)) / (φ²(-q⁵) - φ²(-q))`.
  - `LN_p056_mod_02`: `f⁶(-q²) / f⁶(-q¹⁰) = (ψ⁴(q) / ψ⁴(q⁵)) * (ψ²(q) - 5 q ψ²(q⁵)) / (ψ²(q) - q ψ²(q⁵))`.
  - `LN_p056_mod_03`: `f³(-q) / f³(-q⁵) = (ψ(q) / ψ(q⁵)) * (ψ²(q) - 5 q ψ²(q⁵)) / (ψ²(q) - q ψ²(q⁵))`.
  - `LN_p056_mod_04`: `φ(q) + φ(q⁵) = 2 f(q, q⁹) (q⁸; q²⁰)_∞ (q¹²; q²⁰)_∞ / ((q⁴; q²⁰)_∞ (q¹⁶; q²⁰)_∞)`.
  - `LN_p056_mod_05`: `φ(q) - φ(q⁵) = 2 q f(q³, q⁷) (q⁴; q²⁰)_∞ (q¹⁶; q²⁰)_∞ / ((q⁸; q²⁰)_∞ (q¹²; q²⁰)_∞)`.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook
open LostNotebook.Core.BilateralTheta

namespace LostNotebook.Wave3.Level5Dissections

/-! ### Shared Private Helpers -/

private lemma cancel_cc1 {R : Type*} [CommRing R] {u a b : R⟦X⟧}
    (hu : u.constantCoeff = 1) (h : u * a = u * b) : a = b :=
  (isUnit_of_constantCoeff_eq_one hu).mul_left_cancel h

private lemma cancel_cc1_right {R : Type*} [CommRing R] {u a b : R⟦X⟧}
    (hu : u.constantCoeff = 1) (h : a * u = b * u) : a = b :=
  (isUnit_of_constantCoeff_eq_one hu).mul_right_cancel h

private lemma ne_zero_of_cc {f : ℤ⟦X⟧} (h : f.constantCoeff ≠ 0) : f ≠ 0 :=
  fun h0 ↦ h (by simp [h0])

/-! ### Section 1: Book p. 54 Linear 5-Dissection Identities (`LN_p054_mod_cub1`, `LN_p054_mod_cub3`) -/

section LinearDissections

variable (R : Type*) [CommRing R]

/-- Catalog ID: LN_p054_mod_cub1
**Book p. 54 Linear 5-Dissection Theta Identity `A + B`** (cleared-denominator form over any
commutative ring `R`):
`f(-q, -q⁴) * (f(-q⁷, -q⁸) + q f(-q², -q¹³)) = f(-q², -q³) * f(-q⁵)`. -/
theorem LN_p054_mod_cub1_cleared :
    fTheta (-X : R⟦X⟧) (-(X ^ 4)) *
      (fTheta (-(X ^ 7)) (-(X ^ 8)) + X * fTheta (-(X ^ 2)) (-(X ^ 13))) =
    fTheta (-(X ^ 2)) (-(X ^ 3)) * eulerProdPow R 5 := by
  rw [fTheta_neg_one_four R, fTheta_neg_two_three R,
    show (8 : ℕ) = 15 - 7 by decide, jacobi_triple_product_neg_pow R (by decide) (by decide),
    show (13 : ℕ) = 15 - 2 by decide, jacobi_triple_product_neg_pow R (by decide) (by decide),
    ← rogersCF_eq_rogersH_div_rogersG R]
  linear_combination -eulerProd R * rogersG R * LN_p050_top02_cleared R

/-- Catalog ID: LN_p054_mod_cub1
Field-division form over any field `K`:
`f(-q⁷, -q⁸) + q f(-q², -q¹³) = (f(-q², -q³) / f(-q, -q⁴)) * f(-q⁵)`. -/
theorem LN_p054_mod_cub1 {K : Type*} [Field K] :
    fTheta (-(X ^ 7) : K⟦X⟧) (-(X ^ 8)) + X * fTheta (-(X ^ 2)) (-(X ^ 13)) =
      fTheta (-(X ^ 2)) (-(X ^ 3)) * (fTheta (-X) (-(X ^ 4)))⁻¹ * eulerProdPow K 5 := by
  rw [eq_mul_inv_of_mul_eq (isUnit_fTheta (by simp) (by simp))
    ((mul_comm _ _).trans (LN_p054_mod_cub1_cleared K))]; ring

/-- Catalog ID: LN_p054_mod_cub3
**Book p. 54 Dual Linear 5-Dissection Theta Identity `C - D`** (cleared-denominator form over any
commutative ring `R`):
`f(-q², -q³) * (f(-q⁴, -q¹¹) - q f(-q, -q¹⁴)) = f(-q, -q⁴) * f(-q⁵)`. -/
theorem LN_p054_mod_cub3_cleared :
    fTheta (-(X ^ 2) : R⟦X⟧) (-(X ^ 3)) *
      (fTheta (-(X ^ 4)) (-(X ^ 11)) - X * fTheta (-X) (-(X ^ 14))) =
    fTheta (-X) (-(X ^ 4)) * eulerProdPow R 5 := by
  have h1 : fTheta (-X : R⟦X⟧) (-(X ^ 14)) = jtpPowSeries R 15 1 := by
    simpa [pow_one] using jacobi_triple_product_neg_pow R (k := 15) (r := 1) (by decide) (by decide)
  rw [fTheta_neg_one_four R, fTheta_neg_two_three R, h1,
    show (11 : ℕ) = 15 - 4 by decide, jacobi_triple_product_neg_pow R (by decide) (by decide),
    ← rogersCF_eq_rogersH_div_rogersG R]
  linear_combination -eulerProd R * rogersG R * LN_p050_top01_cleared R

/-- Catalog ID: LN_p054_mod_cub3
Field-division form over any field `K`:
`f(-q⁴, -q¹¹) - q f(-q, -q¹⁴) = (f(-q, -q⁴) / f(-q², -q³)) * f(-q⁵)`. -/
theorem LN_p054_mod_cub3 {K : Type*} [Field K] :
    fTheta (-(X ^ 4) : K⟦X⟧) (-(X ^ 11)) - X * fTheta (-X) (-(X ^ 14)) =
      fTheta (-X) (-(X ^ 4)) * (fTheta (-(X ^ 2)) (-(X ^ 3)))⁻¹ * eulerProdPow K 5 := by
  rw [eq_mul_inv_of_mul_eq (isUnit_fTheta (by simp) (by simp))
    ((mul_comm _ _).trans (LN_p054_mod_cub3_cleared K))]; ring

end LinearDissections

/-! ### Section 2: Level-15 Master Identity & Book p. 54 Cubic Dissections (`LN_p054_mod_cub2`, `LN_p054_mod_cub4`) -/

section CubicDissections

private lemma ring_resolvent_c2 {A : Type*} [CommRing A] {r1 r3 r9 u : A}
    (heq1 : (r3 - r1 ^ 3) * (1 + r1 * r3 ^ 3) = 3 * r1 ^ 2 * r3 ^ 2)
    (heq2 : (r9 - r3 ^ 3) * (1 + r3 * r9 ^ 3) = 3 * r3 ^ 2 * r9 ^ 2)
    (hu : u * r1 * r3 = -r9) :
    r1 ^ 2 * r3 * (r1 ^ 2 * r3 * u - 1) *
      ((1 + u * r1 ^ 2 * r3) * r3 ^ 2 * (1 + u ^ 2) + r1 * u * (r3 ^ 5 * u + 1)) = 0 := by
  rw [show r9 = -(u * r1 * r3) by linear_combination hu] at heq2
  linear_combination -(u * r1 * r3) ^ 2 * heq1 + r1 ^ 2 * heq2

private lemma ring_resolvent_c1 {A : Type*} [CommRing A] {r1 r3 r9 u : A}
    (heq1 : (r3 - r1 ^ 3) * (1 + r1 * r3 ^ 3) = 3 * r1 ^ 2 * r3 ^ 2)
    (heq2 : (r9 - r3 ^ 3) * (1 + r3 * r9 ^ 3) = 3 * r3 ^ 2 * r9 ^ 2)
    (hu : u * r1 * r3 = -r9) :
    r1 * r3 * (r1 ^ 2 * r3 * u - 1) *
      (r1 ^ 4 * r3 ^ 4 * u ^ 2 + r1 ^ 3 * r3 * u ^ 2 + r1 ^ 2 * r3 ^ 3 * u ^ 3 +
        3 * r1 ^ 2 * r3 ^ 3 * u ^ 2 + r1 ^ 2 * r3 ^ 3 * u + r1 * u + r3 ^ 2) = 0 := by
  rw [show r9 = -(u * r1 * r3) by linear_combination hu] at heq2
  linear_combination -(u * r1 * r3) ^ 3 * heq1 + r1 * heq2

private lemma ring_resolvent_relR5 {A : Type*} [CommRing A] {r1 r3 u : A}
    (hc2 : (1 + u * r1 ^ 2 * r3) * r3 ^ 2 * (1 + u ^ 2) + r1 * u * (r3 ^ 5 * u + 1) = 0)
    (hc1 : r1 ^ 4 * r3 ^ 4 * u ^ 2 + r1 ^ 3 * r3 * u ^ 2 + r1 ^ 2 * r3 ^ 3 * u ^ 3 +
      3 * r1 ^ 2 * r3 ^ 3 * u ^ 2 + r1 ^ 2 * r3 ^ 3 * u + r1 * u + r3 ^ 2 = 0) :
    r1 ^ 2 * r3 ^ 3 * u * (r3 ^ 5 * u + 1) *
      (u ^ 3 * (r3 ^ 5) ^ 2 - (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * r3 ^ 5 - u ^ 3) = 0 := by
  set R5 := r3 ^ 5; set K := r1 ^ 2 * r3 * u
  have h1 : r3 ^ 2 * ((R5 * u + 1) * (K ^ 2 + (u ^ 2 + 3 * u + 1) * K + 1) - (u ^ 2 + 1) * (K + 1) ^ 2) = 0 := by
    dsimp [R5, K]; linear_combination (r3 ^ 5 * u + 1) * hc1 - (r1 ^ 2 * r3 * u + 1) * hc2
  have h2 : R5 * (u ^ 2 + 1) ^ 2 * (K + 1) ^ 2 - u * K * (R5 * u + 1) ^ 2 = 0 := by
    dsimp [R5, K]
    linear_combination r3 * (r3 ^ 2 * (1 + u ^ 2) * (1 + u * r1 ^ 2 * r3) - r1 * u * (r3 ^ 5 * u + 1)) * hc2
  linear_combination R5 * (u ^ 2 + 1) ^ 2 * h1 - r3 ^ 2 * (R5 * u - u ^ 2) * h2

private def resolventS5 {A : Type*} [CommRing A] (u R5 : A) : A :=
  R5 * u ^ 9 + 3 * R5 * u ^ 8 + 3 * R5 * u ^ 6 - 10 * R5 * u ^ 5 +
  6 * R5 * u ^ 4 - R5 * u ^ 3 - u ^ 10 + 6 * u ^ 9 + 17 * u ^ 8 - 24 * u ^ 7 +
  44 * u ^ 6 - 66 * u ^ 5 + 45 * u ^ 4 - 39 * u ^ 3 + 28 * u ^ 2 - 9 * u + 1

private def resolventL {A : Type*} [CommRing A] (u R5 : A) : A :=
  R5 * u ^ 4 - 2 * R5 * u ^ 3 + 2 * R5 * u + R5 +
  u ^ 7 + u ^ 6 - 6 * u ^ 5 + 8 * u ^ 4 - 6 * u ^ 3 + 3 * u ^ 2 - u

private def resolventE12 {A : Type*} [CommRing A] (u R5 : A) : A :=
  -R5 * u ^ 15 + R5 * u ^ 14 + 9 * R5 * u ^ 13 - 23 * R5 * u ^ 12 +
  11 * R5 * u ^ 11 + 20 * R5 * u ^ 10 - 14 * R5 * u ^ 9 - 20 * R5 * u ^ 8 +
  11 * R5 * u ^ 7 + 23 * R5 * u ^ 6 + 9 * R5 * u ^ 5 - R5 * u ^ 4 - R5 * u ^ 3 +
  u ^ 12 - 4 * u ^ 11 + 4 * u ^ 10 + 14 * u ^ 9 + 11 * u ^ 8 + 34 * u ^ 7 +
  89 * u ^ 6 + 104 * u ^ 5 + 52 * u ^ 4 - 2 * u ^ 3 - 12 * u ^ 2 - 2 * u + 1

private lemma ring_resolvent_s5_mod {A : Type*} [CommRing A] {u R5 : A}
    (hrel : u ^ 3 * R5 ^ 2 - (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * R5 - u ^ 3 = 0) :
    u ^ 9 * (-(u * R5 + 1)) ^ 5 - 5 * u ^ 8 * (1 + u ^ 2) ^ 2 * R5 * (-(u * R5 + 1)) ^ 3 +
      5 * u ^ 7 * (1 + u ^ 2) ^ 4 * R5 ^ 2 * (-(u * R5 + 1)) =
    (1 + u ^ 2) ^ 4 * R5 ^ 3 * resolventS5 u R5 := by
  unfold resolventS5
  linear_combination (-R5 ^ 3 * u ^ 11 +
    R5 ^ 2 * (u ^ 12 - 9 * u ^ 11 + 9 * u ^ 10 - 33 * u ^ 9 + 41 * u ^ 8 - 54 * u ^ 7 +
      63 * u ^ 6 - 51 * u ^ 5 + 46 * u ^ 4 - 27 * u ^ 3 + 14 * u ^ 2 - 6 * u + 1) +
    R5 * (-4 * u ^ 9 + 3 * u ^ 8 - 5 * u ^ 7 + 6 * u ^ 6 - 5 * u ^ 5 + 3 * u ^ 4 - u ^ 3) +
    u ^ 6) * hrel

private lemma ring_resolvent_E12_mod {A : Type*} [CommRing A] {u R5 : A}
    (hrel : u ^ 3 * R5 ^ 2 - (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * R5 - u ^ 3 = 0) :
    u ^ 8 * (1 + u ^ 2) ^ 2 + u ^ 18 * (1 + u ^ 2) ^ 2 * R5 ^ 2 +
      123 * u ^ 13 * (1 + u ^ 2) ^ 2 * R5 + 11 * u ^ 4 * (1 + u ^ 2) * R5 * resolventS5 u R5 -
      11 * u ^ 9 * (1 + u ^ 2) * R5 ^ 2 * resolventS5 u R5 - R5 ^ 2 * (resolventS5 u R5) ^ 2 =
    u ^ 3 * (1 + u ^ 2) * R5 * (1 - u - u ^ 2) ^ 2 * resolventE12 u R5 := by
  unfold resolventS5 resolventE12
  linear_combination (R5 ^ 2 * (-u ^ 15 - 6 * u ^ 14 - 9 * u ^ 13 - 6 * u ^ 12 +
      2 * u ^ 11 + 48 * u ^ 10 - 43 * u ^ 9 + 66 * u ^ 8 - 136 * u ^ 7 + 126 * u ^ 6 -
      56 * u ^ 5 + 12 * u ^ 4 - u ^ 3) +
    R5 * (u ^ 18 - 2 * u ^ 17 - 4 * u ^ 16 + 22 * u ^ 15 - 84 * u ^ 14 + 65 * u ^ 13 -
      147 * u ^ 12 + 91 * u ^ 11 + 309 * u ^ 10 - 589 * u ^ 9 + 916 * u ^ 8 - 1167 * u ^ 7 +
      1034 * u ^ 6 - 813 * u ^ 5 + 586 * u ^ 4 - 300 * u ^ 3 + 92 * u ^ 2 - 15 * u + 1) -
    u ^ 9 - 2 * u ^ 7 - u ^ 5) * hrel

private lemma ring_resolvent_C_mod {A : Type*} [CommRing A] {u R5 : A}
    (hrel : u ^ 3 * R5 ^ 2 - (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * R5 - u ^ 3 = 0) :
    (resolventL u R5) ^ 2 * resolventE12 u R5 = u ^ 2 * (1 + u ^ 2) ^ 3 * (1 - u - u ^ 2) ^ 8 := by
  unfold resolventL resolventE12
  linear_combination (R5 * (-u ^ 20 + 5 * u ^ 19 + u ^ 18 - 59 * u ^ 17 + 149 * u ^ 16 -
      82 * u ^ 15 - 204 * u ^ 14 + 262 * u ^ 13 + 180 * u ^ 12 - 376 * u ^ 11 - 154 * u ^ 10 +
      376 * u ^ 9 + 180 * u ^ 8 - 262 * u ^ 7 - 204 * u ^ 6 + 82 * u ^ 5 + 149 * u ^ 4 +
      59 * u ^ 3 + u ^ 2 - 5 * u - 1) +
    (-u ^ 23 + 2 * u ^ 22 + 16 * u ^ 21 - 62 * u ^ 20 + 4 * u ^ 19 + 368 * u ^ 18 -
      807 * u ^ 17 + 558 * u ^ 16 + 342 * u ^ 15 - 580 * u ^ 14 - 176 * u ^ 13 + 454 * u ^ 12 +
      69 * u ^ 11 - 184 * u ^ 10 + 27 * u ^ 9 + 10 * u ^ 8 - 71 * u ^ 7 + 26 * u ^ 6 +
      46 * u ^ 5 - 16 * u ^ 4 - 19 * u ^ 3 + 2 * u)) * hrel

private lemma ring_resolvent_LHS_lin {A : Type*} [CommRing A] {r1 r3 r9 u : A}
    (heq2 : (r9 - r3 ^ 3) * (1 + r3 * r9 ^ 3) = 3 * r3 ^ 2 * r9 ^ 2)
    (hu : u * r1 * r3 = -r9)
    (hc2 : (1 + u * r1 ^ 2 * r3) * r3 ^ 2 * (1 + u ^ 2) + r1 * u * (r3 ^ 5 * u + 1) = 0)
    (hrel : u ^ 3 * (r3 ^ 5) ^ 2 -
      (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * r3 ^ 5 - u ^ 3 = 0) :
    (r3 ^ 5) ^ 2 * r3 ^ 4 * r9 ^ 4 * (1 + u ^ 2) ^ 5 * 9 *
      (u * (1 + u ^ 2) * ((1 + r1 * r3 ^ 3) ^ 2 * r3 * r9 ^ 3 * ((1 + r1 * r9) ^ 2) ^ 2) +
        resolventL u (r3 ^ 5) * ((1 + r3 * r9 ^ 3) ^ 2 * r1 * r3 ^ 3 * (r1 * r9) ^ 2)) = 0 := by
  set R5 := r3 ^ 5; set c := 1 + u ^ 2; set L_lin := resolventL u R5
  set W1n := (1 + r1 * r3 ^ 3) ^ 2; set W3n := (1 + r3 * r9 ^ 3) ^ 2; set J07n := (1 + r1 * r9) ^ 2
  have hr9 : r9 = -(u * r1 * r3) := by linear_combination hu
  have hWprod : (1 + r1 * r3 ^ 3) * (r9 - r3 ^ 3) * c = -r1 * r3 * (R5 + u ^ 3) := by
    rw [hr9]; dsimp [R5, c]; linear_combination -r3 * hc2
  have hSn : (r1 * r9 - 1) * r3 ^ 2 * c = r1 * u * (u * R5 + 1) := by
    rw [hr9]; dsimp [R5, c]; linear_combination -hc2
  have hJ07 : J07n * R5 * c ^ 2 = r1 * r9 * (4 * R5 * c ^ 2 - u * (u * R5 + 1) ^ 2) := by
    dsimp [J07n, R5, c] at hSn ⊢
    linear_combination r3 * ((r1 * r9 - 1) * r3 ^ 2 * (1 + u ^ 2) + r1 * u * (u * r3 ^ 5 + 1)) * hSn +
      r1 * u * (u * r3 ^ 5 + 1) ^ 2 * hu
  have hs1 : (R5 + u ^ 3) * (4 * R5 * c ^ 2 - u * (u * R5 + 1) ^ 2) =
      3 * c ^ 2 * R5 * (R5 * (1 + u) + u ^ 2 * (u - 1)) := by
    dsimp [R5, c]; linear_combination (u - r3 ^ 5) * hrel
  have hs2 : (R5 * (1 + u) + u ^ 2 * (u - 1)) ^ 2 = R5 * c * L_lin := by
    dsimp [L_lin, R5, c]; unfold resolventL; linear_combination (-u ^ 3 + 2 * u ^ 2 - u) * hrel
  have h1 : (W1n * r3 * r9 ^ 3 * J07n ^ 2) * (9 * R5 ^ 2 * c ^ 6) * r3 ^ 4 * r9 ^ 4 =
      r1 ^ 4 * r3 ^ 3 * r9 ^ 5 * W3n * (9 * c ^ 4 * R5 ^ 2 * (R5 * c * L_lin)) := by
    calc _ = W1n * J07n ^ 2 * R5 ^ 2 * c ^ 6 * r3 * r9 ^ 3 * (3 * r3 ^ 2 * r9 ^ 2) ^ 2 := by ring
      _ = ((1 + r1 * r3 ^ 3) * (r9 - r3 ^ 3) * c) ^ 2 * (J07n * R5 * c ^ 2) ^ 2 * W3n * r3 * r9 ^ 3 := by
            rw [← heq2]; dsimp [W1n, W3n]; ring
      _ = r1 ^ 4 * r3 ^ 3 * r9 ^ 5 * W3n *
            ((R5 + u ^ 3) * (4 * R5 * c ^ 2 - u * (u * R5 + 1) ^ 2)) ^ 2 := by rw [hWprod, hJ07]; ring
      _ = _ := by rw [hs1]; linear_combination r1 ^ 4 * r3 ^ 3 * r9 ^ 5 * W3n * 9 * c ^ 4 * R5 ^ 2 * hs2
  calc _ = u * ((W1n * r3 * r9 ^ 3 * J07n ^ 2) * (9 * R5 ^ 2 * c ^ 6) * r3 ^ 4 * r9 ^ 4) +
          9 * R5 ^ 2 * c ^ 5 * r3 ^ 4 * r9 ^ 4 * L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) := by ring
    _ = 9 * R5 ^ 2 * c ^ 5 * r1 ^ 3 * r3 ^ 7 * r9 ^ 5 * L_lin * W3n * (u * r1 * r3 + r9) := by
          rw [h1]; dsimp [R5]; ring
    _ = 0 := by rw [hu]; ring

private lemma ring_resolvent_s5_eq {A : Type*} [CommRing A] {r1 r3 r9 u : A}
    (hu : u * r1 * r3 = -r9)
    (hc2 : (1 + u * r1 ^ 2 * r3) * r3 ^ 2 * (1 + u ^ 2) + r1 * u * (r3 ^ 5 * u + 1) = 0)
    (hrel : u ^ 3 * (r3 ^ 5) ^ 2 -
      (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * r3 ^ 5 - u ^ 3 = 0) :
    (r3 ^ 5) ^ 3 * (1 + u ^ 2) ^ 4 *
      ((r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * (1 + u ^ 2) - r9 ^ 5 * resolventS5 u (r3 ^ 5)) = 0 := by
  set R5 := r3 ^ 5; set c := 1 + u ^ 2; set T := -(u * R5 + 1)
  have hr9 : r9 = -(u * r1 * r3) := by linear_combination hu
  have hSn : (r1 * r9 - 1) * r3 ^ 2 * c = -(r1 * u * T) := by
    rw [hr9]; dsimp [R5, c, T]; linear_combination -hc2
  have hstep : (r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c ^ 5 * R5 ^ 3 =
      r9 ^ 5 * (u ^ 9 * T ^ 5 - 5 * u ^ 8 * c ^ 2 * R5 * T ^ 3 + 5 * u ^ 7 * c ^ 4 * R5 ^ 2 * T) := by
    calc _ = u ^ 9 * r3 ^ 5 * (((r1 * r9 - 1) * r3 ^ 2 * c) ^ 5 +
              5 * r1 * r9 * (r3 ^ 2 * c) ^ 2 * ((r1 * r9 - 1) * r3 ^ 2 * c) ^ 3 +
              5 * (r1 * r9) ^ 2 * (r3 ^ 2 * c) ^ 4 * ((r1 * r9 - 1) * r3 ^ 2 * c)) := by dsimp [R5]; ring
      _ = _ := by rw [hSn, hr9]; dsimp [R5]; ring
  linear_combination hstep + r9 ^ 5 * ring_resolvent_s5_mod hrel

private lemma ring_resolvent_E12_eq {A : Type*} [CommRing A] {r1 r3 r9 u : A}
    (hu : u * r1 * r3 = -r9)
    (hrel : u ^ 3 * (r3 ^ 5) ^ 2 -
      (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * r3 ^ 5 - u ^ 3 = 0)
    (hs5 : (r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * (1 + u ^ 2) = r9 ^ 5 * resolventS5 u (r3 ^ 5)) :
    u ^ 8 * r3 ^ 5 * (1 + u ^ 2) *
      (u ^ 10 * (1 + u ^ 2) * ((1 - 11 * r1 ^ 5 - r1 ^ 10) * (1 - 11 * r9 ^ 5 - r9 ^ 10)) -
        r1 ^ 5 * r9 ^ 5 * (1 - u - u ^ 2) ^ 2 * resolventE12 u (r3 ^ 5)) = 0 := by
  set R5 := r3 ^ 5; set c := 1 + u ^ 2; set s5 := resolventS5 u R5
  have hr9_5 : r9 ^ 5 = -(u ^ 5 * r1 ^ 5 * R5) := by
    rw [show r9 = -(u * r1 * r3) by linear_combination hu]; dsimp [R5]; ring
  have hE : R5 * ((1 - 11 * r1 ^ 5 - r1 ^ 10) * (1 - 11 * r9 ^ 5 - r9 ^ 10) * (u ^ 18 * c ^ 2)) =
      u ^ 5 * r1 ^ 5 * r9 ^ 5 * (u ^ 8 * c ^ 2 + u ^ 18 * c ^ 2 * R5 ^ 2 +
        123 * u ^ 13 * c ^ 2 * R5 + 11 * u ^ 4 * c * R5 * s5 -
        11 * u ^ 9 * c * R5 ^ 2 * s5 - R5 ^ 2 * s5 ^ 2) := by
    calc _ = R5 * (((r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c) ^ 2 + 123 * r1 ^ 5 * r9 ^ 5 * (u ^ 18 * c ^ 2) -
              r1 ^ 10 * (u ^ 18 * c ^ 2) - r9 ^ 10 * (u ^ 18 * c ^ 2) +
              11 * (r1 ^ 5 + r9 ^ 5) * (u ^ 9 * c) * ((r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c)) := by ring
      _ = R5 * ((r9 ^ 5 * s5) ^ 2 + 123 * r1 ^ 5 * r9 ^ 5 * (u ^ 18 * c ^ 2) -
            r1 ^ 10 * (u ^ 18 * c ^ 2) - (r9 ^ 5) ^ 2 * (u ^ 18 * c ^ 2) +
            11 * (r1 ^ 5 + r9 ^ 5) * (u ^ 9 * c) * (r9 ^ 5 * s5)) := by rw [hs5]; ring
      _ = _ := by
            linear_combination (R5 * r9 ^ 5 * s5 ^ 2 - R5 * r9 ^ 5 * u ^ 18 * c ^ 2 +
              11 * R5 * r9 ^ 5 * u ^ 9 * c * s5 - u ^ 13 * c ^ 2 * r1 ^ 5) * hr9_5
  linear_combination hE + u ^ 5 * r1 ^ 5 * r9 ^ 5 * ring_resolvent_E12_mod hrel

private lemma ring_resolvent_pow6 {A : Type*} [CommRing A]
    {u c R5 r1 r3 r9 W1n W3n J07n E1n E3n E9n L_lin E12_core φu : A}
    (hLHS_lin : u * c * (W1n * r3 * r9 ^ 3 * J07n ^ 2) =
      -L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2))
    (hE12_lin : u ^ 10 * c * (E1n * E9n) = r1 ^ 5 * r9 ^ 5 * φu ^ 2 * E12_core)
    (hE3 : E3n * u ^ 3 = -R5 * φu ^ 3)
    (hC : L_lin ^ 2 * E12_core = u ^ 2 * c ^ 3 * φu ^ 8) :
    u ^ 36 * c ^ 9 *
      ((W1n * r3 * r9 ^ 3 * J07n ^ 2) ^ 6 * (E1n * E9n) ^ 3 * R5 ^ 10 -
       (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) ^ 6 * E3n ^ 10 * (r1 ^ 5 * r9 ^ 5) ^ 3) = 0 := by
  calc _ = (u * c * (W1n * r3 * r9 ^ 3 * J07n ^ 2)) ^ 6 * (u ^ 10 * c * (E1n * E9n)) ^ 3 * R5 ^ 10 -
          u ^ 6 * c ^ 9 * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) ^ 6 * (E3n * u ^ 3) ^ 10 *
            (r1 ^ 5 * r9 ^ 5) ^ 3 := by ring
    _ = (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) ^ 6 * (r1 ^ 5 * r9 ^ 5) ^ 3 * R5 ^ 10 *
          (φu ^ 6 * (L_lin ^ 2 * E12_core) ^ 3 - u ^ 6 * c ^ 9 * φu ^ 30) := by
          rw [hLHS_lin, hE12_lin, hE3]; ring
    _ = 0 := by rw [hC]; ring

private lemma ring_resolvent_unexpand {A : Type*} [CommRing A]
    {X R1_5 R3_5 R9_5 W1n W3n J07n E1n E3n E9n : A}
    (hpow6_r : (W1n * (X ^ 3 * R3_5) * (X ^ 9 * R9_5) ^ 3 * J07n ^ 2) ^ 6 * (E1n * E9n) ^ 3 *
        (X ^ 15 * R3_5 ^ 5) ^ 10 =
      (W3n * (X * R1_5) * (X ^ 3 * R3_5) ^ 3 * (X * R1_5 * (X ^ 9 * R9_5)) ^ 2) ^ 6 * E3n ^ 10 *
        ((X * R1_5) ^ 5 * (X ^ 9 * R9_5) ^ 5) ^ 3) :
    X ^ 330 * ((W1n * (R3_5 * R9_5 ^ 3) * J07n ^ 2) ^ 6 * (E1n * E9n) ^ 3 * (R3_5 ^ 5) ^ 10) =
    X ^ 330 * ((W3n * (R1_5 * R3_5 ^ 3) * (R1_5 * R9_5) ^ 2) ^ 6 * E3n ^ 10 *
      (R1_5 ^ 5 * R9_5 ^ 5) ^ 3) := by
  linear_combination hpow6_r

private lemma ring_resolvent_F6 {A : Type*} [CommRing A]
    {F F3 f1 f3 f5 f9 f15 f45 R1 R3 R9 A1 A3 A9 Q1 Q3 QJ : A}
    (hFW : F * (f1 * f15 ^ 5 * Q1) = f5 ^ 5 * f3 * (R1 * R3 ^ 3))
    (hFW3 : F3 * (f3 * f45 ^ 5 * Q3) = f15 ^ 5 * f9 * (R3 * R9 ^ 3))
    (h7b1 : A1 * f5 ^ 6 = R1 ^ 5 * f1 ^ 6) (h7b3 : A3 * f15 ^ 6 = R3 ^ 5 * f3 ^ 6)
    (h7b9 : A9 * f45 ^ 6 = R9 ^ 5 * f9 ^ 6) (hid07 : f1 * f5 * f9 * f45 * QJ = R1 * R9 * f3 ^ 4)
    (hpow6 : (Q1 * (R3 * R9 ^ 3) * QJ ^ 2) ^ 6 * (A1 * A9) ^ 3 * (R3 ^ 5) ^ 10 =
      (Q3 * (R1 * R3 ^ 3) * (R1 * R9) ^ 2) ^ 6 * A3 ^ 10 * (R1 ^ 5 * R9 ^ 5) ^ 3) :
    (f1 * f15 ^ 5 * Q1) ^ 6 * (f3 * f45 ^ 5 * Q3) ^ 6 * (f5 ^ 18 * f45 ^ 18 * f15 ^ 60) *
        (A1 ^ 3 * A9 ^ 3 * A3 ^ 10) * QJ ^ 12 * (f1 * f5 * f9 * f45) ^ 12 * F ^ 6 =
    (f1 * f15 ^ 5 * Q1) ^ 6 * (f3 * f45 ^ 5 * Q3) ^ 6 * (f5 ^ 18 * f45 ^ 18 * f15 ^ 60) *
        (A1 ^ 3 * A9 ^ 3 * A3 ^ 10) * QJ ^ 12 * (f1 * f5 * f9 * f45) ^ 12 * F3 ^ 6 := by
  calc _ = (F * (f1 * f15 ^ 5 * Q1)) ^ 6 * (f3 * f45 ^ 5 * Q3) ^ 6 * (A1 * f5 ^ 6) ^ 3 *
          (A9 * f45 ^ 6) ^ 3 * (f1 * f5 * f9 * f45 * QJ) ^ 12 * A3 ^ 10 * f15 ^ 60 := by ring
    _ = f1 ^ 18 * f3 ^ 60 * f5 ^ 30 * f9 ^ 18 * f15 ^ 60 * f45 ^ 30 *
          ((Q3 * (R1 * R3 ^ 3) * (R1 * R9) ^ 2) ^ 6 * A3 ^ 10 * (R1 ^ 5 * R9 ^ 5) ^ 3) := by
          rw [hFW, h7b1, h7b9, hid07]; ring
    _ = (f1 * f15 ^ 5 * Q1) ^ 6 * (f15 ^ 5 * f9 * (R3 * R9 ^ 3)) ^ 6 * (R3 ^ 5 * f3 ^ 6) ^ 10 *
          (A1 * A9) ^ 3 * f5 ^ 18 * f45 ^ 18 * QJ ^ 12 * (f1 * f5 * f9 * f45) ^ 12 := by
          rw [← hpow6]; ring
    _ = _ := by rw [← hFW3, ← h7b3]; ring

/-- **Master Level-15 Eta-Quotient Identity** over any commutative ring `R`:
`f(-q⁵)⁵ * f(-q³) * R̃(q) R̃(q³)³ = f(-q) * f(-q¹⁵)⁵ * (1 + q² R̃(q) R̃(q³)³)²`. -/
theorem level15_eta_W (R : Type*) [CommRing R] :
    (eulerProdPow R 5) ^ 5 * eulerProdPow R 3 *
      (rogersCF R * ((rogersCF R).expand 3 (by decide)) ^ 3) =
    eulerProd R * (eulerProdPow R 15) ^ 5 *
      (1 + X ^ 2 * rogersCF R * ((rogersCF R).expand 3 (by decide)) ^ 3) ^ 2 := by
  simp only [← map_eulerProd ℤ (Int.castRingHom R), ← map_eulerProdPow ℤ (Int.castRingHom R),
    ← map_rogersCF ℤ (Int.castRingHom R), ← PowerSeries.map_X (Int.castRingHom R), ← map_expand,
    ← map_one (PowerSeries.map (Int.castRingHom R)), ← map_pow (PowerSeries.map (Int.castRingHom R)),
    ← map_mul (PowerSeries.map (Int.castRingHom R)), ← map_add (PowerSeries.map (Int.castRingHom R))]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  set R1 := rogersCF ℤ; set R3 := R1.expand 3 (by decide); set R9 := R1.expand 9 (by decide)
  set R1_5 := R1.expand 5 (by decide); set R3_5 := R3.expand 5 (by decide); set R9_5 := R9.expand 5 (by decide)
  set r1 : ℤ⟦X⟧ := X * R1_5; set r3 : ℤ⟦X⟧ := X ^ 3 * R3_5; set r9 : ℤ⟦X⟧ := X ^ 9 * R9_5
  set inv13 : ℤ⟦X⟧ := PowerSeries.invOfUnit (R1_5 * R3_5) 1
  have hinv13 : inv13 * (R1_5 * R3_5) = 1 := PowerSeries.invOfUnit_mul _ 1 (by simp [R1_5, R3_5, R1, R3])
  set u : ℤ⟦X⟧ := -(X ^ 5 * R9_5 * inv13)
  have hu_rel : u * r1 * r3 = -r9 := by
    dsimp [u, r1, r3, r9]; linear_combination -(X ^ 9 * R9_5) * hinv13
  have hX0 : (X : ℤ⟦X⟧) ≠ 0 := fun h ↦ by simpa using congrArg (PowerSeries.coeff 1) h
  have hr10 : r1 ≠ 0 := mul_ne_zero hX0 (ne_zero_of_cc (by simp [R1_5, R1]))
  have hr30 : r3 ≠ 0 := mul_ne_zero (pow_ne_zero _ hX0) (ne_zero_of_cc (by simp [R3_5, R3, R1]))
  have hr90 : r9 ≠ 0 := mul_ne_zero (pow_ne_zero _ hX0) (ne_zero_of_cc (by simp [R9_5, R9, R1]))
  have hu0 : u ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hX0)
    (ne_zero_of_cc (by simp [R9_5, R9, R1]))) (ne_zero_of_cc (by simp [inv13])))
  have heq1 : (r3 - r1 ^ 3) * (1 + r1 * r3 ^ 3) = 3 * r1 ^ 2 * r3 ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (LN_p365_eq11 ℤ)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X] at h
    dsimp [r1, r3, R1_5, R3_5, R3, R1]; linear_combination X ^ 3 * h
  have heq2 : (r9 - r3 ^ 3) * (1 + r3 * r9 ^ 3) = 3 * r3 ^ 2 * r9 ^ 2 := by
    have h3 := congrArg (PowerSeries.expand 3 (by decide)) (LN_p365_eq11 ℤ)
    have hR9' : ((rogersCF ℤ).expand 3 (by decide)).expand 3 (by decide) = R9 :=
      expand_expand_eq ℤ (by decide) (by decide) _
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X, hR9'] at h3
    have h15 := congrArg (PowerSeries.expand 5 (by decide)) h3
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X] at h15
    dsimp [r3, r9, R3_5, R9_5, R9, R3, R1]; linear_combination X ^ 9 * h15
  have h1r19 : r1 ^ 2 * r3 * u - 1 ≠ 0 := ne_zero_of_cc (by simp [r1, r3, u])
  have hc2 : (1 + u * r1 ^ 2 * r3) * r3 ^ 2 * (1 + u ^ 2) + r1 * u * (r3 ^ 5 * u + 1) = 0 := by
    simpa [hr10, hr30, h1r19] using ring_resolvent_c2 heq1 heq2 hu_rel
  have hc1 : r1 ^ 4 * r3 ^ 4 * u ^ 2 + r1 ^ 3 * r3 * u ^ 2 + r1 ^ 2 * r3 ^ 3 * u ^ 3 +
      3 * r1 ^ 2 * r3 ^ 3 * u ^ 2 + r1 ^ 2 * r3 ^ 3 * u + r1 * u + r3 ^ 2 = 0 := by
    simpa [hr10, hr30, h1r19] using ring_resolvent_c1 heq1 heq2 hu_rel
  set R5 := r3 ^ 5; set c := 1 + u ^ 2; set φu := 1 - u - u ^ 2
  set s5_lin := resolventS5 u R5; set L_lin := resolventL u R5; set E12_core := resolventE12 u R5
  set E1n := 1 - 11 * r1 ^ 5 - r1 ^ 10; set E3n := 1 - 11 * r3 ^ 5 - r3 ^ 10; set E9n := 1 - 11 * r9 ^ 5 - r9 ^ 10
  set W1n := (1 + r1 * r3 ^ 3) ^ 2; set W3n := (1 + r3 * r9 ^ 3) ^ 2; set J07n := (1 + r1 * r9) ^ 2
  have hc0 : c ≠ 0 := ne_zero_of_cc (by simp [c, u])
  have hRu : r3 ^ 5 * u + 1 ≠ 0 := ne_zero_of_cc (by simp [r3, u])
  have h90 : (9 : ℤ⟦X⟧) ≠ 0 := ne_zero_of_cc (by rw [map_ofNat]; decide)
  have hrel : u ^ 3 * R5 ^ 2 - (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * R5 - u ^ 3 = 0 := by
    simpa [R5, hr10, hr30, hu0, hRu] using ring_resolvent_relR5 hc2 hc1
  have hLHS_lin : u * c * (W1n * r3 * r9 ^ 3 * J07n ^ 2) =
      -L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) := by
    have h0 : u * c * (W1n * r3 * r9 ^ 3 * J07n ^ 2) +
        L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) = 0 := by
      have h := ring_resolvent_LHS_lin heq2 hu_rel hc2 hrel
      change R5 ^ 2 * r3 ^ 4 * r9 ^ 4 * c ^ 5 * 9 * _ = 0 at h
      simpa [R5, hr30, hr90, hc0, h90] using h
    linear_combination h0
  have hs5 : (r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c = r9 ^ 5 * s5_lin := sub_eq_zero.mp <| by
    simpa [R5, c, s5_lin, hr30, hc0] using ring_resolvent_s5_eq hu_rel hc2 hrel
  have hE12_lin : u ^ 10 * c * (E1n * E9n) = r1 ^ 5 * r9 ^ 5 * φu ^ 2 * E12_core := sub_eq_zero.mp <| by
    simpa [R5, c, E1n, E9n, φu, E12_core, hu0, hr30, hc0] using ring_resolvent_E12_eq hu_rel hrel hs5
  have hE3 : E3n * u ^ 3 = -R5 * φu ^ 3 := by dsimp [E3n, R5, φu]; linear_combination -hrel
  have hpow6_r : (W1n * r3 * r9 ^ 3 * J07n ^ 2) ^ 6 * (E1n * E9n) ^ 3 * R5 ^ 10 =
      (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) ^ 6 * E3n ^ 10 * (r1 ^ 5 * r9 ^ 5) ^ 3 := sub_eq_zero.mp <| by
    simpa [hu0, hc0] using ring_resolvent_pow6 hLHS_lin hE12_lin hE3 (ring_resolvent_C_mod hrel)
  set A1 := 1 - 11 * X * R1 ^ 5 - X ^ 2 * R1 ^ 10
  set A3 := 1 - 11 * X ^ 3 * R3 ^ 5 - X ^ 6 * R3 ^ 10
  set A9 := 1 - 11 * X ^ 9 * R9 ^ 5 - X ^ 18 * R9 ^ 10
  set Q1 := (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2; set Q3 := (1 + X ^ 6 * R3 * R9 ^ 3) ^ 2
  set QJ := (1 + X ^ 2 * R1 * R9) ^ 2
  have hpow6_q :
      (Q1 * (R3 * R9 ^ 3) * QJ ^ 2) ^ 6 * (A1 * A9) ^ 3 * (R3 ^ 5) ^ 10 =
      (Q3 * (R1 * R3 ^ 3) * (R1 * R9) ^ 2) ^ 6 * A3 ^ 10 * (R1 ^ 5 * R9 ^ 5) ^ 3 := by
    refine expand_injective (k := 5) (by decide) ?_
    have hexp : Q1.expand 5 (by decide) = W1n ∧ Q3.expand 5 (by decide) = W3n ∧
        QJ.expand 5 (by decide) = J07n ∧ A1.expand 5 (by decide) = E1n ∧
        A3.expand 5 (by decide) = E3n ∧ A9.expand 5 (by decide) = E9n := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [Q1, Q3, QJ, A1, A3, A9, W1n, W3n, J07n, E1n, E3n, E9n, r1, r3, r9, R1_5, R3_5, R9_5,
          map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X]; ring)
    simp only [map_mul, map_pow, hexp.1, hexp.2.1, hexp.2.2.1, hexp.2.2.2.1, hexp.2.2.2.2.1, hexp.2.2.2.2.2]
    refine mul_X_pow_cancel (k := 330) ?_
    rw [show R5 = X ^ 15 * R3_5 ^ 5 by dsimp [R5, r3]; ring] at hpow6_r
    exact ring_resolvent_unexpand hpow6_r
  set f1 := eulerProd ℤ; set f3 := eulerProdPow ℤ 3; set f5 := eulerProdPow ℤ 5
  set f9 := eulerProdPow ℤ 9; set f15 := eulerProdPow ℤ 15; set f45 := eulerProdPow ℤ 45
  have h7b1 : A1 * f5 ^ 6 = R1 ^ 5 * f1 ^ 6 := LN_p364_eq7b_cleared ℤ
  have h7b3 : A3 * f15 ^ 6 = R3 ^ 5 * f3 ^ 6 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (LN_p364_eq7b_cleared ℤ)
    simpa only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X, A3,
      expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide), show ((X : ℤ⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring] using h
  have h7b9 : A9 * f45 ^ 6 = R9 ^ 5 * f9 ^ 6 := by
    have h := congrArg (PowerSeries.expand 9 (by decide)) (LN_p364_eq7b_cleared ℤ)
    simpa only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X, A9,
      expand_eulerProdPow ℤ (m := 5) (n := 9) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 9) (by decide), show ((X : ℤ⟦X⟧) ^ 9) ^ 2 = X ^ 18 by ring] using h
  have hid07_sq : f1 * f5 * f9 * f45 * QJ = R1 * R9 * f3 ^ 4 := by
    have hRG1 : R1 * rogersG ℤ = rogersH ℤ := rogersCF_eq_rogersH_div_rogersG ℤ
    have hRG9 : R9 * (rogersG ℤ).expand 9 (by decide) = (rogersH ℤ).expand 9 (by decide) := by
      simpa only [map_mul] using congrArg (PowerSeries.expand 9 (by decide)) hRG1
    have hG1 : (rogersG ℤ) ^ 2 * R1 * f1 = f5 := by
      have h := rogersG_mul_rogersH_mul_eulerProd ℤ; rw [← hRG1] at h; linear_combination h
    have hG9 : ((rogersG ℤ).expand 9 (by decide)) ^ 2 * R9 * f9 = f45 := by
      have h := congrArg (PowerSeries.expand 9 (by decide)) hG1
      simpa only [map_mul, map_pow, f1, f5,
        expand_eulerProdPow ℤ (m := 5) (n := 9) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 9) (by decide)] using h
    have h07 : f1 * f9 * (rogersG ℤ * (rogersG ℤ).expand 9 (by decide) * (1 + X ^ 2 * R1 * R9)) = f3 ^ 2 := by
      have h := LN_p236_id07_cleared ℤ; rw [← hRG9, ← hRG1] at h; linear_combination h
    calc f1 * f5 * f9 * f45 * QJ
        = R1 * R9 * (f1 * f9 * (rogersG ℤ * (rogersG ℤ).expand 9 (by decide) *
            (1 + X ^ 2 * R1 * R9))) ^ 2 := by rw [← hG1, ← hG9]; dsimp [QJ]; ring
      _ = R1 * R9 * f3 ^ 4 := by rw [h07]; ring
  set W_num : ℤ⟦X⟧ := f5 ^ 5 * f3 * (R1 * R3 ^ 3); set W_den : ℤ⟦X⟧ := f1 * f15 ^ 5 * Q1
  have hW_den0 : W_den.constantCoeff = 1 := by simp [W_den, Q1, f1, f15]
  set F : ℤ⟦X⟧ := W_num * PowerSeries.invOfUnit W_den 1
  have hF0 : F.constantCoeff = 1 := by simp [F, W_num, f5, f3, R1, R3]
  have hFW : F * W_den = W_num := by
    dsimp [F]; rw [mul_assoc, PowerSeries.invOfUnit_mul W_den 1 hW_den0, mul_one]
  have hFW3 : F.expand 3 (by decide) * (f3 * f45 ^ 5 * Q3) = f15 ^ 5 * f9 * (R3 * R9 ^ 3) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hFW
    have hR9' : R3.expand 3 (by decide) = R9 := expand_expand_eq ℤ (by decide) (by decide) _
    simpa only [map_add, map_mul, map_pow, map_one, PowerSeries.expand_X, W_num, W_den, Q1, Q3,
      f1, f3, f5, f9, f15, f45, hR9',
      expand_eulerProdPow ℤ (m := 3) (n := 3) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 15) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide), show ((X : ℤ⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring] using h
  have hF6 : F ^ 6 = (F.expand 3 (by decide)) ^ 6 :=
    cancel_cc1 (by simp [Q1, Q3, QJ, A1, A3, A9, f1, f3, f5, f9, f15, f45])
      (ring_resolvent_F6 hFW hFW3 h7b1 h7b3 h7b9 hid07_sq hpow6_q)
  have hF1 : F = 1 := eq_one_of_eq_expand (by decide) hF0
    (eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (6 : ℕ) ≠ 0) hF0 (by simp [hF0]) hF6)
  rw [hF1, one_mul] at hFW; exact hFW.symm

/-- **Level-15 Rogers–Ramanujan Cubic-Product Identity** over any commutative ring `R`:
`(G(q) G(q³)³ + q² H(q) H(q³)³) * f(-q) f(-q³) f(-q¹⁵) = f(-q⁵)³`. -/
theorem level15_rogersG_cube_identity (R : Type*) [CommRing R] :
    (rogersG R * ((rogersG R).expand 3 (by decide)) ^ 3 +
      X ^ 2 * (rogersH R * ((rogersH R).expand 3 (by decide)) ^ 3)) *
      eulerProd R * eulerProdPow R 3 * eulerProdPow R 15 =
    (eulerProdPow R 5) ^ 3 := by
  simp only [← map_eulerProd ℤ (Int.castRingHom R), ← map_eulerProdPow ℤ (Int.castRingHom R),
    ← map_rogersG ℤ (Int.castRingHom R), ← map_rogersH ℤ (Int.castRingHom R),
    ← PowerSeries.map_X (Int.castRingHom R), ← map_expand,
    ← map_pow (PowerSeries.map (Int.castRingHom R)),
    ← map_mul (PowerSeries.map (Int.castRingHom R)), ← map_add (PowerSeries.map (Int.castRingHom R))]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  set G1 := rogersG ℤ; set H1 := rogersH ℤ
  set G3 := G1.expand 3 (by decide); set H3 := H1.expand 3 (by decide)
  set R1 := rogersCF ℤ; set R3 := R1.expand 3 (by decide)
  set f1 := eulerProd ℤ; set f3 := eulerProdPow ℤ 3; set f5 := eulerProdPow ℤ 5; set f15 := eulerProdPow ℤ 15
  have hRG1 : R1 * G1 = H1 := rogersCF_eq_rogersH_div_rogersG ℤ
  have hRG3 : R3 * G3 = H3 := by simpa only [map_mul] using congrArg (PowerSeries.expand 3 (by decide)) hRG1
  have hG1 : G1 ^ 2 * R1 * f1 = f5 := by
    have h : G1 * H1 * f1 = f5 := rogersG_mul_rogersH_mul_eulerProd ℤ
    rw [← hRG1] at h; linear_combination h
  have hG3 : G3 ^ 2 * R3 * f3 = f15 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hG1
    simpa only [map_mul, map_pow, f1, f5, expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] using h
  refine eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (2 : ℕ) ≠ 0)
    (by simp [G1, G3, f1, f3, f15]) (by simp [f5]) (cancel_cc1 (u := R1 * R3 ^ 3 * f3) (by simp [R1, R3, f3]) ?_)
  calc R1 * R3 ^ 3 * f3 * ((G1 * G3 ^ 3 + X ^ 2 * (H1 * H3 ^ 3)) * f1 * f3 * f15) ^ 2
      = (G1 ^ 2 * R1 * f1) * (G3 ^ 2 * R3 * f3) ^ 3 * f1 * f15 ^ 2 *
          (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 := by rw [← hRG1, ← hRG3]; ring
    _ = f5 * (f1 * f15 ^ 5 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2) := by rw [hG1, hG3]; ring
    _ = R1 * R3 ^ 3 * f3 * (f5 ^ 3) ^ 2 := by rw [← level15_eta_W ℤ]; ring

private lemma fTheta_multisect3_prod (R : Type*) [CommRing R] {a b : ℕ} (hab : a + b = 5) :
    fTheta (-(X ^ (a + 5)) : R⟦X⟧) (-(X ^ (b + 5))) * fTheta (-(X ^ a)) (-(X ^ (b + 10))) *
      fTheta (-(X ^ b)) (-(X ^ (a + 10))) * eulerProdPow R 5 =
    fTheta (-(X ^ a)) (-(X ^ b)) * (eulerProdPow R 15) ^ 3 := by
  have hm : ∀ c : ℕ, qPochhammerInf ((X : R⟦X⟧) ^ c) (X ^ 5) =
      qPochhammerInf (X ^ c) (X ^ 15) * qPochhammerInf (X ^ (c + 5)) (X ^ 15) *
        qPochhammerInf (X ^ (c + 10)) (X ^ 15) := fun c ↦ by
    have h := qPochhammerInf_multisection (a := (X : R⟦X⟧) ^ c) (q := X ^ 5) (by simp) (m := 3) (by decide)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one] at h
    simpa only [← pow_mul, ← pow_add] using h
  unfold fTheta
  have h15 : ∀ m n : ℕ, m + n = 15 → (-(X ^ m) : R⟦X⟧) * -(X ^ n) = X ^ 15 := fun m n h ↦ by
    rw [neg_mul_neg, ← pow_add, h]
  rw [h15 (a + 5) (b + 5) (by omega), h15 a (b + 10) (by omega), h15 b (a + 10) (by omega),
    show (-(X ^ a) : R⟦X⟧) * -(X ^ b) = X ^ 5 by rw [neg_mul_neg, ← pow_add, hab]]
  simp only [neg_neg]
  rw [show qPochhammerInf ((X : R⟦X⟧) ^ 15) (X ^ 15) = eulerProdPow R 15 from rfl,
    show qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) = eulerProdPow R 5 from rfl, hm a, hm b]
  ring

private lemma fTheta_neg_six_nine (R : Type*) [CommRing R] :
    fTheta (-(X ^ 6) : R⟦X⟧) (-(X ^ 9)) = eulerProdPow R 3 * (rogersG R).expand 3 (by decide) := by
  have h := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg_two_three R)
  rw [expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, map_pow, PowerSeries.expand_X,
    map_mul, ← eulerProdPow_eq_expand R (k := 3) (by decide), ← pow_mul, ← pow_mul] at h
  exact h

private lemma fTheta_neg_three_twelve (R : Type*) [CommRing R] :
    fTheta (-(X ^ 3) : R⟦X⟧) (-(X ^ 12)) = eulerProdPow R 3 * (rogersH R).expand 3 (by decide) := by
  have h := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg_one_four R)
  rw [expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, PowerSeries.expand_X,
    map_mul, ← eulerProdPow_eq_expand R (k := 3) (by decide), ← pow_mul] at h
  exact h

/-- Catalog ID: LN_p054_mod_cub2
**Book p. 54 Cubic 5-Dissection Theta Identity `A³ + B³`** (cleared-denominator form over any
commutative ring `R`):
`f(-q³, -q¹²) * (f³(-q⁷, -q⁸) + q³ f³(-q², -q¹³)) = f(-q⁶, -q⁹) * f³(-q⁵)`. -/
theorem LN_p054_mod_cub2_cleared (R : Type*) [CommRing R] :
    fTheta (-(X ^ 3) : R⟦X⟧) (-(X ^ 12)) *
      ((fTheta (-(X ^ 7)) (-(X ^ 8))) ^ 3 + X ^ 3 * (fTheta (-(X ^ 2)) (-(X ^ 13))) ^ 3) =
    fTheta (-(X ^ 6)) (-(X ^ 9)) * (eulerProdPow R 5) ^ 3 := by
  set A := fTheta (-(X ^ 7) : R⟦X⟧) (-(X ^ 8)); set B := X * fTheta (-(X ^ 2) : R⟦X⟧) (-(X ^ 13))
  set G1 := rogersG R; set H1 := rogersH R; set G3 := G1.expand 3 (by decide); set H3 := H1.expand 3 (by decide)
  set R1 := rogersCF R; set R3 := R1.expand 3 (by decide)
  set f1 := eulerProd R; set f3 := eulerProdPow R 3; set f5 := eulerProdPow R 5; set f15 := eulerProdPow R 15
  have hRG1 : R1 * G1 = H1 := rogersCF_eq_rogersH_div_rogersG R
  have hRG3 : R3 * G3 = H3 := by simpa only [map_mul] using congrArg (PowerSeries.expand 3 (by decide)) hRG1
  have hGH1 : G1 * H1 * f1 = f5 := rogersG_mul_rogersH_mul_eulerProd R
  have hGH3 : G3 * H3 * f3 = f15 := by
    simpa only [map_mul, f1, f5, expand_eulerProdPow R (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand R (k := 3) (by decide)] using congrArg (PowerSeries.expand 3 (by decide)) hGH1
  have hAB_sum : R1 * (A + B) = f5 := cancel_cc1 (u := f1 * G1) (by simp [f1, G1]) <| by
    have h := LN_p054_mod_cub1_cleared R
    rw [fTheta_neg_one_four, fTheta_neg_two_three, ← rogersCF_eq_rogersH_div_rogersG R] at h
    linear_combination h
  have hAB_prod : A * B * H1 = X * f15 ^ 2 * G3 := cancel_cc1_right (u := f3 * H3 * f5) (by simp [f3, H3, H1, f5]) <| by
    have hp := fTheta_multisect3_prod R (a := 2) (b := 3) rfl
    rw [fTheta_neg_three_twelve, fTheta_neg_two_three] at hp
    calc A * B * H1 * (f3 * H3 * f5) = X * H1 * (A * fTheta (-(X ^ 2)) (-(X ^ 13)) * (f3 * H3) * f5) := by dsimp [A, B]; ring
      _ = X * (G1 * H1 * f1) * f15 ^ 2 * f15 := by rw [hp]; ring
      _ = X * f15 ^ 2 * G3 * (f3 * H3 * f5) := by rw [hGH1, ← hGH3]; ring
  have hmaster : (1 + X ^ 2 * R1 * R3 ^ 3) * (A * B) = X * R3 * f5 ^ 2 :=
    cancel_cc1 (u := G1 * H1 * G3 ^ 3 * f1 * f3 * f15) (by simp [G1, H1, G3, f1, f3, f15]) <| by
      calc _ = ((G1 * G3 ^ 3 + X ^ 2 * ((R1 * G1) * (R3 * G3) ^ 3)) * f1 * f3 * f15) * (A * B * H1) := by ring
        _ = f5 ^ 3 * (X * f15 ^ 2 * G3) := by rw [hRG1, hRG3, hAB_prod, level15_rogersG_cube_identity R]
        _ = X * (G1 * H1 * f1) * (G3 * (R3 * G3) * f3) * f15 * G3 * f5 ^ 2 := by rw [hRG3, hGH1, hGH3]; ring
        _ = _ := by ring
  rw [fTheta_neg_three_twelve, fTheta_neg_six_nine]
  refine cancel_cc1 (u := R1 ^ 3 * (1 + X ^ 2 * R1 * R3 ^ 3)) (by simp [R1]) ?_
  calc R1 ^ 3 * (1 + X ^ 2 * R1 * R3 ^ 3) * (f3 * H3 * (A ^ 3 + X ^ 3 * (fTheta (-(X ^ 2) : R⟦X⟧) (-(X ^ 13))) ^ 3))
      = f3 * G3 * (1 + X ^ 2 * R1 * R3 ^ 3) * R3 * (R1 * (A + B)) ^ 3 -
          3 * f3 * G3 * R1 ^ 2 * R3 * (R1 * (A + B)) * ((1 + X ^ 2 * R1 * R3 ^ 3) * (A * B)) := by
            rw [← hRG3]; dsimp [B]; ring
    _ = f3 * G3 * f5 ^ 3 * (R3 * (1 + X ^ 2 * R1 * R3 ^ 3) - 3 * X * R1 ^ 2 * R3 ^ 2) := by
          rw [hAB_sum, hmaster]; ring
    _ = R1 ^ 3 * (1 + X ^ 2 * R1 * R3 ^ 3) * (f3 * G3 * f5 ^ 3) := by
          linear_combination f3 * G3 * f5 ^ 3 * LN_p365_eq11 R

/-- Catalog ID: LN_p054_mod_cub2
Field-division form over any field `K`:
`f³(-q⁷, -q⁸) + q³ f³(-q², -q¹³) = (f(-q⁶, -q⁹) / f(-q³, -q¹²)) * f³(-q⁵)`. -/
theorem LN_p054_mod_cub2 {K : Type*} [Field K] :
    (fTheta (-(X ^ 7) : K⟦X⟧) (-(X ^ 8))) ^ 3 + X ^ 3 * (fTheta (-(X ^ 2)) (-(X ^ 13))) ^ 3 =
      fTheta (-(X ^ 6)) (-(X ^ 9)) * (fTheta (-(X ^ 3)) (-(X ^ 12)))⁻¹ * (eulerProdPow K 5) ^ 3 := by
  rw [eq_mul_inv_of_mul_eq (isUnit_fTheta (by simp) (by simp))
    ((mul_comm _ _).trans (LN_p054_mod_cub2_cleared K))]; ring

/-- Catalog ID: LN_p054_mod_cub4
**Book p. 54 Dual Cubic 5-Dissection Theta Identity `C³ - D³`** (cleared-denominator form over any
commutative ring `R`):
`f(-q⁶, -q⁹) * (f³(-q⁴, -q¹¹) - q³ f³(-q, -q¹⁴)) = f(-q³, -q¹²) * f³(-q⁵)`. -/
theorem LN_p054_mod_cub4_cleared (R : Type*) [CommRing R] :
    fTheta (-(X ^ 6) : R⟦X⟧) (-(X ^ 9)) *
      ((fTheta (-(X ^ 4)) (-(X ^ 11))) ^ 3 - X ^ 3 * (fTheta (-X) (-(X ^ 14))) ^ 3) =
    fTheta (-(X ^ 3)) (-(X ^ 12)) * (eulerProdPow R 5) ^ 3 := by
  set C := fTheta (-(X ^ 4) : R⟦X⟧) (-(X ^ 11)); set D := X * fTheta (-X : R⟦X⟧) (-(X ^ 14))
  set G1 := rogersG R; set H1 := rogersH R; set G3 := G1.expand 3 (by decide); set H3 := H1.expand 3 (by decide)
  set R1 := rogersCF R; set R3 := R1.expand 3 (by decide)
  set f1 := eulerProd R; set f3 := eulerProdPow R 3; set f5 := eulerProdPow R 5; set f15 := eulerProdPow R 15
  have hRG1 : R1 * G1 = H1 := rogersCF_eq_rogersH_div_rogersG R
  have hRG3 : R3 * G3 = H3 := by simpa only [map_mul] using congrArg (PowerSeries.expand 3 (by decide)) hRG1
  have hGH1 : G1 * H1 * f1 = f5 := rogersG_mul_rogersH_mul_eulerProd R
  have hGH3 : G3 * H3 * f3 = f15 := by
    simpa only [map_mul, f1, f5, expand_eulerProdPow R (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand R (k := 3) (by decide)] using congrArg (PowerSeries.expand 3 (by decide)) hGH1
  have hCD_diff : C - D = R1 * f5 := cancel_cc1 (u := f1 * G1) (by simp [f1, G1]) <| by
    have h := LN_p054_mod_cub3_cleared R
    rw [fTheta_neg_one_four, fTheta_neg_two_three, ← rogersCF_eq_rogersH_div_rogersG R] at h
    linear_combination h
  have hCD_prod : C * D * G1 = X * f15 ^ 2 * H3 := cancel_cc1_right (u := f3 * G3 * f5) (by simp [f3, G3, G1, f5]) <| by
    have hp : C * fTheta (-X : R⟦X⟧) (-(X ^ 14)) * fTheta (-(X ^ 6)) (-(X ^ 9)) * f5 =
        fTheta (-X) (-(X ^ 4)) * f15 ^ 3 := by
      have h := fTheta_multisect3_prod R (a := 1) (b := 4) rfl
      simp only [pow_one] at h; linear_combination h
    rw [fTheta_neg_six_nine, fTheta_neg_one_four] at hp
    calc C * D * G1 * (f3 * G3 * f5) = X * G1 * (C * fTheta (-X) (-(X ^ 14)) * (f3 * G3) * f5) := by dsimp [C, D]; ring
      _ = X * (G1 * H1 * f1) * f15 ^ 2 * f15 := by rw [hp]; ring
      _ = X * f15 ^ 2 * H3 * (f3 * G3 * f5) := by rw [hGH1, ← hGH3]; ring
  have hmaster : (1 + X ^ 2 * R1 * R3 ^ 3) * (C * D) = X * R1 * R3 ^ 2 * f5 ^ 2 :=
    cancel_cc1 (u := G1 ^ 2 * G3 ^ 3 * f1 * f3 * f15) (by simp [G1, G3, f1, f3, f15]) <| by
      calc _ = ((G1 * G3 ^ 3 + X ^ 2 * ((R1 * G1) * (R3 * G3) ^ 3)) * f1 * f3 * f15) * (C * D * G1) := by ring
        _ = f5 ^ 3 * (X * f15 ^ 2 * H3) := by rw [hRG1, hRG3, hCD_prod, level15_rogersG_cube_identity R]
        _ = X * (G1 * (R1 * G1) * f1) * (G3 * (R3 * G3) * f3) * f15 * (R3 * G3) * f5 ^ 2 := by
              rw [hRG1, hRG3, hGH1, hGH3]; ring
        _ = _ := by ring
  rw [fTheta_neg_six_nine, fTheta_neg_three_twelve]
  refine cancel_cc1 (u := 1 + X ^ 2 * R1 * R3 ^ 3) (by simp) ?_
  calc (1 + X ^ 2 * R1 * R3 ^ 3) * (f3 * G3 * (C ^ 3 - X ^ 3 * (fTheta (-X : R⟦X⟧) (-(X ^ 14))) ^ 3))
      = f3 * G3 * (C - D) ^ 3 * (1 + X ^ 2 * R1 * R3 ^ 3) +
          3 * f3 * G3 * (C - D) * ((1 + X ^ 2 * R1 * R3 ^ 3) * (C * D)) := by dsimp [D]; ring
    _ = f3 * G3 * f5 ^ 3 * (R1 ^ 3 * (1 + X ^ 2 * R1 * R3 ^ 3) + 3 * X * R1 ^ 2 * R3 ^ 2) := by
          rw [hCD_diff, hmaster]; ring
    _ = (1 + X ^ 2 * R1 * R3 ^ 3) * (f3 * (R3 * G3) * f5 ^ 3) := by
          linear_combination -f3 * G3 * f5 ^ 3 * LN_p365_eq11 R
    _ = (1 + X ^ 2 * R1 * R3 ^ 3) * (f3 * H3 * f5 ^ 3) := by rw [hRG3]

/-- Catalog ID: LN_p054_mod_cub4
Field-division form over any field `K`:
`f³(-q⁴, -q¹¹) - q³ f³(-q, -q¹⁴) = (f(-q³, -q¹²) / f(-q⁶, -q⁹)) * f³(-q⁵)`. -/
theorem LN_p054_mod_cub4 {K : Type*} [Field K] :
    (fTheta (-(X ^ 4) : K⟦X⟧) (-(X ^ 11))) ^ 3 - X ^ 3 * (fTheta (-X) (-(X ^ 14))) ^ 3 =
      fTheta (-(X ^ 3)) (-(X ^ 12)) * (fTheta (-(X ^ 6)) (-(X ^ 9)))⁻¹ * (eulerProdPow K 5) ^ 3 := by
  rw [eq_mul_inv_of_mul_eq (isUnit_fTheta (by simp) (by simp))
    ((mul_comm _ _).trans (LN_p054_mod_cub4_cleared K))]; ring

end CubicDissections

/-! ### Section 3: Book p. 56 Rational Level-5 `φ`/`ψ`-Identities (`LN_p056_mod_01`–`LN_p056_mod_03`) -/

section Level5PhiPsi

private lemma psi_phi_pow6 {R : Type*} [CommRing R] {f g ψ φ : R⟦X⟧}
    (hf : f.constantCoeff = 1) (hg : g.constantCoeff = 1) (hψ : f * ψ = g ^ 2) (hφ : φ * g = f ^ 2) :
    ψ ^ 2 * φ ^ 4 = f ^ 6 ∧ ψ ^ 4 * φ ^ 2 = g ^ 6 :=
  ⟨cancel_cc1 (u := f ^ 2 * g ^ 4) (by simp [hf, hg]) <| by
      calc f ^ 2 * g ^ 4 * (ψ ^ 2 * φ ^ 4) = (f * ψ) ^ 2 * (φ * g) ^ 4 := by ring
        _ = f ^ 2 * g ^ 4 * f ^ 6 := by rw [hψ, hφ]; ring,
   cancel_cc1 (u := f ^ 4 * g ^ 2) (by simp [hf, hg]) <| by
      calc f ^ 4 * g ^ 2 * (ψ ^ 4 * φ ^ 2) = (f * ψ) ^ 4 * (φ * g) ^ 2 := by ring
        _ = f ^ 4 * g ^ 2 * g ^ 6 := by rw [hψ, hφ]; ring⟩

/-- Core `κ`-parametrization bundle extracted from `rr_param_k_master_int` in `ℤ⟦X⟧`
(publicly reused by `LostNotebook.Wave3.SchlafliCore`). -/
theorem level5_kappa_bundle_int :
    let f1 : ℤ⟦X⟧ := eulerProd ℤ
    let f2 : ℤ⟦X⟧ := eulerProdPow ℤ 2
    let f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5
    let f10 : ℤ⟦X⟧ := eulerProdPow ℤ 10
    let ψ1 : ℤ⟦X⟧ := ramanujanPsi ℤ
    let ψ5 : ℤ⟦X⟧ := (ramanujanPsi ℤ).expand 5 (by decide)
    let φm1 : ℤ⟦X⟧ := negSubst ℤ (ramanujanPhi ℤ)
    let φm5 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)
    let κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
    let κ : ℤ⟦X⟧ := X * κ₁
    κ₁ * ψ1 ^ 2 = (1 + κ) * ψ5 ^ 2 ∧
    φm1 ^ 2 = (1 - 4 * κ) * φm5 ^ 2 ∧
    κ₁ * f1 ^ 6 = (1 + κ) * (1 - 4 * κ) ^ 2 * f5 ^ 6 ∧
    κ₁ ^ 2 * f2 ^ 6 = (1 + κ) ^ 2 * (1 - 4 * κ) * f10 ^ 6 := by
  intro f1 f2 f5 f10 ψ1 ψ5 φm1 φm5 κ₁ κ
  have hm := rr_param_k_master_int
  set R1 := rogersCF ℤ; set R2 := (rogersCF ℤ).expand 2 (by decide); set k : ℤ⟦X⟧ := X * R1 * R2 ^ 2
  have hk_eq : k = κ * (1 - k ^ 2) := hm.1
  have hκ₁_k : κ₁ * (1 - k ^ 2) = R1 * R2 ^ 2 :=
    mul_X_cancel (by dsimp [κ, k] at hk_eq ⊢; linear_combination -hk_eq)
  have hκ_psi : κ₁ * ψ1 ^ 2 = (1 + κ) * ψ5 ^ 2 := cancel_cc1 (u := (1 - k ^ 2) ^ 2) (by simp [k]) <| by
    calc (1 - k ^ 2) ^ 2 * (κ₁ * ψ1 ^ 2) = (1 - k ^ 2) * (R1 * R2 ^ 2 * ψ1 ^ 2) := by rw [← hκ₁_k]; ring
      _ = (1 - k ^ 2) * ((1 + k - k ^ 2) * ψ5 ^ 2) := by rw [← hm.2.2.2.2.1]
      _ = (1 - k ^ 2) ^ 2 * ((1 + κ) * ψ5 ^ 2) := by linear_combination (1 - k ^ 2) * ψ5 ^ 2 * hk_eq
  have hκ_phi : φm1 ^ 2 = (1 - 4 * κ) * φm5 ^ 2 := cancel_cc1 (u := 1 - k ^ 2) (by simp [k]) <| by
    linear_combination hm.2.2.2.2.2 - 4 * φm5 ^ 2 * hk_eq
  have hpsi5_f : f5 * ψ5 = f10 ^ 2 := by
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
      using congrArg (PowerSeries.expand 5 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
  have hphi5_f : φm5 * f10 = f5 ^ 2 := by
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide), ← negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩]
      using congrArg (PowerSeries.expand 5 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
  have ⟨hf1_6, hf2_6⟩ := psi_phi_pow6 (by simp) (by simp)
    (ramanujanPsi_mul_eulerProd ℤ) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
  have ⟨hf5_6, hf10_6⟩ := psi_phi_pow6 (by simp [f5]) (by simp [f10]) hpsi5_f hphi5_f
  refine ⟨hκ_psi, hκ_phi, ?_, ?_⟩
  · rw [← hf1_6, ← hf5_6]
    calc κ₁ * (ψ1 ^ 2 * φm1 ^ 4) = (κ₁ * ψ1 ^ 2) * (φm1 ^ 2) ^ 2 := by ring
      _ = (1 + κ) * (1 - 4 * κ) ^ 2 * (ψ5 ^ 2 * φm5 ^ 4) := by rw [hκ_psi, hκ_phi]; ring
  · rw [← hf2_6, ← hf10_6]
    calc κ₁ ^ 2 * (ψ1 ^ 4 * φm1 ^ 2) = (κ₁ * ψ1 ^ 2) ^ 2 * φm1 ^ 2 := by ring
      _ = (1 + κ) ^ 2 * (1 - 4 * κ) * (ψ5 ^ 4 * φm5 ^ 2) := by rw [hκ_psi, hκ_phi]; ring

private lemma div_eq_mul_div_of_cleared {K : Type*} [Field K] {a b c d e f : K⟦X⟧}
    (hb : b.constantCoeff = 1) (hd : d.constantCoeff = 1) (hf : f.constantCoeff = 1)
    (h : a * d * f = b * c * e) :
    a * b⁻¹ = c * d⁻¹ * (e * f⁻¹) := by
  have hib : b * b⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hb])
  have hid : d * d⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hd])
  have hif : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hf])
  refine cancel_cc1_right (u := b * d * f) (by simp [hb, hd, hf]) ?_
  calc a * b⁻¹ * (b * d * f) = (b * b⁻¹) * (a * d * f) := by ring
    _ = b * c * e * (d * d⁻¹) * (f * f⁻¹) := by rw [hib, h, hid, hif]; ring
    _ = c * d⁻¹ * (e * f⁻¹) * (b * d * f) := by ring

variable (R : Type*) [CommRing R]

/-- Catalog ID: LN_p056_mod_01
**Book p. 56 Level-5 `η`-to-`φ` Rational Identity** (cleared-denominator form over any commutative
ring `R`):
`f⁶(-q) * φ⁴(-q⁵) * (φ²(-q⁵) - φ²(-q)) = q * f⁶(-q⁵) * φ⁴(-q) * (5 φ²(-q⁵) - φ²(-q))`. -/
theorem LN_p056_mod_01_cleared :
    (eulerProd R) ^ 6 * ((negSubst R (ramanujanPhi R)).expand 5 (by decide)) ^ 4 *
      (((negSubst R (ramanujanPhi R)).expand 5 (by decide)) ^ 2 -
        (negSubst R (ramanujanPhi R)) ^ 2) =
    X * (eulerProdPow R 5) ^ 6 * (negSubst R (ramanujanPhi R)) ^ 4 *
      (5 * ((negSubst R (ramanujanPhi R)).expand 5 (by decide)) ^ 2 -
        (negSubst R (ramanujanPhi R)) ^ 2) := by
  simp only [← map_eulerProd ℤ (Int.castRingHom R), ← map_eulerProdPow ℤ (Int.castRingHom R),
    ← map_ramanujanPhi ℤ (Int.castRingHom R), ← PowerSeries.map_X (Int.castRingHom R),
    ← map_negSubst, ← map_expand, ← map_ofNat (PowerSeries.map (Int.castRingHom R)),
    ← map_pow (PowerSeries.map (Int.castRingHom R)),
    ← map_mul (PowerSeries.map (Int.castRingHom R)), ← map_sub (PowerSeries.map (Int.castRingHom R))]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  have hb := level5_kappa_bundle_int
  set f1 := eulerProd ℤ; set f2 := eulerProdPow ℤ 2; set f5 := eulerProdPow ℤ 5; set f10 := eulerProdPow ℤ 10
  set φm1 := negSubst ℤ (ramanujanPhi ℤ); set φm5 := (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)
  set κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
  set κ : ℤ⟦X⟧ := X * κ₁
  calc f1 ^ 6 * φm5 ^ 4 * (φm5 ^ 2 - φm1 ^ 2)
      = 4 * X * (κ₁ * f1 ^ 6) * φm5 ^ 6 := by rw [hb.2.1]; ring
    _ = X * f5 ^ 6 * ((1 - 4 * κ) * φm5 ^ 2) ^ 2 * (5 * φm5 ^ 2 - (1 - 4 * κ) * φm5 ^ 2) := by
          rw [hb.2.2.1]; ring
    _ = X * f5 ^ 6 * φm1 ^ 4 * (5 * φm5 ^ 2 - φm1 ^ 2) := by rw [← hb.2.1]; ring

/-- Catalog ID: LN_p056_mod_02
**Book p. 56 Level-5 `f⁶(-q²) / f⁶(-q¹⁰)` `ψ`-Identity** (cleared-denominator form over any
commutative ring `R`):
`f⁶(-q²) * ψ⁴(q⁵) * (ψ²(q) - q ψ²(q⁵)) = f⁶(-q¹⁰) * ψ⁴(q) * (ψ²(q) - 5 q ψ²(q⁵))`. -/
theorem LN_p056_mod_02_cleared :
    (eulerProdPow R 2) ^ 6 * ((ramanujanPsi R).expand 5 (by decide)) ^ 4 *
      ((ramanujanPsi R) ^ 2 - X * ((ramanujanPsi R).expand 5 (by decide)) ^ 2) =
    (eulerProdPow R 10) ^ 6 * (ramanujanPsi R) ^ 4 *
      ((ramanujanPsi R) ^ 2 - 5 * X * ((ramanujanPsi R).expand 5 (by decide)) ^ 2) := by
  simp only [← map_eulerProdPow ℤ (Int.castRingHom R), ← map_ramanujanPsi ℤ (Int.castRingHom R),
    ← PowerSeries.map_X (Int.castRingHom R), ← map_expand,
    ← map_ofNat (PowerSeries.map (Int.castRingHom R)),
    ← map_pow (PowerSeries.map (Int.castRingHom R)),
    ← map_mul (PowerSeries.map (Int.castRingHom R)), ← map_sub (PowerSeries.map (Int.castRingHom R))]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  have hb := level5_kappa_bundle_int
  set f1 := eulerProd ℤ; set f2 := eulerProdPow ℤ 2; set f5 := eulerProdPow ℤ 5; set f10 := eulerProdPow ℤ 10
  set ψ1 := ramanujanPsi ℤ; set ψ5 := (ramanujanPsi ℤ).expand 5 (by decide)
  set κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
  set κ : ℤ⟦X⟧ := X * κ₁
  refine cancel_cc1 (u := κ₁ ^ 3) (by simp [κ₁, f1, f2, f5, f10]) ?_
  calc κ₁ ^ 3 * (f2 ^ 6 * ψ5 ^ 4 * (ψ1 ^ 2 - X * ψ5 ^ 2))
      = (κ₁ ^ 2 * f2 ^ 6) * ψ5 ^ 4 * (κ₁ * ψ1 ^ 2 - κ * ψ5 ^ 2) := by dsimp [κ]; ring
    _ = f10 ^ 6 * ((1 + κ) * ψ5 ^ 2) ^ 2 * ((1 + κ) * ψ5 ^ 2 - 5 * κ * ψ5 ^ 2) := by
          rw [hb.2.2.2, hb.1]; ring
    _ = κ₁ ^ 3 * (f10 ^ 6 * ψ1 ^ 4 * (ψ1 ^ 2 - 5 * X * ψ5 ^ 2)) := by rw [← hb.1]; dsimp [κ]; ring

/-- Catalog ID: LN_p056_mod_02
Field-division form over any field `K`:
`f⁶(-q²) / f⁶(-q¹⁰) = (ψ⁴(q) / ψ⁴(q⁵)) * (ψ²(q) - 5 q ψ²(q⁵)) / (ψ²(q) - q ψ²(q⁵))`. -/
theorem LN_p056_mod_02 {K : Type*} [Field K] :
    (eulerProdPow K 2) ^ 6 * ((eulerProdPow K 10) ^ 6)⁻¹ =
      (ramanujanPsi K) ^ 4 * (((ramanujanPsi K).expand 5 (by decide)) ^ 4)⁻¹ *
        (((ramanujanPsi K) ^ 2 - 5 * X * ((ramanujanPsi K).expand 5 (by decide)) ^ 2) *
          ((ramanujanPsi K) ^ 2 - X * ((ramanujanPsi K).expand 5 (by decide)) ^ 2)⁻¹) :=
  div_eq_mul_div_of_cleared (by simp) (by simp) (by simp) (LN_p056_mod_02_cleared K)

/-- Catalog ID: LN_p056_mod_03
**Book p. 56 Level-5 `f³(-q) / f³(-q⁵)` `ψ`-Identity** (cleared-denominator form over any
commutative ring `R`):
`f³(-q) * ψ(q⁵) * (ψ²(q) - q ψ²(q⁵)) = f³(-q⁵) * ψ(q) * (ψ²(q) - 5 q ψ²(q⁵))`. -/
theorem LN_p056_mod_03_cleared :
    (eulerProd R) ^ 3 * (ramanujanPsi R).expand 5 (by decide) *
      ((ramanujanPsi R) ^ 2 - X * ((ramanujanPsi R).expand 5 (by decide)) ^ 2) =
    (eulerProdPow R 5) ^ 3 * ramanujanPsi R *
      ((ramanujanPsi R) ^ 2 - 5 * X * ((ramanujanPsi R).expand 5 (by decide)) ^ 2) := by
  simp only [← map_eulerProd ℤ (Int.castRingHom R), ← map_eulerProdPow ℤ (Int.castRingHom R),
    ← map_ramanujanPsi ℤ (Int.castRingHom R), ← PowerSeries.map_X (Int.castRingHom R),
    ← map_expand, ← map_ofNat (PowerSeries.map (Int.castRingHom R)),
    ← map_pow (PowerSeries.map (Int.castRingHom R)),
    ← map_mul (PowerSeries.map (Int.castRingHom R)), ← map_sub (PowerSeries.map (Int.castRingHom R))]
  apply congrArg (PowerSeries.map (Int.castRingHom R))
  have hb := level5_kappa_bundle_int
  set f1 := eulerProd ℤ; set f2 := eulerProdPow ℤ 2; set f5 := eulerProdPow ℤ 5; set f10 := eulerProdPow ℤ 10
  set ψ1 := ramanujanPsi ℤ; set ψ5 := (ramanujanPsi ℤ).expand 5 (by decide)
  set κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
  set κ : ℤ⟦X⟧ := X * κ₁
  refine eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (2 : ℕ) ≠ 0)
    (by simp [f1, ψ1, ψ5]) (by simp [f5, ψ1])
    (cancel_cc1 (u := κ₁ ^ 3) (by simp [κ₁, f1, f2, f5, f10]) ?_)
  calc κ₁ ^ 3 * (f1 ^ 3 * ψ5 * (ψ1 ^ 2 - X * ψ5 ^ 2)) ^ 2
      = (κ₁ * f1 ^ 6) * ψ5 ^ 2 * (κ₁ * ψ1 ^ 2 - κ * ψ5 ^ 2) ^ 2 := by dsimp [κ]; ring
    _ = f5 ^ 6 * ((1 + κ) * ψ5 ^ 2) * ((1 + κ) * ψ5 ^ 2 - 5 * κ * ψ5 ^ 2) ^ 2 := by
          rw [hb.2.2.1, hb.1]; ring
    _ = κ₁ ^ 3 * (f5 ^ 3 * ψ1 * (ψ1 ^ 2 - 5 * X * ψ5 ^ 2)) ^ 2 := by rw [← hb.1]; dsimp [κ]; ring

/-- Catalog ID: LN_p056_mod_03
Field-division form over any field `K`:
`f³(-q) / f³(-q⁵) = (ψ(q) / ψ(q⁵)) * (ψ²(q) - 5 q ψ²(q⁵)) / (ψ²(q) - q ψ²(q⁵))`. -/
theorem LN_p056_mod_03 {K : Type*} [Field K] :
    (eulerProd K) ^ 3 * ((eulerProdPow K 5) ^ 3)⁻¹ =
      ramanujanPsi K * ((ramanujanPsi K).expand 5 (by decide))⁻¹ *
        (((ramanujanPsi K) ^ 2 - 5 * X * ((ramanujanPsi K).expand 5 (by decide)) ^ 2) *
          ((ramanujanPsi K) ^ 2 - X * ((ramanujanPsi K).expand 5 (by decide)) ^ 2)⁻¹) :=
  div_eq_mul_div_of_cleared (by simp) (by simp) (by simp) (LN_p056_mod_03_cleared K)

end Level5PhiPsi

/-! ### Section 4: Book p. 56 `φ(q) ± φ(q⁵)` Product Factorizations (`LN_p056_mod_04`, `LN_p056_mod_05`) -/

section PhiSumDiff

variable (R : Type*) [CommRing R]

private lemma rogersGDenom_expand4 :
    (rogersGDenom R).expand 4 (by decide) =
      qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf (X ^ 16) (X ^ 20) := by
  unfold rogersGDenom
  rw [map_mul, expand_qPochhammerInf (by decide) (by simp), expand_qPochhammerInf (by decide) (by simp),
    map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul]

private lemma rogersHDenom_expand4 :
    (rogersHDenom R).expand 4 (by decide) =
      qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf (X ^ 12) (X ^ 20) := by
  unfold rogersHDenom
  rw [map_mul, expand_qPochhammerInf (by decide) (by simp), expand_qPochhammerInf (by decide) (by simp),
    map_pow, map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul, ← pow_mul]

private lemma eulerProdPow_two_multisect5 :
    eulerProdPow R 2 =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf (X ^ 4) (X ^ 10) *
      qPochhammerInf (X ^ 6) (X ^ 10) * qPochhammerInf (X ^ 8) (X ^ 10) *
      qPochhammerInf (X ^ 10) (X ^ 10) := by
  have hf := qPochhammerInf_multisection (a := (X : R⟦X⟧) ^ 2) (q := X ^ 2) (by simp) (m := 5) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one, ← pow_mul, ← pow_add] at hf
  exact hf

private lemma qPoch_split_pow (a b : ℕ) (hb : b ≠ 0) :
    qPochhammerInf ((X : R⟦X⟧) ^ a) (X ^ b) =
      qPochhammerInf (X ^ a) (X ^ (2 * b)) * qPochhammerInf (X ^ (a + b)) (X ^ (2 * b)) := by
  have h := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧) ^ a) (q := X ^ b) (by simp [hb])
  simpa only [← pow_mul, ← pow_add, mul_comm b 2] using h

private lemma qPoch_neg_pow (a b : ℕ) (hb : b ≠ 0) :
    qPochhammerInf ((X : R⟦X⟧) ^ a) (X ^ b) * qPochhammerInf (-(X ^ a)) (X ^ b) =
      qPochhammerInf (X ^ (2 * a)) (X ^ (2 * b)) := by
  have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧) ^ a) (q := X ^ b) (by simp [hb])
  simpa only [← pow_mul, mul_comm _ 2] using h

private lemma eulerProdPow_two_mul_rogersG_mul_rogersH4 :
    eulerProdPow R 2 * rogersG R * (rogersH R).expand 4 (by decide) =
      fTheta (X : R⟦X⟧) (X ^ 9) := by
  have hH4 : (rogersH R).expand 4 (by decide) * (rogersHDenom R).expand 4 (by decide) = 1 := by
    simpa only [map_mul, map_one] using congrArg (PowerSeries.expand 4 (by decide)) (rogersH_mul_denom R)
  refine cancel_cc1_right (u := rogersGDenom R * (rogersHDenom R).expand 4 (by decide))
    (by simp [rogersGDenom, rogersHDenom]) ?_
  calc eulerProdPow R 2 * rogersG R * (rogersH R).expand 4 (by decide) *
          (rogersGDenom R * (rogersHDenom R).expand 4 (by decide))
      = eulerProdPow R 2 * (rogersG R * rogersGDenom R) *
          ((rogersH R).expand 4 (by decide) * (rogersHDenom R).expand 4 (by decide)) := by ring
    _ = eulerProdPow R 2 := by rw [rogersG_mul_denom, hH4, mul_one, mul_one]
    _ = fTheta (X : R⟦X⟧) (X ^ 9) * (rogersGDenom R * (rogersHDenom R).expand 4 (by decide)) := by
          rw [eulerProdPow_two_multisect5, qPoch_split_pow R 2 10 (by decide),
            qPoch_split_pow R 8 10 (by decide), ← qPoch_neg_pow R 1 10 (by decide),
            ← qPoch_neg_pow R 9 10 (by decide), rogersHDenom_expand4]
          unfold fTheta rogersGDenom
          have h1_5 := qPoch_split_pow R 1 5 (by decide); simp only [pow_one] at h1_5
          rw [show (X : R⟦X⟧) * X ^ 9 = X ^ 10 by ring, h1_5, qPoch_split_pow R 4 5 (by decide)]
          simp only [pow_one]; ring

private lemma eulerProdPow_two_mul_rogersH_mul_rogersG4 :
    eulerProdPow R 2 * rogersH R * (rogersG R).expand 4 (by decide) =
      fTheta ((X : R⟦X⟧) ^ 3) (X ^ 7) := by
  have hG4 : (rogersG R).expand 4 (by decide) * (rogersGDenom R).expand 4 (by decide) = 1 := by
    simpa only [map_mul, map_one] using congrArg (PowerSeries.expand 4 (by decide)) (rogersG_mul_denom R)
  refine cancel_cc1_right (u := rogersHDenom R * (rogersGDenom R).expand 4 (by decide))
    (by simp [rogersGDenom, rogersHDenom]) ?_
  calc eulerProdPow R 2 * rogersH R * (rogersG R).expand 4 (by decide) *
          (rogersHDenom R * (rogersGDenom R).expand 4 (by decide))
      = eulerProdPow R 2 * (rogersH R * rogersHDenom R) *
          ((rogersG R).expand 4 (by decide) * (rogersGDenom R).expand 4 (by decide)) := by ring
    _ = eulerProdPow R 2 := by rw [rogersH_mul_denom, hG4, mul_one, mul_one]
    _ = fTheta ((X : R⟦X⟧) ^ 3) (X ^ 7) * (rogersHDenom R * (rogersGDenom R).expand 4 (by decide)) := by
          rw [eulerProdPow_two_multisect5, qPoch_split_pow R 4 10 (by decide),
            qPoch_split_pow R 6 10 (by decide), ← qPoch_neg_pow R 7 10 (by decide),
            ← qPoch_neg_pow R 3 10 (by decide), rogersGDenom_expand4]
          unfold fTheta rogersHDenom
          rw [show (X : R⟦X⟧) ^ 3 * X ^ 7 = X ^ 10 by ring,
            qPoch_split_pow R 2 5 (by decide), qPoch_split_pow R 3 5 (by decide)]; ring

/-- Catalog ID: LN_p056_mod_04
**Book p. 56 Level-5 Factorization of `φ(q) + φ(q⁵)`** (cleared-denominator form over any
commutative ring `R`):
`(φ(q) + φ(q⁵)) * (q⁴; q²⁰)_∞ (q¹⁶; q²⁰)_∞ = 2 * f(q, q⁹) * (q⁸; q²⁰)_∞ (q¹²; q²⁰)_∞`. -/
theorem LN_p056_mod_04_cleared :
    (ramanujanPhi R + (ramanujanPhi R).expand 5 (by decide)) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf (X ^ 16) (X ^ 20)) =
    2 * fTheta (X : R⟦X⟧) (X ^ 9) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf (X ^ 12) (X ^ 20)) := by
  have hG4 : (rogersG R).expand 4 (by decide) * (rogersGDenom R).expand 4 (by decide) = 1 := by
    simpa only [map_mul, map_one] using congrArg (PowerSeries.expand 4 (by decide)) (rogersG_mul_denom R)
  have hH4 : (rogersH R).expand 4 (by decide) * (rogersHDenom R).expand 4 (by decide) = 1 := by
    simpa only [map_mul, map_one] using congrArg (PowerSeries.expand 4 (by decide)) (rogersH_mul_denom R)
  rw [← rogersGDenom_expand4 R, ← rogersHDenom_expand4 R, ← LN_p236_id04_cleared R,
    show ramanujanPhi R = eulerProdPow R 2 * (rogersG R * (rogersG R).expand 4 (by decide) +
      X * (rogersH R * (rogersH R).expand 4 (by decide))) by rw [LN_p236_id02 R, ramanujanPhi_eq_prod R],
    ← eulerProdPow_two_mul_rogersG_mul_rogersH4 R]
  linear_combination 2 * eulerProdPow R 2 * rogersG R * (hG4 - hH4)

/-- Catalog ID: LN_p056_mod_04
Field-division form over any field `K`:
`φ(q) + φ(q⁵) = 2 f(q, q⁹) * ((q⁸; q²⁰)_∞ (q¹²; q²⁰)_∞) / ((q⁴; q²⁰)_∞ (q¹⁶; q²⁰)_∞)`. -/
theorem LN_p056_mod_04 {K : Type*} [Field K] :
    ramanujanPhi K + (ramanujanPhi K).expand 5 (by decide) =
      2 * fTheta (X : K⟦X⟧) (X ^ 9) *
        (qPochhammerInf ((X : K⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf (X ^ 12) (X ^ 20)) *
        (qPochhammerInf ((X : K⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf (X ^ 16) (X ^ 20))⁻¹ :=
  eq_mul_inv_of_mul_eq ((isUnit_qPochhammerInf (by simp)).mul (isUnit_qPochhammerInf (by simp)))
    (LN_p056_mod_04_cleared K)

/-- Catalog ID: LN_p056_mod_05
**Book p. 56 Level-5 Factorization of `φ(q) - φ(q⁵)`** (cleared-denominator form over any
commutative ring `R`):
`(φ(q) - φ(q⁵)) * (q⁸; q²⁰)_∞ (q¹²; q²⁰)_∞ = 2 q * f(q³, q⁷) * (q⁴; q²⁰)_∞ (q¹⁶; q²⁰)_∞`. -/
theorem LN_p056_mod_05_cleared :
    (ramanujanPhi R - (ramanujanPhi R).expand 5 (by decide)) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf (X ^ 12) (X ^ 20)) =
    2 * X * fTheta ((X : R⟦X⟧) ^ 3) (X ^ 7) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf (X ^ 16) (X ^ 20)) := by
  have hG4 : (rogersG R).expand 4 (by decide) * (rogersGDenom R).expand 4 (by decide) = 1 := by
    simpa only [map_mul, map_one] using congrArg (PowerSeries.expand 4 (by decide)) (rogersG_mul_denom R)
  have hH4 : (rogersH R).expand 4 (by decide) * (rogersHDenom R).expand 4 (by decide) = 1 := by
    simpa only [map_mul, map_one] using congrArg (PowerSeries.expand 4 (by decide)) (rogersH_mul_denom R)
  rw [← rogersGDenom_expand4 R, ← rogersHDenom_expand4 R, ← LN_p236_id04_cleared R,
    show ramanujanPhi R = eulerProdPow R 2 * (rogersG R * (rogersG R).expand 4 (by decide) +
      X * (rogersH R * (rogersH R).expand 4 (by decide))) by rw [LN_p236_id02 R, ramanujanPhi_eq_prod R],
    ← eulerProdPow_two_mul_rogersH_mul_rogersG4 R]
  linear_combination 2 * X * eulerProdPow R 2 * rogersH R * (hH4 - hG4)

/-- Catalog ID: LN_p056_mod_05
Field-division form over any field `K`:
`φ(q) - φ(q⁵) = 2 q f(q³, q⁷) * ((q⁴; q²⁰)_∞ (q¹⁶; q²⁰)_∞) / ((q⁸; q²⁰)_∞ (q¹²; q²⁰)_∞)`. -/
theorem LN_p056_mod_05 {K : Type*} [Field K] :
    ramanujanPhi K - (ramanujanPhi K).expand 5 (by decide) =
      2 * X * fTheta ((X : K⟦X⟧) ^ 3) (X ^ 7) *
        (qPochhammerInf ((X : K⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf (X ^ 16) (X ^ 20)) *
        (qPochhammerInf ((X : K⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf (X ^ 12) (X ^ 20))⁻¹ :=
  eq_mul_inv_of_mul_eq ((isUnit_qPochhammerInf (by simp)).mul (isUnit_qPochhammerInf (by simp)))
    (LN_p056_mod_05_cleared K)

end PhiSumDiff

end LostNotebook.Wave3.Level5Dissections
