/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm.SturmBound
public import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Dedekind `η`-Quotient Engine: Transformation, Ligozat Cusp Holomorphy, and `q`-Expansion Bridge

This module provides a reusable, completely self-contained Dedekind `η`-quotient engine atop
Mathlib's `ModularForm.eta` and `ModularForm.discriminant` (`Δ = η^24`):

## Main definitions
* `LostNotebook.Core.ModularSturm.etaSq`: `η(τ)^2` on `ℍ`.
* `LostNotebook.Core.ModularSturm.etaSqChar`: explicit `SL(2, ℤ) →* ℂˣ` character of `η^2`
  factored through `SL(2, ZMod 3) × SL(2, ZMod 4)`.
* `LostNotebook.Core.ModularSturm.etaQuotient N r`: `∏_{δ ∣ N} η(δ τ)^{r δ}` on `ℍ`.
* `LostNotebook.Core.ModularSturm.etaCuspVal24N N r c`: `∑_{δ ∣ N} r δ * gcd(δ, c)^2 * (N / δ)`,
  which is `24 N` times the Ligozat cusp valuation of `etaQuotient N r` at a cusp of denominator `c`.
* `LostNotebook.Core.ModularSturm.etaQuotientMF`: bundles an even-exponent Newman-admissible
  `η`-quotient as `ModularForm (CongruenceSubgroup.Gamma0 N) k`.
* `LostNotebook.Core.ModularSturm.etaFormalProd R N r`: formal power series product
  `∏_{δ ∣ N} (X^δ; X^δ)_∞^{r δ}` in `R⟦X⟧` over any `[CommRing R]`.

## Main results
* `etaSq_slash_SL2Z`: exact transformation `η(γ τ)^2 = etaSqChar γ * (c τ + d) * η(τ)^2` for all
  `γ ∈ SL(2, ℤ)`.
* `etaQuotient_cusp_bdd`: **Ligozat Cusp Holomorphy Theorem** (valid for ALL integer exponents
  `r : ℕ → ℤ`, even or odd!): if `∀ c ∈ N.divisors, 0 ≤ etaCuspVal24N N r c`, then
  `etaQuotient N r ∣[k] γ` is bounded at `i∞` for every `γ ∈ SL(2, ℤ)`.
* `etaQuotient_even_slash_gamma0`: **Newman Modularity Theorem** for even-exponent `η`-quotients
  of even weight `k` on `Γ₀(N)`.
* `etaQuotient_char_of_newman`: any Newman-admissible `η`-quotient (even OR odd exponents!)
  transforms on `Γ₀(N)` with a quadratic character `χ : Γ₀(N) →* ℂˣ` (`χ γ ^ 2 = 1`, `χ T = 1`),
  so `eq_zero_of_gamma0_char_sturm` applies with the sharp bound `⌊k * ψ(N) / 12⌋`!
* `qExpansion_etaQuotient_eq_eulerProd`: `qExpansion 1 (etaQuotient N r) = X ^ v * etaFormalProd ℂ N r`.
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm PowerSeries
open UpperHalfPlane hiding I
open scoped CongruenceSubgroup MatrixGroups Manifold Pointwise Real Topology

namespace LostNotebook.Core.ModularSturm

/-! ### Section 1: Exact `SL(2, ℤ)` Character of `η(τ)^2` via `SL(2, ZMod 3) × SL(2, ZMod 4)` -/

section EtaSqCharacter

/-- Primitive cube root of unity `ζ₃ = exp(2πi / 3)`. -/
noncomputable def zeta3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem zeta3_pow_three : zeta3 ^ 3 = 1 := by
  rw [zeta3, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem zeta3_ne_zero : zeta3 ≠ 0 := Complex.exp_ne_zero _

theorem zeta3_pow_zmod_add (x y : ZMod 3) :
    zeta3 ^ (x + y).val = zeta3 ^ x.val * zeta3 ^ y.val := by
  rw [← pow_add, ZMod.val_add]
  have hdiv : (x.val + y.val) % 3 + 3 * ((x.val + y.val) / 3) = x.val + y.val :=
    Nat.mod_add_div _ 3
  conv_rhs => rw [← hdiv, pow_add, pow_mul, zeta3_pow_three, one_pow, mul_one]

theorem negI_pow_four : (-Complex.I) ^ 4 = 1 := by
  have h : (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
  rw [h, neg_sq, Complex.I_sq]
  norm_num

theorem negI_pow_zmod_add (x y : ZMod 4) :
    (-Complex.I) ^ (x + y).val = (-Complex.I) ^ x.val * (-Complex.I) ^ y.val := by
  rw [← pow_add, ZMod.val_add]
  have hdiv : (x.val + y.val) % 4 + 4 * ((x.val + y.val) / 4) = x.val + y.val :=
    Nat.mod_add_div _ 4
  conv_rhs => rw [← hdiv, pow_add, pow_mul, negI_pow_four, one_pow, mul_one]

/-- The `ZMod 3` abelianization cocycle on `SL(2, ZMod 3)`. -/
def phi3 (a b c d : ZMod 3) : ZMod 3 :=
  c * (a + d) + b * d * (1 - c ^ 2)

/-- The `ZMod 4` abelianization cocycle on `SL(2, ZMod 4)`. -/
def phi4 (a b c d : ZMod 4) : ZMod 4 :=
  if c = 0 ∨ c = 2 then a - 1 + a * b + c else c * (a + d + 1)

private lemma phi3_mul_S : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    phi3 b (-a) d (-c) = phi3 a b c d := by decide

private lemma phi3_mul_T : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    phi3 a (a + b) c (c + d) = phi3 a b c d + 1 := by decide

private lemma phi4_mul_S : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    phi4 b (-a) d (-c) = phi4 a b c d + 1 := by decide

private lemma phi4_mul_T : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    phi4 a (a + b) c (c + d) = phi4 a b c d + 1 := by decide

/-- `phi3` evaluated on `γ ∈ SL(2, ℤ)`. -/
def phi3SL (γ : SL(2, ℤ)) : ZMod 3 :=
  phi3 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)

/-- `phi4` evaluated on `γ ∈ SL(2, ℤ)`. -/
def phi4SL (γ : SL(2, ℤ)) : ZMod 4 :=
  phi4 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)

private lemma det_zmod (N : ℕ) (γ : SL(2, ℤ)) :
    (γ 0 0 : ZMod N) * (γ 1 1 : ZMod N) - (γ 0 1 : ZMod N) * (γ 1 0 : ZMod N) = 1 := by
  have h : (γ.1.det : ZMod N) = 1 := by simp [γ.2]
  rw [Matrix.det_fin_two] at h
  simpa using h

private lemma phi3SL_one : phi3SL 1 = 0 := by simp [phi3SL, phi3]
private lemma phi4SL_one : phi4SL 1 = 0 := by simp [phi4SL, phi4]
private lemma phi3SL_S : phi3SL ModularGroup.S = 0 := by simp [phi3SL, phi3, ModularGroup.S]
private lemma phi3SL_T : phi3SL ModularGroup.T = 1 := by simp [phi3SL, phi3, ModularGroup.T]
private lemma phi4SL_S : phi4SL ModularGroup.S = 1 := by simp [phi4SL, ModularGroup.S]; decide
private lemma phi4SL_T : phi4SL ModularGroup.T = 1 := by simp [phi4SL, phi4, ModularGroup.T]

private lemma phi3SL_mul_S (γ : SL(2, ℤ)) : phi3SL (γ * ModularGroup.S) = phi3SL γ := by
  have h := phi3_mul_S (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_zmod 3 γ)
  simpa [phi3SL, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two] using h

private lemma phi3SL_mul_T (γ : SL(2, ℤ)) : phi3SL (γ * ModularGroup.T) = phi3SL γ + 1 := by
  have h := phi3_mul_T (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_zmod 3 γ)
  simpa [phi3SL, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two] using h

private lemma phi4SL_mul_S (γ : SL(2, ℤ)) : phi4SL (γ * ModularGroup.S) = phi4SL γ + 1 := by
  have h := phi4_mul_S (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_zmod 4 γ)
  simpa [phi4SL, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two] using h

private lemma phi4SL_mul_T (γ : SL(2, ℤ)) : phi4SL (γ * ModularGroup.T) = phi4SL γ + 1 := by
  have h := phi4_mul_T (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_zmod 4 γ)
  simpa [phi4SL, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two] using h

/-- `phi3SL` is additive on `SL(2, ℤ)` (proved by induction on the generators `{S, T}`). -/
theorem phi3SL_mul (γ₁ γ₂ : SL(2, ℤ)) : phi3SL (γ₁ * γ₂) = phi3SL γ₁ + phi3SL γ₂ := by
  have hmem : γ₂ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  revert γ₁
  refine Subgroup.closure_induction (p := fun g _ ↦ ∀ γ₁, phi3SL (γ₁ * g) = phi3SL γ₁ + phi3SL g)
    ?_ ?_ ?_ ?_ hmem
  · intro g hg γ₁
    rcases hg with rfl | rfl
    · rw [phi3SL_mul_S, phi3SL_S, add_zero]
    · rw [phi3SL_mul_T, phi3SL_T]
  · intro γ₁
    rw [mul_one, phi3SL_one, add_zero]
  · intro x y _ _ ihx ihy γ₁
    rw [← mul_assoc, ihy, ihx, ihy x, add_assoc]
  · intro x _ ihx γ₁
    have h1 := ihx (γ₁ * x⁻¹)
    rw [inv_mul_cancel_right] at h1
    have h2 := ihx x⁻¹
    rw [inv_mul_cancel, phi3SL_one] at h2
    linear_combination -h1 + h2

/-- `phi4SL` is additive on `SL(2, ℤ)` (proved by induction on the generators `{S, T}`). -/
theorem phi4SL_mul (γ₁ γ₂ : SL(2, ℤ)) : phi4SL (γ₁ * γ₂) = phi4SL γ₁ + phi4SL γ₂ := by
  have hmem : γ₂ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  revert γ₁
  refine Subgroup.closure_induction (p := fun g _ ↦ ∀ γ₁, phi4SL (γ₁ * g) = phi4SL γ₁ + phi4SL g)
    ?_ ?_ ?_ ?_ hmem
  · intro g hg γ₁
    rcases hg with rfl | rfl
    · rw [phi4SL_mul_S, phi4SL_S]
    · rw [phi4SL_mul_T, phi4SL_T]
  · intro γ₁
    rw [mul_one, phi4SL_one, add_zero]
  · intro x y _ _ ihx ihy γ₁
    rw [← mul_assoc, ihy, ihx, ihy x, add_assoc]
  · intro x _ ihx γ₁
    have h1 := ihx (γ₁ * x⁻¹)
    rw [inv_mul_cancel_right] at h1
    have h2 := ihx x⁻¹
    rw [inv_mul_cancel, phi4SL_one] at h2
    linear_combination -h1 + h2

/-- The exact 12th-root-of-unity multiplier character `χ₂ : SL(2, ℤ) → ℂ` of `η(τ)^2`. -/
noncomputable def etaSqChar (γ : SL(2, ℤ)) : ℂ :=
  zeta3 ^ (phi3SL γ).val * (-Complex.I) ^ (phi4SL γ).val

theorem etaSqChar_one : etaSqChar 1 = 1 := by simp [etaSqChar, phi3SL_one, phi4SL_one]

theorem etaSqChar_mul (γ₁ γ₂ : SL(2, ℤ)) :
    etaSqChar (γ₁ * γ₂) = etaSqChar γ₁ * etaSqChar γ₂ := by
  simp only [etaSqChar, phi3SL_mul, phi4SL_mul, zeta3_pow_zmod_add, negI_pow_zmod_add]
  ring

theorem etaSqChar_ne_zero (γ : SL(2, ℤ)) : etaSqChar γ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ zeta3_ne_zero) (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))

theorem etaSqChar_T : etaSqChar ModularGroup.T = Complex.exp (2 * Real.pi * Complex.I / 12) := by
  rw [etaSqChar, phi3SL_T, phi4SL_T]
  have hv3 : (1 : ZMod 3).val = 1 := rfl
  have hv4 : (1 : ZMod 4).val = 1 := rfl
  rw [hv3, hv4, pow_one, pow_one, zeta3]
  have hnegI : (-Complex.I : ℂ) = Complex.exp (-(Real.pi * Complex.I / 2)) := by
    rw [show -(↑Real.pi * Complex.I / 2) = -(↑Real.pi / 2) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  rw [hnegI, ← Complex.exp_add]
  congr 1; ring

theorem etaSqChar_S : etaSqChar ModularGroup.S = -Complex.I := by
  rw [etaSqChar, phi3SL_S, phi4SL_S]
  have hv3 : (0 : ZMod 3).val = 0 := rfl
  have hv4 : (1 : ZMod 4).val = 1 := rfl
  rw [hv3, hv4, pow_zero, pow_one, one_mul]

/-- The weight-1 function `η(τ)^2` on `ℍ`. -/
noncomputable def etaSq (τ : ℍ) : ℂ :=
  ModularForm.eta (τ : ℂ) ^ 2

theorem etaSq_T_slash : etaSq ∣[(1 : ℤ)] ModularGroup.T = etaSqChar ModularGroup.T • etaSq := by
  ext τ
  rw [SL_slash_apply, modular_T_smul, Pi.smul_apply, smul_eq_mul, etaSqChar_T]
  have hden : denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) τ = 1 := by
    simp [denom, ModularGroup.T]
  rw [hden, _root_.zpow_neg_one, inv_one, mul_one]
  change ModularForm.eta (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ 2 =
    Complex.exp (2 * ↑Real.pi * Complex.I / 12) * ModularForm.eta (τ : ℂ) ^ 2
  have hq1 : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add]
  have hq24 : Function.Periodic.qParam 24 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Complex.exp (2 * ↑Real.pi * Complex.I / 24) * Function.Periodic.qParam 24 (τ : ℂ) := by
    simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, Complex.ofReal_one,
      Complex.ofReal_ofNat, ← Complex.exp_add]
    congr 1; ring
  simp only [ModularForm.eta, ModularForm.eta_q, hq1, hq24, mul_pow]
  rw [← Complex.exp_nat_mul, ← mul_assoc]
  congr 2; congr 1; push_cast; ring

theorem etaSq_S_slash : etaSq ∣[(1 : ℤ)] ModularGroup.S = etaSqChar ModularGroup.S • etaSq := by
  ext τ
  rw [SL_slash_apply, modular_S_smul, Pi.smul_apply, smul_eq_mul, etaSqChar_S]
  have hden : denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) τ = (τ : ℂ) := by
    simp [denom, ModularGroup.S]
  rw [hden, _root_.zpow_neg_one]
  change ModularForm.eta ((-(τ : ℂ))⁻¹) ^ 2 * (τ : ℂ)⁻¹ = -Complex.I * ModularForm.eta (τ : ℂ) ^ 2
  rw [inv_neg]
  have hS := ModularForm.eta_comp_eq_csqrt_I_inv τ.im_pos
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, neg_div, one_div] at hS
  have hsq : ∀ w : ℂ, w ≠ 0 → Complex.sqrt w ^ 2 = w := fun w hw ↦ by
    rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (Complex.log w * (2 : ℂ)⁻¹) = Complex.log w by push_cast; ring,
      Complex.exp_log hw]
  rw [hS, mul_pow, mul_pow, inv_pow, hsq Complex.I Complex.I_ne_zero, hsq (τ : ℂ) τ.ne_zero]
  have hinvI : (Complex.I : ℂ)⁻¹ = -Complex.I := by simp
  rw [hinvI]
  field_simp [τ.ne_zero]

/-- **Exact `SL(2, ℤ)` transformation law for `η(τ)^2`**:
`(η^2 ∣[1] γ) = etaSqChar γ • η^2` for ALL `γ ∈ SL(2, ℤ)`. -/
theorem etaSq_slash_SL2Z (γ : SL(2, ℤ)) : etaSq ∣[(1 : ℤ)] γ = etaSqChar γ • etaSq := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  refine Subgroup.closure_induction
    (p := fun g _ ↦ etaSq ∣[(1 : ℤ)] g = etaSqChar g • etaSq) ?_ ?_ ?_ ?_ hmem
  · intro g hg
    rcases hg with rfl | rfl
    · exact etaSq_S_slash
    · exact etaSq_T_slash
  · simp [etaSqChar_one]
  · intro x y _ _ ihx ihy
    rw [SlashAction.slash_mul, ihx, SL_smul_slash, ihy, smul_smul, etaSqChar_mul]
  · intro x _ ihx
    have h1 := congrArg (· ∣[(1 : ℤ)] x⁻¹) ihx
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one, SL_smul_slash] at h1
    have h2 : etaSqChar x * etaSqChar x⁻¹ = 1 := by
      rw [← etaSqChar_mul, mul_inv_cancel, etaSqChar_one]
    have h3 := congrArg (fun f : ℍ → ℂ ↦ etaSqChar x⁻¹ • f) h1.symm
    simpa [smul_smul, mul_comm (etaSqChar x⁻¹), h2] using h3

end EtaSqCharacter

/-! ### Section 2: General `η`-Quotients and Ligozat Cusp Holomorphy Criterion -/

section EtaQuotientsCore

/-- The Dedekind `η`-quotient `f(τ) = ∏_{δ ∣ N} η(δ τ)^{r δ}` on `ℍ`. -/
noncomputable def etaQuotient (N : ℕ) (r : ℕ → ℤ) (τ : ℍ) : ℂ :=
  ∏ δ ∈ N.divisors, (ModularForm.eta ((δ : ℂ) * (τ : ℂ))) ^ (r δ)

/-- `24 N` times the Ligozat cusp valuation of `etaQuotient N r` at a cusp of denominator `c`:
`∑_{δ ∣ N} r(δ) * gcd(δ, c)^2 * (N / δ)`. -/
def etaCuspVal24N (N : ℕ) (r : ℕ → ℤ) (c : ℕ) : ℤ :=
  ∑ δ ∈ N.divisors, r δ * (((Nat.gcd δ c) ^ 2 * (N / δ) : ℕ) : ℤ)

theorem etaQuotient_ne_zero {N : ℕ} (r : ℕ → ℤ) (τ : ℍ) : etaQuotient N r τ ≠ 0 := by
  rw [etaQuotient]
  refine Finset.prod_ne_zero_iff.mpr fun δ hδ ↦ ?_
  have hδpos : (0 : ℝ) < δ := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hδ)
  have him : ((δ : ℂ) * (τ : ℂ)) ∈ upperHalfPlaneSet := by
    simp [upperHalfPlaneSet, hδpos, τ.im_pos]
  exact zpow_ne_zero _ (ModularForm.eta_ne_zero him)

theorem etaQuotient_mdifferentiable (N : ℕ) (r : ℕ → ℤ) : MDiff (etaQuotient N r) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hfac : ∀ δ ∈ N.divisors,
      DifferentiableOn ℂ (fun z : ℂ ↦ (ModularForm.eta ((δ : ℂ) * z)) ^ (r δ)) upperHalfPlaneSet := by
    intro δ hδ z hz
    have hδpos : (0 : ℝ) < δ := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hδ)
    have hzδ : (δ : ℂ) * z ∈ upperHalfPlaneSet := by
      simp [upperHalfPlaneSet] at hz ⊢; exact mul_pos hδpos hz
    have hη : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta ((δ : ℂ) * w)) z :=
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hzδ).comp z
        ((differentiableAt_const (δ : ℂ)).mul differentiableAt_id)
    cases r δ with
    | ofNat n =>
      simpa [zpow_natCast] using (hη.fun_pow n).differentiableWithinAt
    | negSucc n =>
      simpa [zpow_negSucc] using
        ((hη.fun_pow (n + 1)).fun_inv (pow_ne_zero _ (ModularForm.eta_ne_zero hzδ))).differentiableWithinAt
  have hd : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∏ δ ∈ N.divisors, (ModularForm.eta ((δ : ℂ) * z)) ^ (r δ))
      upperHalfPlaneSet := by
    classical
    refine Finset.induction_on N.divisors (by simp [differentiableOn_const])
      (fun a s ha ih h ↦ ?_) hfac
    have hmul := (h a (Finset.mem_insert_self a s)).mul
      (ih fun d hd ↦ h d (Finset.mem_insert_of_mem hd))
    exact hmul.congr fun z _ ↦ by simp [Finset.prod_insert ha]
  refine hd.congr fun z hz ↦ ?_
  simp [etaQuotient, Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-- Every `η`-quotient satisfies `f(τ)^24 = ∏_{δ ∣ N} Δ(δ τ)^{r δ}`. -/
theorem etaQuotient_pow_24 (N : ℕ) (r : ℕ → ℤ) (τ : ℍ) :
    (etaQuotient N r τ) ^ 24 =
      ∏ δ ∈ N.divisors.attach,
        (ModularForm.discriminant ⟨(δ.1 : ℂ) * (τ : ℂ), by
          have hδpos : (0 : ℝ) < δ.1 := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors δ.2)
          simp [hδpos, τ.im_pos]⟩) ^ (r δ.1) := by
  rw [etaQuotient, ← Finset.prod_attach N.divisors, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun δ _ ↦ ?_
  simp only [ModularForm.discriminant]
  rw [← zpow_natCast, ← _root_.zpow_mul, ← zpow_natCast, ← _root_.zpow_mul, mul_comm (r δ.1)]

/-- Matrix decomposition for computing cusp valuations of `Δ(δ τ) ∣[12] γ`:
`diag(δ, 1) * γ = σ * U` with `σ ∈ SL(2, ℤ)` and upper-triangular `U` (`U 0 0 = g`, `U 1 1 = δ / g`). -/
theorem exists_SL2_upperTriangular_decomp (δ : ℕ) [NeZero δ] (γ : SL(2, ℤ)) :
    ∃ (σ : SL(2, ℤ)) (U : GL (Fin 2) ℝ),
      U 1 0 = 0 ∧ U 0 0 = (Nat.gcd δ (γ 1 0).natAbs : ℝ) ∧
      U 1 1 = ((δ / Nat.gcd δ (γ 1 0).natAbs : ℕ) : ℝ) ∧
      scaleMatGL δ * (mapGL ℝ γ) = (mapGL ℝ σ) * U := by
  let g : ℕ := Nat.gcd δ (γ 1 0).natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne δ))
  have hg_dvd_δ : g ∣ δ := Nat.gcd_dvd_left _ _
  have hg_dvd_c : (g : ℤ) ∣ γ 1 0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  let δ' : ℕ := δ / g
  have hδ_eq : g * δ' = δ := Nat.mul_div_cancel' hg_dvd_δ
  obtain ⟨c', hc'⟩ := hg_dvd_c
  have hcop_dc : Nat.Coprime δ' c'.natAbs := by
    have h1 := Nat.coprime_div_gcd_div_gcd hg_pos (m := δ) (n := (γ 1 0).natAbs)
    have hc_nat : (γ 1 0).natAbs / g = c'.natAbs := by
      have : (γ 1 0).natAbs = g * c'.natAbs := by
        rw [hc', Int.natAbs_mul, Int.natAbs_natCast]
      rw [this, Nat.mul_div_cancel_left _ hg_pos]
    rwa [hc_nat] at h1
  have hcop_ac : IsCoprime (γ 0 0) c' := by
    have hcop_all : IsCoprime (γ 0 0) (γ 1 0) :=
      ⟨γ 1 1, -(γ 0 1), by
        have hdet := γ.2
        rw [Matrix.det_fin_two] at hdet
        linear_combination hdet⟩
    rw [hc'] at hcop_all
    exact hcop_all.of_mul_right_right
  have hcop : IsCoprime ((δ' : ℤ) * γ 0 0) c' :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop_dc)).mul_left hcop_ac
  obtain ⟨v, u', hbez⟩ := hcop
  let σ : SL(2, ℤ) :=
    ⟨!![(δ' : ℤ) * γ 0 0, -u'; c', v], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hbez⟩
  let j : ℤ := v * ((δ : ℤ) * γ 0 1) + u' * γ 1 1
  have hU_det : ((g : ℝ) * (δ' : ℝ)) ≠ 0 := by
    exact_mod_cast (hδ_eq ▸ NeZero.ne δ)
  let U : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(g : ℝ), (j : ℝ); 0, (δ' : ℝ)] (by
      rw [Matrix.det_fin_two]
      simp [hU_det])
  refine ⟨σ, U, by simp [U], by simp [U, g], by simp [U, g, δ'], ?_⟩
  rw [Units.ext_iff, Units.val_mul, Units.val_mul]
  ext r s
  change (((!![(δ : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * (γ.1.map (Int.castRingHom ℝ))) r s) =
    (((σ.1.map (Int.castRingHom ℝ)) * (!![(g : ℝ), (j : ℝ); 0, (δ' : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)) r s)
  have hδR : (δ : ℝ) = (g : ℝ) * (δ' : ℝ) := by exact_mod_cast hδ_eq.symm
  have hcR : ((γ 1 0 : ℤ) : ℝ) = (g : ℝ) * (c' : ℝ) := by exact_mod_cast hc'
  have hbezR : (v : ℝ) * ((δ' : ℝ) * (γ 0 0 : ℝ)) + (u' : ℝ) * (c' : ℝ) = 1 := by
    exact_mod_cast hbez
  have hdetR : (γ 0 0 : ℝ) * (γ 1 1 : ℝ) - (γ 0 1 : ℝ) * (γ 1 0 : ℝ) = 1 := by
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    exact_mod_cast hdet
  fin_cases r <;> fin_cases s <;>
    simp [σ, Matrix.mul_apply, Fin.sum_univ_two, j]
  · rw [hδR]; ring
  · linear_combination -(δ : ℝ) * (γ 0 1 : ℝ) * hbezR - (u' : ℝ) * (δ' : ℝ) * hdetR -
      (u' : ℝ) * (δ' : ℝ) * (γ 0 1 : ℝ) * hcR + (u' : ℝ) * (c' : ℝ) * (γ 0 1 : ℝ) * hδR
  · rw [hcR]; ring
  · linear_combination -(γ 1 1 : ℝ) * hbezR + (v : ℝ) * (δ' : ℝ) * hdetR +
      (v : ℝ) * (δ' : ℝ) * (γ 0 1 : ℝ) * hcR - (v : ℝ) * (c' : ℝ) * (γ 0 1 : ℝ) * hδR

/-- Exact asymptotic theta-rate of `(Δ(δ ·) ∣[12] γ)` at `i∞`. -/
private lemma isTheta_discriminant_scale_slash (δ : ℕ) [NeZero δ] (γ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ ((scaleLevelSL2 δ (CuspForm.discriminant : ModularForm 𝒮ℒ 12) : ℍ → ℂ) ∣[(12 : ℤ)] γ) τ)
      =Θ[atImInfty]
      fun τ : ℍ ↦ Real.exp (-(2 * Real.pi * τ.im *
        (((Nat.gcd δ (γ 1 0).natAbs : ℝ) ^ 2) / (δ : ℝ)))) := by
  let Δδ : ModularForm (CongruenceSubgroup.Gamma0 δ) 12 :=
    scaleLevelSL2 δ (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  have hΔδ_eq : (Δδ : ℍ → ℂ) = ((δ : ℂ) ^ (-11 : ℤ)) •
      ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] scaleMatGL δ) := rfl
  obtain ⟨σ, U, hU10, hU00, hU11, hdecomp⟩ := exists_SL2_upperTriangular_decomp δ γ
  have hslash_eq : (Δδ : ℍ → ℂ) ∣[(12 : ℤ)] γ =
      ((δ : ℂ) ^ (-11 : ℤ)) • ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] U) := by
    rw [hΔδ_eq, SL_smul_slash, SL_slash, ← SlashAction.slash_mul]
    change ((δ : ℂ) ^ (-11 : ℤ)) • ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)]
      (scaleMatGL δ * mapGL ℝ γ)) = _
    rw [hdecomp, SlashAction.slash_mul]
    have hσ : (CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] mapGL ℝ σ =
        (CuspForm.discriminant : ℍ → ℂ) :=
      CuspForm.discriminant.slash_action_eq' _ ⟨σ, rfl⟩
    rw [hσ]
  have hord_Δ : UpperHalfPlane.orderAtInfty (CuspForm.discriminant : ℍ → ℂ) = 1 := by
    have h1 := UpperHalfPlane.orderAtInfty_eq_qExpansion_order
      (f := (CuspForm.discriminant : ℍ → ℂ)) one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL)
      CuspForm.discriminant.holo' (ModularFormClass.bdd_at_infty CuspForm.discriminant)
    rw [h1, CuspForm.coe_discriminant, ModularForm.discriminant_qExpansion_order]
    simp
  have hord_U : UpperHalfPlane.orderAtInfty ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] U) =
      (((Nat.gcd δ (γ 1 0).natAbs : ℝ) ^ 2 / (δ : ℝ) : ℝ) : EReal) := by
    rw [UpperHalfPlane.orderAtInfty_slash_of_upperTriangular _ 12 U hU10, hord_Δ, mul_one,
      hU00, hU11]
    have hg_pos : (0 : ℝ) < (Nat.gcd δ (γ 1 0).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne δ)))
    have hδ'_pos : (0 : ℝ) < ((δ / Nat.gcd δ (γ 1 0).natAbs : ℕ) : ℝ) := by
      have hdvd : Nat.gcd δ (γ 1 0).natAbs ∣ δ := Nat.gcd_dvd_left _ _
      have hne : δ / Nat.gcd δ (γ 1 0).natAbs ≠ 0 := by
        intro h0
        have := Nat.mul_div_cancel' hdvd
        rw [h0, mul_zero] at this
        exact NeZero.ne δ this.symm
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [abs_of_pos (div_pos hg_pos hδ'_pos)]
    congr 1
    have hmul : (Nat.gcd δ (γ 1 0).natAbs : ℝ) * ((δ / Nat.gcd δ (γ 1 0).natAbs : ℕ) : ℝ) = (δ : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left δ (γ 1 0).natAbs)
    have hδ_ne : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne δ)
    field_simp [hδ'_pos.ne', hδ_ne]
    nlinarith [hmul]
  let 𝒢γ : Subgroup (GL (Fin 2) ℝ) :=
    ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (CongruenceSubgroup.Gamma0 δ : Subgroup (GL (Fin 2) ℝ))
  have : 𝒢γ.IsArithmetic := Subgroup.isArithmetic_conj_of_mem (H := 𝒮ℒ) (inv_mem ⟨γ, rfl⟩)
  let Fγ : ModularForm 𝒢γ 12 := ModularForm.translate Δδ (mapGL ℝ γ)
  have hFγ_coe : (Fγ : ℍ → ℂ) = (Δδ : ℍ → ℂ) ∣[(12 : ℤ)] γ := rfl
  have hFγ_ne : (Fγ : ℍ → ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg (· ∣[(12 : ℤ)] γ⁻¹) h0
    rw [hFγ_coe, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
      SlashAction.zero_slash] at h1
    have hI := congrFun h1 UpperHalfPlane.I
    rw [scaleLevelSL2_apply] at hI
    exact ModularForm.discriminant_ne_zero _ hI
  have : Fact (IsCusp OnePoint.infty 𝒢γ) :=
    ⟨𝒢γ.isCusp_of_mem_strictPeriods 𝒢γ.strictWidthInfty_pos 𝒢γ.strictWidthInfty_mem_strictPeriods⟩
  have hθ := UpperHalfPlane.isTheta_orderAtInfty 𝒢γ.strictWidthInfty_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex Fγ 𝒢γ.strictWidthInfty_mem_strictPeriods)
    Fγ.holo' (ModularFormClass.bdd_at_infty Fγ) hFγ_ne
  have hord_Fγ : UpperHalfPlane.orderAtInfty (Fγ : ℍ → ℂ) =
      (((Nat.gcd δ (γ 1 0).natAbs : ℝ) ^ 2 / (δ : ℝ) : ℝ) : EReal) := by
    rw [hFγ_coe, hslash_eq]
    have hc_ne : ((δ : ℂ) ^ (-11 : ℤ)) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne δ))
    change UpperHalfPlane.orderAtInfty
      (fun τ : ℍ ↦ ((δ : ℂ) ^ (-11 : ℤ)) * ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] U) τ) = _
    exact (UpperHalfPlane.orderAtInfty_const_mul hc_ne _).trans hord_U
  have htoReal : (UpperHalfPlane.orderAtInfty (Fγ : ℍ → ℂ)).toReal =
      (Nat.gcd δ (γ 1 0).natAbs : ℝ) ^ 2 / (δ : ℝ) := by
    rw [hord_Fγ]; rfl
  rw [htoReal] at hθ
  exact hθ

private lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {a : ℂ} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ (f i) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

/-- **Ligozat Cusp Holomorphy Theorem** (valid for ALL integer exponents `r : ℕ → ℤ`, even or odd):
If `N ≠ 0`, `∑_{δ ∣ N} r(δ) = 2 k`, and `0 ≤ etaCuspVal24N N r c` for every divisor `c ∣ N`,
then `etaQuotient N r ∣[k] γ` is bounded at `i∞` for every `γ ∈ SL(2, ℤ)`. -/
theorem etaQuotient_cusp_bdd {N : ℕ} [NeZero N] {r : ℕ → ℤ} {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k)
    (hcusp : ∀ c ∈ N.divisors, 0 ≤ etaCuspVal24N N r c)
    (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (etaQuotient N r ∣[k] γ) := by
  let Δfac (δ : { x // x ∈ N.divisors }) : ℍ → ℂ :=
    letI : NeZero δ.1 := ⟨(Nat.pos_of_mem_divisors δ.2).ne'⟩
    ((scaleLevelSL2 δ.1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12) : ℍ → ℂ) ∣[(12 : ℤ)] γ)
  have h24_eq : ∀ τ : ℍ,
      ((etaQuotient N r ∣[k] γ) τ) ^ 24 =
        ∏ δ ∈ N.divisors.attach, (Δfac δ τ) ^ (r δ.1) := by
    intro τ
    have hpow := congrFun (pow_slash_SL2 24 k (etaQuotient N r) γ) τ
    rw [show ((etaQuotient N r ∣[k] γ) τ) ^ 24 = ((etaQuotient N r ∣[k] γ) ^ 24) τ from rfl,
      ← hpow]
    simp only [SL_slash_apply, Pi.pow_apply, etaQuotient_pow_24]
    have hden_ne : denom (mapGL ℝ γ) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
    have hden_prod : ∏ δ ∈ N.divisors.attach, (denom (mapGL ℝ γ) τ ^ (-12 : ℤ)) ^ (r δ.1) =
        denom (mapGL ℝ γ) τ ^ (-((24 : ℤ) * k)) := by
      simp_rw [← _root_.zpow_mul, prod_zpow_eq_zpow_sum _ hden_ne]
      congr 1
      rw [Finset.sum_attach N.divisors (fun d ↦ -12 * r d), ← Finset.mul_sum, hk]
      ring
    change (∏ δ ∈ N.divisors.attach, ModularForm.discriminant _ ^ (r δ.1)) *
        denom (mapGL ℝ γ) τ ^ (-((24 : ℤ) * k)) = _
    rw [← hden_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ _ ↦ ?_
    have : NeZero δ.1 := ⟨(Nat.pos_of_mem_divisors δ.2).ne'⟩
    simp only [Δfac, SL_slash_apply, mul_zpow, scaleLevelSL2_apply]
    rfl
  let c0 : ℕ := Nat.gcd N (γ 1 0).natAbs
  have hc0_mem : c0 ∈ N.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne N⟩
  have hgcd_eq : ∀ δ ∈ N.divisors, Nat.gcd δ (γ 1 0).natAbs = Nat.gcd δ c0 := by
    intro δ hδ
    have hδN : δ ∣ N := Nat.dvd_of_mem_divisors hδ
    dsimp only [c0]
    rw [← Nat.gcd_assoc, Nat.gcd_eq_left hδN]
  have hθ_fac : ∀ δ ∈ N.divisors.attach,
      (fun τ : ℍ ↦ (Δfac δ τ) ^ (r δ.1)) =Θ[atImInfty]
        fun τ : ℍ ↦ Real.exp (-(2 * Real.pi * τ.im *
          ((r δ.1 : ℝ) * ((Nat.gcd δ.1 c0 : ℝ) ^ 2 / (δ.1 : ℝ))))) := by
    intro δ _
    have : NeZero δ.1 := ⟨(Nat.pos_of_mem_divisors δ.2).ne'⟩
    have h1 := isTheta_discriminant_scale_slash δ.1 γ
    rw [hgcd_eq δ.1 δ.2] at h1
    refine (h1.zpow (r δ.1)).trans_eventuallyEq (.of_forall fun τ ↦ ?_)
    dsimp only
    rw [← Real.rpow_intCast, ← Real.exp_mul]
    congr 1; ring
  have hθ_prod := Asymptotics.IsTheta.finsetProd hθ_fac
  have hsum_nonneg : 0 ≤ ∑ δ ∈ N.divisors.attach,
      (r δ.1 : ℝ) * ((Nat.gcd δ.1 c0 : ℝ) ^ 2 / (δ.1 : ℝ)) := by
    rw [Finset.sum_attach N.divisors (fun d ↦ (r d : ℝ) * ((Nat.gcd d c0 : ℝ) ^ 2 / (d : ℝ)))]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hval : (0 : ℝ) ≤ (etaCuspVal24N N r c0 : ℝ) := by exact_mod_cast hcusp c0 hc0_mem
    have hscale : (etaCuspVal24N N r c0 : ℝ) / (N : ℝ) =
        ∑ δ ∈ N.divisors, (r δ : ℝ) * ((Nat.gcd δ c0 : ℝ) ^ 2 / (δ : ℝ)) := by
      rw [etaCuspVal24N, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun δ hδ ↦ ?_
      have hδ_ne : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hδ).ne'
      have hdiv : ((δ : ℝ) * ((N / δ : ℕ) : ℝ)) = (N : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hδ)
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, ← hdiv]
      have hq_ne : ((N / δ : ℕ) : ℝ) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hdiv; exact hN_pos.ne' hdiv.symm
      field_simp [hδ_ne, hq_ne]
    rw [← hscale]
    exact div_nonneg hval hN_pos.le
  have h24_bigO : (fun τ : ℍ ↦ ((etaQuotient N r ∣[k] γ) τ) ^ 24) =O[atImInfty] (1 : ℍ → ℝ) := by
    have h1 : (fun τ : ℍ ↦ ((etaQuotient N r ∣[k] γ) τ) ^ 24) =O[atImInfty]
        fun τ : ℍ ↦ ∏ δ ∈ N.divisors.attach, Real.exp (-(2 * Real.pi * τ.im *
          ((r δ.1 : ℝ) * ((Nat.gcd δ.1 c0 : ℝ) ^ 2 / (δ.1 : ℝ))))) :=
      hθ_prod.1.congr' (.of_forall fun τ ↦ (h24_eq τ).symm) .rfl
    refine h1.trans (.of_bound 1 (.of_forall fun τ ↦ ?_))
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, Pi.one_apply,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, one_mul, Real.exp_le_one_iff]
    have hτ : 0 < 2 * Real.pi * τ.im := by positivity
    nlinarith
  rw [Asymptotics.isBigO_iff] at h24_bigO
  obtain ⟨C, hC⟩ := h24_bigO
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff]
  refine ⟨max C 1, ?_⟩
  filter_upwards [hC] with τ hτ
  simp only [norm_pow, Pi.one_apply, norm_one, mul_one] at hτ ⊢
  have hle1 : ‖(etaQuotient N r ∣[k] γ) τ‖ ^ 24 ≤ max C 1 := hτ.trans (le_max_left C 1)
  by_cases h1 : ‖(etaQuotient N r ∣[k] γ) τ‖ ≤ 1
  · exact h1.trans (le_max_right C 1)
  · push Not at h1
    have hpow_ge : ‖(etaQuotient N r ∣[k] γ) τ‖ ≤ ‖(etaQuotient N r ∣[k] γ) τ‖ ^ 24 := by
      have : 1 ≤ ‖(etaQuotient N r ∣[k] γ) τ‖ ^ 23 := one_le_pow₀ h1.le
      nlinarith
    exact hpow_ge.trans hle1

end EtaQuotientsCore

/-! ### Section 3: Newman Modularity Theorem on `Γ₀(N)` (Even Exponents & General Quadratic Character) -/

section NewmanModularity

private lemma phi3_gamma0_linear :
    ∀ (N3 a b c0 d : ZMod 3), a * d - b * N3 * c0 = 1 →
      ∃ u v : ZMod 3, ∀ x y : ZMod 3, x * y = N3 →
        phi3 a (x * b) (y * c0) d = u * x + v * y := by decide

private lemma phi4_gamma0_linear :
    ∀ (N4 a b c0 d : ZMod 4), a * d - b * N4 * c0 = 1 →
      ∃ u v w : ZMod 4, (w = 0 ∨ w = 2) ∧ ∀ x y : ZMod 4, x * y = N4 →
        phi4 a (x * b) (y * c0) d = u * x + v * y + w := by decide

/-- Given `γ ∈ Γ₀(N)` and `δ ∣ N`, the matrix `γ_δ = [[a, δ b], [c / δ, d]] ∈ SL(2, ℤ)`. -/
private def gamma0ConjMat {N : ℕ} (γ : CongruenceSubgroup.Gamma0 N) {δ : ℕ} (hδ : δ ∣ N) :
    SL(2, ℤ) :=
  let hcN : (N : ℤ) ∣ γ.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
  let c0 : ℤ := γ.1 1 0 / N
  ⟨!![γ.1 0 0, (δ : ℤ) * γ.1 0 1; ((N / δ : ℕ) : ℤ) * c0, γ.1 1 1], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (δ : ℤ) * ((N / δ : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hδ
    have h2 : (N : ℤ) * c0 = γ.1 1 0 := Int.mul_ediv_cancel' hcN
    have hdet := γ.1.2
    rw [Matrix.det_fin_two] at hdet
    linear_combination hdet - γ.1 0 1 * h2 - γ.1 0 1 * c0 * h1⟩

private lemma etaSq_scale_slash_gamma0 {N : ℕ} (γ : CongruenceSubgroup.Gamma0 N)
    {δ : ℕ} (hδ : δ ∣ N) (hδpos : 0 < δ) (τ : ℍ) :
    ModularForm.eta ((δ : ℂ) * ((γ.1 • τ : ℍ) : ℂ)) ^ 2 =
      etaSqChar (gamma0ConjMat γ hδ) * denom (mapGL ℝ γ.1) τ *
        ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ 2 := by
  let τδ : ℍ := ⟨(δ : ℂ) * (τ : ℂ), by
    have : (0 : ℝ) < δ := Nat.cast_pos.mpr hδpos
    simp [this, τ.im_pos]⟩
  have hγδ := congrFun (etaSq_slash_SL2Z (gamma0ConjMat γ hδ)) τδ
  rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg_one] at hγδ
  have hcN : (N : ℤ) ∣ γ.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
  have hc_eq : (δ : ℂ) * ((((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N) : ℤ) : ℂ) = (γ.1 1 0 : ℂ) := by
    have h1 : (δ : ℤ) * ((N / δ : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hδ
    have h2 : (N : ℤ) * (γ.1 1 0 / N) = γ.1 1 0 := Int.mul_ediv_cancel' hcN
    have h3 : (δ : ℤ) * (((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N)) = γ.1 1 0 := by
      rw [← mul_assoc, h1, h2]
    exact_mod_cast h3
  have hden_eq : denom (mapGL ℝ (gamma0ConjMat γ hδ)) τδ = denom (mapGL ℝ γ.1) τ := by
    change (((((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N) : ℤ) : ℝ) : ℂ) * ((δ : ℂ) * (τ : ℂ)) +
        ((γ.1 1 1 : ℝ) : ℂ) =
      ((γ.1 1 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 1 1 : ℝ) : ℂ)
    simp only [Complex.ofReal_intCast]
    linear_combination (τ : ℂ) * hc_eq
  have hsmul_eq : ((gamma0ConjMat γ hδ • τδ : ℍ) : ℂ) = (δ : ℂ) * ((γ.1 • τ : ℍ) : ℂ) := by
    change ((mapGL ℝ (gamma0ConjMat γ hδ) • τδ : ℍ) : ℂ) = (δ : ℂ) * ((mapGL ℝ γ.1 • τ : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_smul_of_det_pos (by simp), UpperHalfPlane.coe_smul_of_det_pos (by simp),
      hden_eq]
    have hnum : UpperHalfPlane.num (mapGL ℝ (gamma0ConjMat γ hδ)) τδ =
        (δ : ℂ) * UpperHalfPlane.num (mapGL ℝ γ.1) τ := by
      change ((γ.1 0 0 : ℝ) : ℂ) * ((δ : ℂ) * (τ : ℂ)) + ((((δ : ℤ) * γ.1 0 1 : ℤ) : ℝ) : ℂ) =
        (δ : ℂ) * (((γ.1 0 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 0 1 : ℝ) : ℂ))
      push_cast; ring
    rw [hnum, mul_div_assoc]
  have hden_ne : denom (mapGL ℝ γ.1) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  change ModularForm.eta (((gamma0ConjMat γ hδ • τδ : ℍ) : ℂ)) ^ 2 *
      (denom (mapGL ℝ (gamma0ConjMat γ hδ)) τδ)⁻¹ =
    etaSqChar (gamma0ConjMat γ hδ) * ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ 2 at hγδ
  rw [hden_eq, hsmul_eq] at hγδ
  have hmul := congrArg (· * denom (mapGL ℝ γ.1) τ) hγδ
  rw [mul_assoc, inv_mul_cancel₀ hden_ne, mul_one] at hmul
  linear_combination hmul

/-- **Newman Transformation Theorem for Even-Exponent `η`-Quotients**:
For `N ≥ 1` and `m : ℕ → ℤ` with even weight `k = ∑_{δ ∣ N} m δ`:
if `12 ∣ ∑_{δ ∣ N} δ * m δ` and `12 ∣ ∑_{δ ∣ N} (N / δ) * m δ`,
then `etaQuotient N (fun δ ↦ 2 * m δ)` is strictly `Γ₀(N)`-invariant of weight `k`! -/
theorem etaQuotient_even_slash_gamma0 {N : ℕ} [NeZero N] {m : ℕ → ℤ} {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, m δ = k)
    (hk_even : Even k)
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * m δ)
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * m δ)
    (γ : CongruenceSubgroup.Gamma0 N) :
    etaQuotient N (fun δ ↦ 2 * m δ) ∣[k] γ.1 = etaQuotient N (fun δ ↦ 2 * m δ) := by
  ext τ
  rw [SL_slash_apply]
  have hden_ne : denom (mapGL ℝ γ.1) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  have hfac : ∀ δ : { x // x ∈ N.divisors },
      ModularForm.eta ((δ.1 : ℂ) * ((γ.1 • τ : ℍ) : ℂ)) ^ (2 * m δ.1) =
        (etaSqChar (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2)) ^ (m δ.1)) *
          (denom (mapGL ℝ γ.1) τ ^ (m δ.1)) *
          ModularForm.eta ((δ.1 : ℂ) * (τ : ℂ)) ^ (2 * m δ.1) := by
    intro δ
    rw [_root_.zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast,
      etaSq_scale_slash_gamma0 γ (Nat.dvd_of_mem_divisors δ.2) (Nat.pos_of_mem_divisors δ.2) τ,
      mul_zpow, mul_zpow, ← zpow_natCast, ← _root_.zpow_mul]
  change (∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * ((γ.1 • τ : ℍ) : ℂ)) ^ (2 * m δ)) *
      denom (mapGL ℝ γ.1) τ ^ (-k) =
    ∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (2 * m δ)
  have hprod : ∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * ((γ.1 • τ : ℍ) : ℂ)) ^ (2 * m δ) =
      (∏ δ ∈ N.divisors.attach,
          etaSqChar (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2)) ^ (m δ.1)) *
        (∏ δ ∈ N.divisors, denom (mapGL ℝ γ.1) τ ^ (m δ)) *
        (∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (2 * m δ)) := by
    rw [← Finset.prod_attach N.divisors,
      ← Finset.prod_attach N.divisors (fun d ↦ denom (mapGL ℝ γ.1) τ ^ (m d)),
      ← Finset.prod_attach N.divisors (fun d ↦ ModularForm.eta ((d : ℂ) * (τ : ℂ)) ^ (2 * m d))]
    simp_rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun δ _ ↦ hfac δ
  rw [hprod]
  have hden_cancel : (∏ δ ∈ N.divisors, denom (mapGL ℝ γ.1) τ ^ (m δ)) *
      denom (mapGL ℝ γ.1) τ ^ (-k) = 1 := by
    rw [prod_zpow_eq_zpow_sum _ hden_ne, hk, ← zpow_add₀ hden_ne, add_neg_cancel, zpow_zero]
  have hchar_one : ∏ δ ∈ N.divisors.attach,
      etaSqChar (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2)) ^ (m δ.1) = 1 := by
    have hcN : (N : ℤ) ∣ γ.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
    let c0 : ℤ := γ.1 1 0 / N
    have hdet_c0 : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * (N : ℤ) * c0 = 1 := by
      have hdet := γ.1.2
      rw [Matrix.det_fin_two] at hdet
      have hc : (N : ℤ) * c0 = γ.1 1 0 := Int.mul_ediv_cancel' hcN
      linear_combination hdet - γ.1 0 1 * hc
    have hsplit : ∏ δ ∈ N.divisors.attach,
        etaSqChar (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2)) ^ (m δ.1) =
        (∏ δ ∈ N.divisors.attach,
          (zeta3 ^ (phi3SL (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2))).val) ^ (m δ.1)) *
        (∏ δ ∈ N.divisors.attach,
          ((-Complex.I) ^ (phi4SL (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2))).val) ^ (m δ.1)) := by
      simp_rw [etaSqChar, mul_zpow, Finset.prod_mul_distrib]
    rw [hsplit]
    have hpart3 : ∏ δ ∈ N.divisors.attach,
        (zeta3 ^ (phi3SL (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2))).val) ^ (m δ.1) = 1 := by
      have hdet3 : (γ.1 0 0 : ZMod 3) * (γ.1 1 1 : ZMod 3) -
          (γ.1 0 1 : ZMod 3) * (N : ZMod 3) * (c0 : ZMod 3) = 1 := by
        simpa using congrArg (Int.cast : ℤ → ZMod 3) hdet_c0
      obtain ⟨u3, v3, huv3⟩ := phi3_gamma0_linear (N : ZMod 3) (γ.1 0 0) (γ.1 0 1) c0 (γ.1 1 1) hdet3
      have hsum3 : (((∑ δ ∈ N.divisors.attach,
          ((phi3SL (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2))).val : ℤ) * m δ.1) : ℤ) : ZMod 3) = 0 := by
        have hterm : ∀ δ : { x // x ∈ N.divisors },
            ((phi3SL (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2))).val : ZMod 3) =
              u3 * (δ.1 : ZMod 3) + v3 * ((N / δ.1 : ℕ) : ZMod 3) := by
          intro δ
          rw [ZMod.natCast_zmod_val]
          have hxy : (δ.1 : ZMod 3) * ((N / δ.1 : ℕ) : ZMod 3) = (N : ZMod 3) := by
            rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors δ.2)]
          have hlin := huv3 (δ.1 : ZMod 3) ((N / δ.1 : ℕ) : ZMod 3) hxy
          simpa only [phi3SL, gamma0ConjMat, c0, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_mul, Int.cast_natCast] using hlin
        rw [Int.cast_sum]
        calc ∑ δ ∈ N.divisors.attach,
              ((((phi3SL (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2))).val : ℤ) * m δ.1 : ℤ) : ZMod 3)
            = ∑ δ ∈ N.divisors.attach,
                (u3 * (δ.1 : ZMod 3) + v3 * ((N / δ.1 : ℕ) : ZMod 3)) * (m δ.1 : ZMod 3) :=
              Finset.sum_congr rfl fun δ _ ↦ by
                rw [Int.cast_mul, Int.cast_natCast, hterm δ]
          _ = u3 * (∑ δ ∈ N.divisors, (δ : ℤ) * m δ : ℤ) +
              v3 * (∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * m δ : ℤ) := by
              simp only [add_mul, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul,
                Int.cast_natCast, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_attach N.divisors (fun d ↦ u3 * ((d : ZMod 3) * (m d : ZMod 3))),
                Finset.sum_attach N.divisors (fun d ↦ v3 * (((N / d : ℕ) : ZMod 3) * (m d : ZMod 3)))]
          _ = 0 := by
              rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ((by decide : (3 : ℤ) ∣ 12).trans h1),
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ((by decide : (3 : ℤ) ∣ 12).trans h2)]
              simp
      obtain ⟨q3, hq3⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hsum3
      simp_rw [← zpow_natCast, ← _root_.zpow_mul, prod_zpow_eq_zpow_sum _ zeta3_ne_zero]
      rw [hq3, _root_.zpow_mul, zpow_natCast, zeta3_pow_three, _root_.one_zpow]
    have hpart4 : ∏ δ ∈ N.divisors.attach,
        ((-Complex.I) ^ (phi4SL (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2))).val) ^ (m δ.1) = 1 := by
      have hdet4 : (γ.1 0 0 : ZMod 4) * (γ.1 1 1 : ZMod 4) -
          (γ.1 0 1 : ZMod 4) * (N : ZMod 4) * (c0 : ZMod 4) = 1 := by
        simpa using congrArg (Int.cast : ℤ → ZMod 4) hdet_c0
      obtain ⟨u4, v4, w4, hw4, huv4⟩ :=
        phi4_gamma0_linear (N : ZMod 4) (γ.1 0 0) (γ.1 0 1) c0 (γ.1 1 1) hdet4
      have hsum4 : (((∑ δ ∈ N.divisors.attach,
          ((phi4SL (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2))).val : ℤ) * m δ.1) : ℤ) : ZMod 4) = 0 := by
        have hterm : ∀ δ : { x // x ∈ N.divisors },
            ((phi4SL (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2))).val : ZMod 4) =
              u4 * (δ.1 : ZMod 4) + v4 * ((N / δ.1 : ℕ) : ZMod 4) + w4 := by
          intro δ
          rw [ZMod.natCast_zmod_val]
          have hxy : (δ.1 : ZMod 4) * ((N / δ.1 : ℕ) : ZMod 4) = (N : ZMod 4) := by
            rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors δ.2)]
          have hlin := huv4 (δ.1 : ZMod 4) ((N / δ.1 : ℕ) : ZMod 4) hxy
          simpa only [phi4SL, gamma0ConjMat, c0, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_mul, Int.cast_natCast] using hlin
        rw [Int.cast_sum]
        calc ∑ δ ∈ N.divisors.attach,
              ((((phi4SL (gamma0ConjMat γ (Nat.dvd_of_mem_divisors δ.2))).val : ℤ) * m δ.1 : ℤ) : ZMod 4)
            = ∑ δ ∈ N.divisors.attach,
                (u4 * (δ.1 : ZMod 4) + v4 * ((N / δ.1 : ℕ) : ZMod 4) + w4) * (m δ.1 : ZMod 4) :=
              Finset.sum_congr rfl fun δ _ ↦ by
                rw [Int.cast_mul, Int.cast_natCast, hterm δ]
          _ = u4 * (∑ δ ∈ N.divisors, (δ : ℤ) * m δ : ℤ) +
              v4 * (∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * m δ : ℤ) +
              w4 * (k : ZMod 4) := by
              rw [← hk]
              simp only [add_mul, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul,
                Int.cast_natCast, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_attach N.divisors (fun d ↦ u4 * ((d : ZMod 4) * (m d : ZMod 4))),
                Finset.sum_attach N.divisors (fun d ↦ v4 * (((N / d : ℕ) : ZMod 4) * (m d : ZMod 4))),
                Finset.sum_attach N.divisors (fun d ↦ w4 * (m d : ZMod 4))]
          _ = 0 := by
              rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ((by decide : (4 : ℤ) ∣ 12).trans h1),
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ((by decide : (4 : ℤ) ∣ 12).trans h2)]
              obtain ⟨k', rfl⟩ := hk_even
              rcases hw4 with rfl | rfl
              · simp
              · push_cast
                have h22 : (2 : ZMod 4) * ((k' : ZMod 4) + (k' : ZMod 4)) = 0 := by
                  rw [← two_mul, ← mul_assoc]
                  have : (2 : ZMod 4) * 2 = 0 := by decide
                  rw [this, zero_mul]
                simpa using h22
      obtain ⟨q4, hq4⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hsum4
      simp_rw [← zpow_natCast, ← _root_.zpow_mul,
        prod_zpow_eq_zpow_sum _ (neg_ne_zero.mpr Complex.I_ne_zero)]
      rw [hq4, _root_.zpow_mul, zpow_natCast, negI_pow_four, _root_.one_zpow]
    rw [hpart3, hpart4, mul_one]
  rw [hchar_one, one_mul]
  calc ((∏ δ ∈ N.divisors, denom (mapGL ℝ γ.1) τ ^ (m δ)) *
          ∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (2 * m δ)) *
        denom (mapGL ℝ γ.1) τ ^ (-k)
      = ((∏ δ ∈ N.divisors, denom (mapGL ℝ γ.1) τ ^ (m δ)) * denom (mapGL ℝ γ.1) τ ^ (-k)) *
          ∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (2 * m δ) := by ring
    _ = ∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (2 * m δ) := by
          rw [hden_cancel, one_mul]

/-- **Bundled `ModularForm` Constructor for Even-Exponent Newman-Admissible `η`-Quotients**:
produces `ModularForm (CongruenceSubgroup.Gamma0 N) k` directly! -/
noncomputable def etaQuotientMF {N : ℕ} [NeZero N] (m : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, m δ = k) (hk_even : Even k)
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * m δ)
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * m δ)
    (hcusp : ∀ c ∈ N.divisors, 0 ≤ etaCuspVal24N N (fun δ ↦ 2 * m δ) c) :
    ModularForm (CongruenceSubgroup.Gamma0 N) k where
  toFun := etaQuotient N (fun δ ↦ 2 * m δ)
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact etaQuotient_even_slash_gamma0 hk hk_even h1 h2 ⟨γ, hγ⟩
  holo' := etaQuotient_mdifferentiable N (fun δ ↦ 2 * m δ)
  bdd_at_cusps' := fun {c} hc ↦ by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    exact etaQuotient_cusp_bdd (by rw [← Finset.mul_sum, hk]) hcusp γ

@[simp]
theorem coe_etaQuotientMF {N : ℕ} [NeZero N] (m : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, m δ = k) (hk_even : Even k)
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * m δ)
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * m δ)
    (hcusp : ∀ c ∈ N.divisors, 0 ≤ etaCuspVal24N N (fun δ ↦ 2 * m δ) c) :
    (etaQuotientMF m hk hk_even h1 h2 hcusp : ℍ → ℂ) = etaQuotient N (fun δ ↦ 2 * m δ) := rfl

/-- **General Quadratic-Character Newman Theorem (Arbitrary `r : ℕ → ℤ`, Even OR Odd Exponents!)**:
If `N ≥ 1`, `∑_{δ ∣ N} r δ = 2 k`, `24 ∣ ∑ δ r δ`, and `24 ∣ ∑ (N/δ) r δ`, then there exists a
quadratic character `χ : Γ₀(N) →* ℂˣ` (`(χ γ)^2 = 1`, `χ T = 1`) such that
`etaQuotient N r ∣[k] γ = (χ γ : ℂ) • etaQuotient N r` for all `γ ∈ Γ₀(N)`! -/
theorem etaQuotient_char_of_newman {N : ℕ} [NeZero N] {r : ℕ → ℤ} {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ) :
    ∃ χ : CongruenceSubgroup.Gamma0 N →* ℂˣ,
      (∀ γ, χ γ ^ 2 = 1) ∧
      χ ⟨ModularGroup.T, T_mem_gamma0 N⟩ = 1 ∧
      ∀ γ : CongruenceSubgroup.Gamma0 N,
        etaQuotient N r ∣[k] γ.1 = (χ γ : ℂ) • etaQuotient N r := by
  have h1_12 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ := (by decide : (12 : ℤ) ∣ 24).trans h1
  have h2_12 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ :=
    (by decide : (12 : ℤ) ∣ 24).trans h2
  have hsq_eq : (etaQuotient N r) ^ 2 = etaQuotient N (fun δ ↦ 2 * r δ) := by
    ext τ
    simp only [Pi.pow_apply, etaQuotient, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun δ _ ↦ ?_
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm (r δ)]; norm_cast
  have hsq_inv : ∀ γ : CongruenceSubgroup.Gamma0 N,
      ((etaQuotient N r) ∣[k] γ.1) ^ 2 = (etaQuotient N r) ^ 2 := by
    intro γ
    rw [← pow_slash_SL2 2 k (etaQuotient N r) γ.1, hsq_eq]
    simpa using etaQuotient_even_slash_gamma0 hk ⟨k, by ring⟩ h1_12 h2_12 γ
  have hconst : ∀ γ : CongruenceSubgroup.Gamma0 N,
      ∃ s : ℂ, s ^ 2 = 1 ∧ etaQuotient N r ∣[k] γ.1 = s • etaQuotient N r := by
    intro γ
    let g : ℍ → ℂ := fun τ ↦ (etaQuotient N r ∣[k] γ.1) τ / etaQuotient N r τ
    have hg_sq : ∀ τ : ℍ, g τ ^ 2 = 1 := fun τ ↦ by
      dsimp only [g]
      rw [div_pow, show ((etaQuotient N r ∣[k] γ.1) τ) ^ 2 = (etaQuotient N r τ) ^ 2 from
        congrFun (hsq_inv γ) τ, div_self (pow_ne_zero 2 (etaQuotient_ne_zero r τ))]
    have hg_cont : Continuous g :=
      ((etaQuotient_mdifferentiable N r).slash k γ.1).continuous.div
        (etaQuotient_mdifferentiable N r).continuous (etaQuotient_ne_zero r)
    have hval : ∀ τ : ℍ, g τ = g UpperHalfPlane.I := by
      have hmem : ∀ τ : ℍ, g τ = 1 ∨ g τ = -1 := fun τ ↦ sq_eq_one_iff.mp (hg_sq τ)
      let S : Set ℍ := {τ | g τ = g UpperHalfPlane.I}
      have hS_closed : IsClosed S := isClosed_eq hg_cont continuous_const
      have hS_open : IsOpen S := by
        have hcomp : S = g ⁻¹' Metric.ball (g UpperHalfPlane.I) 1 := by
          ext τ
          simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, Complex.dist_eq]
          constructor
          · intro h; rw [h, sub_self, norm_zero]; exact zero_lt_one
          · intro hlt
            rcases hmem τ with h1 | h1 <;> rcases hmem UpperHalfPlane.I with h2 | h2
            · rw [h1, h2]
            · exfalso; rw [h1, h2] at hlt; norm_num at hlt
            · exfalso; rw [h1, h2] at hlt; norm_num at hlt
            · rw [h1, h2]
        rw [hcomp]
        exact Metric.isOpen_ball.preimage hg_cont
      have hS_univ : S = Set.univ :=
        IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨UpperHalfPlane.I, rfl⟩
      intro τ
      have hτ : τ ∈ S := by rw [hS_univ]; trivial
      exact hτ
    refine ⟨g UpperHalfPlane.I, hg_sq UpperHalfPlane.I, ?_⟩
    ext τ
    rw [Pi.smul_apply, smul_eq_mul, ← hval τ]
    exact (div_mul_cancel₀ _ (etaQuotient_ne_zero r τ)).symm
  choose s hs_sq hs_eq using hconst
  have hs_ne : ∀ γ, s γ ≠ 0 := fun γ h0 ↦ by
    have := hs_sq γ; rw [h0, zero_pow (by decide)] at this; exact zero_ne_one this
  let χ : CongruenceSubgroup.Gamma0 N →* ℂˣ :=
    { toFun := fun γ ↦ Units.mk0 (s γ) (hs_ne γ)
      map_one' := by
        apply Units.ext
        have h1 := congrFun (hs_eq 1) UpperHalfPlane.I
        simp only [Subgroup.coe_one, SlashAction.slash_one, Pi.smul_apply, smul_eq_mul] at h1
        exact mul_right_cancel₀ (etaQuotient_ne_zero r UpperHalfPlane.I)
          (by simpa [one_mul] using h1.symm)
      map_mul' := fun γ₁ γ₂ ↦ by
        apply Units.ext
        have h1 := hs_eq (γ₁ * γ₂)
        rw [Subgroup.coe_mul, SlashAction.slash_mul, hs_eq γ₁, SL_smul_slash, hs_eq γ₂,
          smul_smul] at h1
        have hI := congrFun h1 UpperHalfPlane.I
        simp only [Pi.smul_apply, smul_eq_mul] at hI
        exact mul_right_cancel₀ (etaQuotient_ne_zero r UpperHalfPlane.I)
          (by simpa [mul_comm] using hI.symm) }
  refine ⟨χ, fun γ ↦ Units.ext (hs_sq γ), ?_, fun γ ↦ hs_eq γ⟩
  apply Units.ext
  change s ⟨ModularGroup.T, T_mem_gamma0 N⟩ = 1
  have hT_eq : etaQuotient N r ∣[k] ModularGroup.T = etaQuotient N r := by
    ext τ
    rw [SL_slash_apply, modular_T_smul]
    have hden : denom (Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) τ = 1 := by
      simp [denom, ModularGroup.T]
    rw [hden, _root_.one_zpow, mul_one]
    change ∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ)) ^ (r δ) =
      ∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (r δ)
    have hstep : ∀ δ ∈ N.divisors,
        ModularForm.eta ((δ : ℂ) * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ)) ^ (r δ) =
          Complex.exp (2 * ↑Real.pi * Complex.I / 24 * ((δ : ℤ) * r δ : ℤ)) *
            ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (r δ) := by
      intro δ _
      have hq1 : Function.Periodic.qParam 1 ((δ : ℂ) * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ)) =
          Function.Periodic.qParam 1 ((δ : ℂ) * (τ : ℂ)) := by
        simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, Complex.ofReal_one, div_one]
        rw [show 2 * ↑Real.pi * Complex.I * ((δ : ℂ) * (1 + (τ : ℂ))) =
            2 * ↑Real.pi * Complex.I * ((δ : ℂ) * (τ : ℂ)) +
              (δ : ℕ) * (2 * ↑Real.pi * Complex.I) by ring,
          Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
      have hq24 : Function.Periodic.qParam 24 ((δ : ℂ) * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ)) =
          Complex.exp (2 * ↑Real.pi * Complex.I / 24 * (δ : ℂ)) *
            Function.Periodic.qParam 24 ((δ : ℂ) * (τ : ℂ)) := by
        simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, Complex.ofReal_one,
          Complex.ofReal_ofNat, ← Complex.exp_add]
        congr 1; ring
      simp only [ModularForm.eta, ModularForm.eta_q, hq1, hq24, mul_zpow, mul_assoc]
      congr 1; rw [← Complex.exp_int_mul]; congr 1; rw [Int.cast_mul, Int.cast_natCast]; ring
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum]
    obtain ⟨v, hv⟩ := h1
    have hsum_cast : (∑ δ ∈ N.divisors, (((δ : ℤ) * r δ : ℤ) : ℂ)) = (24 * v : ℂ) := by
      exact_mod_cast hv
    rw [hsum_cast, show 2 * ↑Real.pi * Complex.I / 24 * (24 * (v : ℂ)) =
        (v : ℤ) * (2 * ↑Real.pi * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow, one_mul]
  have hI := congrFun ((hs_eq ⟨ModularGroup.T, T_mem_gamma0 N⟩).symm.trans hT_eq) UpperHalfPlane.I
  simp only [Pi.smul_apply, smul_eq_mul] at hI
  exact mul_right_cancel₀ (etaQuotient_ne_zero r UpperHalfPlane.I) (by simpa [one_mul] using hI)

end NewmanModularity

/-! ### Section 4: Formal `q`-Expansion Bridge (`qExpansion_etaQuotient_eq_eulerProd`) -/

section FormalBridge

/-- The unit `(X^δ; X^δ)_∞ ∈ (R⟦X⟧)ˣ` for `δ ≠ 0`. -/
noncomputable def eulerProdUnit (R : Type*) [CommRing R] {δ : ℕ} (hδ : δ ≠ 0) : (R⟦X⟧)ˣ :=
  (isUnit_eulerProdPow R hδ).unit

@[simp]
theorem coe_eulerProdUnit (R : Type*) [CommRing R] {δ : ℕ} (hδ : δ ≠ 0) :
    (eulerProdUnit R hδ : R⟦X⟧) = eulerProdPow R δ :=
  IsUnit.unit_spec _

/-- The formal infinite product `∏_{δ ∣ N} (X^δ; X^δ)_∞^{r δ}` in `R⟦X⟧` over any `[CommRing R]`. -/
noncomputable def etaFormalProd (R : Type*) [CommRing R] (N : ℕ) (r : ℕ → ℤ) : R⟦X⟧ :=
  ∏ δ ∈ N.divisors,
    if h : δ = 0 then 1 else ((eulerProdUnit R h ^ r δ : (R⟦X⟧)ˣ) : R⟦X⟧)

theorem map_etaFormalProd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (N : ℕ) (r : ℕ → ℤ) :
    PowerSeries.map φ (etaFormalProd R N r) = etaFormalProd S N r := by
  simp only [etaFormalProd, map_prod]
  refine Finset.prod_congr rfl fun δ _ ↦ ?_
  split_ifs with h
  · simp
  · have hunit : Units.map (PowerSeries.map φ).toMonoidHom (eulerProdUnit R h) =
        eulerProdUnit S h := by
      apply Units.ext
      simp [map_eulerProdPow]
    rw [← hunit, ← map_zpow]
    rfl

private lemma isUnit_finset_prod {M : Type*} [CommMonoid M] {ι : Type*} (s : Finset ι)
    (f : ι → M) (h : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem isUnit_etaFormalProd (R : Type*) [CommRing R] (N : ℕ) (r : ℕ → ℤ) :
    IsUnit (etaFormalProd R N r) := by
  rw [etaFormalProd]
  refine isUnit_finset_prod _ _ fun δ _ ↦ ?_
  split_ifs with h
  · exact isUnit_one
  · exact Units.isUnit _

private lemma tendsto_eulerFunction_zero :
    Tendsto (fun q : ℂ ↦ eulerFunction q) (𝓝 0) (𝓝 1) := by
  have hcont : ContinuousOn (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (Metric.ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have h1 : Tendsto (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    simpa [tprod_one] using (hcont.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto
  refine h1.congr' ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  exact (eulerFunction_eq_tprod (by simpa [Metric.mem_ball, dist_zero_right] using hq)).symm

private lemma mdiff_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, MDiff (F i)) : MDiff (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact mdifferentiable_const (c := (1 : ℂ))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma isBoundedAtImInfty_pow_aux {F : ℍ → ℂ} (hF : IsBoundedAtImInfty F) (m : ℕ) :
    IsBoundedAtImInfty (F ^ m) := by
  induction m with
  | zero => exact Filter.const_boundedAtFilter atImInfty (1 : ℂ)
  | succ m ihm => rw [pow_succ]; exact ihm.mul hF

private lemma isBoundedAtImInfty_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, IsBoundedAtImInfty (F i)) : IsBoundedAtImInfty (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.const_boundedAtFilter atImInfty (1 : ℂ)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_one {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, Tendsto (F i) atImInfty (𝓝 1)) :
    Tendsto (∏ i ∈ s, F i) atImInfty (𝓝 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tendsto_const_nhds
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    change Tendsto (fun x ↦ F a x * (∏ i ∈ s, F i) x) atImInfty (𝓝 1)
    simpa [mul_one] using
      (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma qExpansion_one_const : qExpansion 1 (1 : ℍ → ℂ) = 1 := by
  have hconst : cuspFunction 1 (1 : ℍ → ℂ) = fun _ : ℂ ↦ (1 : ℂ) := by
    ext q
    by_cases hq : q = 0
    · subst hq
      have h0 : cuspFunction 1 (1 : ℍ → ℂ) 0 = valueAtInfty (1 : ℍ → ℂ) :=
        cuspFunction_apply_zero one_pos
          (analyticAt_cuspFunction_zero one_pos (fun _ ↦ rfl) mdifferentiable_const
            (Filter.const_boundedAtFilter atImInfty (1 : ℂ)))
          (fun _ ↦ rfl)
      rw [h0]
      exact (tendsto_const_nhds (x := (1 : ℂ))).limUnder_eq
    · simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq]
  ext n
  rw [qExpansion_coeff, hconst, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n => rw [iteratedDeriv_succ']; simp [deriv_const']

private lemma qExpansion_pow_aux {F : ℍ → ℂ} (hper : Periodic (F ∘ ofComplex) 1)
    (hhol : MDiff F) (hbdd : IsBoundedAtImInfty F) (m : ℕ) :
    qExpansion 1 (F ^ m) = (qExpansion 1 F) ^ m := by
  induction m with
  | zero => simpa using qExpansion_one_const
  | succ m ihm =>
    have hperm : Periodic ((F ^ m) ∘ ofComplex) 1 := fun z ↦ by
      simpa [Function.comp_apply, Pi.pow_apply] using congrArg (· ^ m) (hper z)
    rw [pow_succ, pow_succ, UpperHalfPlane.qExpansion_mul
      (analyticAt_cuspFunction_zero one_pos hperm (hhol.pow m) (isBoundedAtImInfty_pow_aux hbdd m))
      (analyticAt_cuspFunction_zero one_pos hper hhol hbdd), ihm]

private lemma qExpansion_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hper : ∀ i ∈ s, Periodic (F i ∘ ofComplex) 1)
    (hhol : ∀ i ∈ s, MDiff (F i))
    (hbdd : ∀ i ∈ s, IsBoundedAtImInfty (F i)) :
    qExpansion 1 (∏ i ∈ s, F i) = ∏ i ∈ s, qExpansion 1 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using qExpansion_one_const
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hana : AnalyticAt ℂ (cuspFunction 1 (F a)) 0 :=
      analyticAt_cuspFunction_zero one_pos (hper a (Finset.mem_insert_self a s))
        (hhol a (Finset.mem_insert_self a s)) (hbdd a (Finset.mem_insert_self a s))
    have hpers : Periodic ((∏ i ∈ s, F i) ∘ ofComplex) 1 := fun z ↦ by
      simp only [Function.comp_apply, Finset.prod_apply]
      exact Finset.prod_congr rfl fun i hi ↦ hper i (Finset.mem_insert_of_mem hi) z
    have hans : AnalyticAt ℂ (cuspFunction 1 (∏ i ∈ s, F i)) 0 :=
      analyticAt_cuspFunction_zero one_pos hpers
        (mdiff_finset_prod s F fun i hi ↦ hhol i (Finset.mem_insert_of_mem hi))
        (isBoundedAtImInfty_finset_prod s F fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi))
    rw [UpperHalfPlane.qExpansion_mul hana hans,
      ih (fun i hi ↦ hper i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hhol i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi))]

private lemma eulerFn_props {δ : ℕ} (hδ : δ ≠ 0) :
    let f : ℍ → ℂ := fun τ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ δ)
    Periodic (f ∘ ofComplex) 1 ∧ MDiff f ∧ Tendsto f atImInfty (𝓝 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
      have hq : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
        simp [Function.Periodic.qParam, mul_add, Complex.exp_add]
      rw [hq]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  · rw [UpperHalfPlane.mdifferentiable_iff]
    have hd : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∏' n : ℕ, (1 - (Function.Periodic.qParam 1 z ^ δ) ^ (n + 1)))
        upperHalfPlaneSet :=
      ModularForm.differentiableOn_tprod_one_sub_pow.comp (by fun_prop) fun z hz ↦ by
        have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := by
          simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩
        simpa [Metric.mem_ball, dist_zero_right, norm_pow] using
          pow_lt_one₀ (norm_nonneg _) hq hδ
    refine hd.congr fun z hz ↦ ?_
    have hq : ‖Function.Periodic.qParam 1 z ^ δ‖ < 1 := by
      have h1 : ‖Function.Periodic.qParam 1 z‖ < 1 := by
        simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩
      simpa [norm_pow] using pow_lt_one₀ (norm_nonneg _) h1 hδ
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hz, eulerFunction_eq_tprod hq]
  · have hqpow : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ δ) atImInfty (𝓝 0) := by
      simpa [zero_pow hδ] using (UpperHalfPlane.qParam_tendsto_atImInfty one_pos).pow δ
    exact tendsto_eulerFunction_zero.comp hqpow

/-- `qExpansion 1 (fun τ ↦ eulerFunction (qParam 1 τ ^ δ)) = eulerProdPow ℂ δ` for `δ ≠ 0`. -/
theorem qExpansion_eulerFunction_pow {δ : ℕ} (hδ : δ ≠ 0) :
    qExpansion 1 (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ δ)) =
      eulerProdPow ℂ δ := by
  let f : ℍ → ℂ := fun τ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ δ)
  obtain ⟨hper, hhol, htend⟩ := eulerFn_props hδ
  have han : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    analyticAt_cuspFunction_zero one_pos hper hhol (htend.isBigO_one ℝ)
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ (eulerProdPow ℂ δ).coeff m • Function.Periodic.qParam 1 τ ^ m) (f τ) := by
    intro τ
    have hq : ‖Function.Periodic.qParam 1 τ ^ δ‖ < 1 := by
      have h1 : ‖Function.Periodic.qParam 1 τ‖ < 1 := by
        simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
      simpa [norm_pow] using pow_lt_one₀ (norm_nonneg _) h1 hδ
    have he : HasSum (fun n : ℕ ↦ (eulerProd ℂ).coeff n •
        Function.Periodic.qParam 1 τ ^ (δ * n)) (f τ) := by
      convert hasSum_eulerProd_eulerFunction hq using 1
      ext n
      rw [pow_mul, smul_eq_mul]
    refine (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ δ * n)
      (fun a b h ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hδ) h) ?_).mp ?_
    · intro m hm
      have hndvd : ¬ δ ∣ m := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
      rw [eulerProdPow_eq_expand ℂ hδ, PowerSeries.coeff_expand_of_not_dvd δ hδ _ hndvd, zero_smul]
    · convert he using 1
      ext n
      rw [Function.comp_apply, eulerProdPow_eq_expand ℂ hδ, PowerSeries.coeff_expand_mul]
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 f)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 f).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  have heq := h2.eq_formalMultilinearSeries h1
  ext m
  have hm := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) heq
  simpa [FormalMultilinearSeries.coeff_ofScalars] using hm

private lemma analyticAt_qParam_pow (v : ℕ) :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v)) 0 := by
  refine analyticAt_cuspFunction_zero one_pos ?_ ?_
    (((UpperHalfPlane.qParam_tendsto_atImInfty one_pos).pow v).isBigO_one ℝ)
  · intro z
    rw [Complex.ofReal_one]
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
      have hq1 : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
        simp [Function.Periodic.qParam, mul_add, Complex.exp_add]
      rw [hq1]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  · rw [UpperHalfPlane.mdifferentiable_iff]
    exact (show DifferentiableOn ℂ (fun z : ℂ ↦ Function.Periodic.qParam 1 z ^ v) upperHalfPlaneSet
      by fun_prop).congr fun z hz ↦ by simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-- `qExpansion 1 (fun τ ↦ qParam 1 τ ^ v) = X ^ v`. -/
theorem qExpansion_qParam_pow (v : ℕ) :
    qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) = (X : ℂ⟦X⟧) ^ v := by
  let f : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam 1 τ ^ v
  have han : AnalyticAt ℂ (cuspFunction 1 f) 0 := analyticAt_qParam_pow v
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ ((X : ℂ⟦X⟧) ^ v).coeff m • Function.Periodic.qParam 1 τ ^ m) (f τ) := by
    intro τ
    have hfun : (fun m : ℕ ↦ ((X : ℂ⟦X⟧) ^ v).coeff m • Function.Periodic.qParam 1 τ ^ m) =
        fun m : ℕ ↦ if m = v then Function.Periodic.qParam 1 τ ^ v else 0 := by
      ext m; rw [PowerSeries.coeff_X_pow]; split_ifs with h <;> simp [h]
    rw [hfun]; exact hasSum_ite_eq v (f τ)
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 f)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 f).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) (h2.eq_formalMultilinearSeries h1)

/-- **Analytic-to-Formal `q`-Expansion Bridge for Dedekind `η`-Quotients**:
If `N ≥ 1`, `r : ℕ → ℤ`, and `∑_{δ ∣ N} δ * r δ = 24 * v` with `v : ℕ`, then
`qExpansion 1 (etaQuotient N r) = X ^ v * etaFormalProd ℂ N r`! -/
theorem qExpansion_etaQuotient_eq_eulerProd {N : ℕ} [NeZero N] {r : ℕ → ℤ} {v : ℕ}
    (hv : ∑ δ ∈ N.divisors, (δ : ℤ) * r δ = 24 * (v : ℤ)) :
    qExpansion 1 (etaQuotient N r) = (X : ℂ⟦X⟧) ^ v * etaFormalProd ℂ N r := by
  let eFn (δ : ℕ) : ℍ → ℂ := fun τ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ δ)
  let D : ℍ → ℂ := ∏ δ ∈ N.divisors, (eFn δ) ^ ((-r δ).toNat)
  let P : ℍ → ℂ := ∏ δ ∈ N.divisors, (eFn δ) ^ ((r δ).toNat)
  have he_tprod : ∀ δ ∈ N.divisors, ∀ τ : ℍ,
      ∏' n : ℕ, (1 - ModularForm.eta_q n ((δ : ℂ) * (τ : ℂ))) = eFn δ τ := by
    intro δ hδ τ
    have hq : ‖Function.Periodic.qParam 1 τ ^ δ‖ < 1 := by
      have h1 : ‖Function.Periodic.qParam 1 τ‖ < 1 := by
        simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
      simpa [norm_pow] using pow_lt_one₀ (norm_nonneg _) h1 (Nat.pos_of_mem_divisors hδ).ne'
    have hqδ : Function.Periodic.qParam 1 ((δ : ℂ) * (τ : ℂ)) =
        Function.Periodic.qParam 1 τ ^ δ := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      congr 1; ring
    change _ = eulerFunction (Function.Periodic.qParam 1 τ ^ δ)
    rw [eulerFunction_eq_tprod hq]
    exact tprod_congr fun n ↦ by simp [ModularForm.eta_q, hqδ]
  have he_ne : ∀ δ ∈ N.divisors, ∀ τ : ℍ, eFn δ τ ≠ 0 := fun δ hδ τ ↦ by
    rw [← he_tprod δ hδ τ]
    have hδpos : (0 : ℝ) < δ := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hδ)
    exact ModularForm.eta_tprod_ne_zero (by simp [upperHalfPlaneSet, hδpos, τ.im_pos])
  have hpoint : etaQuotient N r * D = (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) * P := by
    ext τ
    simp only [Pi.mul_apply, etaQuotient, D, P, Finset.prod_apply, Pi.pow_apply]
    have hη_split : ∀ δ ∈ N.divisors,
        ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (r δ) =
          Function.Periodic.qParam 24 ((δ : ℂ) * (τ : ℂ)) ^ (r δ) * (eFn δ τ) ^ (r δ) :=
      fun δ hδ ↦ by rw [ModularForm.eta, he_tprod δ hδ τ, mul_zpow]
    rw [Finset.prod_congr rfl hη_split, Finset.prod_mul_distrib, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    · have hpre : ∀ δ ∈ N.divisors,
          Function.Periodic.qParam 24 ((δ : ℂ) * (τ : ℂ)) ^ (r δ) =
            Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 24 * ((δ : ℤ) * r δ : ℤ)) := by
        intro δ _
        simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, ← Complex.exp_int_mul]
        congr 1; push_cast; ring
      rw [Finset.prod_congr rfl hpre, ← Complex.exp_sum, ← Finset.mul_sum]
      have hsumC : (∑ δ ∈ N.divisors, (((δ : ℤ) * r δ : ℤ) : ℂ)) = 24 * (v : ℂ) := by
        exact_mod_cast hv
      rw [hsumC, Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      congr 1; ring
    · refine Finset.prod_congr rfl fun δ hδ ↦ ?_
      rw [← zpow_natCast, ← zpow_add₀ (he_ne δ hδ τ), ← zpow_natCast]
      congr 1; omega
  have hper_D : Periodic (D ∘ ofComplex) 1 := fun z ↦ by
    simp only [Function.comp_apply, D, Finset.prod_apply, Pi.pow_apply]
    exact Finset.prod_congr rfl fun δ hδ ↦
      congrArg (· ^ _) ((eulerFn_props (Nat.pos_of_mem_divisors hδ).ne').1 z)
  have hhol_D : MDiff D := mdiff_finset_prod N.divisors _ fun δ hδ ↦
    (eulerFn_props (Nat.pos_of_mem_divisors hδ).ne').2.1.pow _
  have htD : Tendsto D atImInfty (𝓝 1) := tendsto_finset_prod_one N.divisors _ fun δ hδ ↦ by
    change Tendsto (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ δ) ^ (-r δ).toNat)
      atImInfty (𝓝 1)
    simpa using (eulerFn_props (Nat.pos_of_mem_divisors hδ).ne').2.2.pow ((-r δ).toNat)
  have hper_P : Periodic (P ∘ ofComplex) 1 := fun z ↦ by
    simp only [Function.comp_apply, P, Finset.prod_apply, Pi.pow_apply]
    exact Finset.prod_congr rfl fun δ hδ ↦
      congrArg (· ^ _) ((eulerFn_props (Nat.pos_of_mem_divisors hδ).ne').1 z)
  have hhol_P : MDiff P := mdiff_finset_prod N.divisors _ fun δ hδ ↦
    (eulerFn_props (Nat.pos_of_mem_divisors hδ).ne').2.1.pow _
  have htP : Tendsto P atImInfty (𝓝 1) := tendsto_finset_prod_one N.divisors _ fun δ hδ ↦ by
    change Tendsto (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ δ) ^ (r δ).toNat)
      atImInfty (𝓝 1)
    simpa using (eulerFn_props (Nat.pos_of_mem_divisors hδ).ne').2.2.pow ((r δ).toNat)
  have hD_ne : ∀ τ : ℍ, D τ ≠ 0 := fun τ ↦ by
    simp only [D, Finset.prod_apply, Pi.pow_apply]
    exact Finset.prod_ne_zero_iff.mpr fun δ hδ ↦ pow_ne_zero _ (he_ne δ hδ τ)
  have hper_eta : Periodic (etaQuotient N r ∘ ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
      have h1 := congrFun hpoint ⟨z + 1, hz1⟩
      have h2 := congrFun hpoint ⟨z, hz⟩
      simp only [Pi.mul_apply] at h1 h2
      have hDz : D ⟨z + 1, hz1⟩ = D ⟨z, hz⟩ := by
        simpa [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
          using hper_D z
      have hPz : P ⟨z + 1, hz1⟩ = P ⟨z, hz⟩ := by
        simpa [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
          using hper_P z
      have hqz : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
        simp [Function.Periodic.qParam, mul_add, Complex.exp_add]
      rw [hDz, hPz, hqz] at h1
      exact mul_right_cancel₀ (hD_ne ⟨z, hz⟩) (h1.trans h2.symm)
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  have hbdd_eta : IsBoundedAtImInfty (etaQuotient N r) := by
    have ht_rhs : Tendsto (fun τ : ℍ ↦ (Function.Periodic.qParam 1 τ ^ v * P τ) / D τ)
        atImInfty (𝓝 ((0 : ℂ) ^ v * 1 / 1)) :=
      (((UpperHalfPlane.qParam_tendsto_atImInfty one_pos).pow v).mul htP).div htD one_ne_zero
    have heq_div : ∀ τ : ℍ, (Function.Periodic.qParam 1 τ ^ v * P τ) / D τ = etaQuotient N r τ := by
      intro τ
      have hp := congrFun hpoint τ
      simp only [Pi.mul_apply] at hp
      rw [← hp, mul_div_cancel_right₀ _ (hD_ne τ)]
    exact (ht_rhs.congr heq_div).isBigO_one ℝ
  have han_eta : AnalyticAt ℂ (cuspFunction 1 (etaQuotient N r)) 0 :=
    analyticAt_cuspFunction_zero one_pos hper_eta (etaQuotient_mdifferentiable N r) hbdd_eta
  have han_D : AnalyticAt ℂ (cuspFunction 1 D) 0 :=
    analyticAt_cuspFunction_zero one_pos hper_D hhol_D (htD.isBigO_one ℝ)
  have han_P : AnalyticAt ℂ (cuspFunction 1 P) 0 :=
    analyticAt_cuspFunction_zero one_pos hper_P hhol_P (htP.isBigO_one ℝ)
  have han_qv : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v)) 0 :=
    analyticAt_qParam_pow v
  have hq_prod_pow : ∀ (e : ℕ → ℕ),
      qExpansion 1 (∏ δ ∈ N.divisors, (eFn δ) ^ (e δ)) =
        ∏ δ ∈ N.divisors, (eulerProdPow ℂ δ) ^ (e δ) := by
    intro e
    rw [qExpansion_finset_prod N.divisors (fun δ ↦ (eFn δ) ^ (e δ))
      (fun δ hδ z ↦ by
        simpa [Function.comp_apply, Pi.pow_apply] using
          congrArg (· ^ _) ((eulerFn_props (Nat.pos_of_mem_divisors hδ).ne').1 z))
      (fun δ hδ ↦ (eulerFn_props (Nat.pos_of_mem_divisors hδ).ne').2.1.pow _)
      (fun δ hδ ↦ isBoundedAtImInfty_pow_aux
        ((eulerFn_props (Nat.pos_of_mem_divisors hδ).ne').2.2.isBigO_one ℝ) _)]
    refine Finset.prod_congr rfl fun δ hδ ↦ ?_
    have hδne := (Nat.pos_of_mem_divisors hδ).ne'
    rw [qExpansion_pow_aux (eulerFn_props hδne).1 (eulerFn_props hδne).2.1
      ((eulerFn_props hδne).2.2.isBigO_one ℝ), qExpansion_eulerFunction_pow hδne]
  have hq_D : qExpansion 1 D = ∏ δ ∈ N.divisors, (eulerProdPow ℂ δ) ^ ((-r δ).toNat) :=
    hq_prod_pow fun δ ↦ (-r δ).toNat
  have hq_P : qExpansion 1 P = ∏ δ ∈ N.divisors, (eulerProdPow ℂ δ) ^ ((r δ).toNat) :=
    hq_prod_pow fun δ ↦ (r δ).toNat
  have hmul_q : qExpansion 1 (etaQuotient N r) * qExpansion 1 D =
      ((X : ℂ⟦X⟧) ^ v * etaFormalProd ℂ N r) * qExpansion 1 D := by
    rw [← UpperHalfPlane.qExpansion_mul han_eta han_D, hpoint,
      UpperHalfPlane.qExpansion_mul han_qv han_P, qExpansion_qParam_pow, hq_P, hq_D, mul_assoc]
    congr 1
    rw [etaFormalProd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ hδ ↦ ?_
    have hδne : δ ≠ 0 := (Nat.pos_of_mem_divisors hδ).ne'
    rw [dite_eq_right hδne]
    have h1 : ((eulerProdUnit ℂ hδne ^ (r δ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
        (eulerProdPow ℂ δ) ^ ((-r δ).toNat) =
        ((eulerProdUnit ℂ hδne ^ (r δ) * eulerProdUnit ℂ hδne ^ ((-r δ).toNat : ℤ) : (ℂ⟦X⟧)ˣ) :
          ℂ⟦X⟧) := by
      rw [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]
    rw [h1, ← _root_.zpow_add, show r δ + ((-r δ).toNat : ℤ) = ((r δ).toNat : ℤ) by omega,
      zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]
  have hunitD : IsUnit (qExpansion 1 D) := by
    rw [hq_D]
    exact isUnit_finset_prod _ _ fun δ hδ ↦ (isUnit_eulerProdPow ℂ (Nat.pos_of_mem_divisors hδ).ne').pow _
  exact hunitD.mul_right_cancel hmul_q

end FormalBridge

end LostNotebook.Core.ModularSturm
