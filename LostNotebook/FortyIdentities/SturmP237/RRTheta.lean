/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP237.RepZ5
public import LostNotebook.FortyIdentities.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Analytic Rogers–Ramanujan Vector `(q^{-1/60} G(q), q^{11/60} H(q))ᵀ` on `ℍ`

Constructs the analytic Rogers–Ramanujan functions `rrG`, `rrH` on the upper half-plane `ℍ`
directly via Mathlib's two-variable Jacobi theta function `jacobiTheta₂` and Dedekind `η`:
* `rrTheta1 τ = exp(πi τ / 20) · jacobiTheta₂ (1/2 + τ/2) (5 τ)` (`= q^{1/40} G(q) f(-q)`)
* `rrTheta2 τ = exp(9πi τ / 20) · jacobiTheta₂ (1/2 + 3τ/2) (5 τ)` (`= q^{9/40} H(q) f(-q)`)
* `rrG τ = rrTheta1 τ / η(τ)` (`= q^{-1/60} G(q)`), `rrH τ = rrTheta2 τ / η(τ)` (`= q^{11/60} H(q)`).

Proves holomorphy on `ℍ` and the full `SL(2, ℤ)` vector transformation law `rrVec_slash_SL2Z`:
`rrVec (γ • τ) = etaSqChar γ ^ (-5 : ℤ) • (rho5 γ).mulVec (rrVec τ)`.
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm PowerSeries
open UpperHalfPlane hiding I
open LostNotebook LostNotebook.Core.ModularSturm
open scoped CongruenceSubgroup MatrixGroups Manifold Pointwise Real Topology

namespace LostNotebook.FortyIdentities.SturmP237

/-! ### Section 1: Analytic Rogers–Ramanujan Functions and Holomorphy -/

section Definitions

/-- Helper: `r • τ` as an element of `ℍ` for `r : ℕ`, `[NeZero r]`. -/
def scaleH (r : ℕ) [NeZero r] (τ : ℍ) : ℍ :=
  ⟨(r : ℂ) * (τ : ℂ), by
    have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
    simp [hr, τ.im_pos]⟩

@[simp]
theorem coe_scaleH (r : ℕ) [NeZero r] (τ : ℍ) : ((scaleH r τ : ℍ) : ℂ) = (r : ℂ) * (τ : ℂ) := rfl

/-- Helper: `τ + 1/2` as an element of `ℍ`. -/
noncomputable def shiftHalfH (τ : ℍ) : ℍ :=
  ⟨(τ : ℂ) + 1 / 2, by simp [τ.im_pos]⟩

@[simp]
theorem coe_shiftHalfH (τ : ℍ) : ((shiftHalfH τ : ℍ) : ℂ) = (τ : ℂ) + 1 / 2 := rfl

/-- Unnormalized holomorphic theta series `∑_{n ∈ ℤ} (-1)^n q^{n(5n+1)/2} = G(q) f(-q)`. -/
noncomputable def rrTheta1Hol (τ : ℍ) : ℂ :=
  jacobiTheta₂ (1 / 2 + (τ : ℂ) / 2) (5 * (τ : ℂ))

/-- Unnormalized holomorphic theta series `∑_{n ∈ ℤ} (-1)^n q^{n(5n+3)/2} = H(q) f(-q)`. -/
noncomputable def rrTheta2Hol (τ : ℍ) : ℂ :=
  jacobiTheta₂ (1 / 2 + 3 * (τ : ℂ) / 2) (5 * (τ : ℂ))

/-- `θ₁(τ) = exp(πi τ / 20) · jacobiTheta₂ (1/2 + τ/2) (5 τ) = q^{1/40} G(q) f(-q)`. -/
noncomputable def rrTheta1 (τ : ℍ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 20) * rrTheta1Hol τ

/-- `θ₂(τ) = exp(9πi τ / 20) · jacobiTheta₂ (1/2 + 3τ/2) (5 τ) = q^{9/40} H(q) f(-q)`. -/
noncomputable def rrTheta2 (τ : ℍ) : ℂ :=
  Complex.exp (9 * Real.pi * Complex.I * (τ : ℂ) / 20) * rrTheta2Hol τ

/-- Analytic Rogers–Ramanujan function `g(τ) = θ₁(τ) / η(τ) = q^{-1/60} G(q)`. -/
noncomputable def rrG (τ : ℍ) : ℂ := rrTheta1 τ / ModularForm.eta (τ : ℂ)

/-- Analytic Rogers–Ramanujan function `h(τ) = θ₂(τ) / η(τ) = q^{11/60} H(q)`. -/
noncomputable def rrH (τ : ℍ) : ℂ := rrTheta2 τ / ModularForm.eta (τ : ℂ)

/-- Holomorphic-at-`i∞` Rogers–Ramanujan function `G(q)` on `ℍ`. -/
noncomputable def rrG_hol (τ : ℍ) : ℂ :=
  rrTheta1Hol τ / eulerFunction (Function.Periodic.qParam 1 τ)

/-- Holomorphic-at-`i∞` Rogers–Ramanujan function `H(q)` on `ℍ`. -/
noncomputable def rrH_hol (τ : ℍ) : ℂ :=
  rrTheta2Hol τ / eulerFunction (Function.Periodic.qParam 1 τ)

/-- The 2-component Rogers–Ramanujan vector `v(τ) = ![rrG τ, rrH τ]`. -/
noncomputable def rrVec (τ : ℍ) : Fin 2 → ℂ := ![rrG τ, rrH τ]

theorem eulerFunction_qParam_ne_zero (τ : ℍ) :
    eulerFunction (Function.Periodic.qParam 1 τ) ≠ 0 := by
  have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 := by
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  rw [eulerFunction_eq_tprod hq]
  exact ModularForm.eta_tprod_ne_zero τ.im_pos

theorem eta_eq_qParam24_mul_eulerFunction (τ : ℍ) :
    ModularForm.eta (τ : ℂ) =
      Function.Periodic.qParam 24 (τ : ℂ) * eulerFunction (Function.Periodic.qParam 1 τ) := by
  have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 := by
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  rw [ModularForm.eta, eulerFunction_eq_tprod hq]

theorem rrG_eq_exp_mul_hol (τ : ℍ) :
    rrG τ = Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ) / 60)) * rrG_hol τ := by
  rw [rrG, rrTheta1, rrG_hol, eta_eq_qParam24_mul_eulerFunction]
  have hq24 : Function.Periodic.qParam 24 (τ : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 24) := by
    simp [Function.Periodic.qParam]
  rw [hq24]
  have hexp : Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20) /
      Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 24) =
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (τ : ℂ) / 60)) := by
    rw [← Complex.exp_sub]; congr 1; ring
  calc Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20) * rrTheta1Hol τ /
        (Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 24) *
          eulerFunction (Function.Periodic.qParam 1 τ))
      = (Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20) /
          Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 24)) *
        (rrTheta1Hol τ / eulerFunction (Function.Periodic.qParam 1 τ)) := by ring
    _ = _ := by rw [hexp]

theorem rrH_eq_exp_mul_hol (τ : ℍ) :
    rrH τ = Complex.exp (22 * Real.pi * Complex.I * (τ : ℂ) / 60) * rrH_hol τ := by
  rw [rrH, rrTheta2, rrH_hol, eta_eq_qParam24_mul_eulerFunction]
  have hq24 : Function.Periodic.qParam 24 (τ : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 24) := by
    simp [Function.Periodic.qParam]
  rw [hq24]
  have hexp : Complex.exp (9 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) /
      Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 24) =
      Complex.exp (22 * ↑Real.pi * Complex.I * (τ : ℂ) / 60) := by
    rw [← Complex.exp_sub]; congr 1; ring
  calc Complex.exp (9 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) * rrTheta2Hol τ /
        (Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 24) *
          eulerFunction (Function.Periodic.qParam 1 τ))
      = (Complex.exp (9 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) /
          Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 24)) *
        (rrTheta2Hol τ / eulerFunction (Function.Periodic.qParam 1 τ)) := by ring
    _ = _ := by rw [hexp]

private lemma differentiableOn_jacobi_linear (c : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ jacobiTheta₂ (1 / 2 + c * z / 2) (5 * z)) upperHalfPlaneSet := by
  intro z hz
  have h5z : 0 < (5 * z).im := by
    change 0 < z.im at hz
    simpa [mul_im] using mul_pos (by norm_num : (0 : ℝ) < 5) hz
  have hf : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2) (1 / 2 + c * z / 2, 5 * z) :=
    (hasFDerivAt_jacobiTheta₂ (1 / 2 + c * z / 2) h5z).differentiableAt
  have hg : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 + c * w / 2, 5 * w)) z := by fun_prop
  exact (hf.comp z hg).differentiableWithinAt

theorem rrTheta1Hol_mdiff : MDiff rrTheta1Hol := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (differentiableOn_jacobi_linear 1).congr fun z hz ↦ ?_
  simp [rrTheta1Hol, Function.comp_apply, ofComplex_apply_of_im_pos hz]

theorem rrTheta2Hol_mdiff : MDiff rrTheta2Hol := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (differentiableOn_jacobi_linear 3).congr fun z hz ↦ ?_
  simp [rrTheta2Hol, Function.comp_apply, ofComplex_apply_of_im_pos hz]

theorem rrG_mdiff : MDiff rrG := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (↑Real.pi * Complex.I * z / 20) *
        jacobiTheta₂ (1 / 2 + 1 * z / 2) (5 * z) / ModularForm.eta z) upperHalfPlaneSet := by
    refine ((DifferentiableOn.mul (by fun_prop) (differentiableOn_jacobi_linear 1)).div ?_ ?_)
    · intro z hz
      exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt
    · intro z hz
      exact ModularForm.eta_ne_zero hz
  refine h1.congr fun z hz ↦ ?_
  simp [rrG, rrTheta1, rrTheta1Hol, Function.comp_apply, ofComplex_apply_of_im_pos hz]

theorem rrH_mdiff : MDiff rrH := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (9 * ↑Real.pi * Complex.I * z / 20) *
        jacobiTheta₂ (1 / 2 + 3 * z / 2) (5 * z) / ModularForm.eta z) upperHalfPlaneSet := by
    refine ((DifferentiableOn.mul (by fun_prop) (differentiableOn_jacobi_linear 3)).div ?_ ?_)
    · intro z hz
      exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt
    · intro z hz
      exact ModularForm.eta_ne_zero hz
  refine h1.congr fun z hz ↦ ?_
  simp [rrH, rrTheta2, rrTheta2Hol, Function.comp_apply, ofComplex_apply_of_im_pos hz]

theorem rrG_hol_mdiff : MDiff rrG_hol := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have heul : DifferentiableOn ℂ (fun z : ℂ ↦ eulerFunction (Function.Periodic.qParam 1 z))
      upperHalfPlaneSet := by
    have hd : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∏' n : ℕ, (1 - Function.Periodic.qParam 1 z ^ (n + 1))) upperHalfPlaneSet :=
      ModularForm.differentiableOn_tprod_one_sub_pow.comp (by fun_prop) fun z hz ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩
    refine hd.congr fun z hz ↦ ?_
    exact eulerFunction_eq_tprod (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩)
  have hdiv := (differentiableOn_jacobi_linear 1).div heul fun z hz ↦
    eulerFunction_qParam_ne_zero ⟨z, hz⟩
  refine hdiv.congr fun z hz ↦ ?_
  simp [rrG_hol, rrTheta1Hol, Function.comp_apply, ofComplex_apply_of_im_pos hz]

theorem rrH_hol_mdiff : MDiff rrH_hol := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have heul : DifferentiableOn ℂ (fun z : ℂ ↦ eulerFunction (Function.Periodic.qParam 1 z))
      upperHalfPlaneSet := by
    have hd : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∏' n : ℕ, (1 - Function.Periodic.qParam 1 z ^ (n + 1))) upperHalfPlaneSet :=
      ModularForm.differentiableOn_tprod_one_sub_pow.comp (by fun_prop) fun z hz ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩
    refine hd.congr fun z hz ↦ ?_
    exact eulerFunction_eq_tprod (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩)
  have hdiv := (differentiableOn_jacobi_linear 3).div heul fun z hz ↦
    eulerFunction_qParam_ne_zero ⟨z, hz⟩
  refine hdiv.congr fun z hz ↦ ?_
  simp [rrH_hol, rrTheta2Hol, Function.comp_apply, ofComplex_apply_of_im_pos hz]

end Definitions

/-! ### Section 2: Exact `SL(2, ℤ)` Vector Transformation Law (`rrVec_slash_SL2Z`) -/

section SL2ZTransform

theorem rrTheta1Hol_add_one (τ : ℍ) :
    rrTheta1Hol (ModularGroup.T • τ) = rrTheta1Hol τ := by
  rw [modular_T_smul]
  simp only [rrTheta1Hol, UpperHalfPlane.coe_vadd, Complex.ofReal_one, jacobiTheta₂, jacobiTheta₂_term]
  refine tsum_congr fun n ↦ ?_
  have hexp : 2 * ↑Real.pi * Complex.I * (n : ℂ) * (1 / 2 + (1 + (τ : ℂ)) / 2) +
      ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (1 + (τ : ℂ))) =
      (2 * ↑Real.pi * Complex.I * (n : ℂ) * (1 / 2 + (τ : ℂ) / 2) +
        ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ))) +
      (((n * (5 * n + 1) / 2 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I)) := by
    have hev : (2 : ℤ) ∣ n * (5 * n + 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (5 * (k + k) + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (5 * k + 3), by ring⟩
    have hmul : (2 : ℂ) * ((n * (5 * n + 1) / 2 : ℤ) : ℂ) = (n : ℂ) * (5 * (n : ℂ) + 1) := by
      exact_mod_cast Int.mul_ediv_cancel' hev
    linear_combination (↑Real.pi * Complex.I) * hmul.symm
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem rrTheta2Hol_add_one (τ : ℍ) :
    rrTheta2Hol (ModularGroup.T • τ) = rrTheta2Hol τ := by
  rw [modular_T_smul]
  simp only [rrTheta2Hol, UpperHalfPlane.coe_vadd, Complex.ofReal_one, jacobiTheta₂, jacobiTheta₂_term]
  refine tsum_congr fun n ↦ ?_
  have hexp : 2 * ↑Real.pi * Complex.I * (n : ℂ) * (1 / 2 + 3 * (1 + (τ : ℂ)) / 2) +
      ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (1 + (τ : ℂ))) =
      (2 * ↑Real.pi * Complex.I * (n : ℂ) * (1 / 2 + 3 * (τ : ℂ) / 2) +
        ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ))) +
      (((n * (5 * n + 3) / 2 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I)) := by
    have hev : (2 : ℤ) ∣ n * (5 * n + 3) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (5 * (k + k) + 3), by ring⟩
      · exact ⟨(2 * k + 1) * (5 * k + 4), by ring⟩
    have hmul : (2 : ℂ) * ((n * (5 * n + 3) / 2 : ℤ) : ℂ) = (n : ℂ) * (5 * (n : ℂ) + 3) := by
      exact_mod_cast Int.mul_ediv_cancel' hev
    linear_combination (↑Real.pi * Complex.I) * hmul.symm
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem rrG_hol_T (τ : ℍ) : rrG_hol (ModularGroup.T • τ) = rrG_hol τ := by
  rw [rrG_hol, rrTheta1Hol_add_one, modular_T_smul]
  have hq : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = Function.Periodic.qParam 1 τ := by
    simp [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add]
  rw [hq]; rfl

theorem rrH_hol_T (τ : ℍ) : rrH_hol (ModularGroup.T • τ) = rrH_hol τ := by
  rw [rrH_hol, rrTheta2Hol_add_one, modular_T_smul]
  have hq : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = Function.Periodic.qParam 1 τ := by
    simp [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add]
  rw [hq]; rfl

theorem rrVec_T_slash (τ : ℍ) :
    rrVec (ModularGroup.T • τ) =
      etaSqChar ModularGroup.T ^ (-5 : ℤ) • (rho5 ModularGroup.T).mulVec (rrVec τ) := by
  obtain ⟨h00, h01, h10, h11⟩ := rho5_T_entries
  have hTchar : etaSqChar ModularGroup.T ^ (-5 : ℤ) =
      Complex.exp (-(10 * Real.pi * Complex.I / 12)) := by
    rw [etaSqChar_T, show (-5 : ℤ) = -((5 : ℕ) : ℤ) by decide, _root_.zpow_neg, zpow_natCast,
      ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; push_cast; ring
  ext i
  fin_cases i
  · simp only [Fin.mk_zero, rrVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h00, h01, zero_mul, add_zero, rrG_eq_exp_mul_hol, rrG_eq_exp_mul_hol, rrG_hol_T,
      modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, hTchar, Z5.zeta5C,
      ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · simp only [Fin.mk_one, rrVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h10, h11, zero_mul, zero_add, rrH_eq_exp_mul_hol, rrH_eq_exp_mul_hol, rrH_hol_T,
      modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, hTchar, Z5.zeta5C,
      ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- Square-root identity `((5 I) / τ)^(1/2) = √5 * √I / √τ` on `ℍ` (both have strictly positive Re). -/
private lemma cpow_five_I_div_eq (τ : ℍ) :
    (5 * Complex.I / (τ : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt 5 : ℂ) * Complex.sqrt Complex.I * (Complex.sqrt (τ : ℂ))⁻¹ := by
  have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hw_ne : 5 * Complex.I / (τ : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hτ_ne
  let w : ℂ := (5 * Complex.I / (τ : ℂ)) ^ (1 / 2 : ℂ)
  let v : ℂ := (Real.sqrt 5 : ℂ) * Complex.sqrt Complex.I * (Complex.sqrt (τ : ℂ))⁻¹
  have hsq : ∀ z : ℂ, z ≠ 0 → Complex.sqrt z ^ 2 = z := fun z hz ↦ by
    rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (Complex.log z * (2 : ℂ)⁻¹) = Complex.log z by push_cast; ring,
      Complex.exp_log hz]
  have hw_sq : w ^ 2 = 5 * Complex.I / (τ : ℂ) := by
    dsimp only [w]
    rw [Complex.cpow_def_of_ne_zero hw_ne, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (Complex.log _ * (1 / 2 : ℂ)) = Complex.log _ by push_cast; ring,
      Complex.exp_log hw_ne]
  have hv_sq : v ^ 2 = 5 * Complex.I / (τ : ℂ) := by
    dsimp only [v]
    rw [mul_pow, mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      hsq Complex.I Complex.I_ne_zero, hsq (τ : ℂ) hτ_ne]
    push_cast; ring
  have hw_re_pos : 0 < w.re := by
    have hre : 0 < (5 * Complex.I / (τ : ℂ)).re := by
      have heq : (5 * Complex.I / (τ : ℂ)).re = 5 * τ.im / Complex.normSq (τ : ℂ) := by
        rw [div_eq_mul_inv, mul_re, inv_re, inv_im]; simp; ring
      rw [heq]
      have h1 : 0 < τ.im := τ.im_pos
      have h2 : 0 < Complex.normSq (τ : ℂ) := Complex.normSq_pos.mpr hτ_ne
      positivity
    have harg : |(5 * Complex.I / (τ : ℂ)).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hhalf : |(5 * Complex.I / (τ : ℂ)).arg / 2| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.pi_pos]
    dsimp only [w]
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re]
    have him : (Complex.log (5 * Complex.I / (τ : ℂ)) * (1 / 2 : ℂ)).im =
        (5 * Complex.I / (τ : ℂ)).arg / 2 := by
      rw [mul_im, Complex.log_im]; simp [div_eq_mul_inv]
    rw [him]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hhalf))
  have hv_re_pos : 0 < v.re := by
    have hI_arg : (Complex.I : ℂ).arg = Real.pi / 2 := Complex.arg_I
    have hsqI_eq : Complex.sqrt Complex.I =
        Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
      rw [Complex.sqrt, Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log, hI_arg]
      simp only [norm_I, Real.log_one, Complex.ofReal_zero, zero_add]
      congr 1; push_cast; ring
    have hsqI_re : (Complex.sqrt Complex.I).re = Real.cos (Real.pi / 4) := by
      rw [hsqI_eq, Complex.exp_ofReal_mul_I_re]
    have hsqI_im : (Complex.sqrt Complex.I).im = Real.sin (Real.pi / 4) := by
      rw [hsqI_eq, Complex.exp_ofReal_mul_I_im]
    have hargτ : (τ : ℂ).arg ∈ Set.Ioo 0 Real.pi := by
      have hsin_pos : 0 < Real.sin (τ : ℂ).arg := by
        rw [Complex.sin_arg]
        exact div_pos τ.im_pos (norm_pos_iff.mpr hτ_ne)
      refine ⟨?_, ?_⟩
      · by_contra hle
        push Not at hle
        have hnp : Real.sin (τ : ℂ).arg ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg _).le
        linarith
      · rcases (Complex.arg_le_pi (τ : ℂ)).lt_or_eq with hlt | heq
        · exact hlt
        · rw [heq, Real.sin_pi] at hsin_pos
          linarith
    have hsqτ_re : 0 < (Complex.sqrt (τ : ℂ)).re := by
      rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hτ_ne, Complex.exp_re]
      have him : (Complex.log (τ : ℂ) * (2 : ℂ)⁻¹).im = (τ : ℂ).arg / 2 := by
        rw [mul_im, Complex.log_im]; simp [div_eq_mul_inv]
      rw [him]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [hargτ.1, Real.pi_pos],
        by linarith [hargτ.2]⟩)
    have hsqτ_im : 0 < (Complex.sqrt (τ : ℂ)).im := by
      rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hτ_ne, Complex.exp_im]
      have him : (Complex.log (τ : ℂ) * (2 : ℂ)⁻¹).im = (τ : ℂ).arg / 2 := by
        rw [mul_im, Complex.log_im]; simp [div_eq_mul_inv]
      rw [him]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith [hargτ.1])
        (by linarith [hargτ.2, Real.pi_pos]))
    have hsqτ_ne : Complex.sqrt (τ : ℂ) ≠ 0 := fun h0 ↦ by rw [h0] at hsqτ_re; simp at hsqτ_re
    dsimp only [v]
    rw [mul_assoc, Complex.re_ofReal_mul, mul_re, inv_re, inv_im, hsqI_re, hsqI_im]
    have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
    have hns : 0 < Complex.normSq (Complex.sqrt (τ : ℂ)) := Complex.normSq_pos.mpr hsqτ_ne
    have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hterm : 0 < Real.cos (Real.pi / 4) * ((Complex.sqrt (τ : ℂ)).re /
          Complex.normSq (Complex.sqrt (τ : ℂ))) -
        Real.sin (Real.pi / 4) * (-(Complex.sqrt (τ : ℂ)).im /
          Complex.normSq (Complex.sqrt (τ : ℂ))) := by
      have : Real.cos (Real.pi / 4) * ((Complex.sqrt (τ : ℂ)).re /
            Complex.normSq (Complex.sqrt (τ : ℂ))) -
          Real.sin (Real.pi / 4) * (-(Complex.sqrt (τ : ℂ)).im /
            Complex.normSq (Complex.sqrt (τ : ℂ))) =
          (Real.cos (Real.pi / 4) * (Complex.sqrt (τ : ℂ)).re +
            Real.sin (Real.pi / 4) * (Complex.sqrt (τ : ℂ)).im) /
            Complex.normSq (Complex.sqrt (τ : ℂ)) := by ring
      rw [this]; positivity
    exact mul_pos hpos5 hterm
  have hfac : (w - v) * (w + v) = 0 := by linear_combination hw_sq - hv_sq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hre := congrArg Complex.re hadd
    simp only [add_re, zero_re] at hre
    linarith

/-- Residue mod-5 splitting of the functional-equation theta sum for `k ∈ {1, 3}` (odd). -/
private lemma rrTheta_S_aux (τ : ℍ) (k : ℤ) (hk_odd : Odd k) :
    Complex.exp (k ^ 2 * Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
      jacobiTheta₂ (1 / 2 + k * (-(τ : ℂ)⁻¹) / 2) (5 * (-(τ : ℂ)⁻¹)) =
    ((Real.sqrt 5 : ℂ) * Complex.sqrt Complex.I * (Complex.sqrt (τ : ℂ))⁻¹)⁻¹ *
      ((Complex.exp (Real.pi * Complex.I * k / 10) +
          Complex.exp (-(Real.pi * Complex.I * k / 10))) * rrTheta1 τ +
       (Complex.exp (3 * Real.pi * Complex.I * k / 10) +
          Complex.exp (-(3 * Real.pi * Complex.I * k / 10))) * rrTheta2 τ) := by
  have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hτ5_im : 0 < ((τ : ℂ) / 5).im := by
    have : ((τ : ℂ) / 5).im = τ.im / 5 := by simp [div_eq_mul_inv]
    rw [this]; exact div_pos τ.im_pos (by norm_num)
  have hfe := jacobiTheta₂_functional_equation (1 / 2 + k * (-(τ : ℂ)⁻¹) / 2) (5 * (-(τ : ℂ)⁻¹))
  have h1 : -Complex.I * (5 * (-(τ : ℂ)⁻¹)) = 5 * Complex.I / (τ : ℂ) := by ring
  have h2 : (1 / 2 + k * (-(τ : ℂ)⁻¹) / 2) / (5 * (-(τ : ℂ)⁻¹)) = (-(τ : ℂ) + k) / 10 := by
    field_simp [hτ_ne]; ring
  have h3 : -1 / (5 * (-(τ : ℂ)⁻¹)) = (τ : ℂ) / 5 := by
    field_simp [hτ_ne]
  have h4 : Complex.exp (k ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
      Complex.exp (-↑Real.pi * Complex.I * (1 / 2 + k * (-(τ : ℂ)⁻¹) / 2) ^ 2 /
        (5 * (-(τ : ℂ)⁻¹))) =
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * k / 10) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hτ_ne]; ring
  rw [hfe, h1, h2, h3, cpow_five_I_div_eq τ, one_div]
  calc Complex.exp (k ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
        (((Real.sqrt 5 : ℂ) * Complex.sqrt Complex.I * (Complex.sqrt (τ : ℂ))⁻¹)⁻¹ *
          Complex.exp (-↑Real.pi * Complex.I * (1 / 2 + k * (-(τ : ℂ)⁻¹) / 2) ^ 2 /
            (5 * (-(τ : ℂ)⁻¹))) *
          jacobiTheta₂ ((-(τ : ℂ) + k) / 10) ((τ : ℂ) / 5))
      = ((Real.sqrt 5 : ℂ) * Complex.sqrt Complex.I * (Complex.sqrt (τ : ℂ))⁻¹)⁻¹ *
        ((Complex.exp (k ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
          Complex.exp (-↑Real.pi * Complex.I * (1 / 2 + k * (-(τ : ℂ)⁻¹) / 2) ^ 2 /
            (5 * (-(τ : ℂ)⁻¹)))) *
          jacobiTheta₂ ((-(τ : ℂ) + k) / 10) ((τ : ℂ) / 5)) := by ring
    _ = ((Real.sqrt 5 : ℂ) * Complex.sqrt Complex.I * (Complex.sqrt (τ : ℂ))⁻¹)⁻¹ *
        (Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * k / 10) *
          jacobiTheta₂ ((-(τ : ℂ) + k) / 10) ((τ : ℂ) / 5)) := by rw [h4]
    _ = _ := by
      congr 1
      let f : ℤ → ℂ := fun m ↦
        Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * k / 10) *
          jacobiTheta₂_term m ((-(τ : ℂ) + k) / 10) ((τ : ℂ) / 5)
      have hsum_f : Summable f :=
        (hasSum_jacobiTheta₂_term ((-(τ : ℂ) + k) / 10) hτ5_im).summable.mul_left _
      have hmain : Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * k / 10) *
          jacobiTheta₂ ((-(τ : ℂ) + k) / 10) ((τ : ℂ) / 5) = ∑' m : ℤ, f m := by
        rw [jacobiTheta₂, ← tsum_mul_left]
      rw [hmain]
      let e5 : Fin 5 × ℤ ≃ ℤ :=
        { toFun := fun p ↦ 5 * p.2 + (p.1.1 : ℤ)
          invFun := fun m ↦ (⟨(m % 5).toNat, by omega⟩, m / 5)
          left_inv := fun ⟨r, n⟩ ↦ by
            ext
            · dsimp; omega
            · dsimp; omega
          right_inv := fun m ↦ by dsimp; omega }
      have hsum_prod : Summable (fun p : Fin 5 × ℤ ↦ f (e5 p)) :=
        (e5.summable_iff).mpr hsum_f
      rw [← e5.tsum_eq, Summable.tsum_prod' hsum_prod (fun r ↦ hsum_prod.comp_injective
        (fun a b h ↦ by simpa using h))]
      rw [tsum_fintype, Fin.sum_univ_five]
      have hodd_exp : ∀ n : ℤ, Complex.exp (↑Real.pi * Complex.I * (k : ℂ) * (n : ℂ)) =
          Complex.exp (↑Real.pi * Complex.I * (n : ℂ)) := fun n ↦ by
        obtain ⟨t, rfl⟩ := hk_odd
        have h : ↑Real.pi * Complex.I * ((2 * t + 1 : ℤ) : ℂ) * (n : ℂ) =
            ↑Real.pi * Complex.I * (n : ℂ) + ((t * n : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          push_cast; ring
        rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hr0 : ∑' n : ℤ, f (e5 (0, n)) =
          Complex.exp (-(↑Real.pi * Complex.I * k / 10)) * rrTheta1 τ := by
        rw [rrTheta1, rrTheta1Hol, jacobiTheta₂, ← mul_assoc, ← tsum_mul_left,
          ← (Equiv.neg ℤ).tsum_eq]
        refine tsum_congr fun n ↦ ?_
        simp only [f, e5, Equiv.coe_fn_mk, Equiv.neg_apply, Fin.val_zero, CharP.cast_eq_zero,
          add_zero, jacobiTheta₂_term, ← Complex.exp_add]
        have hsplit : (↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * (k : ℂ) / 10) +
            (2 * ↑Real.pi * Complex.I * ((5 * (-n) : ℤ) : ℂ) * ((-(τ : ℂ) + k) / 10) +
              ↑Real.pi * Complex.I * ((5 * (-n) : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) =
            (-(↑Real.pi * Complex.I * (k : ℂ) / 10) + ↑Real.pi * Complex.I * (τ : ℂ) / 20 +
              (2 * ↑Real.pi * Complex.I * (n : ℂ) * ((τ : ℂ) / 2) +
                ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ)))) +
            ↑Real.pi * Complex.I * (k : ℂ) * ((-n : ℤ) : ℂ) := by
          push_cast; ring
        have hsplit2 : (-(↑Real.pi * Complex.I * (k : ℂ) / 10) + ↑Real.pi * Complex.I * (τ : ℂ) / 20) +
            (2 * ↑Real.pi * Complex.I * (n : ℂ) * (1 / 2 + (τ : ℂ) / 2) +
              ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ))) =
            (-(↑Real.pi * Complex.I * (k : ℂ) / 10) + ↑Real.pi * Complex.I * (τ : ℂ) / 20 +
              (2 * ↑Real.pi * Complex.I * (n : ℂ) * ((τ : ℂ) / 2) +
                ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ)))) +
            ↑Real.pi * Complex.I * (n : ℂ) := by ring
        rw [hsplit, hsplit2, Complex.exp_add, Complex.exp_add, hodd_exp (-n)]
        have hneg : Complex.exp (↑Real.pi * Complex.I * ((-n : ℤ) : ℂ)) =
            Complex.exp (↑Real.pi * Complex.I * (n : ℂ)) := by
          rw [show ↑Real.pi * Complex.I * ((-n : ℤ) : ℂ) =
              ↑Real.pi * Complex.I * (n : ℂ) + ((-n : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by
              push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hneg, ← Complex.exp_add, ← Complex.exp_add]
      have hr1 : ∑' n : ℤ, f (e5 (1, n)) =
          Complex.exp (↑Real.pi * Complex.I * k / 10) * rrTheta1 τ := by
        rw [rrTheta1, rrTheta1Hol, jacobiTheta₂, ← mul_assoc, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        simp only [f, e5, Equiv.coe_fn_mk, Fin.val_one, Nat.cast_one, jacobiTheta₂_term,
          ← Complex.exp_add]
        have hsplit : (↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * (k : ℂ) / 10) +
            (2 * ↑Real.pi * Complex.I * ((5 * n + 1 : ℤ) : ℂ) * ((-(τ : ℂ) + k) / 10) +
              ↑Real.pi * Complex.I * ((5 * n + 1 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) =
            (↑Real.pi * Complex.I * (k : ℂ) / 10 + ↑Real.pi * Complex.I * (τ : ℂ) / 20 +
              (2 * ↑Real.pi * Complex.I * (n : ℂ) * ((τ : ℂ) / 2) +
                ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ)))) +
            ↑Real.pi * Complex.I * (k : ℂ) * (n : ℂ) := by
          push_cast; ring
        have hsplit2 : (↑Real.pi * Complex.I * (k : ℂ) / 10 + ↑Real.pi * Complex.I * (τ : ℂ) / 20) +
            (2 * ↑Real.pi * Complex.I * (n : ℂ) * (1 / 2 + (τ : ℂ) / 2) +
              ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ))) =
            (↑Real.pi * Complex.I * (k : ℂ) / 10 + ↑Real.pi * Complex.I * (τ : ℂ) / 20 +
              (2 * ↑Real.pi * Complex.I * (n : ℂ) * ((τ : ℂ) / 2) +
                ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ)))) +
            ↑Real.pi * Complex.I * (n : ℂ) := by ring
        rw [hsplit, hsplit2, Complex.exp_add, hodd_exp n, ← Complex.exp_add]
      have hr2 : ∑' n : ℤ, f (e5 (2, n)) =
          Complex.exp (3 * ↑Real.pi * Complex.I * k / 10) * rrTheta2 τ := by
        rw [rrTheta2, rrTheta2Hol, jacobiTheta₂, ← mul_assoc, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        simp only [f, e5, Equiv.coe_fn_mk, Fin.val_two, Nat.cast_ofNat, jacobiTheta₂_term,
          ← Complex.exp_add]
        have hsplit : (↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * (k : ℂ) / 10) +
            (2 * ↑Real.pi * Complex.I * ((5 * n + 2 : ℤ) : ℂ) * ((-(τ : ℂ) + k) / 10) +
              ↑Real.pi * Complex.I * ((5 * n + 2 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) =
            (3 * ↑Real.pi * Complex.I * (k : ℂ) / 10 + 9 * ↑Real.pi * Complex.I * (τ : ℂ) / 20 +
              (2 * ↑Real.pi * Complex.I * (n : ℂ) * (3 * (τ : ℂ) / 2) +
                ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ)))) +
            ↑Real.pi * Complex.I * (k : ℂ) * (n : ℂ) := by
          push_cast; ring
        have hsplit2 : (3 * ↑Real.pi * Complex.I * (k : ℂ) / 10 +
              9 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) +
            (2 * ↑Real.pi * Complex.I * (n : ℂ) * (1 / 2 + 3 * (τ : ℂ) / 2) +
              ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ))) =
            (3 * ↑Real.pi * Complex.I * (k : ℂ) / 10 + 9 * ↑Real.pi * Complex.I * (τ : ℂ) / 20 +
              (2 * ↑Real.pi * Complex.I * (n : ℂ) * (3 * (τ : ℂ) / 2) +
                ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ)))) +
            ↑Real.pi * Complex.I * (n : ℂ) := by ring
        rw [hsplit, hsplit2, Complex.exp_add, hodd_exp n, ← Complex.exp_add]
      have hr3 : ∑' n : ℤ, f (e5 (3, n)) = 0 := by
        let inv3 : ℤ ≃ ℤ :=
          { toFun := fun n ↦ -n - 1
            invFun := fun n ↦ -n - 1
            left_inv := fun n ↦ by ring
            right_inv := fun n ↦ by ring }
        have hneg : ∀ n : ℤ, f (e5 (3, inv3 n)) = -f (e5 (3, n)) := fun n ↦ by
          simp only [f, e5, inv3, Equiv.coe_fn_mk, jacobiTheta₂_term, ← Complex.exp_add]
          have hval3 : ((3 : Fin 5).1 : ℤ) = 3 := rfl
          rw [hval3]
          have hdiff : (↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * (k : ℂ) / 10) +
              (2 * ↑Real.pi * Complex.I * ((5 * (-n - 1) + 3 : ℤ) : ℂ) * ((-(τ : ℂ) + k) / 10) +
                ↑Real.pi * Complex.I * ((5 * (-n - 1) + 3 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) =
              ((↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * (k : ℂ) / 10) +
                (2 * ↑Real.pi * Complex.I * ((5 * n + 3 : ℤ) : ℂ) * ((-(τ : ℂ) + k) / 10) +
                  ↑Real.pi * Complex.I * ((5 * n + 3 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))) +
              ↑Real.pi * Complex.I * (k : ℂ) * ((-2 * n - 1 : ℤ) : ℂ) := by
            push_cast; ring
          have hpi : Complex.exp (↑Real.pi * Complex.I * ((-2 * n - 1 : ℤ) : ℂ)) = -1 := by
            rw [show ↑Real.pi * Complex.I * ((-2 * n - 1 : ℤ) : ℂ) =
                ↑Real.pi * Complex.I + ((-n - 1 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by
                push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
                Complex.exp_pi_mul_I]
          rw [hdiff, Complex.exp_add, hodd_exp (-2 * n - 1), hpi, mul_neg_one]
        have hsum_neg : ∑' n : ℤ, f (e5 (3, n)) = -(∑' n : ℤ, f (e5 (3, n))) := by
          conv_lhs => rw [← inv3.tsum_eq]
          simp_rw [hneg, tsum_neg]
        linear_combination (1 / 2 : ℂ) * hsum_neg
      have hr4 : ∑' n : ℤ, f (e5 (4, n)) =
          Complex.exp (-(3 * ↑Real.pi * Complex.I * k / 10)) * rrTheta2 τ := by
        let inv4 : ℤ ≃ ℤ :=
          { toFun := fun n ↦ -n - 1
            invFun := fun n ↦ -n - 1
            left_inv := fun n ↦ by ring
            right_inv := fun n ↦ by ring }
        rw [rrTheta2, rrTheta2Hol, jacobiTheta₂, ← mul_assoc, ← tsum_mul_left, ← inv4.tsum_eq]
        refine tsum_congr fun n ↦ ?_
        simp only [f, e5, inv4, Equiv.coe_fn_mk, jacobiTheta₂_term, ← Complex.exp_add]
        have hval4 : ((4 : Fin 5).1 : ℤ) = 4 := rfl
        rw [hval4]
        have hsplit : (↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * (k : ℂ) / 10) +
            (2 * ↑Real.pi * Complex.I * ((5 * (-n - 1) + 4 : ℤ) : ℂ) * ((-(τ : ℂ) + k) / 10) +
              ↑Real.pi * Complex.I * ((5 * (-n - 1) + 4 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) =
            (-(3 * ↑Real.pi * Complex.I * (k : ℂ) / 10) +
              9 * ↑Real.pi * Complex.I * (τ : ℂ) / 20 +
              (2 * ↑Real.pi * Complex.I * (n : ℂ) * (3 * (τ : ℂ) / 2) +
                ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ)))) +
            ↑Real.pi * Complex.I * (k : ℂ) * ((-n : ℤ) : ℂ) := by
          push_cast; ring
        have hsplit2 : (-(3 * ↑Real.pi * Complex.I * (k : ℂ) / 10) +
              9 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) +
            (2 * ↑Real.pi * Complex.I * (n : ℂ) * (1 / 2 + 3 * (τ : ℂ) / 2) +
              ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ))) =
            (-(3 * ↑Real.pi * Complex.I * (k : ℂ) / 10) +
              9 * ↑Real.pi * Complex.I * (τ : ℂ) / 20 +
              (2 * ↑Real.pi * Complex.I * (n : ℂ) * (3 * (τ : ℂ) / 2) +
                ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ)))) +
            ↑Real.pi * Complex.I * (n : ℂ) := by ring
        rw [hsplit, hsplit2, Complex.exp_add, hodd_exp (-n)]
        have hneg : Complex.exp (↑Real.pi * Complex.I * ((-n : ℤ) : ℂ)) =
            Complex.exp (↑Real.pi * Complex.I * (n : ℂ)) := by
          rw [show ↑Real.pi * Complex.I * ((-n : ℤ) : ℂ) =
              ↑Real.pi * Complex.I * (n : ℂ) + ((-n : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by
              push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hneg, ← Complex.exp_add]
      rw [hr0, hr1, hr2, hr3, hr4]
      ring

/-- `Z5.zeta5C + Z5.zeta5C^4 - Z5.zeta5C^2 - Z5.zeta5C^3 = Real.sqrt 5`. -/
private lemma zeta5_gauss_sum_eq_sqrt5 :
    let z := Z5.zeta5C
    z + z ^ 4 - z ^ 2 - z ^ 3 = (Real.sqrt 5 : ℂ) := by
  intro z
  let s5 := z + z ^ 4 - z ^ 2 - z ^ 3
  have hcyc : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := Z5.zeta5C_cyclotomic
  have hs5_sq : s5 ^ 2 = 5 := by
    let s5Z : Z5 := ⟨-1, 0, -2, -2⟩
    have hs5_eq : s5Z.toComplex = s5 := by
      simp only [s5Z, Z5.toComplex, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat,
        zero_mul, add_zero, s5, z]
      linear_combination -hcyc
    have hmul : Z5.mul s5Z s5Z = Z5.ofInt 5 := by decide
    have hC := congrArg Z5.toComplex hmul
    rw [Z5.toComplex_mul, hs5_eq, Z5.toComplex_ofInt] at hC
    simpa [sq] using hC
  have hs5_re : 0 < s5.re := by
    have hcos1 : (z + z ^ 4).re = 2 * Real.cos (2 * Real.pi / 5) := by
      have hz4 : z ^ 4 = Complex.exp ((-(2 * Real.pi / 5) : ℝ) * Complex.I) := by
        dsimp only [z]
        rw [Z5.zeta5C, ← Complex.exp_nat_mul]
        have h : ((4 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
            ((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I + 2 * ↑Real.pi * Complex.I := by
          push_cast; ring
        rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hz1 : z = Complex.exp ((2 * Real.pi / 5 : ℝ) * Complex.I) := by
        dsimp only [z]; rw [Z5.zeta5C]; congr 1; push_cast; ring
      rw [hz4, hz1, add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg]; ring
    have hcos2 : (z ^ 2 + z ^ 3).re = 2 * Real.cos (4 * Real.pi / 5) := by
      have hz2 : z ^ 2 = Complex.exp ((4 * Real.pi / 5 : ℝ) * Complex.I) := by
        dsimp only [z]; rw [Z5.zeta5C, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hz3 : z ^ 3 = Complex.exp ((-(4 * Real.pi / 5) : ℝ) * Complex.I) := by
        dsimp only [z]
        rw [Z5.zeta5C, ← Complex.exp_nat_mul]
        have h : ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
            ((-(4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I + 2 * ↑Real.pi * Complex.I := by
          push_cast; ring
        rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hz3, hz2, add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg]; ring
    have hs5_re_eq : s5.re = (z + z ^ 4).re - (z ^ 2 + z ^ 3).re := by
      simp only [s5, add_re, sub_re]; ring
    rw [hs5_re_eq, hcos1, hcos2]
    have h1 : 0 < Real.cos (2 * Real.pi / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2 : Real.cos (4 * Real.pi / 5) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  have hfac : (s5 - (Real.sqrt 5 : ℂ)) * (s5 + (Real.sqrt 5 : ℂ)) = 0 := by
    have h5 : ((Real.sqrt 5 : ℂ)) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    linear_combination hs5_sq - h5
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hre := congrArg Complex.re hadd
    simp only [add_re, Complex.ofReal_re, zero_re] at hre
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]

theorem rrVec_S_slash (τ : ℍ) :
    rrVec (ModularGroup.S • τ) =
      etaSqChar ModularGroup.S ^ (-5 : ℤ) • (rho5 ModularGroup.S).mulVec (rrVec τ) := by
  have hSchar : etaSqChar ModularGroup.S ^ (-5 : ℤ) = Complex.I := by
    rw [etaSqChar_S, show (-5 : ℤ) = -((5 : ℕ) : ℤ) by decide, _root_.zpow_neg, zpow_natCast]
    have h5 : (-Complex.I) ^ 5 = -Complex.I := by
      have : (-Complex.I) ^ 5 = ((-Complex.I) ^ 4) * (-Complex.I) := by ring
      rw [this, negI_pow_four, one_mul]
    rw [h5, inv_neg, Complex.inv_I, neg_neg]
  have hS_eta : ModularForm.eta (-(τ : ℂ)⁻¹) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (τ : ℂ) * ModularForm.eta (τ : ℂ)) := by
    simpa [neg_div, one_div] using ModularForm.eta_comp_eq_csqrt_I_inv τ.im_pos
  have hsqI_ne : Complex.sqrt Complex.I ≠ 0 := by
    intro h0
    have h1 : Complex.sqrt Complex.I ^ 2 = Complex.I := by
      rw [Complex.sqrt, Complex.cpow_def_of_ne_zero Complex.I_ne_zero, ← Complex.exp_nat_mul,
        show ((2 : ℕ) : ℂ) * (Complex.log Complex.I * (2 : ℂ)⁻¹) = Complex.log Complex.I by
          push_cast; ring, Complex.exp_log Complex.I_ne_zero]
    rw [h0, zero_pow (by decide)] at h1
    exact Complex.I_ne_zero h1.symm
  have hsqτ_ne : Complex.sqrt (τ : ℂ) ≠ 0 := by
    intro h0
    have h1 : Complex.sqrt (τ : ℂ) ^ 2 = (τ : ℂ) := by
      rw [Complex.sqrt, Complex.cpow_def_of_ne_zero τ.ne_zero, ← Complex.exp_nat_mul,
        show ((2 : ℕ) : ℂ) * (Complex.log (τ : ℂ) * (2 : ℂ)⁻¹) = Complex.log (τ : ℂ) by
          push_cast; ring, Complex.exp_log τ.ne_zero]
    rw [h0, zero_pow (by decide)] at h1
    exact τ.ne_zero h1.symm
  have hη_ne : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have h5_ne : (Real.sqrt 5 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdiv_factor : ∀ A B : ℂ,
      (((Real.sqrt 5 : ℂ) * Complex.sqrt Complex.I * (Complex.sqrt (τ : ℂ))⁻¹)⁻¹ *
          (A * rrTheta1 τ + B * rrTheta2 τ)) / ModularForm.eta (-(τ : ℂ)⁻¹) =
        (A / (Real.sqrt 5 : ℂ)) * rrG τ + (B / (Real.sqrt 5 : ℂ)) * rrH τ := fun A B ↦ by
    rw [hS_eta, rrG, rrH]
    field_simp [h5_ne, hsqI_ne, hsqτ_ne, hη_ne]
  obtain ⟨h00, h01, h10, h11⟩ := rho5_S_entries
  have hs5 := zeta5_gauss_sum_eq_sqrt5
  dsimp only at hs5 h00 h01 h10 h11
  rw [hs5] at h00 h01 h10 h11
  have hnegI : -Complex.I = Complex.exp (-(↑Real.pi * Complex.I / 2)) := by
    rw [show -(↑Real.pi * Complex.I / 2) = (-(Real.pi / 2) : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hcos1 : Complex.exp (↑Real.pi * Complex.I * 1 / 10) +
      Complex.exp (-(↑Real.pi * Complex.I * 1 / 10)) =
      -Complex.I * (Z5.zeta5C - Z5.zeta5C ^ 4) := by
    rw [hnegI, Z5.zeta5C, ← Complex.exp_nat_mul, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have he1 : -(↑Real.pi * Complex.I / 2) + 2 * ↑Real.pi * Complex.I / 5 =
        -(↑Real.pi * Complex.I * 1 / 10) := by ring
    have he2 : -(↑Real.pi * Complex.I / 2) + ((4 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
        ↑Real.pi * Complex.I * 1 / 10 + ↑Real.pi * Complex.I := by push_cast; ring
    rw [he1, he2, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hcos3 : Complex.exp (3 * ↑Real.pi * Complex.I * 1 / 10) +
      Complex.exp (-(3 * ↑Real.pi * Complex.I * 1 / 10)) =
      -Complex.I * (Z5.zeta5C ^ 2 - Z5.zeta5C ^ 3) := by
    rw [hnegI, Z5.zeta5C, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_sub,
      ← Complex.exp_add, ← Complex.exp_add]
    have he1 : -(↑Real.pi * Complex.I / 2) + ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
        3 * ↑Real.pi * Complex.I * 1 / 10 := by push_cast; ring
    have he2 : -(↑Real.pi * Complex.I / 2) + ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
        -(3 * ↑Real.pi * Complex.I * 1 / 10) + ↑Real.pi * Complex.I := by push_cast; ring
    rw [he1, he2, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hcos9 : Complex.exp (3 * ↑Real.pi * Complex.I * 3 / 10) +
      Complex.exp (-(3 * ↑Real.pi * Complex.I * 3 / 10)) =
      Complex.I * (Z5.zeta5C - Z5.zeta5C ^ 4) := by
    have h1 : 3 * ↑Real.pi * Complex.I * 3 / 10 =
        -(↑Real.pi * Complex.I * 1 / 10) + ↑Real.pi * Complex.I := by ring
    have h2 : -(-(↑Real.pi * Complex.I * 1 / 10) + ↑Real.pi * Complex.I) =
        ↑Real.pi * Complex.I * 1 / 10 + -(↑Real.pi * Complex.I) := by ring
    have hneg_pi : Complex.exp (-(↑Real.pi * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [h1, h2, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, hneg_pi]
    linear_combination -hcos1
  have hScoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [modular_S_smul]; simp [inv_neg]
  ext i
  fin_cases i
  · simp only [Fin.mk_zero, rrVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hSchar, h00, h01]
    have hth1 := rrTheta_S_aux τ 1 (by decide)
    have hLHS : rrG (ModularGroup.S • τ) =
        (Complex.exp ((1 : ℤ) ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
          jacobiTheta₂ (1 / 2 + (1 : ℤ) * (-(τ : ℂ)⁻¹) / 2) (5 * (-(τ : ℂ)⁻¹))) /
          ModularForm.eta (-(τ : ℂ)⁻¹) := by
      rw [rrG, rrTheta1, rrTheta1Hol, hScoe]
      congr 1; congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [hLHS, hth1, hdiv_factor]
    push_cast at hcos1 hcos3 ⊢
    rw [hcos1, hcos3]
    ring
  · simp only [Fin.mk_one, rrVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hSchar, h10, h11]
    have hth2 := rrTheta_S_aux τ 3 (by decide)
    have hLHS : rrH (ModularGroup.S • τ) =
        (Complex.exp ((3 : ℤ) ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
          jacobiTheta₂ (1 / 2 + (3 : ℤ) * (-(τ : ℂ)⁻¹) / 2) (5 * (-(τ : ℂ)⁻¹))) /
          ModularForm.eta (-(τ : ℂ)⁻¹) := by
      rw [rrH, rrTheta2, rrTheta2Hol, hScoe]
      congr 1; congr 1; congr 1; push_cast; ring
    rw [hLHS, hth2, hdiv_factor]
    have h3eq : ↑Real.pi * Complex.I * (3 : ℂ) / 10 = 3 * ↑Real.pi * Complex.I * 1 / 10 := by ring
    push_cast at hcos3 hcos9 ⊢
    rw [h3eq, hcos3, hcos9]
    ring

/-- **Full `SL(2, ℤ)` Transformation Law for the Rogers–Ramanujan Vector**:
`rrVec (γ • τ) = etaSqChar γ ^ (-5 : ℤ) • (rho5 γ).mulVec (rrVec τ)` for all `γ ∈ SL(2, ℤ)`. -/
theorem rrVec_slash_SL2Z (γ : SL(2, ℤ)) (τ : ℍ) :
    rrVec (γ • τ) = etaSqChar γ ^ (-5 : ℤ) • (rho5 γ).mulVec (rrVec τ) := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  revert τ
  refine Subgroup.closure_induction
    (p := fun g _ ↦ ∀ τ : ℍ, rrVec (g • τ) = etaSqChar g ^ (-5 : ℤ) • (rho5 g).mulVec (rrVec τ))
    ?_ ?_ ?_ ?_ hmem
  · intro g hg τ
    rcases hg with rfl | rfl
    · exact rrVec_S_slash τ
    · exact rrVec_T_slash τ
  · intro τ
    simp [etaSqChar_one, rho5_one]
  · intro x y _ _ ihx ihy τ
    rw [mul_smul, ihx (y • τ), ihy τ, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec,
      ← mul_zpow, ← etaSqChar_mul, ← rho5_mul]
  · intro x _ ihx τ
    have h1 := ihx (x⁻¹ • τ)
    rw [smul_inv_smul] at h1
    have hchar : etaSqChar x⁻¹ ^ (-5 : ℤ) * etaSqChar x ^ (-5 : ℤ) = 1 := by
      rw [← mul_zpow, ← etaSqChar_mul, inv_mul_cancel, etaSqChar_one, _root_.one_zpow]
    have hmat : rho5 x⁻¹ * rho5 x = 1 := by
      rw [← rho5_mul, inv_mul_cancel, rho5_one]
    have h2 := congrArg (fun v : Fin 2 → ℂ ↦ etaSqChar x⁻¹ ^ (-5 : ℤ) • (rho5 x⁻¹).mulVec v) h1
    simp only [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, hchar, hmat, one_smul,
      Matrix.one_mulVec] at h2
    exact h2.symm

end SL2ZTransform

end LostNotebook.FortyIdentities.SturmP237
