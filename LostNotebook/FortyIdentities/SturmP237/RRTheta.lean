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
  rw [eulerFunction_eq_tprod (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ)]
  exact ModularForm.eta_tprod_ne_zero τ.im_pos

theorem eta_eq_qParam24_mul_eulerFunction (τ : ℍ) :
    ModularForm.eta (τ : ℂ) =
      Function.Periodic.qParam 24 (τ : ℂ) * eulerFunction (Function.Periodic.qParam 1 τ) := by
  rw [ModularForm.eta, eulerFunction_eq_tprod (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ)]

private lemma rr_eq_exp_mul_hol (a b : ℂ) (F : ℍ → ℂ) (τ : ℍ)
    (hab : a - 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 24 = b) :
    Complex.exp a * F τ / ModularForm.eta (τ : ℂ) =
      Complex.exp b * (F τ / eulerFunction (Function.Periodic.qParam 1 τ)) := by
  rw [eta_eq_qParam24_mul_eulerFunction,
    show Function.Periodic.qParam 24 (τ : ℂ) = Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 24)
      by simp [Function.Periodic.qParam],
    ← div_mul_div_comm, ← Complex.exp_sub, hab]

theorem rrG_eq_exp_mul_hol (τ : ℍ) :
    rrG τ = Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ) / 60)) * rrG_hol τ :=
  rr_eq_exp_mul_hol _ _ rrTheta1Hol τ (by ring)

theorem rrH_eq_exp_mul_hol (τ : ℍ) :
    rrH τ = Complex.exp (22 * Real.pi * Complex.I * (τ : ℂ) / 60) * rrH_hol τ :=
  rr_eq_exp_mul_hol _ _ rrTheta2Hol τ (by ring)

private lemma differentiableOn_jacobi_linear (c : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ jacobiTheta₂ (1 / 2 + c * z / 2) (5 * z)) upperHalfPlaneSet := by
  intro z hz
  have h5z : 0 < (5 * z).im := by
    change 0 < z.im at hz; simpa [mul_im] using mul_pos (by norm_num : (0 : ℝ) < 5) hz
  exact (((hasFDerivAt_jacobiTheta₂ (1 / 2 + c * z / 2) h5z).differentiableAt).comp z
    (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 + c * w / 2, 5 * w)) z)).differentiableWithinAt

private lemma differentiableOn_euler_qParam :
    DifferentiableOn ℂ (fun z : ℂ ↦ eulerFunction (Function.Periodic.qParam 1 z))
      upperHalfPlaneSet := by
  refine (ModularForm.differentiableOn_tprod_one_sub_pow.comp (by fun_prop) fun z hz ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩).congr
      fun z hz ↦ eulerFunction_eq_tprod (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩)

theorem rrTheta1Hol_mdiff : MDiff rrTheta1Hol := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (differentiableOn_jacobi_linear 1).congr fun z hz ↦ by
    simp [rrTheta1Hol, Function.comp_apply, ofComplex_apply_of_im_pos hz]

theorem rrTheta2Hol_mdiff : MDiff rrTheta2Hol := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (differentiableOn_jacobi_linear 3).congr fun z hz ↦ by
    simp [rrTheta2Hol, Function.comp_apply, ofComplex_apply_of_im_pos hz]

private lemma mdiff_exp_jacobi_div_eta (a c : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (a * z) *
      jacobiTheta₂ (1 / 2 + c * z / 2) (5 * z) / ModularForm.eta z) upperHalfPlaneSet :=
  ((DifferentiableOn.mul (by fun_prop) (differentiableOn_jacobi_linear c)).div
    (fun _ hz ↦ (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt)
    (fun _ hz ↦ ModularForm.eta_ne_zero hz))

theorem rrG_mdiff : MDiff rrG := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (mdiff_exp_jacobi_div_eta (↑Real.pi * Complex.I / 20) 1).congr fun z hz ↦ by
    simp [rrG, rrTheta1, rrTheta1Hol, Function.comp_apply, ofComplex_apply_of_im_pos hz,
      mul_div_right_comm]

theorem rrH_mdiff : MDiff rrH := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (mdiff_exp_jacobi_div_eta (9 * ↑Real.pi * Complex.I / 20) 3).congr fun z hz ↦ by
    simp [rrH, rrTheta2, rrTheta2Hol, Function.comp_apply, ofComplex_apply_of_im_pos hz,
      mul_div_right_comm]

theorem rrG_hol_mdiff : MDiff rrG_hol := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact ((differentiableOn_jacobi_linear 1).div differentiableOn_euler_qParam fun z hz ↦
    eulerFunction_qParam_ne_zero ⟨z, hz⟩).congr fun z hz ↦ by
    simp [rrG_hol, rrTheta1Hol, Function.comp_apply, ofComplex_apply_of_im_pos hz]

theorem rrH_hol_mdiff : MDiff rrH_hol := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact ((differentiableOn_jacobi_linear 3).div differentiableOn_euler_qParam fun z hz ↦
    eulerFunction_qParam_ne_zero ⟨z, hz⟩).congr fun z hz ↦ by
    simp [rrH_hol, rrTheta2Hol, Function.comp_apply, ofComplex_apply_of_im_pos hz]

end Definitions

/-! ### Section 2: Exact `SL(2, ℤ)` Vector Transformation Law (`rrVec_slash_SL2Z`) -/

section SL2ZTransform

private lemma exp_eq_of_two_pi_I {a b : ℂ} (m : ℤ)
    (h : a - b = (m : ℂ) * (2 * ↑Real.pi * Complex.I)) : Complex.exp a = Complex.exp b := by
  rw [show a = b + (m : ℂ) * (2 * ↑Real.pi * Complex.I) by linear_combination h,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_eq_neg_of_odd_pi_I {a b : ℂ} (m : ℤ)
    (h : a - b = ↑Real.pi * Complex.I + (m : ℂ) * (2 * ↑Real.pi * Complex.I)) :
    Complex.exp a = -Complex.exp b := by
  rw [show a = b + ↑Real.pi * Complex.I + (m : ℂ) * (2 * ↑Real.pi * Complex.I) by
      linear_combination h,
    Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

private lemma jacobi_add_one (c : ℤ) (hc : Odd c) (τ : ℍ) :
    jacobiTheta₂ (1 / 2 + (c : ℂ) * (((ModularGroup.T • τ : ℍ) : ℂ)) / 2)
      (5 * (((ModularGroup.T • τ : ℍ) : ℂ))) =
    jacobiTheta₂ (1 / 2 + (c : ℂ) * (τ : ℂ) / 2) (5 * (τ : ℂ)) := by
  rw [modular_T_smul]
  simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one, jacobiTheta₂, jacobiTheta₂_term]
  obtain ⟨t, rfl⟩ := hc
  refine tsum_congr fun n ↦ ?_
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact exp_eq_of_two_pi_I (m * (5 * (m + m) + (2 * t + 1))) (by push_cast; ring)
  · exact exp_eq_of_two_pi_I ((2 * m + 1) * (5 * m + t + 3)) (by push_cast; ring)

theorem rrTheta1Hol_add_one (τ : ℍ) : rrTheta1Hol (ModularGroup.T • τ) = rrTheta1Hol τ := by
  simpa [rrTheta1Hol] using jacobi_add_one 1 (by decide) τ

theorem rrTheta2Hol_add_one (τ : ℍ) : rrTheta2Hol (ModularGroup.T • τ) = rrTheta2Hol τ := by
  simpa [rrTheta2Hol] using jacobi_add_one 3 (by decide) τ

private lemma qParam_T (τ : ℍ) :
    Function.Periodic.qParam 1 ((ModularGroup.T • τ : ℍ) : ℂ) = Function.Periodic.qParam 1 τ := by
  rw [modular_T_smul]; simp [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add]

theorem rrG_hol_T (τ : ℍ) : rrG_hol (ModularGroup.T • τ) = rrG_hol τ := by
  rw [rrG_hol, rrTheta1Hol_add_one, qParam_T, rrG_hol]

theorem rrH_hol_T (τ : ℍ) : rrH_hol (ModularGroup.T • τ) = rrH_hol τ := by
  rw [rrH_hol, rrTheta2Hol_add_one, qParam_T, rrH_hol]

theorem rrVec_T_slash (τ : ℍ) :
    rrVec (ModularGroup.T • τ) =
      etaSqChar ModularGroup.T ^ (-5 : ℤ) • (rho5 ModularGroup.T).mulVec (rrVec τ) := by
  obtain ⟨h00, h01, h10, h11⟩ := rho5_T_entries
  have hTchar : etaSqChar ModularGroup.T ^ (-5 : ℤ) =
      Complex.exp (-(10 * Real.pi * Complex.I / 12)) := by
    rw [etaSqChar_T, show (-5 : ℤ) = -((5 : ℕ) : ℤ) by decide, _root_.zpow_neg, zpow_natCast,
      ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; push_cast; ring
  ext i; fin_cases i
  · simp only [Fin.mk_zero, rrVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, zero_mul, add_zero]
    rw [rrG_eq_exp_mul_hol, rrG_eq_exp_mul_hol, rrG_hol_T, modular_T_smul, UpperHalfPlane.coe_vadd,
      Complex.ofReal_one, hTchar, Z5.zeta5C, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add,
      ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · simp only [Fin.mk_one, rrVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h10, h11, zero_mul, zero_add]
    rw [rrH_eq_exp_mul_hol, rrH_eq_exp_mul_hol, rrH_hol_T, modular_T_smul, UpperHalfPlane.coe_vadd,
      Complex.ofReal_one, hTchar, Z5.zeta5C, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add,
      ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

private lemma csqrt_sq {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Complex.log z * (2 : ℂ)⁻¹) = Complex.log z by push_cast; ring,
    Complex.exp_log hz]

private lemma csqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 :=
  fun h ↦ hz (by rw [← csqrt_sq hz, h]; simp)

/-- Square-root identity `((5 I) / τ)^(1/2) = √5 * √I / √τ` on `ℍ` (both have strictly positive Re). -/
private lemma cpow_five_I_div_eq (τ : ℍ) :
    (5 * Complex.I / (τ : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt 5 : ℂ) * Complex.sqrt Complex.I * (Complex.sqrt (τ : ℂ))⁻¹ := by
  have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hw_ne : 5 * Complex.I / (τ : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hτ_ne
  let w : ℂ := (5 * Complex.I / (τ : ℂ)) ^ (1 / 2 : ℂ)
  let v : ℂ := (Real.sqrt 5 : ℂ) * Complex.sqrt Complex.I * (Complex.sqrt (τ : ℂ))⁻¹
  have hw_sq : w ^ 2 = 5 * Complex.I / (τ : ℂ) := by
    rw [show w = Complex.sqrt (5 * Complex.I / (τ : ℂ)) by simp [w, Complex.sqrt, one_div]]
    exact csqrt_sq hw_ne
  have hv_sq : v ^ 2 = 5 * Complex.I / (τ : ℂ) := by
    simp only [v, mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      csqrt_sq Complex.I_ne_zero, csqrt_sq hτ_ne]
    push_cast; ring
  have hw_re_pos : 0 < w.re := by
    have hre : 0 < (5 * Complex.I / (τ : ℂ)).re := by
      rw [show (5 * Complex.I / (τ : ℂ)).re = 5 * τ.im / Complex.normSq (τ : ℂ) by
        rw [div_eq_mul_inv, mul_re, inv_re, inv_im]; simp; ring]
      exact div_pos (mul_pos (by norm_num) τ.im_pos) (Complex.normSq_pos.mpr hτ_ne)
    have harg : |(5 * Complex.I / (τ : ℂ)).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hhalf : |(5 * Complex.I / (τ : ℂ)).arg / 2| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Real.pi_pos]
    rw [show w = Complex.exp (Complex.log (5 * Complex.I / (τ : ℂ)) * (1 / 2 : ℂ)) from
      Complex.cpow_def_of_ne_zero hw_ne _, Complex.exp_re,
      show (Complex.log (5 * Complex.I / (τ : ℂ)) * (1 / 2 : ℂ)).im =
        (5 * Complex.I / (τ : ℂ)).arg / 2 by rw [mul_im, Complex.log_im]; simp [div_eq_mul_inv]]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hhalf))
  have hv_re_pos : 0 < v.re := by
    have hargτ : (τ : ℂ).arg ∈ Set.Ioo 0 Real.pi := by
      have hsin : 0 < Real.sin (τ : ℂ).arg := by
        rw [Complex.sin_arg]; exact div_pos τ.im_pos (norm_pos_iff.mpr hτ_ne)
      refine ⟨by_contra fun hle ↦ ?_, (Complex.arg_le_pi _).lt_of_ne fun heq ↦ by
        rw [heq, Real.sin_pi] at hsin; linarith⟩
      push Not at hle
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg _).le]
    have hv_exp : v = (Real.sqrt 5 : ℂ) *
        Complex.exp ((Complex.log Complex.I - Complex.log (τ : ℂ)) * (2 : ℂ)⁻¹) := by
      simp only [v, mul_assoc, Complex.sqrt, Complex.cpow_def_of_ne_zero Complex.I_ne_zero,
        Complex.cpow_def_of_ne_zero hτ_ne, ← Complex.exp_neg, ← Complex.exp_add]
      congr 2; ring
    rw [hv_exp, Complex.re_ofReal_mul, Complex.exp_re,
      show ((Complex.log Complex.I - Complex.log (τ : ℂ)) * (2 : ℂ)⁻¹).im =
        (Real.pi / 2 - (τ : ℂ).arg) / 2 by
        rw [mul_im, sub_im, Complex.log_im, Complex.log_im, Complex.arg_I]; simp [div_eq_mul_inv]]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hargτ.2, Real.pi_pos], by linarith [hargτ.1, Real.pi_pos]⟩))
  rcases mul_eq_zero.mp (by linear_combination hw_sq - hv_sq : (w - v) * (w + v) = 0) with h | h
  · exact sub_eq_zero.mp h
  · exfalso; have hre := congrArg Complex.re h; simp only [add_re, zero_re] at hre; linarith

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
    rw [show ((τ : ℂ) / 5).im = τ.im / 5 by simp [div_eq_mul_inv]]; exact div_pos τ.im_pos (by norm_num)
  have hfe := jacobiTheta₂_functional_equation (1 / 2 + k * (-(τ : ℂ)⁻¹) / 2) (5 * (-(τ : ℂ)⁻¹))
  rw [hfe,
    show -Complex.I * (5 * (-(τ : ℂ)⁻¹)) = 5 * Complex.I / (τ : ℂ) by ring,
    show (1 / 2 + k * (-(τ : ℂ)⁻¹) / 2) / (5 * (-(τ : ℂ)⁻¹)) = (-(τ : ℂ) + k) / 10 by
      field_simp [hτ_ne]; ring,
    show -1 / (5 * (-(τ : ℂ)⁻¹)) = (τ : ℂ) / 5 by field_simp [hτ_ne],
    cpow_five_I_div_eq τ, one_div]
  have hpre : Complex.exp (k ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
      Complex.exp (-↑Real.pi * Complex.I * (1 / 2 + k * (-(τ : ℂ)⁻¹) / 2) ^ 2 / (5 * (-(τ : ℂ)⁻¹))) =
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * k / 10) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hτ_ne]; ring
  rw [show Complex.exp (k ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
      (((Real.sqrt 5 : ℂ) * Complex.sqrt Complex.I * (Complex.sqrt (τ : ℂ))⁻¹)⁻¹ *
        Complex.exp (-↑Real.pi * Complex.I * (1 / 2 + k * (-(τ : ℂ)⁻¹) / 2) ^ 2 / (5 * (-(τ : ℂ)⁻¹))) *
        jacobiTheta₂ ((-(τ : ℂ) + k) / 10) ((τ : ℂ) / 5)) =
      ((Real.sqrt 5 : ℂ) * Complex.sqrt Complex.I * (Complex.sqrt (τ : ℂ))⁻¹)⁻¹ *
        ((Complex.exp (k ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
          Complex.exp (-↑Real.pi * Complex.I * (1 / 2 + k * (-(τ : ℂ)⁻¹) / 2) ^ 2 / (5 * (-(τ : ℂ)⁻¹)))) *
          jacobiTheta₂ ((-(τ : ℂ) + k) / 10) ((τ : ℂ) / 5)) by ring, hpre]
  congr 1
  let f : ℤ → ℂ := fun m ↦
    Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * k / 10) *
      jacobiTheta₂_term m ((-(τ : ℂ) + k) / 10) ((τ : ℂ) / 5)
  have hsum_f : Summable f :=
    (hasSum_jacobiTheta₂_term ((-(τ : ℂ) + k) / 10) hτ5_im).summable.mul_left _
  rw [show Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - ↑Real.pi * Complex.I * k / 10) *
      jacobiTheta₂ ((-(τ : ℂ) + k) / 10) ((τ : ℂ) / 5) = ∑' m : ℤ, f m by
    rw [jacobiTheta₂, ← tsum_mul_left]]
  let e5 : Fin 5 × ℤ ≃ ℤ :=
    { toFun := fun p ↦ 5 * p.2 + (p.1.1 : ℤ)
      invFun := fun m ↦ (⟨(m % 5).toNat, by omega⟩, m / 5)
      left_inv := fun ⟨r, n⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun m ↦ by dsimp; omega }
  have hsum_prod : Summable (fun p : Fin 5 × ℤ ↦ f (e5 p)) := e5.summable_iff.mpr hsum_f
  rw [← e5.tsum_eq, Summable.tsum_prod' hsum_prod
      (fun r ↦ hsum_prod.comp_injective fun _ _ h ↦ by simpa using h),
    tsum_fintype, Fin.sum_univ_five]
  obtain ⟨t, rfl⟩ := hk_odd
  let inv3 : ℤ ≃ ℤ :=
    { toFun := fun n ↦ -n - 1, invFun := fun n ↦ -n - 1,
      left_inv := fun _ ↦ by ring, right_inv := fun _ ↦ by ring }
  have hr0 : ∑' n : ℤ, f (e5 (0, n)) =
      Complex.exp (-(↑Real.pi * Complex.I * ((2 * t + 1 : ℤ) : ℂ) / 10)) * rrTheta1 τ := by
    rw [rrTheta1, rrTheta1Hol, jacobiTheta₂, ← mul_assoc, ← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [f, e5, Equiv.coe_fn_mk, Equiv.neg_apply, Fin.val_zero, CharP.cast_eq_zero, add_zero,
      jacobiTheta₂_term, ← Complex.exp_add]
    exact exp_eq_of_two_pi_I (-(t + 1) * n) (by push_cast; ring)
  have hr1 : ∑' n : ℤ, f (e5 (1, n)) =
      Complex.exp (↑Real.pi * Complex.I * ((2 * t + 1 : ℤ) : ℂ) / 10) * rrTheta1 τ := by
    rw [rrTheta1, rrTheta1Hol, jacobiTheta₂, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [f, e5, Equiv.coe_fn_mk, Fin.val_one, Nat.cast_one, jacobiTheta₂_term, ← Complex.exp_add]
    exact exp_eq_of_two_pi_I (t * n) (by push_cast; ring)
  have hr2 : ∑' n : ℤ, f (e5 (2, n)) =
      Complex.exp (3 * ↑Real.pi * Complex.I * ((2 * t + 1 : ℤ) : ℂ) / 10) * rrTheta2 τ := by
    rw [rrTheta2, rrTheta2Hol, jacobiTheta₂, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [f, e5, Equiv.coe_fn_mk, Fin.val_two, Nat.cast_ofNat, jacobiTheta₂_term, ← Complex.exp_add]
    exact exp_eq_of_two_pi_I (t * n) (by push_cast; ring)
  have hr3 : ∑' n : ℤ, f (e5 (3, n)) = 0 := by
    have hneg : ∀ n : ℤ, f (e5 (3, inv3 n)) = -f (e5 (3, n)) := fun n ↦ by
      simp only [f, e5, inv3, Equiv.coe_fn_mk, jacobiTheta₂_term, ← Complex.exp_add,
        show ((3 : Fin 5).1 : ℤ) = 3 from rfl]
      exact exp_eq_neg_of_odd_pi_I (-(2 * t + 1) * n - t - 1) (by push_cast; ring)
    have hsum_neg : ∑' n : ℤ, f (e5 (3, n)) = -(∑' n : ℤ, f (e5 (3, n))) := by
      conv_lhs => rw [← inv3.tsum_eq]
      simp_rw [hneg, tsum_neg]
    linear_combination (1 / 2 : ℂ) * hsum_neg
  have hr4 : ∑' n : ℤ, f (e5 (4, n)) =
      Complex.exp (-(3 * ↑Real.pi * Complex.I * ((2 * t + 1 : ℤ) : ℂ) / 10)) * rrTheta2 τ := by
    rw [rrTheta2, rrTheta2Hol, jacobiTheta₂, ← mul_assoc, ← tsum_mul_left, ← inv3.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [f, e5, inv3, Equiv.coe_fn_mk, jacobiTheta₂_term, ← Complex.exp_add,
      show ((4 : Fin 5).1 : ℤ) = 4 from rfl]
    exact exp_eq_of_two_pi_I (-(t + 1) * n) (by push_cast; ring)
  rw [hr0, hr1, hr2, hr3, hr4]; ring

/-- `Z5.zeta5C + Z5.zeta5C^4 - Z5.zeta5C^2 - Z5.zeta5C^3 = Real.sqrt 5`. -/
private lemma zeta5_gauss_sum_eq_sqrt5 :
    let z := Z5.zeta5C
    z + z ^ 4 - z ^ 2 - z ^ 3 = (Real.sqrt 5 : ℂ) := by
  intro z
  let s5 := z + z ^ 4 - z ^ 2 - z ^ 3
  have hs5_sq : s5 ^ 2 = 5 := by
    let s5Z : Z5 := ⟨-1, 0, -2, -2⟩
    have hs5_eq : s5Z.toComplex = s5 := by
      simp only [s5Z, Z5.toComplex, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat,
        zero_mul, add_zero, s5, z]
      linear_combination -Z5.zeta5C_cyclotomic
    have hC := congrArg Z5.toComplex (by decide : Z5.mul s5Z s5Z = Z5.ofInt 5)
    rw [Z5.toComplex_mul, hs5_eq, Z5.toComplex_ofInt] at hC
    simpa [sq] using hC
  have hs5_re : 0 < s5.re := by
    have hre : ∀ n : ℕ, (z ^ n).re = Real.cos (2 * n * Real.pi / 5) := fun n ↦ by
      rw [show z ^ n = Complex.exp ((2 * (n : ℝ) * Real.pi / 5 : ℝ) * Complex.I) by
        rw [show z = Complex.exp (2 * ↑Real.pi * Complex.I / 5) from rfl, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring, Complex.exp_ofReal_mul_I_re]
    have h4 : Real.cos (2 * (4 : ℕ) * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
      rw [show (2 * (4 : ℕ) * Real.pi / 5 : ℝ) = -(2 * Real.pi / 5) + 2 * Real.pi by push_cast; ring,
        Real.cos_add_two_pi, Real.cos_neg]
    have h3 : Real.cos (2 * (3 : ℕ) * Real.pi / 5) = Real.cos (4 * Real.pi / 5) := by
      rw [show (2 * (3 : ℕ) * Real.pi / 5 : ℝ) = -(4 * Real.pi / 5) + 2 * Real.pi by push_cast; ring,
        Real.cos_add_two_pi, Real.cos_neg]
    have hz1 : z.re = Real.cos (2 * Real.pi / 5) := by simpa using hre 1
    have hs5_re_eq : s5.re = 2 * Real.cos (2 * Real.pi / 5) - 2 * Real.cos (4 * Real.pi / 5) := by
      simp only [s5, add_re, sub_re, hz1, hre, h4, h3]
      push_cast; ring_nf
    rw [hs5_re_eq]
    have h1 : 0 < Real.cos (2 * Real.pi / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2 : Real.cos (4 * Real.pi / 5) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  have h5 : ((Real.sqrt 5 : ℂ)) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  rcases mul_eq_zero.mp (by linear_combination hs5_sq - h5 :
    (s5 - (Real.sqrt 5 : ℂ)) * (s5 + (Real.sqrt 5 : ℂ)) = 0) with h | h
  · exact sub_eq_zero.mp h
  · exfalso; have hre := congrArg Complex.re h
    simp only [add_re, Complex.ofReal_re, zero_re] at hre
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]

theorem rrVec_S_slash (τ : ℍ) :
    rrVec (ModularGroup.S • τ) =
      etaSqChar ModularGroup.S ^ (-5 : ℤ) • (rho5 ModularGroup.S).mulVec (rrVec τ) := by
  have hSchar : etaSqChar ModularGroup.S ^ (-5 : ℤ) = Complex.I := by
    rw [etaSqChar_S, show (-5 : ℤ) = -((5 : ℕ) : ℤ) by decide, _root_.zpow_neg, zpow_natCast,
      show (-Complex.I) ^ 5 = (-Complex.I) ^ 4 * (-Complex.I) by ring, negI_pow_four, one_mul,
      inv_neg, Complex.inv_I, neg_neg]
  have hS_eta : ModularForm.eta (-(τ : ℂ)⁻¹) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (τ : ℂ) * ModularForm.eta (τ : ℂ)) := by
    simpa [neg_div, one_div] using ModularForm.eta_comp_eq_csqrt_I_inv τ.im_pos
  have hdiv_factor : ∀ A B : ℂ,
      (((Real.sqrt 5 : ℂ) * Complex.sqrt Complex.I * (Complex.sqrt (τ : ℂ))⁻¹)⁻¹ *
          (A * rrTheta1 τ + B * rrTheta2 τ)) / ModularForm.eta (-(τ : ℂ)⁻¹) =
        (A / (Real.sqrt 5 : ℂ)) * rrG τ + (B / (Real.sqrt 5 : ℂ)) * rrH τ := fun A B ↦ by
    rw [hS_eta, rrG, rrH]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne',
      csqrt_ne_zero Complex.I_ne_zero, csqrt_ne_zero τ.ne_zero, ModularForm.eta_ne_zero τ.im_pos]
  obtain ⟨h00, h01, h10, h11⟩ := rho5_S_entries
  have hs5 := zeta5_gauss_sum_eq_sqrt5
  dsimp only at hs5 h00 h01 h10 h11
  rw [hs5] at h00 h01 h10 h11
  have hnegI : -Complex.I = Complex.exp (-(↑Real.pi * Complex.I / 2)) := by
    rw [show -(↑Real.pi * Complex.I / 2) = (-(Real.pi / 2) : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hcos1 : Complex.exp (↑Real.pi * Complex.I * 1 / 10) +
      Complex.exp (-(↑Real.pi * Complex.I * 1 / 10)) = -Complex.I * (Z5.zeta5C - Z5.zeta5C ^ 4) := by
    rw [hnegI, Z5.zeta5C, ← Complex.exp_nat_mul, mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show -(↑Real.pi * Complex.I / 2) + 2 * ↑Real.pi * Complex.I / 5 =
        -(↑Real.pi * Complex.I * 1 / 10) by ring,
      show -(↑Real.pi * Complex.I / 2) + ((4 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
        ↑Real.pi * Complex.I * 1 / 10 + ↑Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hcos3 : Complex.exp (3 * ↑Real.pi * Complex.I * 1 / 10) +
      Complex.exp (-(3 * ↑Real.pi * Complex.I * 1 / 10)) =
      -Complex.I * (Z5.zeta5C ^ 2 - Z5.zeta5C ^ 3) := by
    rw [hnegI, Z5.zeta5C, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_sub,
      ← Complex.exp_add, ← Complex.exp_add,
      show -(↑Real.pi * Complex.I / 2) + ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
        3 * ↑Real.pi * Complex.I * 1 / 10 by push_cast; ring,
      show -(↑Real.pi * Complex.I / 2) + ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
        -(3 * ↑Real.pi * Complex.I * 1 / 10) + ↑Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hcos9 : Complex.exp (3 * ↑Real.pi * Complex.I * 3 / 10) +
      Complex.exp (-(3 * ↑Real.pi * Complex.I * 3 / 10)) = Complex.I * (Z5.zeta5C - Z5.zeta5C ^ 4) := by
    have hneg_pi : Complex.exp (-(↑Real.pi * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [show 3 * ↑Real.pi * Complex.I * 3 / 10 = -(↑Real.pi * Complex.I * 1 / 10) + ↑Real.pi * Complex.I by ring,
      show -(-(↑Real.pi * Complex.I * 1 / 10) + ↑Real.pi * Complex.I) =
        ↑Real.pi * Complex.I * 1 / 10 + -(↑Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, hneg_pi]
    linear_combination -hcos1
  have hScoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by rw [modular_S_smul]; simp [inv_neg]
  ext i; fin_cases i
  · simp only [Fin.mk_zero, rrVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hSchar, h00, h01]
    have hLHS : rrG (ModularGroup.S • τ) =
        (Complex.exp ((1 : ℤ) ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
          jacobiTheta₂ (1 / 2 + (1 : ℤ) * (-(τ : ℂ)⁻¹) / 2) (5 * (-(τ : ℂ)⁻¹))) /
          ModularForm.eta (-(τ : ℂ)⁻¹) := by
      rw [rrG, rrTheta1, rrTheta1Hol, hScoe]; simp
    rw [hLHS, rrTheta_S_aux τ 1 (by decide), hdiv_factor]; push_cast at hcos1 hcos3 ⊢
    rw [hcos1, hcos3]; ring
  · simp only [Fin.mk_one, rrVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hSchar, h10, h11]
    have hLHS : rrH (ModularGroup.S • τ) =
        (Complex.exp ((3 : ℤ) ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
          jacobiTheta₂ (1 / 2 + (3 : ℤ) * (-(τ : ℂ)⁻¹) / 2) (5 * (-(τ : ℂ)⁻¹))) /
          ModularForm.eta (-(τ : ℂ)⁻¹) := by
      rw [rrH, rrTheta2, rrTheta2Hol, hScoe]; congr 3; push_cast; ring
    rw [hLHS, rrTheta_S_aux τ 3 (by decide), hdiv_factor]
    rw [show ↑Real.pi * Complex.I * (3 : ℤ) / 10 = 3 * ↑Real.pi * Complex.I * 1 / 10 by push_cast; ring]
    push_cast at hcos3 hcos9 ⊢; rw [hcos3, hcos9]; ring

/-- **Full `SL(2, ℤ)` Transformation Law for the Rogers–Ramanujan Vector**:
`rrVec (γ • τ) = etaSqChar γ ^ (-5 : ℤ) • (rho5 γ).mulVec (rrVec τ)` for all `γ ∈ SL(2, ℤ)`. -/
theorem rrVec_slash_SL2Z (γ : SL(2, ℤ)) (τ : ℍ) :
    rrVec (γ • τ) = etaSqChar γ ^ (-5 : ℤ) • (rho5 γ).mulVec (rrVec τ) := by
  revert τ
  refine Subgroup.closure_induction (k := ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)))
    (p := fun g _ ↦ ∀ τ : ℍ, rrVec (g • τ) = etaSqChar g ^ (-5 : ℤ) • (rho5 g).mulVec (rrVec τ))
    (fun _ hg τ ↦ by rcases hg with rfl | rfl; exacts [rrVec_S_slash τ, rrVec_T_slash τ])
    (fun τ ↦ by simp [etaSqChar_one, rho5_one])
    (fun x y _ _ ihx ihy τ ↦ by
      rw [mul_smul, ihx (y • τ), ihy τ, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec,
        ← mul_zpow, ← etaSqChar_mul, ← rho5_mul])
    (fun x _ ihx τ ↦ ?_)
    (by rw [SpecialLinearGroup.SL2Z_generators]; trivial)
  have h1 := ihx (x⁻¹ • τ); rw [smul_inv_smul] at h1
  have hchar : etaSqChar x⁻¹ ^ (-5 : ℤ) * etaSqChar x ^ (-5 : ℤ) = 1 := by
    rw [← mul_zpow, ← etaSqChar_mul, inv_mul_cancel, etaSqChar_one, _root_.one_zpow]
  have hmat : rho5 x⁻¹ * rho5 x = 1 := by rw [← rho5_mul, inv_mul_cancel, rho5_one]
  have h2 := congrArg (fun v : Fin 2 → ℂ ↦ etaSqChar x⁻¹ ^ (-5 : ℤ) • (rho5 x⁻¹).mulVec v) h1
  simp only [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, hchar, hmat, one_smul,
    Matrix.one_mulVec] at h2
  exact h2.symm

end SL2ZTransform

end LostNotebook.FortyIdentities.SturmP237
