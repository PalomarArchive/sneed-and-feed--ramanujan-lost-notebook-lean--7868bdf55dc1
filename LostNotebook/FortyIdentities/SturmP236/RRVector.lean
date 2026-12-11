/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP236.SL2Mod5Rep
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Analytic Rogers–Ramanujan Vector Modular Form `(rrG, rrH)` on `SL(2, ℤ)`

Constructs `rrTheta c τ`, `rrG τ = q^{-1/60} G(q)`, and `rrH τ = q^{11/60} H(q)` directly from
Mathlib's `jacobiTheta₂` and `ModularForm.eta`, proves holomorphy on `ℍ`, and establishes the
exact `SL(2, ℤ)` vector transformation law `rrGH_slash_SL2Z` factored through `rrRep5`.
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm
open UpperHalfPlane hiding I
open scoped CongruenceSubgroup MatrixGroups Manifold Pointwise Real Topology

namespace LostNotebook.FortyIdentities.SturmP236

/-- Unified analytic Rogers–Ramanujan theta numerator:
`rrTheta c τ = exp(c² π i τ / 20) * jacobiTheta₂ (c τ / 2 + 1/2) (5 τ)`.
For `c = 1` this is `q^{1/40} A(q)`, and for `c = 3` this is `q^{9/40} B(q)`. -/
noncomputable def rrTheta (c : ℤ) (τ : ℍ) : ℂ :=
  Complex.exp ((c : ℂ) ^ 2 * Real.pi * Complex.I * (τ : ℂ) / 20) *
    jacobiTheta₂ ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ))

/-- Analytic Rogers–Ramanujan modular function `rrG τ = q^{-1/60} G(q)`. -/
noncomputable def rrG (τ : ℍ) : ℂ :=
  rrTheta 1 τ / ModularForm.eta (τ : ℂ)

/-- Analytic Rogers–Ramanujan modular function `rrH τ = q^{11/60} H(q)`. -/
noncomputable def rrH (τ : ℍ) : ℂ :=
  rrTheta 3 τ / ModularForm.eta (τ : ℂ)

/-- Scaled point `d * τ ∈ ℍ` for `d : ℕ` with `0 < d`. -/
def scalePoint {d : ℕ} (hd : 0 < d) (τ : ℍ) : ℍ :=
  ⟨(d : ℂ) * (τ : ℂ), by
    have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    simp [hdp, τ.im_pos]⟩

@[simp]
lemma coe_scalePoint {d : ℕ} (hd : 0 < d) (τ : ℍ) :
    ((scalePoint hd τ : ℍ) : ℂ) = (d : ℂ) * (τ : ℂ) := rfl

lemma rrTheta_mdifferentiable (c : ℤ) : MDiff (rrTheta c) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hd : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp ((c : ℂ) ^ 2 * Real.pi * Complex.I * z / 20) *
        jacobiTheta₂ ((c : ℂ) * z / 2 + 1 / 2) (5 * z))
      upperHalfPlaneSet := by
    intro z hz
    have h5z : 0 < (5 * z).im := by
      have hz' : 0 < z.im := hz
      have : (5 * z).im = 5 * z.im := by simp
      linarith
    have hth : DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta₂ ((c : ℂ) * w / 2 + 1 / 2) (5 * w)) z := by
      have hpair : DifferentiableAt ℂ (fun w : ℂ ↦ ((c : ℂ) * w / 2 + 1 / 2, 5 * w)) z :=
        (((differentiableAt_const _).mul differentiableAt_id).div_const 2 |>.add
          (differentiableAt_const _)).prodMk ((differentiableAt_const _).mul differentiableAt_id)
      exact (hasFDerivAt_jacobiTheta₂ _ h5z).differentiableAt.comp z hpair
    have hexp : DifferentiableAt ℂ
        (fun w : ℂ ↦ Complex.exp ((c : ℂ) ^ 2 * Real.pi * Complex.I * w / 20)) z := by
      fun_prop
    exact (hexp.mul hth).differentiableWithinAt
  refine hd.congr fun z hz ↦ ?_
  simp [rrTheta, Function.comp_apply, ofComplex_apply_of_im_pos hz]

theorem rrG_mdifferentiable : MDiff rrG := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 := (UpperHalfPlane.mdifferentiable_iff).mp (rrTheta_mdifferentiable 1)
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ ModularForm.eta z) upperHalfPlaneSet :=
    fun z hz ↦ (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt
  refine (h1.div h2 fun z hz ↦ ModularForm.eta_ne_zero hz).congr fun z hz ↦ ?_
  simp [rrG, Function.comp_apply, ofComplex_apply_of_im_pos hz]

theorem rrH_mdifferentiable : MDiff rrH := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 := (UpperHalfPlane.mdifferentiable_iff).mp (rrTheta_mdifferentiable 3)
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ ModularForm.eta z) upperHalfPlaneSet :=
    fun z hz ↦ (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt
  refine (h1.div h2 fun z hz ↦ ModularForm.eta_ne_zero hz).congr fun z hz ↦ ?_
  simp [rrH, Function.comp_apply, ofComplex_apply_of_im_pos hz]

private lemma cexp_int_two_pi_I (m : ℤ) : Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]

private lemma cexp_pi_I_even (m : ℤ) (hm : Even m) :
    Complex.exp ((m : ℂ) * Real.pi * Complex.I) = 1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [show (((k + k : ℤ) : ℂ) * ↑Real.pi * Complex.I) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) by
    push_cast; ring]
  exact cexp_int_two_pi_I k

private lemma cexp_pi_I_int (m : ℤ) :
    Complex.exp ((m : ℂ) * Real.pi * Complex.I) = (-1 : ℂ) ^ m := by
  rw [show (m : ℂ) * ↑Real.pi * Complex.I = (m : ℂ) * (↑Real.pi * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma rrTheta_T (c : ℤ) (hc : Odd c) (τ : ℍ) :
    rrTheta c (ModularGroup.T • τ) =
      Complex.exp ((c : ℂ) ^ 2 * Real.pi * Complex.I / 20) * rrTheta c τ := by
  rw [modular_T_smul]
  simp only [rrTheta, UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  have hth : jacobiTheta₂ ((c : ℂ) * (1 + (τ : ℂ)) / 2 + 1 / 2) (5 * (1 + (τ : ℂ))) =
      jacobiTheta₂ ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) := by
    simp only [jacobiTheta₂, jacobiTheta₂_term]
    refine tsum_congr fun n ↦ ?_
    have hev : Even (c * n + 5 * n ^ 2) := by
      obtain ⟨k, rfl⟩ := hc
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(2 * k + 1) * m + 5 * (2 * m ^ 2), by ring⟩
      · exact ⟨(2 * k + 1) * m + k + 10 * m ^ 2 + 10 * m + 3, by ring⟩
    have hexp : 2 * ↑Real.pi * Complex.I * (n : ℂ) * ((c : ℂ) * (1 + (τ : ℂ)) / 2 + 1 / 2) +
        ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (1 + (τ : ℂ))) =
        (2 * ↑Real.pi * Complex.I * (n : ℂ) * ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) +
          ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ))) +
        (((c * n + 5 * n ^ 2 : ℤ) : ℂ) * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, cexp_pi_I_even _ hev, mul_one]
  rw [hth, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

private lemma eta_T_apply (τ : ℍ) :
    ModularForm.eta (((ModularGroup.T • τ : ℍ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / 24) * ModularForm.eta (τ : ℂ) := by
  rw [modular_T_smul]
  have hq1 : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add]
  have hq24 : Function.Periodic.qParam 24 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Complex.exp (2 * ↑Real.pi * Complex.I / 24) * Function.Periodic.qParam 24 (τ : ℂ) := by
    simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, Complex.ofReal_one,
      Complex.ofReal_ofNat, ← Complex.exp_add]
    congr 1; ring
  simp only [ModularForm.eta, ModularForm.eta_q, hq1, hq24, mul_assoc]

theorem rrG_T (τ : ℍ) :
    LostNotebook.Core.ModularSturm.etaSqChar ModularGroup.T ^ 5 * rrG (ModularGroup.T • τ) =
      zeta5 ^ 2 * rrG τ := by
  rw [rrG, rrG, rrTheta_T 1 ⟨0, by ring⟩ τ, eta_T_apply,
    LostNotebook.Core.ModularSturm.etaSqChar_T, zeta5]
  have hexp : (Complex.exp (2 * ↑Real.pi * Complex.I / 12)) ^ 5 *
      (Complex.exp ((1 : ℤ) ^ 2 * ↑Real.pi * Complex.I / 20) /
        Complex.exp (2 * ↑Real.pi * Complex.I / 24)) =
      (Complex.exp (2 * ↑Real.pi * Complex.I / 5)) ^ 2 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc (Complex.exp (2 * ↑Real.pi * Complex.I / 12)) ^ 5 *
        (Complex.exp ((1 : ℤ) ^ 2 * ↑Real.pi * Complex.I / 20) * rrTheta 1 τ /
          (Complex.exp (2 * ↑Real.pi * Complex.I / 24) * ModularForm.eta (τ : ℂ)))
      = ((Complex.exp (2 * ↑Real.pi * Complex.I / 12)) ^ 5 *
          (Complex.exp ((1 : ℤ) ^ 2 * ↑Real.pi * Complex.I / 20) /
            Complex.exp (2 * ↑Real.pi * Complex.I / 24))) *
        (rrTheta 1 τ / ModularForm.eta (τ : ℂ)) := by ring
    _ = (Complex.exp (2 * ↑Real.pi * Complex.I / 5)) ^ 2 * (rrTheta 1 τ / ModularForm.eta (τ : ℂ)) := by
        rw [hexp]

theorem rrH_T (τ : ℍ) :
    LostNotebook.Core.ModularSturm.etaSqChar ModularGroup.T ^ 5 * rrH (ModularGroup.T • τ) =
      zeta5 ^ 3 * rrH τ := by
  rw [rrH, rrH, rrTheta_T 3 ⟨1, by ring⟩ τ, eta_T_apply,
    LostNotebook.Core.ModularSturm.etaSqChar_T, zeta5]
  have hexp : (Complex.exp (2 * ↑Real.pi * Complex.I / 12)) ^ 5 *
      (Complex.exp ((3 : ℤ) ^ 2 * ↑Real.pi * Complex.I / 20) /
        Complex.exp (2 * ↑Real.pi * Complex.I / 24)) =
      (Complex.exp (2 * ↑Real.pi * Complex.I / 5)) ^ 3 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc (Complex.exp (2 * ↑Real.pi * Complex.I / 12)) ^ 5 *
        (Complex.exp ((3 : ℤ) ^ 2 * ↑Real.pi * Complex.I / 20) * rrTheta 3 τ /
          (Complex.exp (2 * ↑Real.pi * Complex.I / 24) * ModularForm.eta (τ : ℂ)))
      = ((Complex.exp (2 * ↑Real.pi * Complex.I / 12)) ^ 5 *
          (Complex.exp ((3 : ℤ) ^ 2 * ↑Real.pi * Complex.I / 20) /
            Complex.exp (2 * ↑Real.pi * Complex.I / 24))) *
        (rrTheta 3 τ / ModularForm.eta (τ : ℂ)) := by ring
    _ = (Complex.exp (2 * ↑Real.pi * Complex.I / 5)) ^ 3 * (rrTheta 3 τ / ModularForm.eta (τ : ℂ)) := by
        rw [hexp]

/-! #### Exact `S`-Transformation of `rrG` and `rrH` via `jacobiTheta₂_functional_equation` -/

private lemma cpow_half_eq_of_re_pos {w₁ w₂ : ℂ} (hsq : w₁ ^ 2 = w₂ ^ 2)
    (h1 : 0 < w₁.re) (h2 : 0 < w₂.re) : w₁ = w₂ := by
  have hfac : (w₁ - w₂) * (w₁ + w₂) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hre := congrArg Complex.re h
    simp only [add_re, zero_re] at hre
    linarith

private lemma cpow_half_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; linarith
  rw [Complex.cpow_def_of_ne_zero hz_ne]
  have hlog : Complex.log z * (1 / 2 : ℂ) = ↑(Real.log ‖z‖ / 2) + ↑(z.arg / 2) * Complex.I := by
    rw [Complex.log, add_mul]; push_cast; ring
  rw [hlog, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hcos : 0 < Real.cos (z.arg / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    have := abs_lt.mp harg
    constructor <;> linarith
  exact mul_pos (Real.exp_pos _) hcos

private lemma cpow_half_sq {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Complex.log z * (1 / 2 : ℂ)) = Complex.log z by push_cast; ring,
    Complex.exp_log hz]

private lemma arg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < z.arg ∧ z.arg < Real.pi := by
  have hne : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hz; linarith
  have hsin : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]
    exact div_pos hz (norm_pos_iff.mpr hne)
  have h1 : 0 < z.arg := by
    by_contra hle
    push Not at hle
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg z).le
    linarith
  have h2 : z.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi z) fun heq ↦ by
    rw [heq, Real.sin_pi] at hsin; linarith
  exact ⟨h1, h2⟩

private lemma csqrt_I_inv_mul_csqrt_eq (τ : ℍ) :
    (Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) := by
  have hre_it : 0 < (-Complex.I * (τ : ℂ)).re := by
    have : (-Complex.I * (τ : ℂ)).re = (τ : ℂ).im := by simp
    rw [this]; exact τ.im_pos
  have hit_ne : -Complex.I * (τ : ℂ) ≠ 0 := fun h ↦ by rw [h, zero_re] at hre_it; linarith
  have hsq : ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ)) ^ 2 =
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 := by
    rw [mul_pow, inv_pow, cpow_half_sq hit_ne]
    have hI : Complex.sqrt Complex.I ^ 2 = Complex.I := by
      simp [Complex.sqrt]
    have hτ : Complex.sqrt (τ : ℂ) ^ 2 = (τ : ℂ) := by
      simp [Complex.sqrt]
    rw [hI, hτ, inv_I]
  apply cpow_half_eq_of_re_pos hsq _ (cpow_half_re_pos hre_it)
  have hsqrtI : Complex.sqrt Complex.I = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    have hre1 : 0 < (Complex.sqrt Complex.I).re := by
      rw [Complex.sqrt, Complex.cpow_def_of_ne_zero Complex.I_ne_zero]
      have hlog : Complex.log Complex.I * (2 : ℂ)⁻¹ = ↑(Real.pi / 4) * Complex.I := by
        rw [Complex.log, Complex.norm_I, Real.log_one, Complex.arg_I]; push_cast; ring
      rw [hlog, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hre2 : 0 < (((1 + Complex.I) / (Real.sqrt 2 : ℂ)) : ℂ).re := by
      rw [div_ofReal_re, add_re, one_re, Complex.I_re, add_zero]
      exact div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
    apply cpow_half_eq_of_re_pos _ hre1 hre2
    rw [show Complex.sqrt Complex.I ^ 2 = Complex.I by simp [Complex.sqrt],
      div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hnum : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
      linear_combination Complex.I_sq
    rw [hnum]; push_cast; ring
  have hinvI : (Complex.sqrt Complex.I)⁻¹ = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [hsqrtI]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    apply inv_eq_of_mul_eq_one_right
    rw [div_mul_div_comm, ← sq, hsq2]
    have h12 : (1 + Complex.I) * (1 - Complex.I) = 2 := by
      linear_combination -Complex.I_sq
    rw [h12, div_self (by norm_num : (2 : ℂ) ≠ 0)]
  have harg := arg_mem_Ioo_of_im_pos τ.im_pos
  have hst_re : 0 < (Complex.sqrt (τ : ℂ)).re := by
    rw [Complex.sqrt, Complex.cpow_def_of_ne_zero τ.ne_zero]
    have hlog : Complex.log (τ : ℂ) * (2 : ℂ)⁻¹ =
        ↑(Real.log ‖(τ : ℂ)‖ / 2) + ↑((τ : ℂ).arg / 2) * Complex.I := by
      rw [Complex.log, add_mul]; push_cast; ring
    rw [hlog, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2]⟩)
  have hst_im : 0 < (Complex.sqrt (τ : ℂ)).im := by
    rw [Complex.sqrt, Complex.cpow_def_of_ne_zero τ.ne_zero]
    have hlog : Complex.log (τ : ℂ) * (2 : ℂ)⁻¹ =
        ↑(Real.log ‖(τ : ℂ)‖ / 2) + ↑((τ : ℂ).arg / 2) * Complex.I := by
      rw [Complex.log, add_mul]; push_cast; ring
    rw [hlog, Complex.exp_add, Complex.mul_im, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    exact mul_pos (Real.exp_pos _)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [harg.1]) (by linarith [harg.2]))
  rw [hinvI, Complex.mul_re, div_ofReal_re, div_ofReal_im,
    sub_re, one_re, Complex.I_re, sub_zero, sub_im, one_im, Complex.I_im, zero_sub]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have : 1 / Real.sqrt 2 * (Complex.sqrt (τ : ℂ)).re - -1 / Real.sqrt 2 * (Complex.sqrt (τ : ℂ)).im =
      ((Complex.sqrt (τ : ℂ)).re + (Complex.sqrt (τ : ℂ)).im) / Real.sqrt 2 := by ring
  rw [this]
  exact div_pos (add_pos hst_re hst_im) hs2

private lemma cpow_half_five_div (τ : ℍ) :
    1 / (-Complex.I * (5 * (-(τ : ℂ)⁻¹))) ^ (1 / 2 : ℂ) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt 5 : ℂ) := by
  have hre1 : 0 < (-Complex.I * (τ : ℂ)).re := by
    have : (-Complex.I * (τ : ℂ)).re = (τ : ℂ).im := by simp
    rw [this]; exact τ.im_pos
  have hit_ne : -Complex.I * (τ : ℂ) ≠ 0 := fun h ↦ by rw [h, zero_re] at hre1; linarith
  have hw_eq : -Complex.I * (5 * (-(τ : ℂ)⁻¹)) = (5 : ℂ) / (-Complex.I * (τ : ℂ)) := by
    apply eq_div_of_mul_eq hit_ne
    calc -Complex.I * (5 * -(τ : ℂ)⁻¹) * (-Complex.I * (τ : ℂ))
        = -5 * (Complex.I ^ 2) * ((τ : ℂ)⁻¹ * (τ : ℂ)) := by ring
      _ = 5 := by rw [Complex.I_sq, inv_mul_cancel₀ τ.ne_zero]; ring
  have hre2 : 0 < (-Complex.I * (5 * (-(τ : ℂ)⁻¹))).re := by
    rw [hw_eq, div_eq_mul_inv, Complex.mul_re, show (5 : ℂ).re = 5 by norm_num,
      show (5 : ℂ).im = 0 by norm_num, zero_mul, sub_zero, Complex.inv_re]
    exact mul_pos (by norm_num) (div_pos hre1 (Complex.normSq_pos.mpr hit_ne))
  have hw_ne : -Complex.I * (5 * (-(τ : ℂ)⁻¹)) ≠ 0 := fun h ↦ by rw [h, zero_re] at hre2; linarith
  have hl_ne : ((-Complex.I * (5 * (-(τ : ℂ)⁻¹))) ^ (1 / 2 : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hw_ne]; exact Complex.exp_ne_zero _
  have hsq : (1 / (-Complex.I * (5 * (-(τ : ℂ)⁻¹))) ^ (1 / 2 : ℂ)) ^ 2 =
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt 5 : ℂ)) ^ 2 := by
    rw [div_pow, one_pow, div_pow, cpow_half_sq hw_ne, cpow_half_sq hit_ne,
      ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), hw_eq]
    field_simp [hit_ne]
    push_cast; ring
  have hpos1 : 0 < (1 / (-Complex.I * (5 * (-(τ : ℂ)⁻¹))) ^ (1 / 2 : ℂ)).re := by
    rw [one_div, Complex.inv_re]
    exact div_pos (cpow_half_re_pos hre2) (Complex.normSq_pos.mpr hl_ne)
  have hpos2 : 0 < ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt 5 : ℂ)).re := by
    rw [div_ofReal_re]
    exact div_pos (cpow_half_re_pos hre1) (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))
  exact cpow_half_eq_of_re_pos hsq hpos1 hpos2

private lemma tsum_int_split_five (f : ℤ → ℂ) (hf : Summable f) :
    (∑' k : ℤ, f k) =
      (∑' n : ℤ, f (5 * n - 2)) + (∑' n : ℤ, f (5 * n - 1)) +
      (∑' n : ℤ, f (5 * n)) + (∑' n : ℤ, f (5 * n + 1)) +
      (∑' n : ℤ, f (5 * n + 2)) := by
  let e : ℤ × Fin 5 ≃ ℤ :=
    { toFun := fun p ↦ 5 * p.1 + ((p.2 : ℤ) - 2)
      invFun := fun k ↦ ((k + 2) / 5, ⟨((k + 2) % 5).toNat, by omega⟩)
      left_inv := fun ⟨n, ⟨r, hr⟩⟩ ↦ by
        ext <;> dsimp only <;> omega
      right_inv := fun k ↦ by
        dsimp only
        have h1 : 0 ≤ (k + 2) % 5 := Int.emod_nonneg _ (by decide)
        have h2 : (k + 2) % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
        omega }
  rw [← e.tsum_eq]
  have hprod : Summable (fun p : ℤ × Fin 5 ↦ f (e p)) := hf.comp_injective e.injective
  rw [hprod.tsum_prod' (fun n ↦ (hasSum_fintype _).summable)]
  have hsum : ∀ n : ℤ, (∑ r : Fin 5, f (e (n, r))) =
      f (5 * n - 2) + f (5 * n - 1) + f (5 * n) + f (5 * n + 1) + f (5 * n + 2) := by
    intro n
    rw [Fin.sum_univ_five]
    have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    simp only [e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [show 5 * n + ((0 : ℤ) - 2) = 5 * n - 2 by ring,
      show 5 * n + ((1 : ℤ) - 2) = 5 * n - 1 by ring,
      show 5 * n + ((2 : ℤ) - 2) = 5 * n by ring,
      show 5 * n + ((3 : ℤ) - 2) = 5 * n + 1 by ring,
      show 5 * n + ((4 : ℤ) - 2) = 5 * n + 2 by ring]
  simp_rw [tsum_fintype, hsum]
  have hs : ∀ r : ℤ, Summable (fun n : ℤ ↦ f (5 * n + r)) := fun r ↦
    hf.comp_injective fun a b hab ↦ by omega
  have hs_sub : ∀ r : ℤ, Summable (fun n : ℤ ↦ f (5 * n - r)) := fun r ↦ by
    simpa [sub_eq_add_neg] using hs (-r)
  have hs0 : Summable (fun n : ℤ ↦ f (5 * n)) := by simpa using hs 0
  rw [Summable.tsum_add (((hs_sub 2).add (hs_sub 1)).add hs0 |>.add (hs 1)) (hs 2),
    Summable.tsum_add (((hs_sub 2).add (hs_sub 1)).add hs0) (hs 1),
    Summable.tsum_add ((hs_sub 2).add (hs_sub 1)) hs0,
    Summable.tsum_add (hs_sub 2) (hs_sub 1)]

theorem rrTheta_eq_tsum (c : ℤ) (τ : ℍ) :
    rrTheta c τ =
      ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) * ((10 * n + c : ℤ) : ℂ) ^ 2 / 20) := by
  rw [rrTheta, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  have harg : (c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20 +
      (2 * ↑Real.pi * Complex.I * (n : ℂ) * ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) +
        ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ))) =
      (n : ℂ) * ↑Real.pi * Complex.I +
        ↑Real.pi * Complex.I * (τ : ℂ) * ((10 * n + c : ℤ) : ℂ) ^ 2 / 20 := by
    push_cast; ring
  rw [harg, Complex.exp_add, cexp_pi_I_int]

private lemma rrTheta_S_aux (c : ℤ) (hc : Odd c) (τ : ℍ) :
    rrTheta c (ModularGroup.S • τ) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt 5 : ℂ) *
        ((Complex.exp ((c : ℂ) * Real.pi * Complex.I / 10) +
          Complex.exp (-((c : ℂ) * Real.pi * Complex.I / 10))) * rrTheta 1 τ +
         (Complex.exp (3 * (c : ℂ) * Real.pi * Complex.I / 10) +
          Complex.exp (-(3 * (c : ℂ) * Real.pi * Complex.I / 10))) * rrTheta 3 τ) := by
  rw [modular_S_smul, rrTheta, UpperHalfPlane.coe_mk, inv_neg]
  have hS_eq : jacobiTheta₂ ((c : ℂ) * (-(τ : ℂ)⁻¹) / 2 + 1 / 2) (5 * (-(τ : ℂ)⁻¹)) =
      1 / (-Complex.I * (5 * (-(τ : ℂ)⁻¹))) ^ (1 / 2 : ℂ) *
        Complex.exp (-Real.pi * Complex.I * ((c : ℂ) * (-(τ : ℂ)⁻¹) / 2 + 1 / 2) ^ 2 /
          (5 * (-(τ : ℂ)⁻¹))) *
        jacobiTheta₂ (((c : ℂ) * (-(τ : ℂ)⁻¹) / 2 + 1 / 2) / (5 * (-(τ : ℂ)⁻¹)))
          (-1 / (5 * (-(τ : ℂ)⁻¹))) :=
    jacobiTheta₂_functional_equation _ _
  rw [hS_eq, cpow_half_five_div]
  have htau_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hz_arg : ((c : ℂ) * (-(τ : ℂ)⁻¹) / 2 + 1 / 2) / (5 * (-(τ : ℂ)⁻¹)) =
      (-(τ : ℂ) + (c : ℂ)) / 10 := by
    field_simp [htau_ne]; ring
  have hw_arg : -1 / (5 * (-(τ : ℂ)⁻¹)) = (τ : ℂ) / 5 := by
    field_simp [htau_ne]
  rw [hz_arg, hw_arg]
  have hexp_comb : Complex.exp ((c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt 5 : ℂ) *
        Complex.exp (-↑Real.pi * Complex.I * ((c : ℂ) * (-(τ : ℂ)⁻¹) / 2 + 1 / 2) ^ 2 /
          (5 * (-(τ : ℂ)⁻¹))) *
        jacobiTheta₂ ((-(τ : ℂ) + (c : ℂ)) / 10) ((τ : ℂ) / 5)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt 5 : ℂ) *
        (Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - (c : ℂ) * ↑Real.pi * Complex.I / 10) *
          jacobiTheta₂ ((-(τ : ℂ) + (c : ℂ)) / 10) ((τ : ℂ) / 5)) := by
    have h1 : Complex.exp ((c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
        Complex.exp (-↑Real.pi * Complex.I * ((c : ℂ) * (-(τ : ℂ)⁻¹) / 2 + 1 / 2) ^ 2 /
          (5 * (-(τ : ℂ)⁻¹))) =
        Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - (c : ℂ) * ↑Real.pi * Complex.I / 10) := by
      rw [← Complex.exp_add]; congr 1; field_simp [htau_ne]; ring
    calc _ = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt 5 : ℂ) *
          ((Complex.exp ((c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (-(τ : ℂ)⁻¹) / 20) *
            Complex.exp (-↑Real.pi * Complex.I * ((c : ℂ) * (-(τ : ℂ)⁻¹) / 2 + 1 / 2) ^ 2 /
              (5 * (-(τ : ℂ)⁻¹)))) *
            jacobiTheta₂ ((-(τ : ℂ) + (c : ℂ)) / 10) ((τ : ℂ) / 5)) := by ring
      _ = _ := by rw [h1]
  rw [hexp_comb]
  congr 1
  rw [jacobiTheta₂, ← tsum_mul_left]
  have him : 0 < ((τ : ℂ) / 5).im := by
    have : ((τ : ℂ) / 5).im = (τ : ℂ).im / 5 := by simp
    rw [this]; exact div_pos τ.im_pos (by norm_num)
  have hsum : Summable (fun k : ℤ ↦
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - (c : ℂ) * ↑Real.pi * Complex.I / 10) *
        jacobiTheta₂_term k ((-(τ : ℂ) + (c : ℂ)) / 10) ((τ : ℂ) / 5)) :=
    ((summable_jacobiTheta₂_term_iff _ _).mpr him).mul_left _
  rw [tsum_int_split_five _ hsum]
  have hterm : ∀ k : ℤ,
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - (c : ℂ) * ↑Real.pi * Complex.I / 10) *
        jacobiTheta₂_term k ((-(τ : ℂ) + (c : ℂ)) / 10) ((τ : ℂ) / 5) =
      Complex.exp ((c : ℂ) * ((2 * k - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
        Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * k - 1 : ℤ) : ℂ) ^ 2 / 20) := by
    intro k
    rw [jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hterm]
  have hodd_pow : ∀ n : ℤ, Complex.exp ((c : ℂ) * (n : ℂ) * ↑Real.pi * Complex.I) = (-1 : ℂ) ^ n := by
    intro n
    obtain ⟨m, rfl⟩ := hc
    rw [show (((2 * m + 1 : ℤ) : ℂ) * (n : ℂ) * ↑Real.pi * Complex.I) =
        ((n : ℂ) * ↑Real.pi * Complex.I) + ((((m * n + m * n : ℤ) : ℂ) * ↑Real.pi * Complex.I)) by
      push_cast; ring,
      Complex.exp_add, cexp_pi_I_even _ ⟨m * n, rfl⟩, mul_one, cexp_pi_I_int]
  have hclass : ∀ r : ℤ,
      (∑' n : ℤ, Complex.exp ((c : ℂ) * ((2 * (5 * n + r) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
          Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * (5 * n + r) - 1 : ℤ) : ℂ) ^ 2 / 20)) =
        Complex.exp ((c : ℂ) * ((2 * r - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
          ∑' n : ℤ, (-1 : ℂ) ^ n *
            Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((10 * n + (2 * r - 1) : ℤ) : ℂ) ^ 2 / 20) := by
    intro r
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hphase : Complex.exp ((c : ℂ) * ((2 * (5 * n + r) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) =
        Complex.exp ((c : ℂ) * ((2 * r - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) * (-1 : ℂ) ^ n := by
      rw [← hodd_pow n, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hsq : ((2 * (5 * n + r) - 1 : ℤ) : ℂ) = ((10 * n + (2 * r - 1) : ℤ) : ℂ) := by
      push_cast; ring
    rw [hphase, hsq, mul_assoc]
  have hc_m2 : (∑' n : ℤ, Complex.exp ((c : ℂ) * ((2 * (5 * n - 2) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * (5 * n - 2) - 1 : ℤ) : ℂ) ^ 2 / 20)) = 0 := by
    have h := hclass (-2)
    simp only [show ∀ n : ℤ, 5 * n + -2 = 5 * n - 2 by intro n; ring] at h
    rw [h]
    suffices h0 : (∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((10 * n + (2 * (-2) - 1) : ℤ) : ℂ) ^ 2 / 20)) = 0 by
      rw [h0, mul_zero]
    let eInv : ℤ ≃ ℤ := ⟨fun n ↦ 1 - n, fun n ↦ 1 - n, fun n ↦ by ring, fun n ↦ by ring⟩
    have hneg : (∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((10 * n + (2 * (-2) - 1) : ℤ) : ℂ) ^ 2 / 20)) =
      -(∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((10 * n + (2 * (-2) - 1) : ℤ) : ℂ) ^ 2 / 20)) := by
      conv_lhs => rw [← eInv.tsum_eq]
      rw [← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      have h1 : (-1 : ℂ) ^ (1 - n) = -((-1 : ℂ) ^ n) := by
        rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, div_eq_mul_inv, ← _root_.zpow_neg]
        have : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
          rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]
        rw [this]; ring
      have h2 : ((10 * (1 - n) + (2 * (-2) - 1) : ℤ) : ℂ) ^ 2 =
          ((10 * n + (2 * (-2) - 1) : ℤ) : ℂ) ^ 2 := by push_cast; ring
      simp only [eInv, Equiv.coe_fn_mk, h1, h2, neg_mul]
    linear_combination hneg / 2
  have hc_m1 : (∑' n : ℤ, Complex.exp ((c : ℂ) * ((2 * (5 * n - 1) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * (5 * n - 1) - 1 : ℤ) : ℂ) ^ 2 / 20)) =
      Complex.exp (-(3 * (c : ℂ) * ↑Real.pi * Complex.I / 10)) * rrTheta 3 τ := by
    have h := hclass (-1)
    simp only [show ∀ n : ℤ, 5 * n + -1 = 5 * n - 1 by intro n; ring] at h
    rw [h, rrTheta_eq_tsum 3]
    congr 1
    · congr 1; push_cast; ring
    · rw [← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      have h1 : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]
      have h2 : ((10 * (-n) + (2 * (-1) - 1) : ℤ) : ℂ) ^ 2 = ((10 * n + 3 : ℤ) : ℂ) ^ 2 := by
        push_cast; ring
      simp only [Equiv.neg_apply, h1, h2]
  have hc_0 : (∑' n : ℤ, Complex.exp ((c : ℂ) * ((2 * (5 * n) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * (5 * n) - 1 : ℤ) : ℂ) ^ 2 / 20)) =
      Complex.exp (-((c : ℂ) * ↑Real.pi * Complex.I / 10)) * rrTheta 1 τ := by
    have h := hclass 0
    simp only [add_zero] at h
    rw [h, rrTheta_eq_tsum 1]
    congr 1
    · congr 1; push_cast; ring
    · rw [← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      have h1 : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]
      have h2 : ((10 * (-n) + (2 * 0 - 1) : ℤ) : ℂ) ^ 2 = ((10 * n + 1 : ℤ) : ℂ) ^ 2 := by
        push_cast; ring
      simp only [Equiv.neg_apply, h1, h2]
  have hc_1 : (∑' n : ℤ, Complex.exp ((c : ℂ) * ((2 * (5 * n + 1) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * (5 * n + 1) - 1 : ℤ) : ℂ) ^ 2 / 20)) =
      Complex.exp ((c : ℂ) * ↑Real.pi * Complex.I / 10) * rrTheta 1 τ := by
    rw [hclass 1, rrTheta_eq_tsum 1]
    congr 2; push_cast; ring
  have hc_2 : (∑' n : ℤ, Complex.exp ((c : ℂ) * ((2 * (5 * n + 2) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * (5 * n + 2) - 1 : ℤ) : ℂ) ^ 2 / 20)) =
      Complex.exp (3 * (c : ℂ) * ↑Real.pi * Complex.I / 10) * rrTheta 3 τ := by
    rw [hclass 2, rrTheta_eq_tsum 3]
    congr 2; push_cast; ring
  rw [hc_m2, hc_m1, hc_0, hc_1, hc_2]
  ring

private lemma sqrt5_eq_zeta5 : (Real.sqrt 5 : ℂ) = zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4 := by
  have hz5 : zeta5 ^ 5 = 1 := zeta5_pow_five
  have hz6 : zeta5 ^ 6 = zeta5 := by rw [pow_succ, hz5, one_mul]
  have hz7 : zeta5 ^ 7 = zeta5 ^ 2 := by rw [show (7 : ℕ) = 5 + 2 by rfl, pow_add, hz5, one_mul]
  have hz8 : zeta5 ^ 8 = zeta5 ^ 3 := by rw [show (8 : ℕ) = 5 + 3 by rfl, pow_add, hz5, one_mul]
  have hsq : (zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4) ^ 2 = 5 := by
    calc (zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4) ^ 2
        = zeta5 ^ 2 - 2 * zeta5 ^ 3 - zeta5 ^ 4 + 4 * zeta5 ^ 5 - zeta5 ^ 6 - 2 * zeta5 ^ 7 + zeta5 ^ 8 := by ring
      _ = 5 - (1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4) := by rw [hz5, hz6, hz7, hz8]; ring
      _ = 5 := by rw [zeta5_cyclotomic, sub_zero]
  have hre : 0 < (zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4).re := by
    have hz : ∀ k : ℕ, (zeta5 ^ k).re = Real.cos (k * (2 * Real.pi / 5)) := fun k ↦ by
      rw [zeta5, ← Complex.exp_nat_mul,
        show (k : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = ↑((k : ℝ) * (2 * Real.pi / 5)) * Complex.I by
          push_cast; ring, Complex.exp_ofReal_mul_I_re]
    rw [add_re, sub_re, sub_re, show zeta5.re = (zeta5 ^ 1).re by rw [pow_one],
      hz 1, hz 2, hz 3, hz 4]
    have hc1 : 0 < Real.cos (1 * (2 * Real.pi / 5)) := by
      apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]
    have hc4 : 0 < Real.cos (4 * (2 * Real.pi / 5)) := by
      have : Real.cos (4 * (2 * Real.pi / 5)) = Real.cos (2 * Real.pi / 5) := by
        rw [show 4 * (2 * Real.pi / 5) = 2 * Real.pi - 2 * Real.pi / 5 by ring,
          Real.cos_two_pi_sub]
      rw [this]; simpa using hc1
    have hc2 : Real.cos (2 * (2 * Real.pi / 5)) < 0 := by
      rw [show 2 * (2 * Real.pi / 5) = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
      linarith [Real.cos_pos_of_mem_Ioo (x := Real.pi / 5)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    have hc3 : Real.cos (3 * (2 * Real.pi / 5)) < 0 := by
      rw [show 3 * (2 * Real.pi / 5) = Real.pi / 5 + Real.pi by ring, Real.cos_add_pi]
      linarith [Real.cos_pos_of_mem_Ioo (x := Real.pi / 5)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    linarith
  have hsq' : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = (zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4) ^ 2 := by
    rw [hsq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  exact cpow_half_eq_of_re_pos hsq' (by simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]) hre

private lemma sDiag_eq :
    q5Eval ⟨-1, -2, -3, 1⟩ / 5 =
      -Complex.I * ((Complex.exp (Real.pi * Complex.I / 10) +
        Complex.exp (-(Real.pi * Complex.I / 10))) / (Real.sqrt 5 : ℂ)) := by
  have hexp1 : -Complex.I * (Complex.exp (↑Real.pi * Complex.I / 10) +
      Complex.exp (-(↑Real.pi * Complex.I / 10))) = -(zeta5 - zeta5 ^ 4) := by
    have hI : (-Complex.I : ℂ) = Complex.exp (-(↑Real.pi * Complex.I / 2)) := by
      rw [show -(↑Real.pi * Complex.I / 2) = ↑(-(Real.pi / 2)) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [hI, mul_add, ← Complex.exp_add, ← Complex.exp_add, zeta5, ← Complex.exp_nat_mul]
    have h1 : Complex.exp (-(↑Real.pi * Complex.I / 2) + ↑Real.pi * Complex.I / 10) =
        Complex.exp (4 * (2 * ↑Real.pi * Complex.I / 5)) := by
      rw [show -(↑Real.pi * Complex.I / 2) + ↑Real.pi * Complex.I / 10 =
          4 * (2 * ↑Real.pi * Complex.I / 5) - 2 * ↑Real.pi * Complex.I by ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have h2 : Complex.exp (-(↑Real.pi * Complex.I / 2) + -(↑Real.pi * Complex.I / 10)) =
        -Complex.exp (2 * ↑Real.pi * Complex.I / 5) := by
      rw [show -(↑Real.pi * Complex.I / 2) + -(↑Real.pi * Complex.I / 10) =
          2 * ↑Real.pi * Complex.I / 5 - ↑Real.pi * Complex.I by ring,
        Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    rw [h1, h2]; push_cast; ring
  rw [← mul_div_assoc, hexp1, sqrt5_eq_zeta5]
  have hs5_ne : (zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4 : ℂ) ≠ 0 := by
    rw [← sqrt5_eq_zeta5]; exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
  rw [div_eq_div_iff (by norm_num : (5 : ℂ) ≠ 0) hs5_ne]
  have hz5 : zeta5 ^ 5 = 1 := zeta5_pow_five
  have hz6 : zeta5 ^ 6 = zeta5 := by rw [pow_succ, hz5, one_mul]
  have hz7 : zeta5 ^ 7 = zeta5 ^ 2 := by rw [show (7 : ℕ) = 5 + 2 by rfl, pow_add, hz5, one_mul]
  simp only [q5Eval]
  push_cast
  calc (-1 + -2 * zeta5 + -3 * zeta5 ^ 2 + 1 * zeta5 ^ 3) *
        (zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4)
      = -zeta5 - zeta5 ^ 2 + 5 * zeta5 ^ 4 - 4 * zeta5 ^ 6 + zeta5 ^ 7 := by ring
    _ = -(zeta5 - zeta5 ^ 4) * 5 := by rw [hz6, hz7]; ring

private lemma sOff_eq :
    q5Eval ⟨-2, -4, -1, -3⟩ / 5 =
      -Complex.I * ((Complex.exp (3 * Real.pi * Complex.I / 10) +
        Complex.exp (-(3 * Real.pi * Complex.I / 10))) / (Real.sqrt 5 : ℂ)) := by
  have hexp2 : -Complex.I * (Complex.exp (3 * ↑Real.pi * Complex.I / 10) +
      Complex.exp (-(3 * ↑Real.pi * Complex.I / 10))) = -(zeta5 ^ 2 - zeta5 ^ 3) := by
    have hI : (-Complex.I : ℂ) = Complex.exp (-(↑Real.pi * Complex.I / 2)) := by
      rw [show -(↑Real.pi * Complex.I / 2) = ↑(-(Real.pi / 2)) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [hI, mul_add, ← Complex.exp_add, ← Complex.exp_add, zeta5, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul]
    have h1 : Complex.exp (-(↑Real.pi * Complex.I / 2) + 3 * ↑Real.pi * Complex.I / 10) =
        -Complex.exp (2 * (2 * ↑Real.pi * Complex.I / 5)) := by
      rw [show -(↑Real.pi * Complex.I / 2) + 3 * ↑Real.pi * Complex.I / 10 =
          2 * (2 * ↑Real.pi * Complex.I / 5) - ↑Real.pi * Complex.I by ring,
        Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    have h2 : Complex.exp (-(↑Real.pi * Complex.I / 2) + -(3 * ↑Real.pi * Complex.I / 10)) =
        Complex.exp (3 * (2 * ↑Real.pi * Complex.I / 5)) := by
      rw [show -(↑Real.pi * Complex.I / 2) + -(3 * ↑Real.pi * Complex.I / 10) =
          3 * (2 * ↑Real.pi * Complex.I / 5) - 2 * ↑Real.pi * Complex.I by ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [h1, h2]; push_cast; ring
  rw [← mul_div_assoc, hexp2, sqrt5_eq_zeta5]
  have hs5_ne : (zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4 : ℂ) ≠ 0 := by
    rw [← sqrt5_eq_zeta5]; exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
  rw [div_eq_div_iff (by norm_num : (5 : ℂ) ≠ 0) hs5_ne]
  have hz5 : zeta5 ^ 5 = 1 := zeta5_pow_five
  have hz6 : zeta5 ^ 6 = zeta5 := by rw [pow_succ, hz5, one_mul]
  have hz7 : zeta5 ^ 7 = zeta5 ^ 2 := by rw [show (7 : ℕ) = 5 + 2 by rfl, pow_add, hz5, one_mul]
  simp only [q5Eval]
  push_cast
  calc (-2 + -4 * zeta5 + -1 * zeta5 ^ 2 + -3 * zeta5 ^ 3) *
        (zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4)
      = -2 * zeta5 - 2 * zeta5 ^ 2 + 5 * zeta5 ^ 3 + 2 * zeta5 ^ 6 - 3 * zeta5 ^ 7 := by ring
    _ = -(zeta5 ^ 2 - zeta5 ^ 3) * 5 := by rw [hz6, hz7]; ring

private lemma exp_nine_pi_ten_add :
    Complex.exp (9 * Real.pi * Complex.I / 10) + Complex.exp (-(9 * Real.pi * Complex.I / 10)) =
      -(Complex.exp (Real.pi * Complex.I / 10) + Complex.exp (-(Real.pi * Complex.I / 10))) := by
  have h1 : Complex.exp (9 * ↑Real.pi * Complex.I / 10) =
      -Complex.exp (-(↑Real.pi * Complex.I / 10)) := by
    rw [show 9 * ↑Real.pi * Complex.I / 10 = -(↑Real.pi * Complex.I / 10) + ↑Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h2 : Complex.exp (-(9 * ↑Real.pi * Complex.I / 10)) =
      -Complex.exp (↑Real.pi * Complex.I / 10) := by
    rw [show -(9 * ↑Real.pi * Complex.I / 10) = ↑Real.pi * Complex.I / 10 - ↑Real.pi * Complex.I by ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  rw [h1, h2]; ring

theorem rrG_S (τ : ℍ) :
    LostNotebook.Core.ModularSturm.etaSqChar ModularGroup.S ^ 5 * rrG (ModularGroup.S • τ) =
      rrRep5 ModularGroup.S 0 0 * rrG τ + rrRep5 ModularGroup.S 0 1 * rrH τ := by
  have hηS : ModularForm.eta (((ModularGroup.S • τ : ℍ) : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * ModularForm.eta (τ : ℂ) := by
    rw [modular_S_smul, UpperHalfPlane.coe_mk, ← csqrt_I_inv_mul_csqrt_eq, mul_assoc]
    have h := ModularForm.eta_comp_eq_csqrt_I_inv τ.im_pos
    simpa [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, neg_div, one_div] using h
  have hη_ne : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have hit_ne : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    have hre : 0 < (-Complex.I * (τ : ℂ)).re := by
      have : (-Complex.I * (τ : ℂ)).re = (τ : ℂ).im := by simp
      rw [this]; exact τ.im_pos
    have hne : -Complex.I * (τ : ℂ) ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; linarith
    rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
  have hchar : LostNotebook.Core.ModularSturm.etaSqChar ModularGroup.S ^ 5 = -Complex.I := by
    rw [LostNotebook.Core.ModularSturm.etaSqChar_S]
    have : (-Complex.I) ^ 5 = ((-Complex.I) ^ 2) ^ 2 * (-Complex.I) := by ring
    rw [this, neg_sq, Complex.I_sq]; norm_num
  rw [hchar, rrG, rrG, rrH, rrTheta_S_aux 1 ⟨0, by ring⟩, hηS, rrRep5_S, matQ5Eval, matQ5S5]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_one, one_mul, mul_one, sDiag_eq, sOff_eq]
  simp only [neg_mul] at hit_ne ⊢
  field_simp [hη_ne, hit_ne]
  ring

theorem rrH_S (τ : ℍ) :
    LostNotebook.Core.ModularSturm.etaSqChar ModularGroup.S ^ 5 * rrH (ModularGroup.S • τ) =
      rrRep5 ModularGroup.S 1 0 * rrG τ + rrRep5 ModularGroup.S 1 1 * rrH τ := by
  have hηS : ModularForm.eta (((ModularGroup.S • τ : ℍ) : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * ModularForm.eta (τ : ℂ) := by
    rw [modular_S_smul, UpperHalfPlane.coe_mk, ← csqrt_I_inv_mul_csqrt_eq, mul_assoc]
    have h := ModularForm.eta_comp_eq_csqrt_I_inv τ.im_pos
    simpa [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, neg_div, one_div] using h
  have hη_ne : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have hit_ne : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    have hre : 0 < (-Complex.I * (τ : ℂ)).re := by
      have : (-Complex.I * (τ : ℂ)).re = (τ : ℂ).im := by simp
      rw [this]; exact τ.im_pos
    have hne : -Complex.I * (τ : ℂ) ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; linarith
    rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
  have hchar : LostNotebook.Core.ModularSturm.etaSqChar ModularGroup.S ^ 5 = -Complex.I := by
    rw [LostNotebook.Core.ModularSturm.etaSqChar_S]
    have : (-Complex.I) ^ 5 = ((-Complex.I) ^ 2) ^ 2 * (-Complex.I) := by ring
    rw [this, neg_sq, Complex.I_sq]; norm_num
  rw [hchar, rrH, rrG, rrH, rrTheta_S_aux 3 ⟨1, by ring⟩, hηS, rrRep5_S, matQ5Eval, matQ5S5]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_ofNat, q5Eval_neg, neg_div, sDiag_eq, sOff_eq]
  have h9' : 3 * (3 : ℂ) * ↑Real.pi * Complex.I / 10 = 9 * ↑Real.pi * Complex.I / 10 := by ring
  rw [h9', exp_nine_pi_ten_add]
  simp only [neg_mul] at hit_ne ⊢
  field_simp [hη_ne, hit_ne]
  ring

/-- **Exact `SL(2, ℤ)` Vector Transformation Law for `(rrG, rrH)`**:
for every `γ ∈ SL(2, ℤ)` and `τ ∈ ℍ`,
`(etaSqChar γ)^5 • [rrG (γ • τ), rrH (γ • τ)]ᵀ = rrRep5 γ * [rrG τ, rrH τ]ᵀ`. -/
theorem rrGH_slash_SL2Z (γ : SL(2, ℤ)) (τ : ℍ) :
    (LostNotebook.Core.ModularSturm.etaSqChar γ ^ 5 * rrG (γ • τ) =
      rrRep5 γ 0 0 * rrG τ + rrRep5 γ 0 1 * rrH τ) ∧
    (LostNotebook.Core.ModularSturm.etaSqChar γ ^ 5 * rrH (γ • τ) =
      rrRep5 γ 1 0 * rrG τ + rrRep5 γ 1 1 * rrH τ) := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  revert τ
  refine Subgroup.closure_induction
    (p := fun g _ ↦ ∀ τ : ℍ,
      (LostNotebook.Core.ModularSturm.etaSqChar g ^ 5 * rrG (g • τ) =
        rrRep5 g 0 0 * rrG τ + rrRep5 g 0 1 * rrH τ) ∧
      (LostNotebook.Core.ModularSturm.etaSqChar g ^ 5 * rrH (g • τ) =
        rrRep5 g 1 0 * rrG τ + rrRep5 g 1 1 * rrH τ))
    ?_ ?_ ?_ ?_ hmem
  · intro g hg τ
    rcases hg with rfl | rfl
    · exact ⟨rrG_S τ, rrH_S τ⟩
    · refine ⟨?_, ?_⟩
      · simpa [rrRep5_T] using rrG_T τ
      · simpa [rrRep5_T] using rrH_T τ
  · intro τ
    simp [LostNotebook.Core.ModularSturm.etaSqChar_one, rrRep5_one]
  · intro x y _ _ ihx ihy τ
    obtain ⟨hxG, hxH⟩ := ihx (y • τ)
    obtain ⟨hyG, hyH⟩ := ihy τ
    rw [LostNotebook.Core.ModularSturm.etaSqChar_mul, mul_pow, mul_smul, rrRep5_mul]
    constructor
    · calc LostNotebook.Core.ModularSturm.etaSqChar x ^ 5 *
            LostNotebook.Core.ModularSturm.etaSqChar y ^ 5 * rrG (x • y • τ)
          = LostNotebook.Core.ModularSturm.etaSqChar y ^ 5 *
              (LostNotebook.Core.ModularSturm.etaSqChar x ^ 5 * rrG (x • y • τ)) := by ring
        _ = rrRep5 x 0 0 * (LostNotebook.Core.ModularSturm.etaSqChar y ^ 5 * rrG (y • τ)) +
              rrRep5 x 0 1 * (LostNotebook.Core.ModularSturm.etaSqChar y ^ 5 * rrH (y • τ)) := by
            rw [hxG]; ring
        _ = (rrRep5 x * rrRep5 y) 0 0 * rrG τ + (rrRep5 x * rrRep5 y) 0 1 * rrH τ := by
            rw [hyG, hyH]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · calc LostNotebook.Core.ModularSturm.etaSqChar x ^ 5 *
            LostNotebook.Core.ModularSturm.etaSqChar y ^ 5 * rrH (x • y • τ)
          = LostNotebook.Core.ModularSturm.etaSqChar y ^ 5 *
              (LostNotebook.Core.ModularSturm.etaSqChar x ^ 5 * rrH (x • y • τ)) := by ring
        _ = rrRep5 x 1 0 * (LostNotebook.Core.ModularSturm.etaSqChar y ^ 5 * rrG (y • τ)) +
              rrRep5 x 1 1 * (LostNotebook.Core.ModularSturm.etaSqChar y ^ 5 * rrH (y • τ)) := by
            rw [hxH]; ring
        _ = (rrRep5 x * rrRep5 y) 1 0 * rrG τ + (rrRep5 x * rrRep5 y) 1 1 * rrH τ := by
            rw [hyG, hyH]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · intro x _ ihx τ
    obtain ⟨hG, hH⟩ := ihx (x⁻¹ • τ)
    rw [smul_inv_smul] at hG hH
    have hprod : rrRep5 x⁻¹ * rrRep5 x = 1 := by rw [← rrRep5_mul, inv_mul_cancel, rrRep5_one]
    have h00 : rrRep5 x⁻¹ 0 0 * rrRep5 x 0 0 + rrRep5 x⁻¹ 0 1 * rrRep5 x 1 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hprod 0) 0
    have h01 : rrRep5 x⁻¹ 0 0 * rrRep5 x 0 1 + rrRep5 x⁻¹ 0 1 * rrRep5 x 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hprod 0) 1
    have h10 : rrRep5 x⁻¹ 1 0 * rrRep5 x 0 0 + rrRep5 x⁻¹ 1 1 * rrRep5 x 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hprod 1) 0
    have h11 : rrRep5 x⁻¹ 1 0 * rrRep5 x 0 1 + rrRep5 x⁻¹ 1 1 * rrRep5 x 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hprod 1) 1
    have hχ : LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 *
        LostNotebook.Core.ModularSturm.etaSqChar x ^ 5 = 1 := by
      rw [← mul_pow, ← LostNotebook.Core.ModularSturm.etaSqChar_mul, inv_mul_cancel,
        LostNotebook.Core.ModularSturm.etaSqChar_one, one_pow]
    constructor
    · calc LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 * rrG (x⁻¹ • τ)
          = LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 *
              ((rrRep5 x⁻¹ 0 0 * rrRep5 x 0 0 + rrRep5 x⁻¹ 0 1 * rrRep5 x 1 0) * rrG (x⁻¹ • τ) +
               (rrRep5 x⁻¹ 0 0 * rrRep5 x 0 1 + rrRep5 x⁻¹ 0 1 * rrRep5 x 1 1) * rrH (x⁻¹ • τ)) := by
            rw [h00, h01]; ring
        _ = LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 *
              (rrRep5 x⁻¹ 0 0 * (rrRep5 x 0 0 * rrG (x⁻¹ • τ) + rrRep5 x 0 1 * rrH (x⁻¹ • τ)) +
               rrRep5 x⁻¹ 0 1 * (rrRep5 x 1 0 * rrG (x⁻¹ • τ) + rrRep5 x 1 1 * rrH (x⁻¹ • τ))) := by ring
        _ = (LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 *
              LostNotebook.Core.ModularSturm.etaSqChar x ^ 5) *
              (rrRep5 x⁻¹ 0 0 * rrG τ + rrRep5 x⁻¹ 0 1 * rrH τ) := by rw [← hG, ← hH]; ring
        _ = rrRep5 x⁻¹ 0 0 * rrG τ + rrRep5 x⁻¹ 0 1 * rrH τ := by rw [hχ, one_mul]
    · calc LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 * rrH (x⁻¹ • τ)
          = LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 *
              ((rrRep5 x⁻¹ 1 0 * rrRep5 x 0 0 + rrRep5 x⁻¹ 1 1 * rrRep5 x 1 0) * rrG (x⁻¹ • τ) +
               (rrRep5 x⁻¹ 1 0 * rrRep5 x 0 1 + rrRep5 x⁻¹ 1 1 * rrRep5 x 1 1) * rrH (x⁻¹ • τ)) := by
            rw [h10, h11]; ring
        _ = LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 *
              (rrRep5 x⁻¹ 1 0 * (rrRep5 x 0 0 * rrG (x⁻¹ • τ) + rrRep5 x 0 1 * rrH (x⁻¹ • τ)) +
               rrRep5 x⁻¹ 1 1 * (rrRep5 x 1 0 * rrG (x⁻¹ • τ) + rrRep5 x 1 1 * rrH (x⁻¹ • τ))) := by ring
        _ = (LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 *
              LostNotebook.Core.ModularSturm.etaSqChar x ^ 5) *
              (rrRep5 x⁻¹ 1 0 * rrG τ + rrRep5 x⁻¹ 1 1 * rrH τ) := by rw [← hG, ← hH]; ring
        _ = rrRep5 x⁻¹ 1 0 * rrG τ + rrRep5 x⁻¹ 1 1 * rrH τ := by rw [hχ, one_mul]

end LostNotebook.FortyIdentities.SturmP236
