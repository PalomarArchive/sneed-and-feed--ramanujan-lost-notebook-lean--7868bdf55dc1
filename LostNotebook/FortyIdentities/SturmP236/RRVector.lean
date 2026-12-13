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
  refine (DifferentiableOn.congr (f := fun z : ℂ ↦
      Complex.exp ((c : ℂ) ^ 2 * Real.pi * Complex.I * z / 20) *
        jacobiTheta₂ ((c : ℂ) * z / 2 + 1 / 2) (5 * z)) (fun z hz ↦ ?_) fun z hz ↦ ?_)
  · have hz' : 0 < z.im := hz
    have h5z : 0 < (5 * z).im := by simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; linarith
    have hpair : DifferentiableAt ℂ (fun w : ℂ ↦ ((c : ℂ) * w / 2 + 1 / 2, 5 * w)) z := by fun_prop
    have hth : DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta₂ ((c : ℂ) * w / 2 + 1 / 2) (5 * w)) z := by
      exact (hasFDerivAt_jacobiTheta₂ _ h5z).differentiableAt.comp z hpair
    exact ((by fun_prop : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.exp ((c : ℂ) ^ 2 * Real.pi * Complex.I * w / 20)) z).mul hth).differentiableWithinAt
  · simp [rrTheta, Function.comp_apply, ofComplex_apply_of_im_pos hz]

private lemma rrTheta_div_eta_mdiff (c : ℤ) :
    MDiff (fun τ : ℍ ↦ rrTheta c τ / ModularForm.eta (τ : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 := UpperHalfPlane.mdifferentiable_iff.mp (rrTheta_mdifferentiable c)
  have h2 : DifferentiableOn ℂ ModularForm.eta upperHalfPlaneSet :=
    fun z hz ↦ (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt
  refine (h1.div h2 fun z hz ↦ ModularForm.eta_ne_zero hz).congr fun z hz ↦ ?_
  simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]

theorem rrG_mdifferentiable : MDiff rrG := rrTheta_div_eta_mdiff 1

theorem rrH_mdifferentiable : MDiff rrH := rrTheta_div_eta_mdiff 3

private lemma cexp_pi_I_even (m : ℤ) (hm : Even m) :
    Complex.exp ((m : ℂ) * Real.pi * Complex.I) = 1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [show (((k + k : ℤ) : ℂ) * ↑Real.pi * Complex.I) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]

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
    refine tsum_congr fun n ↦ ?_
    have hev : Even (c * n + 5 * n ^ 2) := by
      obtain ⟨k, rfl⟩ := hc
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(2 * k + 1) * m + 5 * (2 * m ^ 2), by ring⟩
      · exact ⟨(2 * k + 1) * m + k + 10 * m ^ 2 + 10 * m + 3, by ring⟩
    simp only [jacobiTheta₂_term]
    rw [show 2 * ↑Real.pi * Complex.I * (n : ℂ) * ((c : ℂ) * (1 + (τ : ℂ)) / 2 + 1 / 2) +
          ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (1 + (τ : ℂ))) =
        (2 * ↑Real.pi * Complex.I * (n : ℂ) * ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) +
          ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ))) +
        (((c * n + 5 * n ^ 2 : ℤ) : ℂ) * ↑Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, cexp_pi_I_even _ hev, mul_one]
  rw [hth, ← mul_assoc, ← Complex.exp_add]; congr 2; ring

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
      Complex.ofReal_ofNat, ← Complex.exp_add]; congr 1; ring
  simp only [ModularForm.eta, ModularForm.eta_q, hq1, hq24, mul_assoc]

private lemma rrGH_T_aux (c : ℤ) (hc : Odd c) (k : ℕ) (hk : 5 * (2 / 12 : ℂ) + (c : ℂ) ^ 2 / 20 - 2 / 24 = (k : ℂ) * (2 / 5)) (τ : ℍ) :
    LostNotebook.Core.ModularSturm.etaSqChar ModularGroup.T ^ 5 *
        (rrTheta c (ModularGroup.T • τ) / ModularForm.eta ((ModularGroup.T • τ : ℍ) : ℂ)) =
      zeta5 ^ k * (rrTheta c τ / ModularForm.eta (τ : ℂ)) := by
  rw [rrTheta_T c hc τ, eta_T_apply, LostNotebook.Core.ModularSturm.etaSqChar_T, zeta5]
  have hexp : (Complex.exp (2 * ↑Real.pi * Complex.I / 12)) ^ 5 *
      (Complex.exp ((c : ℂ) ^ 2 * ↑Real.pi * Complex.I / 20) /
        Complex.exp (2 * ↑Real.pi * Complex.I / 24)) =
      (Complex.exp (2 * ↑Real.pi * Complex.I / 5)) ^ k := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub, ← Complex.exp_add]
    congr 1; push_cast; linear_combination (↑Real.pi * Complex.I) * hk
  rw [← hexp]; ring

theorem rrG_T (τ : ℍ) :
    LostNotebook.Core.ModularSturm.etaSqChar ModularGroup.T ^ 5 * rrG (ModularGroup.T • τ) =
      zeta5 ^ 2 * rrG τ :=
  rrGH_T_aux 1 ⟨0, by ring⟩ 2 (by norm_num) τ

theorem rrH_T (τ : ℍ) :
    LostNotebook.Core.ModularSturm.etaSqChar ModularGroup.T ^ 5 * rrH (ModularGroup.T • τ) =
      zeta5 ^ 3 * rrH τ :=
  rrGH_T_aux 3 ⟨1, by ring⟩ 3 (by norm_num) τ

/-! #### Exact `S`-Transformation of `rrG` and `rrH` via `jacobiTheta₂_functional_equation` -/

private lemma cpow_half_eq_of_re_pos {w₁ w₂ : ℂ} (hsq : w₁ ^ 2 = w₂ ^ 2)
    (h1 : 0 < w₁.re) (h2 : 0 < w₂.re) : w₁ = w₂ :=
  sub_eq_zero.mp <| (mul_eq_zero.mp (by linear_combination hsq : (w₁ - w₂) * (w₁ + w₂) = 0)).resolve_right
    fun h ↦ by have := congrArg Complex.re h; simp only [add_re, zero_re] at this; linarith

private lemma cpow_half_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  rw [Complex.cpow_def_of_ne_zero (fun h ↦ by rw [h, zero_re] at hz; linarith),
    show Complex.log z * (1 / 2 : ℂ) = ↑(Real.log ‖z‖ / 2) + ↑(z.arg / 2) * Complex.I by
      rw [Complex.log, add_mul]; push_cast; ring,
    Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

private lemma cpow_half_sq {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Complex.log z * (1 / 2 : ℂ)) = Complex.log z by push_cast; ring,
    Complex.exp_log hz]

private lemma arg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg ∧ z.arg < Real.pi := by
  have hsin : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]; exact div_pos hz (norm_pos_iff.mpr fun h ↦ by rw [h, zero_im] at hz; linarith)
  refine ⟨by by_contra hle; push Not at hle; linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg z).le],
    lt_of_le_of_ne (Complex.arg_le_pi z) fun heq ↦ by rw [heq, Real.sin_pi] at hsin; linarith⟩

private lemma neg_I_mul_re_pos (τ : ℍ) : 0 < (-Complex.I * (τ : ℂ)).re := by
  simpa using τ.im_pos

private lemma neg_I_mul_ne_zero (τ : ℍ) : -Complex.I * (τ : ℂ) ≠ 0 :=
  fun h ↦ by have := neg_I_mul_re_pos τ; rw [h, zero_re] at this; linarith

private lemma csqrt_I_inv_mul_csqrt_eq (τ : ℍ) :
    (Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) := by
  have hsq : ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ)) ^ 2 =
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 := by
    rw [mul_pow, inv_pow, cpow_half_sq (neg_I_mul_ne_zero τ)]
    simp [Complex.sqrt, inv_I]
  apply cpow_half_eq_of_re_pos hsq _ (cpow_half_re_pos (neg_I_mul_re_pos τ))
  have hsqrtI : Complex.sqrt Complex.I = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    refine cpow_half_eq_of_re_pos ?_ ?_ ?_
    · rw [show Complex.sqrt Complex.I ^ 2 = Complex.I by simp [Complex.sqrt],
        div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        show (1 + Complex.I) ^ 2 = 2 * Complex.I by linear_combination Complex.I_sq]
      push_cast; ring
    · rw [Complex.sqrt, Complex.cpow_def_of_ne_zero Complex.I_ne_zero,
        show Complex.log Complex.I * (2 : ℂ)⁻¹ = ↑(Real.pi / 4) * Complex.I by
          rw [Complex.log, Complex.norm_I, Real.log_one, Complex.arg_I]; push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · rw [div_ofReal_re, add_re, one_re, Complex.I_re, add_zero]
      exact div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
  have hinvI : (Complex.sqrt Complex.I)⁻¹ = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [hsqrtI]
    apply inv_eq_of_mul_eq_one_right
    rw [div_mul_div_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show (1 + Complex.I) * (1 - Complex.I) = 2 by linear_combination -Complex.I_sq]
    norm_num
  have harg := arg_mem_Ioo_of_im_pos τ.im_pos
  have hst : Complex.sqrt (τ : ℂ) =
      ↑(Real.exp (Real.log ‖(τ : ℂ)‖ / 2)) * Complex.exp (↑((τ : ℂ).arg / 2) * Complex.I) := by
    rw [Complex.sqrt, Complex.cpow_def_of_ne_zero τ.ne_zero,
      show Complex.log (τ : ℂ) * (2 : ℂ)⁻¹ = ↑(Real.log ‖(τ : ℂ)‖ / 2) + ↑((τ : ℂ).arg / 2) * Complex.I by
        rw [Complex.log, add_mul]; push_cast; ring, Complex.exp_add, Complex.ofReal_exp]
  have hst_re : 0 < (Complex.sqrt (τ : ℂ)).re := by
    rw [hst, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2]⟩)
  have hst_im : 0 < (Complex.sqrt (τ : ℂ)).im := by
    rw [hst, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith [harg.1]) (by linarith [harg.2]))
  rw [hinvI, Complex.mul_re, div_ofReal_re, div_ofReal_im, sub_re, one_re, Complex.I_re, sub_zero,
    sub_im, one_im, Complex.I_im, zero_sub,
    show 1 / Real.sqrt 2 * (Complex.sqrt (τ : ℂ)).re - -1 / Real.sqrt 2 * (Complex.sqrt (τ : ℂ)).im =
      ((Complex.sqrt (τ : ℂ)).re + (Complex.sqrt (τ : ℂ)).im) / Real.sqrt 2 by ring]
  exact div_pos (add_pos hst_re hst_im) (Real.sqrt_pos.mpr zero_lt_two)

private lemma cpow_half_five_div (τ : ℍ) :
    1 / (-Complex.I * (5 * (-(τ : ℂ)⁻¹))) ^ (1 / 2 : ℂ) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt 5 : ℂ) := by
  have hre1 := neg_I_mul_re_pos τ
  have hit_ne := neg_I_mul_ne_zero τ
  have hw_eq : -Complex.I * (5 * (-(τ : ℂ)⁻¹)) = (5 : ℂ) / (-Complex.I * (τ : ℂ)) :=
    eq_div_of_mul_eq hit_ne <| by
      calc -Complex.I * (5 * -(τ : ℂ)⁻¹) * (-Complex.I * (τ : ℂ))
          = -5 * Complex.I ^ 2 * ((τ : ℂ)⁻¹ * (τ : ℂ)) := by ring
        _ = 5 := by rw [Complex.I_sq, inv_mul_cancel₀ τ.ne_zero]; ring
  have hre2 : 0 < (-Complex.I * (5 * (-(τ : ℂ)⁻¹))).re := by
    rw [hw_eq, div_eq_mul_inv, show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_pos (by norm_num) (div_pos hre1 (Complex.normSq_pos.mpr hit_ne))
  have hw_ne : -Complex.I * (5 * (-(τ : ℂ)⁻¹)) ≠ 0 := fun h ↦ by rw [h, zero_re] at hre2; linarith
  have hl_ne : ((-Complex.I * (5 * (-(τ : ℂ)⁻¹))) ^ (1 / 2 : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hw_ne]; exact Complex.exp_ne_zero _
  refine cpow_half_eq_of_re_pos ?_ ?_ ?_
  · rw [div_pow, one_pow, div_pow, cpow_half_sq hw_ne, cpow_half_sq hit_ne,
      ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), hw_eq]
    field_simp [hit_ne]; push_cast; ring
  · rw [one_div, Complex.inv_re]; exact div_pos (cpow_half_re_pos hre2) (Complex.normSq_pos.mpr hl_ne)
  · rw [div_ofReal_re]; exact div_pos (cpow_half_re_pos hre1) (Real.sqrt_pos.mpr (by norm_num))

private lemma tsum_int_split_five (f : ℤ → ℂ) (hf : Summable f) :
    (∑' k : ℤ, f k) =
      (∑' n : ℤ, f (5 * n - 2)) + (∑' n : ℤ, f (5 * n - 1)) +
      (∑' n : ℤ, f (5 * n)) + (∑' n : ℤ, f (5 * n + 1)) +
      (∑' n : ℤ, f (5 * n + 2)) := by
  let e : ℤ × Fin 5 ≃ ℤ :=
    { toFun := fun p ↦ 5 * p.1 + ((p.2 : ℤ) - 2)
      invFun := fun k ↦ ((k + 2) / 5, ⟨((k + 2) % 5).toNat, by omega⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ by ext <;> dsimp only <;> omega
      right_inv := fun k ↦ by dsimp only; omega }
  rw [← e.tsum_eq]
  have hprod : Summable (fun p : ℤ × Fin 5 ↦ f (e p)) := hf.comp_injective e.injective
  rw [hprod.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
  have hsum : ∀ n : ℤ, (∑ r : Fin 5, f (e (n, r))) =
      f (5 * n - 2) + f (5 * n - 1) + f (5 * n) + f (5 * n + 1) + f (5 * n + 2) := fun n ↦ by
    rw [Fin.sum_univ_five]
    simp only [e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    congr 4; ring
  simp_rw [tsum_fintype, hsum]
  have hs : ∀ r : ℤ, Summable (fun n : ℤ ↦ f (5 * n + r)) := fun r ↦
    hf.comp_injective fun _ _ h ↦ by omega
  have hsm : ∀ r : ℤ, Summable (fun n : ℤ ↦ f (5 * n - r)) := fun r ↦ by
    simpa [sub_eq_add_neg] using hs (-r)
  have hs0 : Summable (fun n : ℤ ↦ f (5 * n)) := by simpa using hs 0
  rw [Summable.tsum_add (((hsm 2).add (hsm 1)).add hs0 |>.add (hs 1)) (hs 2),
    Summable.tsum_add (((hsm 2).add (hsm 1)).add hs0) (hs 1),
    Summable.tsum_add ((hsm 2).add (hsm 1)) hs0, Summable.tsum_add (hsm 2) (hsm 1)]

theorem rrTheta_eq_tsum (c : ℤ) (τ : ℍ) :
    rrTheta c τ =
      ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) * ((10 * n + c : ℤ) : ℂ) ^ 2 / 20) := by
  rw [rrTheta, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add,
    show (c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20 +
        (2 * ↑Real.pi * Complex.I * (n : ℂ) * ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) +
          ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ))) =
        (n : ℂ) * ↑Real.pi * Complex.I +
          ↑Real.pi * Complex.I * (τ : ℂ) * ((10 * n + c : ℤ) : ℂ) ^ 2 / 20 by push_cast; ring,
    Complex.exp_add, cexp_pi_I_int]

private lemma neg_one_zpow_neg (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
  rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]

private lemma rrTheta_neg_tsum (d : ℤ) (τ : ℍ) :
    (∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) * ((10 * n - d : ℤ) : ℂ) ^ 2 / 20)) =
      rrTheta d τ := by
  rw [rrTheta_eq_tsum, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, neg_one_zpow_neg]
  congr 2; push_cast; ring

private lemma rrTheta_S_aux (c : ℤ) (hc : Odd c) (τ : ℍ) :
    rrTheta c (ModularGroup.S • τ) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt 5 : ℂ) *
        ((Complex.exp ((c : ℂ) * Real.pi * Complex.I / 10) +
          Complex.exp (-((c : ℂ) * Real.pi * Complex.I / 10))) * rrTheta 1 τ +
         (Complex.exp (3 * (c : ℂ) * Real.pi * Complex.I / 10) +
          Complex.exp (-(3 * (c : ℂ) * Real.pi * Complex.I / 10))) * rrTheta 3 τ) := by
  rw [modular_S_smul, rrTheta, UpperHalfPlane.coe_mk, inv_neg, jacobiTheta₂_functional_equation,
    cpow_half_five_div]
  have htau_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [show ((c : ℂ) * -(τ : ℂ)⁻¹ / 2 + 1 / 2) / (5 * -(τ : ℂ)⁻¹) = (-(τ : ℂ) + (c : ℂ)) / 10 by
        field_simp [htau_ne]; ring,
    show -1 / (5 * -(τ : ℂ)⁻¹) = (τ : ℂ) / 5 by field_simp [htau_ne]]
  have h1 : Complex.exp ((c : ℂ) ^ 2 * ↑Real.pi * Complex.I * -(τ : ℂ)⁻¹ / 20) *
      Complex.exp (-↑Real.pi * Complex.I * ((c : ℂ) * -(τ : ℂ)⁻¹ / 2 + 1 / 2) ^ 2 / (5 * -(τ : ℂ)⁻¹)) =
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - (c : ℂ) * ↑Real.pi * Complex.I / 10) := by
    rw [← Complex.exp_add]; congr 1; field_simp [htau_ne]; ring
  rw [show Complex.exp ((c : ℂ) ^ 2 * ↑Real.pi * Complex.I * -(τ : ℂ)⁻¹ / 20) *
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt 5 : ℂ) *
        Complex.exp (-↑Real.pi * Complex.I * ((c : ℂ) * -(τ : ℂ)⁻¹ / 2 + 1 / 2) ^ 2 / (5 * -(τ : ℂ)⁻¹)) *
        jacobiTheta₂ ((-(τ : ℂ) + (c : ℂ)) / 10) ((τ : ℂ) / 5)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt 5 : ℂ) *
        (Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - (c : ℂ) * ↑Real.pi * Complex.I / 10) *
          jacobiTheta₂ ((-(τ : ℂ) + (c : ℂ)) / 10) ((τ : ℂ) / 5)) by rw [← h1]; ring]
  congr 1
  rw [jacobiTheta₂, ← tsum_mul_left]
  have him : 0 < ((τ : ℂ) / 5).im := by
    rw [show ((τ : ℂ) / 5).im = τ.im / 5 by simp]; exact div_pos τ.im_pos (by norm_num)
  rw [tsum_int_split_five _ (((summable_jacobiTheta₂_term_iff _ _).mpr him).mul_left _)]
  have hterm : ∀ k : ℤ,
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) / 20 - (c : ℂ) * ↑Real.pi * Complex.I / 10) *
        jacobiTheta₂_term k ((-(τ : ℂ) + (c : ℂ)) / 10) ((τ : ℂ) / 5) =
      Complex.exp ((c : ℂ) * ((2 * k - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
        Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * k - 1 : ℤ) : ℂ) ^ 2 / 20) := fun k ↦ by
    rw [jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm]
  have hodd_pow : ∀ n : ℤ, Complex.exp ((c : ℂ) * (n : ℂ) * ↑Real.pi * Complex.I) = (-1 : ℂ) ^ n := fun n ↦ by
    obtain ⟨m, rfl⟩ := hc
    rw [show (((2 * m + 1 : ℤ) : ℂ) * (n : ℂ) * ↑Real.pi * Complex.I) =
        ((n : ℂ) * ↑Real.pi * Complex.I) + ((((m * n + m * n : ℤ) : ℂ) * ↑Real.pi * Complex.I)) by
          push_cast; ring, Complex.exp_add, cexp_pi_I_even _ ⟨m * n, rfl⟩, mul_one, cexp_pi_I_int]
  have hclass : ∀ r : ℤ,
      (∑' n : ℤ, Complex.exp ((c : ℂ) * ((2 * (5 * n + r) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
          Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * (5 * n + r) - 1 : ℤ) : ℂ) ^ 2 / 20)) =
        Complex.exp ((c : ℂ) * ((2 * r - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
          ∑' n : ℤ, (-1 : ℂ) ^ n *
            Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((10 * n + (2 * r - 1) : ℤ) : ℂ) ^ 2 / 20) := fun r ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show Complex.exp ((c : ℂ) * ((2 * (5 * n + r) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) =
          Complex.exp ((c : ℂ) * ((2 * r - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) * (-1 : ℂ) ^ n by
        rw [← hodd_pow n, ← Complex.exp_add]; congr 1; push_cast; ring,
      show ((2 * (5 * n + r) - 1 : ℤ) : ℂ) = ((10 * n + (2 * r - 1) : ℤ) : ℂ) by push_cast; ring,
      mul_assoc]
  have hc_m2 : (∑' n : ℤ, Complex.exp ((c : ℂ) * ((2 * (5 * n - 2) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * (5 * n - 2) - 1 : ℤ) : ℂ) ^ 2 / 20)) = 0 := by
    have h := hclass (-2)
    simp only [show ∀ n : ℤ, 5 * n + -2 = 5 * n - 2 by intro; ring] at h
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
        rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, div_eq_mul_inv, ← _root_.zpow_neg,
          neg_one_zpow_neg]; ring
      simp only [eInv, Equiv.coe_fn_mk, h1, neg_mul,
        show ((10 * (1 - n) + (2 * (-2) - 1) : ℤ) : ℂ) ^ 2 =
          ((10 * n + (2 * (-2) - 1) : ℤ) : ℂ) ^ 2 by push_cast; ring]
    linear_combination hneg / 2
  have hc_m1 : (∑' n : ℤ, Complex.exp ((c : ℂ) * ((2 * (5 * n - 1) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * (5 * n - 1) - 1 : ℤ) : ℂ) ^ 2 / 20)) =
      Complex.exp (-(3 * (c : ℂ) * ↑Real.pi * Complex.I / 10)) * rrTheta 3 τ := by
    have h := hclass (-1)
    simp only [show ∀ n : ℤ, 5 * n + -1 = 5 * n - 1 by intro; ring] at h
    rw [h, ← rrTheta_neg_tsum 3 τ]; congr 2; push_cast; ring
  have hc_0 : (∑' n : ℤ, Complex.exp ((c : ℂ) * ((2 * (5 * n) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * (5 * n) - 1 : ℤ) : ℂ) ^ 2 / 20)) =
      Complex.exp (-((c : ℂ) * ↑Real.pi * Complex.I / 10)) * rrTheta 1 τ := by
    have h := hclass 0; simp only [add_zero] at h
    rw [h, ← rrTheta_neg_tsum 1 τ]; congr 2; push_cast; ring
  have hc_1 : (∑' n : ℤ, Complex.exp ((c : ℂ) * ((2 * (5 * n + 1) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * (5 * n + 1) - 1 : ℤ) : ℂ) ^ 2 / 20)) =
      Complex.exp ((c : ℂ) * ↑Real.pi * Complex.I / 10) * rrTheta 1 τ := by
    rw [hclass 1, rrTheta_eq_tsum 1]; congr 2; push_cast; ring
  have hc_2 : (∑' n : ℤ, Complex.exp ((c : ℂ) * ((2 * (5 * n + 2) - 1 : ℤ) : ℂ) * ↑Real.pi * Complex.I / 10) *
      Complex.exp (↑Real.pi * Complex.I * (τ : ℂ) * ((2 * (5 * n + 2) - 1 : ℤ) : ℂ) ^ 2 / 20)) =
      Complex.exp (3 * (c : ℂ) * ↑Real.pi * Complex.I / 10) * rrTheta 3 τ := by
    rw [hclass 2, rrTheta_eq_tsum 3]; congr 2; push_cast; ring
  rw [hc_m2, hc_m1, hc_0, hc_1, hc_2]; ring

private lemma sqrt5_eq_zeta5 : (Real.sqrt 5 : ℂ) = zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4 := by
  have hsq : (zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4) ^ 2 = 5 := by
    linear_combination -zeta5_cyclotomic + (zeta5 ^ 3 - 2 * zeta5 ^ 2 - zeta5 + 4) * zeta5_pow_five
  have hre : 0 < (zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4).re := by
    have hz : ∀ k : ℕ, (zeta5 ^ k).re = Real.cos (k * (2 * Real.pi / 5)) := fun k ↦ by
      rw [zeta5, ← Complex.exp_nat_mul,
        show (k : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = ↑((k : ℝ) * (2 * Real.pi / 5)) * Complex.I by
          push_cast; ring, Complex.exp_ofReal_mul_I_re]
    rw [add_re, sub_re, sub_re, show zeta5.re = (zeta5 ^ 1).re by rw [pow_one], hz 1, hz 2, hz 3, hz 4]
    have hc1 : 0 < Real.cos (2 * Real.pi / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hc5 : 0 < Real.cos (Real.pi / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h4 : Real.cos (4 * (2 * Real.pi / 5)) = Real.cos (2 * Real.pi / 5) := by
      rw [show 4 * (2 * Real.pi / 5) = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
    have h2 : Real.cos (2 * (2 * Real.pi / 5)) = -Real.cos (Real.pi / 5) := by
      rw [show 2 * (2 * Real.pi / 5) = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
    have h3 : Real.cos (3 * (2 * Real.pi / 5)) = -Real.cos (Real.pi / 5) := by
      rw [show 3 * (2 * Real.pi / 5) = Real.pi / 5 + Real.pi by ring, Real.cos_add_pi]
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, h2, h3, h4]; linarith
  have hsq' : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = (zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4) ^ 2 := by
    rw [hsq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  exact cpow_half_eq_of_re_pos hsq' (by simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]) hre

private lemma neg_I_eq_exp : (-Complex.I : ℂ) = Complex.exp (-(↑Real.pi * Complex.I / 2)) := by
  rw [show -(↑Real.pi * Complex.I / 2) = ↑(-(Real.pi / 2)) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma sEntry_eq_aux (x : Q5) (a : ℂ) (rhs : ℂ)
    (hexp : -Complex.I * (Complex.exp (a * ↑Real.pi * Complex.I / 10) +
      Complex.exp (-(a * ↑Real.pi * Complex.I / 10))) = rhs)
    (hpoly : q5Eval x * (zeta5 - zeta5 ^ 2 - zeta5 ^ 3 + zeta5 ^ 4) = rhs * 5) :
    q5Eval x / 5 = -Complex.I * ((Complex.exp (a * Real.pi * Complex.I / 10) +
      Complex.exp (-(a * Real.pi * Complex.I / 10))) / (Real.sqrt 5 : ℂ)) := by
  rw [← mul_div_assoc, hexp, sqrt5_eq_zeta5,
    div_eq_div_iff (by norm_num) (by rw [← sqrt5_eq_zeta5]; exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne')]
  exact hpoly

private lemma sDiag_eq :
    q5Eval ⟨-1, -2, -3, 1⟩ / 5 =
      -Complex.I * ((Complex.exp (Real.pi * Complex.I / 10) +
        Complex.exp (-(Real.pi * Complex.I / 10))) / (Real.sqrt 5 : ℂ)) := by
  simpa using sEntry_eq_aux ⟨-1, -2, -3, 1⟩ 1 (-(zeta5 - zeta5 ^ 4))
    (by
      rw [neg_I_eq_exp, mul_add, ← Complex.exp_add, ← Complex.exp_add, zeta5, ← Complex.exp_nat_mul,
        show -(↑Real.pi * Complex.I / 2) + 1 * ↑Real.pi * Complex.I / 10 =
          4 * (2 * ↑Real.pi * Complex.I / 5) - 2 * ↑Real.pi * Complex.I by ring,
        show -(↑Real.pi * Complex.I / 2) + -(1 * ↑Real.pi * Complex.I / 10) =
          2 * ↑Real.pi * Complex.I / 5 - ↑Real.pi * Complex.I by ring,
        Complex.exp_sub, Complex.exp_sub, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I]
      push_cast; ring)
    (by simp only [q5Eval]; push_cast
        linear_combination (zeta5 ^ 2 - 4 * zeta5) * zeta5_pow_five)

private lemma sOff_eq :
    q5Eval ⟨-2, -4, -1, -3⟩ / 5 =
      -Complex.I * ((Complex.exp (3 * Real.pi * Complex.I / 10) +
        Complex.exp (-(3 * Real.pi * Complex.I / 10))) / (Real.sqrt 5 : ℂ)) :=
  sEntry_eq_aux ⟨-2, -4, -1, -3⟩ 3 (-(zeta5 ^ 2 - zeta5 ^ 3))
    (by
      rw [neg_I_eq_exp, mul_add, ← Complex.exp_add, ← Complex.exp_add, zeta5, ← Complex.exp_nat_mul,
        ← Complex.exp_nat_mul,
        show -(↑Real.pi * Complex.I / 2) + 3 * ↑Real.pi * Complex.I / 10 =
          2 * (2 * ↑Real.pi * Complex.I / 5) - ↑Real.pi * Complex.I by ring,
        show -(↑Real.pi * Complex.I / 2) + -(3 * ↑Real.pi * Complex.I / 10) =
          3 * (2 * ↑Real.pi * Complex.I / 5) - 2 * ↑Real.pi * Complex.I by ring,
        Complex.exp_sub, Complex.exp_sub, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I]
      push_cast; ring)
    (by simp only [q5Eval]; push_cast
        linear_combination (-3 * zeta5 ^ 2 + 2 * zeta5) * zeta5_pow_five)

private lemma exp_nine_pi_ten_add :
    Complex.exp (9 * Real.pi * Complex.I / 10) + Complex.exp (-(9 * Real.pi * Complex.I / 10)) =
      -(Complex.exp (Real.pi * Complex.I / 10) + Complex.exp (-(Real.pi * Complex.I / 10))) := by
  have h1 : Complex.exp (9 * ↑Real.pi * Complex.I / 10) = -Complex.exp (-(↑Real.pi * Complex.I / 10)) := by
    rw [show 9 * ↑Real.pi * Complex.I / 10 = -(↑Real.pi * Complex.I / 10) + ↑Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h2 : Complex.exp (-(9 * ↑Real.pi * Complex.I / 10)) = -Complex.exp (↑Real.pi * Complex.I / 10) := by
    rw [show -(9 * ↑Real.pi * Complex.I / 10) = ↑Real.pi * Complex.I / 10 - ↑Real.pi * Complex.I by ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  rw [h1, h2]; ring

private lemma eta_S_apply (τ : ℍ) :
    ModularForm.eta (((ModularGroup.S • τ : ℍ) : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * ModularForm.eta (τ : ℂ) := by
  rw [modular_S_smul, UpperHalfPlane.coe_mk, ← csqrt_I_inv_mul_csqrt_eq, mul_assoc]
  simpa [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, neg_div, one_div] using
    ModularForm.eta_comp_eq_csqrt_I_inv τ.im_pos

private lemma etaSqChar_S_pow5 : LostNotebook.Core.ModularSturm.etaSqChar ModularGroup.S ^ 5 = -Complex.I := by
  rw [LostNotebook.Core.ModularSturm.etaSqChar_S]
  calc (-Complex.I) ^ 5 = ((-Complex.I) ^ 2) ^ 2 * (-Complex.I) := by ring
    _ = -Complex.I := by rw [neg_sq, Complex.I_sq]; norm_num

private lemma cpow_neg_I_mul_ne_zero (τ : ℍ) : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (neg_I_mul_ne_zero τ)]; exact Complex.exp_ne_zero _

theorem rrG_S (τ : ℍ) :
    LostNotebook.Core.ModularSturm.etaSqChar ModularGroup.S ^ 5 * rrG (ModularGroup.S • τ) =
      rrRep5 ModularGroup.S 0 0 * rrG τ + rrRep5 ModularGroup.S 0 1 * rrH τ := by
  have hη_ne := ModularForm.eta_ne_zero τ.im_pos
  have hit_ne := cpow_neg_I_mul_ne_zero τ
  rw [etaSqChar_S_pow5, rrG, rrG, rrH, rrTheta_S_aux 1 ⟨0, by ring⟩, eta_S_apply, rrRep5_S, matQ5Eval, matQ5S5]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_one, one_mul, mul_one, sDiag_eq, sOff_eq]
  simp only [neg_mul] at hit_ne ⊢; field_simp [hη_ne, hit_ne]; ring

theorem rrH_S (τ : ℍ) :
    LostNotebook.Core.ModularSturm.etaSqChar ModularGroup.S ^ 5 * rrH (ModularGroup.S • τ) =
      rrRep5 ModularGroup.S 1 0 * rrG τ + rrRep5 ModularGroup.S 1 1 * rrH τ := by
  have hη_ne := ModularForm.eta_ne_zero τ.im_pos
  have hit_ne := cpow_neg_I_mul_ne_zero τ
  rw [etaSqChar_S_pow5, rrH, rrG, rrH, rrTheta_S_aux 3 ⟨1, by ring⟩, eta_S_apply, rrRep5_S, matQ5Eval, matQ5S5]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_ofNat, q5Eval_neg, neg_div, sDiag_eq, sOff_eq]
  rw [show 3 * (3 : ℂ) * ↑Real.pi * Complex.I / 10 = 9 * ↑Real.pi * Complex.I / 10 by ring, exp_nine_pi_ten_add]
  simp only [neg_mul] at hit_ne ⊢; field_simp [hη_ne, hit_ne]; ring

/-- **Exact `SL(2, ℤ)` Vector Transformation Law for `(rrG, rrH)`**:
for every `γ ∈ SL(2, ℤ)` and `τ ∈ ℍ`,
`(etaSqChar γ)^5 • [rrG (γ • τ), rrH (γ • τ)]ᵀ = rrRep5 γ * [rrG τ, rrH τ]ᵀ`. -/
theorem rrGH_slash_SL2Z (γ : SL(2, ℤ)) (τ : ℍ) :
    (LostNotebook.Core.ModularSturm.etaSqChar γ ^ 5 * rrG (γ • τ) =
      rrRep5 γ 0 0 * rrG τ + rrRep5 γ 0 1 * rrH τ) ∧
    (LostNotebook.Core.ModularSturm.etaSqChar γ ^ 5 * rrH (γ • τ) =
      rrRep5 γ 1 0 * rrG τ + rrRep5 γ 1 1 * rrH τ) := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  revert τ
  refine Subgroup.closure_induction
    (p := fun g _ ↦ ∀ τ : ℍ,
      (LostNotebook.Core.ModularSturm.etaSqChar g ^ 5 * rrG (g • τ) =
        rrRep5 g 0 0 * rrG τ + rrRep5 g 0 1 * rrH τ) ∧
      (LostNotebook.Core.ModularSturm.etaSqChar g ^ 5 * rrH (g • τ) =
        rrRep5 g 1 0 * rrG τ + rrRep5 g 1 1 * rrH τ))
    ?_ ?_ ?_ ?_ hmem
  · rintro _ (rfl | rfl) τ
    · exact ⟨rrG_S τ, rrH_S τ⟩
    · exact ⟨by simpa [rrRep5_T] using rrG_T τ, by simpa [rrRep5_T] using rrH_T τ⟩
  · intro τ; simp [LostNotebook.Core.ModularSturm.etaSqChar_one, rrRep5_one]
  · intro x y _ _ ihx ihy τ
    obtain ⟨hxG, hxH⟩ := ihx (y • τ); obtain ⟨hyG, hyH⟩ := ihy τ
    rw [LostNotebook.Core.ModularSturm.etaSqChar_mul, mul_pow, mul_smul, rrRep5_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    constructor
    · linear_combination LostNotebook.Core.ModularSturm.etaSqChar y ^ 5 * hxG +
        rrRep5 x 0 0 * hyG + rrRep5 x 0 1 * hyH
    · linear_combination LostNotebook.Core.ModularSturm.etaSqChar y ^ 5 * hxH +
        rrRep5 x 1 0 * hyG + rrRep5 x 1 1 * hyH
  · intro x _ ihx τ
    obtain ⟨hG, hH⟩ := ihx (x⁻¹ • τ); rw [smul_inv_smul] at hG hH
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
    · linear_combination -LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 * rrG (x⁻¹ • τ) * h00 -
        LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 * rrH (x⁻¹ • τ) * h01 -
        LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 * rrRep5 x⁻¹ 0 0 * hG -
        LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 * rrRep5 x⁻¹ 0 1 * hH +
        (rrRep5 x⁻¹ 0 0 * rrG τ + rrRep5 x⁻¹ 0 1 * rrH τ) * hχ
    · linear_combination -LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 * rrG (x⁻¹ • τ) * h10 -
        LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 * rrH (x⁻¹ • τ) * h11 -
        LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 * rrRep5 x⁻¹ 1 0 * hG -
        LostNotebook.Core.ModularSturm.etaSqChar x⁻¹ ^ 5 * rrRep5 x⁻¹ 1 1 * hH +
        (rrRep5 x⁻¹ 1 0 * rrG τ + rrRep5 x⁻¹ 1 1 * rrH τ) * hχ

end LostNotebook.FortyIdentities.SturmP236
