/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm.EtaQuotients
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Higher-Level `Γ₀(N)` Eisenstein & Lambert Modular Forms

This module builds genuine higher-level modular forms from Mathlib's `E2`, `E₄`, `E₆`, and `Δ`
for arbitrary level `N`, with exact formal `q`-expansion bridges into `LostNotebook`'s
`eisensteinP`, `eisensteinQ`, `eisensteinR`, `sigmaGen`, and `tauGenFun`:

## Main definitions
* `LostNotebook.Core.ModularSturm.eisenstein2SubScale d`: the weight-2 `Γ₀(d)` modular form
  `E₂(τ) - d E₂(d τ)` (the classical level-`d` Eisenstein–Lambert form for EVERY `d ≥ 1`!).
* `LostNotebook.Core.ModularSturm.eisenstein4Level N d hdN`: `E₄(d τ) ∈ ModularForm (Γ₀(N)) 4`.
* `LostNotebook.Core.ModularSturm.eisenstein6Level N d hdN`: `E₆(d τ) ∈ ModularForm (Γ₀(N)) 6`.
* `LostNotebook.Core.ModularSturm.discriminantLevel N d hdN`: `Δ(d τ) ∈ ModularForm (Γ₀(N)) 12`.

## Main results
* `qExpansion_eisenstein2SubScale`:
  `qExpansion 1 (eisenstein2SubScale d) = eisensteinP ℂ - (d : ℂ) • (eisensteinP ℂ).expand d`.
* `qExpansion_eisenstein4Level`, `qExpansion_eisenstein6Level`, `qExpansion_discriminantLevel`:
  exact `q`-expansion bridges to `(eisensteinQ ℂ).expand d`, `(eisensteinR ℂ).expand d`,
  and `(tauGenFun ℂ).expand d`.
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm EisensteinSeries PowerSeries
open UpperHalfPlane hiding I
open scoped CongruenceSubgroup MatrixGroups Manifold Real Topology

namespace LostNotebook.Core.ModularSturm

/-! ### Section 1: Weight-2 `Γ₀(d)` Eisenstein–Lambert Modular Form `E₂(τ) - d E₂(d τ)` -/

section WeightTwoEisenstein

private lemma isBoundedAtImInfty_D2 (γ : SL(2, ℤ)) : IsBoundedAtImInfty (EisensteinSeries.D2 γ) := by
  rw [isBoundedAtImInfty_iff]
  by_cases hc : γ 1 0 = 0
  · refine ⟨0, 1, fun τ _ ↦ ?_⟩
    simp [EisensteinSeries.D2, hc]
  · refine ⟨2 * Real.pi, 1, fun τ hτ ↦ ?_⟩
    rw [EisensteinSeries.D2, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_intCast]
    have hden_im : |(γ 1 0 : ℝ)| * τ.im ≤ ‖denom (mapGL ℝ γ) τ‖ := by
      have him : (denom (mapGL ℝ γ) τ).im = (γ 1 0 : ℝ) * τ.im := by
        simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      calc |(γ 1 0 : ℝ)| * τ.im
          = |(γ 1 0 : ℝ) * τ.im| := by rw [abs_mul, abs_of_pos τ.im_pos]
        _ = |(denom (mapGL ℝ γ) τ).im| := by rw [him]
        _ ≤ ‖denom (mapGL ℝ γ) τ‖ := Complex.abs_im_le_norm _
    have hc_pos : (0 : ℝ) < |(γ 1 0 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc)
    have hden_ge : |(γ 1 0 : ℝ)| ≤ ‖denom (mapGL ℝ γ) τ‖ :=
      (by nlinarith : |(γ 1 0 : ℝ)| ≤ |(γ 1 0 : ℝ)| * τ.im).trans hden_im
    have hden_pos : 0 < ‖denom (mapGL ℝ γ) τ‖ := lt_of_lt_of_le hc_pos hden_ge
    change 2 * Real.pi * |(γ 1 0 : ℝ)| / ‖denom (mapGL ℝ γ) τ‖ ≤ 2 * Real.pi
    rw [div_le_iff₀ hden_pos]
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith

private lemma isBoundedAtImInfty_E2_slash (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (E2 ∣[(2 : ℤ)] γ) := by
  rw [EisensteinSeries.E2_slash_action]
  exact isBoundedAtImInfty_E2.sub
    ((Filter.const_boundedAtFilter atImInfty _).mul (isBoundedAtImInfty_D2 γ))

/-- For `γ ∈ Γ₀(d)`, the scaled quasi-modular defect `D2 γ' ∣[2] diag(d, 1)` cancels `D2 γ`. -/
private lemma E2_sub_scale_slash_gamma0 (d : ℕ) [NeZero d] (γ : CongruenceSubgroup.Gamma0 d) :
    (E2 - (E2 ∣[(2 : ℤ)] scaleMatGL d)) ∣[(2 : ℤ)] γ.1 = E2 - (E2 ∣[(2 : ℤ)] scaleMatGL d) := by
  have hd_dvd : (d : ℤ) ∣ γ.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
  obtain ⟨c', hc'⟩ := hd_dvd
  let γ' : SL(2, ℤ) :=
    ⟨!![γ.1 0 0, (d : ℤ) * γ.1 0 1; c', γ.1 1 1], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdet := γ.1.2
      rw [Matrix.det_fin_two] at hdet
      rw [hc'] at hdet
      linear_combination hdet⟩
  have hconj : scaleMatGL d * mapGL ℝ γ.1 = mapGL ℝ γ' * scaleMatGL d := by
    rw [Units.ext_iff, Units.val_mul, Units.val_mul]
    ext i j
    change (((scaleMatGL d : Matrix (Fin 2) (Fin 2) ℝ) * (γ.1.1.map (Int.castRingHom ℝ))) i j) =
      (((γ'.1.map (Int.castRingHom ℝ)) * (scaleMatGL d : Matrix (Fin 2) (Fin 2) ℝ)) i j)
    have hcoe : ((γ.1 1 0 : ℤ) : ℝ) = (d : ℝ) * (c' : ℝ) := by exact_mod_cast hc'
    fin_cases i <;> fin_cases j <;>
      simp [scaleMatGL, γ', Matrix.mul_apply, Fin.sum_univ_two, hcoe, mul_comm]
  have hD2_eq : EisensteinSeries.D2 γ' ∣[(2 : ℤ)] scaleMatGL d = EisensteinSeries.D2 γ.1 := by
    ext τ
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    rw [ModularForm.slash_def]
    dsimp only
    rw [scaleMatGL_sigma, scaleMatGL_smul, scaleMatGL_denom, scaleMatGL_det,
      _root_.one_zpow, mul_one, abs_of_pos hd_pos, Complex.ofReal_natCast,
      show (2 : ℤ) - 1 = 1 by decide, zpow_one]
    simp only [EisensteinSeries.D2]
    have hden : denom (mapGL ℝ γ') ((d : ℂ) * (τ : ℂ)) = denom (mapGL ℝ γ.1) τ := by
      change ((c' : ℝ) : ℂ) * ((d : ℂ) * (τ : ℂ)) + ((γ.1 1 1 : ℝ) : ℂ) =
        ((γ.1 1 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 1 1 : ℝ) : ℂ)
      have hcC : ((γ.1 1 0 : ℤ) : ℂ) = (d : ℂ) * (c' : ℂ) := by exact_mod_cast hc'
      simp only [Complex.ofReal_intCast, hcC]
      ring
    change 2 * ↑Real.pi * Complex.I * ((γ' 1 0 : ℤ) : ℂ) /
        denom (mapGL ℝ γ') ((d : ℂ) * (τ : ℂ)) * (d : ℂ) =
      2 * ↑Real.pi * Complex.I * ((γ.1 1 0 : ℤ) : ℂ) / denom (mapGL ℝ γ.1) τ
    rw [hden]
    have hnum : ((γ' 1 0 : ℤ) : ℂ) * (d : ℂ) = ((γ.1 1 0 : ℤ) : ℂ) := by
      have : γ' 1 0 = c' := rfl
      rw [this]
      have hcC : ((γ.1 1 0 : ℤ) : ℂ) = (d : ℂ) * (c' : ℂ) := by exact_mod_cast hc'
      rw [hcC]; ring
    rw [div_mul_eq_mul_div]
    congr 1
    linear_combination (2 * ↑Real.pi * Complex.I) * hnum
  rw [SlashAction.sub_slash, EisensteinSeries.E2_slash_action γ.1]
  have hscale_slash : (E2 ∣[(2 : ℤ)] scaleMatGL d) ∣[(2 : ℤ)] γ.1 =
      (E2 ∣[(2 : ℤ)] scaleMatGL d) - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ.1 := by
    rw [SL_slash, ← SlashAction.slash_mul]
    change E2 ∣[(2 : ℤ)] (scaleMatGL d * mapGL ℝ γ.1) = _
    rw [hconj, SlashAction.slash_mul]
    have hE2' : E2 ∣[(2 : ℤ)] mapGL ℝ γ' =
        E2 - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ' :=
      EisensteinSeries.E2_slash_action γ'
    rw [hE2', SlashAction.sub_slash]
    have hsmul : ((1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ') ∣[(2 : ℤ)] scaleMatGL d =
        (1 / (2 * riemannZeta 2)) • (EisensteinSeries.D2 γ' ∣[(2 : ℤ)] scaleMatGL d) := by
      ext τ
      rw [ModularForm.slash_def, ModularForm.slash_def]
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [scaleMatGL_sigma, scaleMatGL_sigma]
      ring
    rw [hsmul, hD2_eq]
  rw [hscale_slash]
  ext τ
  simp [Pi.sub_apply]

/-- **Weight-2 `Γ₀(d)` Eisenstein–Lambert Modular Form**:
`eisenstein2SubScale d (τ) = E₂(τ) - d E₂(d τ)` belongs to `ModularForm (CongruenceSubgroup.Gamma0 d) 2`
for EVERY `d ≥ 1`! -/
noncomputable def eisenstein2SubScale (d : ℕ) [NeZero d] :
    ModularForm (CongruenceSubgroup.Gamma0 d) 2 where
  toFun := E2 - (E2 ∣[(2 : ℤ)] scaleMatGL d)
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact E2_sub_scale_slash_gamma0 d ⟨γ, hγ⟩
  holo' := E2_mdifferentiable.sub (E2_mdifferentiable.slash 2 (scaleMatGL d))
  bdd_at_cusps' := fun {c} hc ↦ by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashAction.sub_slash]
    refine (isBoundedAtImInfty_E2_slash γ).sub ?_
    obtain ⟨σ, U, hU10, _, _, hdecomp⟩ := exists_SL2_upperTriangular_decomp d γ
    rw [SL_slash, ← SlashAction.slash_mul]
    change IsBoundedAtImInfty (E2 ∣[(2 : ℤ)] (scaleMatGL d * mapGL ℝ γ))
    rw [hdecomp, SlashAction.slash_mul]
    exact (isBoundedAtImInfty_E2_slash σ).slash 2 hU10

theorem eisenstein2SubScale_apply (d : ℕ) [NeZero d] (τ : ℍ) :
    eisenstein2SubScale d τ =
      E2 τ - (d : ℂ) * E2 ⟨(d : ℂ) * (τ : ℂ), by
        have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
        simp [hd, τ.im_pos]⟩ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  change E2 τ - (E2 ∣[(2 : ℤ)] scaleMatGL d) τ = _
  rw [ModularForm.slash_def]
  dsimp only
  rw [scaleMatGL_sigma, scaleMatGL_smul, scaleMatGL_denom, scaleMatGL_det,
    _root_.one_zpow, mul_one, abs_of_pos hd_pos, Complex.ofReal_natCast,
    show (2 : ℤ) - 1 = 1 by decide, zpow_one, mul_comm]

/-- The `q`-expansion of `E2` equals `eisensteinP ℂ`. -/
theorem qExpansion_E2_eq : qExpansion 1 E2 = eisensteinP ℂ := by
  have han : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
    analyticAt_cuspFunction_zero one_pos EisensteinSeries.E2_periodic E2_mdifferentiable
      isBoundedAtImInfty_E2
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ (eisensteinP ℂ).coeff m • Function.Periodic.qParam 1 τ ^ m) (E2 τ) := by
    intro τ
    have hfun : (fun m : ℕ ↦ (eisensteinP ℂ).coeff m • Function.Periodic.qParam 1 τ ^ m) =
        fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else -24 * (ArithmeticFunction.sigma 1 m : ℂ)) •
          Complex.exp (2 * Real.pi * Complex.I * τ) ^ m := by
      funext m
      have hq : Function.Periodic.qParam 1 τ = Complex.exp (2 * Real.pi * Complex.I * τ) := by
        simp [Function.Periodic.qParam]
      rw [hq]; congr 1
      by_cases hm : m = 0
      · subst hm
        simp [eisensteinP, -PowerSeries.coeff_zero_eq_constantCoeff]
      · simp [eisensteinP, hm]
    rw [hfun]
    exact EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 E2)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 E2).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) (h2.eq_formalMultilinearSeries h1)

/-- Exact `q`-expansion of `eisenstein2SubScale d`:
`qExpansion 1 (E₂(τ) - d E₂(d τ)) = eisensteinP ℂ - d • (eisensteinP ℂ).expand d`. -/
theorem qExpansion_eisenstein2SubScale (d : ℕ) [NeZero d] :
    qExpansion 1 (eisenstein2SubScale d : ℍ → ℂ) =
      eisensteinP ℂ - (d : ℂ) • (eisensteinP ℂ).expand d (NeZero.ne d) := by
  have hd : d ≠ 0 := NeZero.ne d
  have han : AnalyticAt ℂ (cuspFunction 1 (eisenstein2SubScale d : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (eisenstein2SubScale d) one_pos
      (one_mem_strictPeriods_gamma0 d)
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ (eisensteinP ℂ - (d : ℂ) • (eisensteinP ℂ).expand d hd).coeff m •
        Function.Periodic.qParam 1 τ ^ m) (eisenstein2SubScale d τ) := by
    intro τ
    let τd : ℍ := ⟨(d : ℂ) * (τ : ℂ), by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      simp [hd_pos, τ.im_pos]⟩
    have h1 : HasSum (fun m : ℕ ↦ (eisensteinP ℂ).coeff m • Function.Periodic.qParam 1 τ ^ m)
        (E2 τ) := by
      have := UpperHalfPlane.hasSum_qExpansion one_pos EisensteinSeries.E2_periodic
        E2_mdifferentiable isBoundedAtImInfty_E2 τ
      rwa [qExpansion_E2_eq] at this
    have h2_raw : HasSum (fun n : ℕ ↦ (eisensteinP ℂ).coeff n • Function.Periodic.qParam 1 τd ^ n)
        (E2 τd) := by
      have := UpperHalfPlane.hasSum_qExpansion one_pos EisensteinSeries.E2_periodic
        E2_mdifferentiable isBoundedAtImInfty_E2 τd
      rwa [qExpansion_E2_eq] at this
    have hqd : Function.Periodic.qParam 1 τd = Function.Periodic.qParam 1 τ ^ d := by
      simp only [Function.Periodic.qParam, τd, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      congr 1; ring
    have h2 : HasSum (fun m : ℕ ↦ ((d : ℂ) • (eisensteinP ℂ).expand d hd).coeff m •
        Function.Periodic.qParam 1 τ ^ m) ((d : ℂ) * E2 τd) := by
      refine (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ d * n)
        (fun a b h ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h) ?_).mp ?_
      · intro m hm
        have hndvd : ¬ d ∣ m := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_expand_of_not_dvd d hd _ hndvd, smul_zero,
          zero_smul]
      · convert h2_raw.mul_left (d : ℂ) using 1
        ext n
        rw [Function.comp_apply, PowerSeries.coeff_smul, PowerSeries.coeff_expand_mul, hqd,
          ← pow_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [eisenstein2SubScale_apply]
    convert h1.sub h2 using 1
    ext m
    rw [map_sub, sub_smul]
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (eisenstein2SubScale d : ℍ → ℂ))
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦
        (qExpansion 1 (eisenstein2SubScale d : ℍ → ℂ)).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) (h2.eq_formalMultilinearSeries h1)

end WeightTwoEisenstein

/-! ### Section 2: Ready-to-Use Scaled `E₄`, `E₆`, `Δ` on `Γ₀(N)` -/

section ScaledLevelOne

private lemma bernoulli_four_aux : bernoulli 4 = -1 / 30 := by decide +kernel
private lemma bernoulli_six_aux : bernoulli 6 = 1 / 42 := by decide +kernel

/-- `E₄(d τ)` as a modular form in `ModularForm (CongruenceSubgroup.Gamma0 N) 4` for `d ∣ N`. -/
noncomputable def eisenstein4Level (N d : ℕ) [NeZero d] (hdN : d ∣ N) :
    ModularForm (CongruenceSubgroup.Gamma0 N) 4 :=
  restrictGamma0 hdN (scaleLevelSL2 d E₄)

/-- `E₆(d τ)` as a modular form in `ModularForm (CongruenceSubgroup.Gamma0 N) 6` for `d ∣ N`. -/
noncomputable def eisenstein6Level (N d : ℕ) [NeZero d] (hdN : d ∣ N) :
    ModularForm (CongruenceSubgroup.Gamma0 N) 6 :=
  restrictGamma0 hdN (scaleLevelSL2 d E₆)

/-- `Δ(d τ)` as a modular form in `ModularForm (CongruenceSubgroup.Gamma0 N) 12` for `d ∣ N`. -/
noncomputable def discriminantLevel (N d : ℕ) [NeZero d] (hdN : d ∣ N) :
    ModularForm (CongruenceSubgroup.Gamma0 N) 12 :=
  restrictGamma0 hdN (scaleLevelSL2 d (CuspForm.discriminant : ModularForm 𝒮ℒ 12))

theorem qExpansion_eisenstein4Level (N d : ℕ) [NeZero d] (hdN : d ∣ N) :
    qExpansion 1 (eisenstein4Level N d hdN : ℍ → ℂ) = (eisensteinQ ℂ).expand d (NeZero.ne d) := by
  rw [eisenstein4Level, coe_restrictGamma0, qExpansion_scaleLevelSL2]
  congr 1
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) ⟨2, rfl⟩ m]
  by_cases hm : m = 0
  · subst hm; simp [eisensteinQ, -PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [eisensteinQ, hm, bernoulli_four_aux]; ring

theorem qExpansion_eisenstein6Level (N d : ℕ) [NeZero d] (hdN : d ∣ N) :
    qExpansion 1 (eisenstein6Level N d hdN : ℍ → ℂ) = (eisensteinR ℂ).expand d (NeZero.ne d) := by
  rw [eisenstein6Level, coe_restrictGamma0, qExpansion_scaleLevelSL2]
  congr 1
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) ⟨3, rfl⟩ m]
  by_cases hm : m = 0
  · subst hm; simp [eisensteinR, -PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [eisensteinR, hm, bernoulli_six_aux]; ring

theorem qExpansion_discriminantLevel (N d : ℕ) [NeZero d] (hdN : d ∣ N) :
    qExpansion 1 (discriminantLevel N d hdN : ℍ → ℂ) = (tauGenFun ℂ).expand d (NeZero.ne d) := by
  rw [discriminantLevel, coe_restrictGamma0, qExpansion_scaleLevelSL2]
  congr 1
  exact qExpansion_discriminant_eq_tauGenFun

end ScaledLevelOne

end LostNotebook.Core.ModularSturm
