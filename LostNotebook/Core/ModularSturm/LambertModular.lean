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
  · exact ⟨0, 1, fun τ _ ↦ by simp [EisensteinSeries.D2, hc]⟩
  · refine ⟨2 * Real.pi, 1, fun τ hτ ↦ ?_⟩
    have hc_pos : (0 : ℝ) < |(γ 1 0 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc)
    have hden_ge : |(γ 1 0 : ℝ)| ≤ ‖denom (mapGL ℝ γ) τ‖ := by
      have him : (denom (mapGL ℝ γ) τ).im = (γ 1 0 : ℝ) * τ.im := by
        simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      calc |(γ 1 0 : ℝ)| ≤ |(γ 1 0 : ℝ)| * τ.im := by nlinarith
        _ = |(denom (mapGL ℝ γ) τ).im| := by rw [him, abs_mul, abs_of_pos τ.im_pos]
        _ ≤ ‖denom (mapGL ℝ γ) τ‖ := Complex.abs_im_le_norm _
    rw [EisensteinSeries.D2, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_intCast]
    change 2 * Real.pi * |(γ 1 0 : ℝ)| / ‖denom (mapGL ℝ γ) τ‖ ≤ 2 * Real.pi
    rw [div_le_iff₀ (hc_pos.trans_le hden_ge)]
    nlinarith [Real.pi_pos]

private lemma isBoundedAtImInfty_E2_slash (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (E2 ∣[(2 : ℤ)] γ) := by
  rw [EisensteinSeries.E2_slash_action]
  exact isBoundedAtImInfty_E2.sub
    ((Filter.const_boundedAtFilter atImInfty _).mul (isBoundedAtImInfty_D2 γ))

/-- For `γ ∈ Γ₀(d)`, the scaled quasi-modular defect `D2 γ' ∣[2] diag(d, 1)` cancels `D2 γ`. -/
private lemma E2_sub_scale_slash_gamma0 (d : ℕ) [NeZero d] (γ : CongruenceSubgroup.Gamma0 d) :
    (E2 - (E2 ∣[(2 : ℤ)] scaleMatGL d)) ∣[(2 : ℤ)] γ.1 = E2 - (E2 ∣[(2 : ℤ)] scaleMatGL d) := by
  obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
  let γ' : SL(2, ℤ) :=
    ⟨!![γ.1 0 0, (d : ℤ) * γ.1 0 1; c', γ.1 1 1], by
      have hdet := γ.1.2
      rw [Matrix.det_fin_two] at hdet ⊢
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hdet + γ.1 0 1 * hc'⟩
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
    have hcC : ((γ.1 1 0 : ℤ) : ℂ) = (d : ℂ) * (c' : ℂ) := by exact_mod_cast hc'
    rw [ModularForm.slash_def]; dsimp only
    rw [scaleMatGL_sigma, scaleMatGL_smul, scaleMatGL_denom, scaleMatGL_det,
      _root_.one_zpow, mul_one, abs_of_pos hd_pos, Complex.ofReal_natCast,
      show (2 : ℤ) - 1 = 1 by decide, zpow_one]
    have hden : denom (mapGL ℝ γ') ((d : ℂ) * (τ : ℂ)) = denom (mapGL ℝ γ.1) τ := by
      change ((c' : ℝ) : ℂ) * ((d : ℂ) * (τ : ℂ)) + ((γ.1 1 1 : ℝ) : ℂ) =
        ((γ.1 1 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 1 1 : ℝ) : ℂ)
      simp only [Complex.ofReal_intCast, hcC]; ring
    change 2 * ↑Real.pi * Complex.I * (c' : ℂ) / denom (mapGL ℝ γ') ((d : ℂ) * (τ : ℂ)) * (d : ℂ) =
      2 * ↑Real.pi * Complex.I * ((γ.1 1 0 : ℤ) : ℂ) / denom (mapGL ℝ γ.1) τ
    rw [hden, div_mul_eq_mul_div, hcC]
    congr 1; ring
  rw [SlashAction.sub_slash, EisensteinSeries.E2_slash_action γ.1, SL_slash,
    ← SlashAction.slash_mul]
  change E2 - _ - (E2 ∣[(2 : ℤ)] (scaleMatGL d * mapGL ℝ γ.1)) = _
  rw [hconj, SlashAction.slash_mul,
    show E2 ∣[(2 : ℤ)] mapGL ℝ γ' = E2 - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ' from
      EisensteinSeries.E2_slash_action γ',
    SlashAction.sub_slash,
    show ((1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ') ∣[(2 : ℤ)] scaleMatGL d =
        (1 / (2 * riemannZeta 2)) • (EisensteinSeries.D2 γ' ∣[(2 : ℤ)] scaleMatGL d) by
      ext τ; simp only [ModularForm.slash_def, Pi.smul_apply, smul_eq_mul, scaleMatGL_sigma]; ring,
    hD2_eq]
  ext τ; simp [Pi.sub_apply]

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

private lemma qExpansion_eq_of_hasSum {f : ℍ → ℂ} {p : ℂ⟦X⟧}
    (han : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ p.coeff m • Function.Periodic.qParam 1 τ ^ m) (f τ)) :
    qExpansion 1 f = p := by
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 f)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 f).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff m) (h2.eq_formalMultilinearSeries h1)

/-- The `q`-expansion of `E2` equals `eisensteinP ℂ`. -/
theorem qExpansion_E2_eq : qExpansion 1 E2 = eisensteinP ℂ := by
  refine qExpansion_eq_of_hasSum
    (analyticAt_cuspFunction_zero one_pos EisensteinSeries.E2_periodic E2_mdifferentiable
      isBoundedAtImInfty_E2) fun τ ↦ ?_
  convert EisensteinSeries.hasSum_qExpansion_E2 (z := τ) using 1
  ext m
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  congr 1
  rcases eq_or_ne m 0 with rfl | hm
  · simp [eisensteinP, -PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [eisensteinP, hm]

/-- Exact `q`-expansion of `eisenstein2SubScale d`:
`qExpansion 1 (E₂(τ) - d E₂(d τ)) = eisensteinP ℂ - d • (eisensteinP ℂ).expand d`. -/
theorem qExpansion_eisenstein2SubScale (d : ℕ) [NeZero d] :
    qExpansion 1 (eisenstein2SubScale d : ℍ → ℂ) =
      eisensteinP ℂ - (d : ℂ) • (eisensteinP ℂ).expand d (NeZero.ne d) := by
  have hd : d ≠ 0 := NeZero.ne d
  refine qExpansion_eq_of_hasSum
    (ModularFormClass.analyticAt_cuspFunction_zero (eisenstein2SubScale d) one_pos
      (one_mem_strictPeriods_gamma0 d)) fun τ ↦ ?_
  let τd : ℍ := ⟨(d : ℂ) * (τ : ℂ), by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    simp [hd_pos, τ.im_pos]⟩
  have hE2 : ∀ z : ℍ,
      HasSum (fun m : ℕ ↦ (eisensteinP ℂ).coeff m • Function.Periodic.qParam 1 z ^ m) (E2 z) := by
    intro z
    simpa [qExpansion_E2_eq] using UpperHalfPlane.hasSum_qExpansion one_pos
      EisensteinSeries.E2_periodic E2_mdifferentiable isBoundedAtImInfty_E2 z
  have hqd : Function.Periodic.qParam 1 τd = Function.Periodic.qParam 1 τ ^ d := by
    simp only [Function.Periodic.qParam, τd, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1; ring
  have h2 : HasSum (fun m : ℕ ↦ ((d : ℂ) • (eisensteinP ℂ).expand d hd).coeff m •
      Function.Periodic.qParam 1 τ ^ m) ((d : ℂ) * E2 τd) := by
    refine (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ d * n)
      (fun a b h ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h) ?_).mp ?_
    · intro m hm
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_expand_of_not_dvd d hd _
        (fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩), smul_zero, zero_smul]
    · convert (hE2 τd).mul_left (d : ℂ) using 1
      ext n
      simp only [Function.comp_apply, PowerSeries.coeff_smul, PowerSeries.coeff_expand_mul, hqd,
        ← pow_mul, smul_eq_mul, mul_assoc]
  rw [eisenstein2SubScale_apply]
  convert (hE2 τ).sub h2 using 1
  ext m
  rw [map_sub, sub_smul]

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
  congr 1; ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) ⟨2, rfl⟩ m]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [eisensteinQ, -PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [eisensteinQ, hm, bernoulli_four_aux]; ring

theorem qExpansion_eisenstein6Level (N d : ℕ) [NeZero d] (hdN : d ∣ N) :
    qExpansion 1 (eisenstein6Level N d hdN : ℍ → ℂ) = (eisensteinR ℂ).expand d (NeZero.ne d) := by
  rw [eisenstein6Level, coe_restrictGamma0, qExpansion_scaleLevelSL2]
  congr 1; ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) ⟨3, rfl⟩ m]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [eisensteinR, -PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [eisensteinR, hm, bernoulli_six_aux]; ring

theorem qExpansion_discriminantLevel (N d : ℕ) [NeZero d] (hdN : d ∣ N) :
    qExpansion 1 (discriminantLevel N d hdN : ℍ → ℂ) = (tauGenFun ℂ).expand d (NeZero.ne d) := by
  rw [discriminantLevel, coe_restrictGamma0, qExpansion_scaleLevelSL2]
  congr 1
  exact qExpansion_discriminant_eq_tauGenFun

end ScaledLevelOne

end LostNotebook.Core.ModularSturm
