/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP237.RRQExp

/-!
# `Γ₀(N)` Modular Forms from Rogers–Ramanujan `A`/`B` Products

Constructs the level-`N` Rogers–Ramanujan modular building blocks:
* `rrA r s τ = g(r τ) g(s τ) + h(r τ) h(s τ)` (`5 ∣ r + s`, `5 ∤ r`),
* `rrB r s τ = g(r τ) h(s τ) - h(r τ) g(s τ)` (`5 ∣ r - s`, `5 ∤ r`),
* `rrA07 τ` for `G(-q) G(q^9) - q^2 H(-q) H(q^9)` at level 36,
proves their exact `Γ₀(N)` slash invariance (via `RepZ5` and `rrVec_slash_SL2Z`), and establishes
their uniform 5th-power cusp boundedness (via `rrMono5_scale_slash_bdd` / `rrMono5_half_slash_bdd`).
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm PowerSeries
open UpperHalfPlane hiding I
open LostNotebook LostNotebook.Core.ModularSturm
open scoped CongruenceSubgroup MatrixGroups Manifold Pointwise Real Topology

namespace LostNotebook.FortyIdentities.SturmP237

/-! ### Section 1: Conjugation on `scaleH` and `shiftHalfH` under `Γ₀(N)` -/

section Gamma0Conj

private lemma gamma0_scale_mul_div {N : ℕ} (γ : CongruenceSubgroup.Gamma0 N)
    {δ : ℕ} (hδ : δ ∣ N) :
    (δ : ℤ) * (((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N)) = γ.1 1 0 := by
  have hcN : (N : ℤ) ∣ γ.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
  rw [← mul_assoc, show (δ : ℤ) * ((N / δ : ℕ) : ℤ) = (N : ℤ) by exact_mod_cast Nat.mul_div_cancel' hδ,
    Int.mul_ediv_cancel' hcN]

/-- Conjugated `SL(2, ℤ)` matrix for scaling `τ ↦ δ τ` under `γ ∈ Γ₀(N)` when `δ ∣ N`. -/
def gamma0ConjMat' {N : ℕ} [NeZero N] (γ : CongruenceSubgroup.Gamma0 N)
    {δ : ℕ} (hδ : δ ∣ N) : SL(2, ℤ) :=
  ⟨!![γ.1 0 0, (δ : ℤ) * γ.1 0 1; ((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N), γ.1 1 1], by
    have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
      have h := γ.1.2; rw [Matrix.det_fin_two] at h; exact h
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hdet - γ.1 0 1 * gamma0_scale_mul_div γ hδ⟩

private lemma gamma0ConjMat'_denom {N : ℕ} [NeZero N] (γ : CongruenceSubgroup.Gamma0 N)
    {δ : ℕ} (hδ : δ ∣ N) [NeZero δ] (τ : ℍ) :
    denom (mapGL ℝ (gamma0ConjMat' γ hδ)) (scaleH δ τ) = denom (mapGL ℝ γ.1) τ := by
  have hc_eq : ((δ : ℤ) : ℂ) * ((((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N) : ℤ) : ℂ) = (γ.1 1 0 : ℂ) := by
    exact_mod_cast gamma0_scale_mul_div γ hδ
  change (((((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N) : ℤ) : ℝ) : ℂ) * ((δ : ℂ) * (τ : ℂ)) +
      ((γ.1 1 1 : ℝ) : ℂ) = ((γ.1 1 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 1 1 : ℝ) : ℂ)
  simp only [Complex.ofReal_intCast]
  linear_combination (τ : ℂ) * hc_eq

lemma scaleH_smul_gamma0 {N : ℕ} [NeZero N] (γ : CongruenceSubgroup.Gamma0 N)
    {δ : ℕ} (hδ : δ ∣ N) [NeZero δ] (τ : ℍ) :
    scaleH δ (γ.1 • τ) = gamma0ConjMat' γ hδ • scaleH δ τ := by
  apply UpperHalfPlane.ext
  rw [coe_scaleH]
  change (δ : ℂ) * ((mapGL ℝ γ.1 • τ : ℍ) : ℂ) =
    ((mapGL ℝ (gamma0ConjMat' γ hδ) • scaleH δ τ : ℍ) : ℂ)
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp), UpperHalfPlane.coe_smul_of_det_pos (by simp),
    gamma0ConjMat'_denom]
  have hnum : UpperHalfPlane.num (mapGL ℝ (gamma0ConjMat' γ hδ)) (scaleH δ τ) =
      (δ : ℂ) * UpperHalfPlane.num (mapGL ℝ γ.1) τ := by
    change ((γ.1 0 0 : ℝ) : ℂ) * ((δ : ℂ) * (τ : ℂ)) + ((((δ : ℤ) * γ.1 0 1 : ℤ) : ℝ) : ℂ) =
      (δ : ℂ) * (((γ.1 0 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 0 1 : ℝ) : ℂ))
    push_cast; ring
  rw [hnum, mul_div_assoc]

lemma scaleH_mdiff (r : ℕ) [NeZero r] {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (fun τ : ℍ ↦ f (scaleH r τ)) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  refine (hf.comp ((differentiable_const _ |>.mul differentiable_id).differentiableOn) fun z hz ↦ by
    change 0 < z.im at hz; change 0 < ((r : ℂ) * z).im; simpa [mul_im] using mul_pos hr hz).congr
    fun z hz ↦ by
      change 0 < z.im at hz
      have hz' : 0 < ((r : ℂ) * z).im := by simpa [mul_im] using mul_pos hr hz
      simp only [Function.comp_apply, Pi.mul_apply, id_eq, ofComplex_apply_of_im_pos hz,
        ofComplex_apply_of_im_pos hz', scaleH]

lemma shiftHalfH_mdiff {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (fun τ : ℍ ↦ f (shiftHalfH τ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  refine (hf.comp ((differentiable_id.add (differentiable_const _)).differentiableOn) fun z hz ↦ by
    change 0 < z.im at hz; change 0 < (z + 1 / 2).im; simpa using hz).congr fun z hz ↦ by
      change 0 < z.im at hz; have hz' : 0 < (z + 1 / 2).im := by simpa using hz
      simp only [Function.comp_apply, Pi.add_apply, id_eq, ofComplex_apply_of_im_pos hz,
        ofComplex_apply_of_im_pos hz', shiftHalfH]

private lemma etaSq_of_smul_denom {γ γ' : SL(2, ℤ)} {p : ℍ → ℍ} {τ : ℍ}
    (hsmul : p (γ • τ) = γ' • p τ) (hden : denom (mapGL ℝ γ') (p τ) = denom (mapGL ℝ γ) τ) :
    etaSq (p (γ • τ)) = etaSqChar γ' * denom (mapGL ℝ γ) τ * etaSq (p τ) := by
  have h := congrFun (etaSq_slash_SL2Z γ') (p τ)
  rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, ← hsmul] at h
  change etaSq (p (γ • τ)) * denom (mapGL ℝ γ') (p τ) ^ (-1 : ℤ) = etaSqChar γ' * etaSq (p τ) at h
  rw [hden, _root_.zpow_neg_one] at h
  have hmul := congrArg (· * denom (mapGL ℝ γ) τ) h
  rw [mul_assoc, inv_mul_cancel₀ (UpperHalfPlane.denom_ne_zero _ τ), mul_one] at hmul
  linear_combination hmul

lemma etaSq_scale_slash_gamma0' {N : ℕ} [NeZero N] (γ : CongruenceSubgroup.Gamma0 N)
    {δ : ℕ} (hδ : δ ∣ N) [NeZero δ] (τ : ℍ) :
    etaSq (scaleH δ (γ.1 • τ)) =
      etaSqChar (gamma0ConjMat' γ hδ) * denom (mapGL ℝ γ.1) τ * etaSq (scaleH δ τ) :=
  etaSq_of_smul_denom (scaleH_smul_gamma0 γ hδ τ) (gamma0ConjMat'_denom γ hδ τ)

private lemma gamma0_36_div_rels (γ : CongruenceSubgroup.Gamma0 36) :
    2 * (γ.1 1 0 / 2) = γ.1 1 0 ∧ 4 * (γ.1 1 0 / 4) = γ.1 1 0 ∧
      2 * ((γ.1 1 1 - γ.1 0 0) / 2) = γ.1 1 1 - γ.1 0 0 := by
  have hc36 : (36 : ℤ) ∣ γ.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
  have hc4 : (4 : ℤ) ∣ γ.1 1 0 := (by decide : (4 : ℤ) ∣ 36).trans hc36
  have hc2 : (2 : ℤ) ∣ γ.1 1 0 := (by decide : (2 : ℤ) ∣ 4).trans hc4
  have hda2 : (2 : ℤ) ∣ γ.1 1 1 - γ.1 0 0 := by
    obtain ⟨k, hk⟩ := hc2
    have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
      have h := γ.1.2; rw [Matrix.det_fin_two] at h; exact h
    have hodd : (γ.1 0 0 * γ.1 1 1) % 2 = 1 := by
      rw [show γ.1 0 0 * γ.1 1 1 = 2 * (γ.1 0 1 * k) + 1 by linear_combination hdet + γ.1 0 1 * hk]
      omega
    have hm := Int.mul_emod (γ.1 0 0) (γ.1 1 1) 2
    have ha : γ.1 0 0 % 2 = 1 := by
      by_contra h; have h0 : γ.1 0 0 % 2 = 0 := by omega
      rw [h0, zero_mul, Int.zero_emod] at hm; omega
    have hd : γ.1 1 1 % 2 = 1 := by
      by_contra h; have h0 : γ.1 1 1 % 2 = 0 := by omega
      rw [h0, mul_zero, Int.zero_emod] at hm; omega
    omega
  exact ⟨Int.mul_ediv_cancel' hc2, Int.mul_ediv_cancel' hc4, Int.mul_ediv_cancel' hda2⟩

/-- Conjugated `SL(2, ℤ)` matrix for the half-shift `τ ↦ τ + 1/2` under `γ ∈ Γ₀(36)`. -/
def gamma0HalfConjMat (γ : CongruenceSubgroup.Gamma0 36) : SL(2, ℤ) :=
  let a : ℤ := γ.1 0 0
  let b : ℤ := γ.1 0 1
  let c : ℤ := γ.1 1 0
  let d : ℤ := γ.1 1 1
  ⟨!![a + c / 2, b + (d - a) / 2 - c / 4; c, d - c / 2], by
    obtain ⟨h2c, h4c, h2da⟩ := gamma0_36_div_rels γ
    have hdet : a * d - b * c = 1 := by have h := γ.1.2; rw [Matrix.det_fin_two] at h; exact h
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul : 4 * ((a + c / 2) * (d - c / 2) - (b + (d - a) / 2 - c / 4) * c) = 4 * (a * d - b * c) := by
      linear_combination (2 * d - 2 * a - 2 * (c / 2) - c) * h2c - 2 * c * h2da + c * h4c
    omega⟩

lemma shiftHalfH_smul_gamma0 (γ : CongruenceSubgroup.Gamma0 36) (τ : ℍ) :
    shiftHalfH (γ.1 • τ) = gamma0HalfConjMat γ • shiftHalfH τ ∧
    denom (mapGL ℝ (gamma0HalfConjMat γ)) (shiftHalfH τ) = denom (mapGL ℝ γ.1) τ := by
  obtain ⟨h2cZ, h4cZ, h2daZ⟩ := gamma0_36_div_rels γ
  have h2c : (2 : ℂ) * ((γ.1 1 0 / 2 : ℤ) : ℂ) = (γ.1 1 0 : ℂ) := by exact_mod_cast h2cZ
  have h4c : (4 : ℂ) * ((γ.1 1 0 / 4 : ℤ) : ℂ) = (γ.1 1 0 : ℂ) := by exact_mod_cast h4cZ
  have h2da : (2 : ℂ) * (((γ.1 1 1 - γ.1 0 0) / 2 : ℤ) : ℂ) = (γ.1 1 1 : ℂ) - (γ.1 0 0 : ℂ) := by
    exact_mod_cast h2daZ
  have hden : denom (mapGL ℝ (gamma0HalfConjMat γ)) (shiftHalfH τ) = denom (mapGL ℝ γ.1) τ := by
    change ((γ.1 1 0 : ℝ) : ℂ) * ((τ : ℂ) + 1 / 2) + (((γ.1 1 1 - γ.1 1 0 / 2 : ℤ) : ℝ) : ℂ) =
      ((γ.1 1 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 1 1 : ℝ) : ℂ)
    push_cast; linear_combination -(1 / 2 : ℂ) * h2c
  refine ⟨?_, hden⟩
  apply UpperHalfPlane.ext
  rw [coe_shiftHalfH]
  change ((mapGL ℝ γ.1 • τ : ℍ) : ℂ) + 1 / 2 = ((mapGL ℝ (gamma0HalfConjMat γ) • shiftHalfH τ : ℍ) : ℂ)
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp), UpperHalfPlane.coe_smul_of_det_pos (by simp), hden]
  have hnum : UpperHalfPlane.num (mapGL ℝ (gamma0HalfConjMat γ)) (shiftHalfH τ) =
      UpperHalfPlane.num (mapGL ℝ γ.1) τ + (1 / 2 : ℂ) * denom (mapGL ℝ γ.1) τ := by
    change (((γ.1 0 0 + γ.1 1 0 / 2 : ℤ) : ℝ) : ℂ) * ((τ : ℂ) + 1 / 2) +
        (((γ.1 0 1 + (γ.1 1 1 - γ.1 0 0) / 2 - γ.1 1 0 / 4 : ℤ) : ℝ) : ℂ) =
      ((γ.1 0 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 0 1 : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (((γ.1 1 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 1 1 : ℝ) : ℂ))
    push_cast; linear_combination ((τ : ℂ) / 2 + 1 / 4) * h2c + (1 / 2 : ℂ) * h2da - (1 / 4 : ℂ) * h4c
  rw [hnum, add_div, mul_div_cancel_right₀ _ (UpperHalfPlane.denom_ne_zero _ τ)]

end Gamma0Conj

/-! ### Section 2: `rrA`, `rrB`, `rrA07` and Their Weight-10 `Γ₀(N)`-Invariant Tilde Forms -/

section RRAandB

/-- Rogers–Ramanujan symmetric bilinear form `g(r τ) g(s τ) + h(r τ) h(s τ)`. -/
noncomputable def rrA (r s : ℕ) [NeZero r] [NeZero s] (τ : ℍ) : ℂ :=
  rrG (scaleH r τ) * rrG (scaleH s τ) + rrH (scaleH r τ) * rrH (scaleH s τ)

/-- Rogers–Ramanujan antisymmetric bilinear form `g(r τ) h(s τ) - h(r τ) g(s τ)`. -/
noncomputable def rrB (r s : ℕ) [NeZero r] [NeZero s] (τ : ℍ) : ℂ :=
  rrG (scaleH r τ) * rrH (scaleH s τ) - rrH (scaleH r τ) * rrG (scaleH s τ)

/-- Level-36 half-shift Rogers–Ramanujan form for `LN_p237_id07`:
`exp(πi / 60) * (g(τ + 1/2) g(9 τ) + ζ₅² h(τ + 1/2) h(9 τ))`. -/
noncomputable def rrA07 (τ : ℍ) : ℂ :=
  Complex.exp (↑Real.pi * Complex.I / 60) *
    (rrG (shiftHalfH τ) * rrG (scaleH 9 τ) + Z5.zeta5C ^ 2 * rrH (shiftHalfH τ) * rrH (scaleH 9 τ))

/-- Weight-10 `Γ₀(N)`-invariant normalization of `rrA r s`. -/
noncomputable def rrATilde (r s : ℕ) [NeZero r] [NeZero s] (τ : ℍ) : ℂ :=
  rrA r s τ * etaSq (scaleH r τ) ^ 5 * etaSq (scaleH s τ) ^ 5

/-- Weight-10 `Γ₀(N)`-invariant normalization of `rrB r s`. -/
noncomputable def rrBTilde (r s : ℕ) [NeZero r] [NeZero s] (τ : ℍ) : ℂ :=
  rrB r s τ * etaSq (scaleH r τ) ^ 5 * etaSq (scaleH s τ) ^ 5

/-- Weight-10 `Γ₀(36)`-invariant normalization of `rrA07`. -/
noncomputable def rrA07Tilde (τ : ℍ) : ℂ :=
  rrA07 τ * etaSq (shiftHalfH τ) ^ 5 * etaSq (scaleH 9 τ) ^ 5

theorem rrA_mdiff (r s : ℕ) [NeZero r] [NeZero s] : MDiff (rrA r s) :=
  ((scaleH_mdiff r rrG_mdiff).mul (scaleH_mdiff s rrG_mdiff)).add
    ((scaleH_mdiff r rrH_mdiff).mul (scaleH_mdiff s rrH_mdiff))

theorem rrB_mdiff (r s : ℕ) [NeZero r] [NeZero s] : MDiff (rrB r s) :=
  ((scaleH_mdiff r rrG_mdiff).mul (scaleH_mdiff s rrH_mdiff)).sub
    ((scaleH_mdiff r rrH_mdiff).mul (scaleH_mdiff s rrG_mdiff))

theorem rrA07_mdiff : MDiff rrA07 :=
  mdifferentiable_const.mul
    (((shiftHalfH_mdiff rrG_mdiff).mul (scaleH_mdiff 9 rrG_mdiff)).add
      ((mdifferentiable_const.mul (shiftHalfH_mdiff rrH_mdiff)).mul (scaleH_mdiff 9 rrH_mdiff)))

private lemma zmod5_cancel {a x y : ℤ} (ha : ¬ (5 : ℤ) ∣ a) (h : (5 : ℤ) ∣ a * x - a * y) :
    (5 : ℤ) ∣ x - y := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ha' : (a : ZMod 5) ≠ 0 := fun h0 ↦ ha (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp h0)
  have h' : ((a * x - a * y : ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr (by simpa using h)
  push_cast at h'
  have hxy : ((x - y : ℤ) : ZMod 5) = 0 := by
    push_cast; exact (mul_eq_zero.mp (by linear_combination h' : (a : ZMod 5) * (x - y) = 0)).resolve_left ha'
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) 5).mp hxy

private lemma rho5_congr_of_dvd5 {γ₁ γ₂ : SL(2, ℤ)}
    (h : ∀ i j : Fin 2, (5 : ℤ) ∣ γ₁ i j - γ₂ i j) : rho5 γ₁ = rho5 γ₂ := by
  have heq : ∀ i j : Fin 2, ((γ₁ i j : ℤ) : ZMod 5) = ((γ₂ i j : ℤ) : ZMod 5) := fun i j ↦ by
    have h0 : ((γ₁ i j - γ₂ i j : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr (by simpa using h i j)
    push_cast at h0; exact sub_eq_zero.mp h0
  exact rho5_congr_mod5 (heq 0 0) (heq 0 1) (heq 1 0) (heq 1 1)

private lemma tilde_slash_of_factors {F : ℍ → ℂ} {p₁ p₂ : ℍ → ℍ} {γ γ₁ γ₂ : SL(2, ℤ)}
    (hF : ∀ τ, F (γ • τ) = etaSqChar γ₁ ^ (-5 : ℤ) * etaSqChar γ₂ ^ (-5 : ℤ) * F τ)
    (hη1 : ∀ τ, etaSq (p₁ (γ • τ)) = etaSqChar γ₁ * denom (mapGL ℝ γ) τ * etaSq (p₁ τ))
    (hη2 : ∀ τ, etaSq (p₂ (γ • τ)) = etaSqChar γ₂ * denom (mapGL ℝ γ) τ * etaSq (p₂ τ)) :
    (fun τ ↦ F τ * etaSq (p₁ τ) ^ 5 * etaSq (p₂ τ) ^ 5) ∣[(10 : ℤ)] γ =
      fun τ ↦ F τ * etaSq (p₁ τ) ^ 5 * etaSq (p₂ τ) ^ 5 := by
  ext τ; rw [SL_slash_apply]
  have hden_ne := UpperHalfPlane.denom_ne_zero (mapGL ℝ γ) τ
  have hc1 : etaSqChar γ₁ ^ (-5 : ℤ) * etaSqChar γ₁ ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero γ₁)]; simp
  have hc2 : etaSqChar γ₂ ^ (-5 : ℤ) * etaSqChar γ₂ ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero γ₂)]; simp
  have hdn : denom (mapGL ℝ γ) τ ^ 5 * denom (mapGL ℝ γ) τ ^ 5 * denom (mapGL ℝ γ) τ ^ (-10 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hden_ne, ← zpow_add₀ hden_ne]; simp
  change F (γ • τ) * etaSq (p₁ (γ • τ)) ^ 5 * etaSq (p₂ (γ • τ)) ^ 5 * denom (mapGL ℝ γ) τ ^ (-10 : ℤ) = _
  rw [hF, hη1, hη2, mul_pow, mul_pow, mul_pow, mul_pow]
  calc (etaSqChar γ₁ ^ (-5 : ℤ) * etaSqChar γ₂ ^ (-5 : ℤ) * F τ) *
        (etaSqChar γ₁ ^ 5 * denom (mapGL ℝ γ) τ ^ 5 * etaSq (p₁ τ) ^ 5) *
        (etaSqChar γ₂ ^ 5 * denom (mapGL ℝ γ) τ ^ 5 * etaSq (p₂ τ) ^ 5) * denom (mapGL ℝ γ) τ ^ (-10 : ℤ)
      = (etaSqChar γ₁ ^ (-5 : ℤ) * etaSqChar γ₁ ^ 5) * (etaSqChar γ₂ ^ (-5 : ℤ) * etaSqChar γ₂ ^ 5) *
        (denom (mapGL ℝ γ) τ ^ 5 * denom (mapGL ℝ γ) τ ^ 5 * denom (mapGL ℝ γ) τ ^ (-10 : ℤ)) *
        (F τ * etaSq (p₁ τ) ^ 5 * etaSq (p₂ τ) ^ 5) := by ring
    _ = _ := by rw [hc1, hc2, hdn]; ring

/-- `rrATilde r s` is strictly `Γ₀(N)`-invariant of weight 10 whenever `r, s ∣ N`, `5 ∣ r + s`,
and `5 ∤ r`. -/
theorem rrATilde_slash_gamma0 {N r s : ℕ} [NeZero N] [NeZero r] [NeZero s]
    (hr : r ∣ N) (hs : s ∣ N) (h5 : 5 ∣ r + s) (hn5 : ¬ 5 ∣ r)
    (γ : CongruenceSubgroup.Gamma0 N) :
    rrATilde r s ∣[(10 : ℤ)] γ.1 = rrATilde r s := by
  let γr := gamma0ConjMat' γ hr
  let γs := gamma0ConjMat' γ hs
  have hrho : (rho5 γr)ᵀ * rho5 γs = 1 := by
    have hrs5 : (5 : ℤ) ∣ (s : ℤ) + (r : ℤ) := by exact_mod_cast (by simpa [add_comm] using h5 : 5 ∣ s + r)
    have hq5 : (5 : ℤ) ∣ ((N / s : ℕ) : ℤ) + ((N / r : ℕ) : ℤ) := by
      have h1 : (s : ℤ) * ((N / s : ℕ) : ℤ) = (r : ℤ) * ((N / r : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hs).trans (Nat.mul_div_cancel' hr).symm
      have h2 : (5 : ℤ) ∣ (r : ℤ) * ((N / s : ℕ) : ℤ) - (r : ℤ) * (-((N / r : ℕ) : ℤ)) := by
        rw [show (r : ℤ) * ((N / s : ℕ) : ℤ) - (r : ℤ) * (-((N / r : ℕ) : ℤ)) =
          ((s : ℤ) + (r : ℤ)) * ((N / s : ℕ) : ℤ) by linear_combination -h1]
        exact dvd_mul_of_dvd_left hrs5 _
      simpa [sub_neg_eq_add] using zmod5_cancel (by exact_mod_cast hn5) h2
    rw [rho5_congr_of_dvd5 (γ₁ := γs) (γ₂ := conjJ γr) fun i j ↦ ?_, rho5_transpose_mul_conjJ]
    fin_cases i <;> fin_cases j <;>
      simp only [γr, γs, gamma0ConjMat', conjJ, Fin.mk_zero, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, dvd_zero, sub_neg_eq_add]
    · rw [← add_mul]; exact dvd_mul_of_dvd_left hrs5 _
    · rw [← add_mul]; exact dvd_mul_of_dvd_left hq5 _
  refine tilde_slash_of_factors (fun τ ↦ ?_) (etaSq_scale_slash_gamma0' γ hr)
    (etaSq_scale_slash_gamma0' γ hs)
  have hvr := scaleH_smul_gamma0 γ hr τ ▸ rrVec_slash_SL2Z γr (scaleH r τ)
  have hvs := scaleH_smul_gamma0 γ hs τ ▸ rrVec_slash_SL2Z γs (scaleH s τ)
  have hdot : ∀ u v : Fin 2 → ℂ, u 0 * v 0 + u 1 * v 1 = dotProduct u v := fun _ _ ↦ by
    simp [dotProduct, Fin.sum_univ_two]
  change rrVec (scaleH r (γ.1 • τ)) 0 * rrVec (scaleH s (γ.1 • τ)) 0 +
      rrVec (scaleH r (γ.1 • τ)) 1 * rrVec (scaleH s (γ.1 • τ)) 1 = _
  rw [hdot, hvr, hvs, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hrho, Matrix.one_mulVec]
  simp only [rrA, rrVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- `rrBTilde r s` is strictly `Γ₀(N)`-invariant of weight 10 whenever `r, s ∣ N`, `s ≤ r`,
`5 ∣ r - s`, and `5 ∤ r`. -/
theorem rrBTilde_slash_gamma0 {N r s : ℕ} [NeZero N] [NeZero r] [NeZero s]
    (hr : r ∣ N) (hs : s ∣ N) (hle : s ≤ r) (h5 : 5 ∣ r - s) (hn5 : ¬ 5 ∣ r)
    (γ : CongruenceSubgroup.Gamma0 N) :
    rrBTilde r s ∣[(10 : ℤ)] γ.1 = rrBTilde r s := by
  let γr := gamma0ConjMat' γ hr
  let γs := gamma0ConjMat' γ hs
  have hrho : rho5 γs = rho5 γr := by
    have hrs5 : (5 : ℤ) ∣ (s : ℤ) - (r : ℤ) := by
      have h1 : (5 : ℤ) ∣ (r : ℤ) - (s : ℤ) := by rw [← Int.ofNat_sub hle]; exact_mod_cast h5
      simpa using h1.neg_right
    have hq5 : (5 : ℤ) ∣ ((N / s : ℕ) : ℤ) - ((N / r : ℕ) : ℤ) := by
      have h1 : (s : ℤ) * ((N / s : ℕ) : ℤ) = (r : ℤ) * ((N / r : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hs).trans (Nat.mul_div_cancel' hr).symm
      have h2 : (5 : ℤ) ∣ (r : ℤ) * ((N / s : ℕ) : ℤ) - (r : ℤ) * ((N / r : ℕ) : ℤ) := by
        rw [show (r : ℤ) * ((N / s : ℕ) : ℤ) - (r : ℤ) * ((N / r : ℕ) : ℤ) =
          -((s : ℤ) - (r : ℤ)) * ((N / s : ℕ) : ℤ) by linear_combination h1]
        exact dvd_mul_of_dvd_left hrs5.neg_right _
      exact zmod5_cancel (by exact_mod_cast hn5) h2
    refine rho5_congr_of_dvd5 fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [γr, γs, gamma0ConjMat', Fin.mk_zero, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, dvd_zero]
    · rw [← sub_mul]; exact dvd_mul_of_dvd_left hrs5 _
    · rw [← sub_mul]; exact dvd_mul_of_dvd_left hq5 _
  have hdet : rho5 γr 0 0 * rho5 γr 1 1 - rho5 γr 0 1 * rho5 γr 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using rho5_det γr
  refine tilde_slash_of_factors (fun τ ↦ ?_) (etaSq_scale_slash_gamma0' γ hr)
    (etaSq_scale_slash_gamma0' γ hs)
  have hvr := scaleH_smul_gamma0 γ hr τ ▸ rrVec_slash_SL2Z γr (scaleH r τ)
  have hvs := hrho ▸ scaleH_smul_gamma0 γ hs τ ▸ rrVec_slash_SL2Z γs (scaleH s τ)
  have hgr := congrFun hvr 0; have hhr := congrFun hvr 1
  have hgs := congrFun hvs 0; have hhs := congrFun hvs 1
  simp only [rrVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hgr hhr hgs hhs
  simp only [rrB, hgr, hhr, hgs, hhs]
  linear_combination (etaSqChar γr ^ (-5 : ℤ) * etaSqChar γs ^ (-5 : ℤ) *
    (rrG (scaleH r τ) * rrH (scaleH s τ) - rrH (scaleH r τ) * rrG (scaleH s τ))) * hdet

/-- `rrA07Tilde` is strictly `Γ₀(36)`-invariant of weight 10! -/
theorem rrA07Tilde_slash_gamma0 (γ : CongruenceSubgroup.Gamma0 36) :
    rrA07Tilde ∣[(10 : ℤ)] γ.1 = rrA07Tilde := by
  let γh := gamma0HalfConjMat γ
  let γ9 := gamma0ConjMat' γ (by decide : 9 ∣ 36)
  let T3 : SL(2, ℤ) := ModularGroup.T * ModularGroup.T * ModularGroup.T
  let T2 : SL(2, ℤ) := ModularGroup.T * ModularGroup.T
  have hT3_mat : T3.1 = !![(1 : ℤ), 3; 0, 1] := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hT2_mat : T2.1 = !![(1 : ℤ), 2; 0, 1] := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hcongr_h : ∀ i j : Fin 2, (5 : ℤ) ∣ γh i j - (T3 * γ.1 * T2) i j := by
    obtain ⟨h2c, h4c, h2da⟩ := gamma0_36_div_rels γ
    intro i j; fin_cases i <;> fin_cases j
    · change (5 : ℤ) ∣ (γ.1 0 0 + γ.1 1 0 / 2) - (T3.1 * γ.1.1 * T2.1) 0 0
      rw [hT3_mat, hT2_mat]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      exact zmod5_cancel (a := 2) (by decide) (by
        rw [← mul_sub, show 2 * ((γ.1 0 0 + γ.1 1 0 / 2) - _) = -5 * γ.1 1 0 by linear_combination h2c]
        exact ⟨-γ.1 1 0, by ring⟩)
    · change (5 : ℤ) ∣ (γ.1 0 1 + (γ.1 1 1 - γ.1 0 0) / 2 - γ.1 1 0 / 4) - (T3.1 * γ.1.1 * T2.1) 0 1
      rw [hT3_mat, hT2_mat]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      exact zmod5_cancel (a := 4) (by decide) (by
        rw [← mul_sub, show 4 * ((γ.1 0 1 + (γ.1 1 1 - γ.1 0 0) / 2 - γ.1 1 0 / 4) - _) =
          5 * (-2 * γ.1 0 0 - 5 * γ.1 1 0 - 2 * γ.1 1 1) by linear_combination 2 * h2da - h4c]
        exact dvd_mul_right 5 _)
    · change (5 : ℤ) ∣ γ.1 1 0 - (T3.1 * γ.1.1 * T2.1) 1 0
      rw [hT3_mat, hT2_mat]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    · change (5 : ℤ) ∣ (γ.1 1 1 - γ.1 1 0 / 2) - (T3.1 * γ.1.1 * T2.1) 1 1
      rw [hT3_mat, hT2_mat]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      exact zmod5_cancel (a := 2) (by decide) (by
        rw [← mul_sub, show 2 * ((γ.1 1 1 - γ.1 1 0 / 2) - _) = -5 * γ.1 1 0 by linear_combination -h2c]
        exact ⟨-γ.1 1 0, by ring⟩)
  have hcongr_9 : ∀ i j : Fin 2, (5 : ℤ) ∣ γ9 i j - conjJ γ.1 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [γ9, gamma0ConjMat', conjJ, Fin.mk_zero, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, dvd_zero,
        sub_neg_eq_add, Nat.cast_ofNat]
    · exact ⟨2 * γ.1 0 1, by ring⟩
    · have h36 : 36 * (γ.1 1 0 / 36) = γ.1 1 0 :=
        Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2)
      have h5 : (4 : ℤ) * (γ.1 1 0 / 36) + γ.1 1 0 = 5 * (8 * (γ.1 1 0 / 36)) := by
        linear_combination -h36
      simp [h5]
  have hT_mat : rho5 ModularGroup.T = !![Z5.zeta5C ^ 2, 0; 0, Z5.zeta5C ^ 3] := by
    obtain ⟨h00, h01, h10, h11⟩ := rho5_T_entries
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hz5 : Z5.zeta5C ^ 5 = 1 := Z5.zeta5C_pow_five
  have hrhoT3 : rho5 T3 = !![Z5.zeta5C, 0; 0, Z5.zeta5C ^ 4] := by
    simp only [T3, rho5_mul, hT_mat]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination Z5.zeta5C * hz5
    · linear_combination Z5.zeta5C ^ 4 * hz5
  have hrhoT2 : rho5 T2 = !![Z5.zeta5C ^ 4, 0; 0, Z5.zeta5C] := by
    simp only [T2, rho5_mul, hT_mat]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination Z5.zeta5C * hz5
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Z5.zeta5C ^ 2]
  have hD_inv : (rho5 γh)ᵀ * D * rho5 γ9 = D := by
    rw [rho5_congr_of_dvd5 hcongr_h, rho5_congr_of_dvd5 hcongr_9, rho5_mul, rho5_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, hrhoT3, hrhoT2]
    have hT3D : (!![Z5.zeta5C, 0; 0, Z5.zeta5C ^ 4] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * D =
        Z5.zeta5C • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination Z5.zeta5C * hz5
    have hT2z : (!![Z5.zeta5C ^ 4, 0; 0, Z5.zeta5C] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *
        (Z5.zeta5C • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = D := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hz5
      · ring
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (!![Z5.zeta5C, 0; 0, Z5.zeta5C ^ 4] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ, hT3D,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, rho5_transpose_mul_conjJ, hT2z]
  refine tilde_slash_of_factors (fun τ ↦ ?_)
    (fun τ ↦ etaSq_of_smul_denom (shiftHalfH_smul_gamma0 γ τ).1 (shiftHalfH_smul_gamma0 γ τ).2)
    (etaSq_scale_slash_gamma0' γ (by decide : 9 ∣ 36))
  have hvh := (shiftHalfH_smul_gamma0 γ τ).1 ▸ rrVec_slash_SL2Z γh (shiftHalfH τ)
  have hv9 := scaleH_smul_gamma0 γ (by decide : 9 ∣ 36) τ ▸ rrVec_slash_SL2Z γ9 (scaleH 9 τ)
  have hform : ∀ u v : Fin 2 → ℂ, u 0 * v 0 + Z5.zeta5C ^ 2 * u 1 * v 1 =
      dotProduct u (D.mulVec v) := fun _ _ ↦ by simp [D, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  change Complex.exp (↑Real.pi * Complex.I / 60) *
      (rrVec (shiftHalfH (γ.1 • τ)) 0 * rrVec (scaleH 9 (γ.1 • τ)) 0 +
        Z5.zeta5C ^ 2 * rrVec (shiftHalfH (γ.1 • τ)) 1 * rrVec (scaleH 9 (γ.1 • τ)) 1) = _
  rw [hform, hvh, hv9, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hD_inv, ← hform]
  simp only [rrA07, rrVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

end RRAandB

/-! ### Section 3: Slash Helpers and 5th-Power Cusp Boundedness -/

section FifthPowerCusp

private lemma isBoundedAtImInfty_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, IsBoundedAtImInfty (F i)) :
    IsBoundedAtImInfty (fun τ : ℍ ↦ ∑ i ∈ s, F i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; exact Filter.const_boundedAtFilter atImInfty (0 : ℂ)
  | insert x s hx ih =>
    have h1 : (fun τ : ℍ ↦ ∑ i ∈ insert x s, F i τ) = fun τ ↦ F x τ + ∑ i ∈ s, F i τ := by
      ext τ; rw [Finset.sum_insert hx]
    rw [h1]
    exact (hF x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma finset_sum_slash_SL2 {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ) (k : ℤ)
    (γ : SL(2, ℤ)) :
    ((fun τ : ℍ ↦ ∑ i ∈ s, F i τ) ∣[k] γ) = fun τ : ℍ ↦ ∑ i ∈ s, (F i ∣[k] γ) τ := by
  ext τ; simp only [SL_slash_apply, Finset.sum_mul]

lemma mul_slash_SL2 (k₁ k₂ : ℤ) (f g : ℍ → ℂ) (γ : SL(2, ℤ)) :
    ((fun τ ↦ f τ * g τ) ∣[(k₁ + k₂ : ℤ)] γ) = fun τ ↦ (f ∣[k₁] γ) τ * (g ∣[k₂] γ) τ := by
  ext τ; simp only [SL_slash_apply]; rw [neg_add, zpow_add₀ (UpperHalfPlane.denom_ne_zero _ τ)]; ring

lemma const_mul_slash_SL2 (c : ℂ) (k : ℤ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    ((fun τ ↦ c * f τ) ∣[k] γ) = fun τ ↦ c * (f ∣[k] γ) τ := by
  ext τ; simp only [SL_slash_apply]; ring

lemma T_inv_of_slash {f : ℍ → ℂ} {k : ℤ} (h : f ∣[k] ModularGroup.T = f) (τ : ℍ) :
    f (ModularGroup.T • τ) = f τ := by
  have hτ := congrFun h τ
  have hden : denom (mapGL ℝ ModularGroup.T) τ = 1 := by
    change ((ModularGroup.T 1 0 : ℝ) : ℂ) * (τ : ℂ) + ((ModularGroup.T 1 1 : ℝ) : ℂ) = 1
    simp [ModularGroup.T]
  rw [SL_slash_apply] at hτ
  change f (ModularGroup.T • τ) * denom (mapGL ℝ ModularGroup.T) τ ^ (-k) = f τ at hτ
  simpa [hden] using hτ

/-- If `(f^5) ∣[5 k] γ` is bounded at `i∞`, then `f ∣[k] γ` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_of_pow_five {f : ℍ → ℂ} {k : ℤ} {γ : SL(2, ℤ)}
    (h : IsBoundedAtImInfty ((fun τ : ℍ ↦ f τ ^ 5) ∣[(5 * k : ℤ)] γ)) :
    IsBoundedAtImInfty (f ∣[k] γ) := by
  have hpow : ((fun τ : ℍ ↦ f τ ^ 5) ∣[(5 * k : ℤ)] γ) = fun τ : ℍ ↦ (f ∣[k] γ) τ ^ 5 := by
    ext τ; simp only [SL_slash_apply]; rw [mul_pow]; congr 1
    rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
  rw [hpow] at h
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 1, hC.mono fun τ hτ ↦ ?_⟩
  simp only [Pi.one_apply, norm_one, mul_one, norm_pow] at hτ ⊢
  by_cases h1 : ‖(f ∣[k] γ) τ‖ ≤ 1
  · exact h1.trans (le_max_right C 1)
  · exact ((le_self_pow₀ (le_of_not_ge h1) (by decide)).trans hτ).trans (le_max_left C 1)

private lemma bilinear5_slash_bdd {c d : ℂ} {f₁ g₁ f₂ g₂ e₁ e₂ : ℍ → ℂ} {γ : SL(2, ℤ)}
    (hb1 : ∀ a ≤ 5, IsBoundedAtImInfty ((fun τ ↦ f₁ τ ^ a * g₁ τ ^ (5 - a) * e₁ τ) ∣[(1 : ℤ)] γ))
    (hb2 : ∀ a ≤ 5, IsBoundedAtImInfty ((fun τ ↦ f₂ τ ^ a * g₂ τ ^ (5 - a) * e₂ τ) ∣[(1 : ℤ)] γ)) :
    IsBoundedAtImInfty
      ((fun τ : ℍ ↦ (c * (f₁ τ * f₂ τ + d * (g₁ τ * g₂ τ))) ^ 5 * e₁ τ * e₂ τ) ∣[(2 : ℤ)] γ) := by
  have hexp : (fun τ : ℍ ↦ (c * (f₁ τ * f₂ τ + d * (g₁ τ * g₂ τ))) ^ 5 * e₁ τ * e₂ τ) =
      fun τ ↦ ∑ a ∈ Finset.range 6, ((c ^ 5 * d ^ (5 - a) * (Nat.choose 5 a : ℂ)) *
        ((f₁ τ ^ a * g₁ τ ^ (5 - a) * e₁ τ) * (f₂ τ ^ a * g₂ τ ^ (5 - a) * e₂ τ))) := by
    ext τ; rw [mul_pow, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [mul_pow, mul_pow, mul_pow]; ring
  rw [hexp, finset_sum_slash_SL2]
  refine isBoundedAtImInfty_finset_sum _ _ fun a ha ↦ ?_
  have ha5 : a ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [const_mul_slash_SL2, show (2 : ℤ) = 1 + 1 by norm_num, mul_slash_SL2]
  exact (Filter.const_boundedAtFilter atImInfty _).mul ((hb1 a ha5).mul (hb2 a ha5))

theorem rrA5_slash_bdd (r s : ℕ) [NeZero r] [NeZero s] (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty
      ((fun τ : ℍ ↦ rrA r s τ ^ 5 * etaSq (scaleH r τ) * etaSq (scaleH s τ)) ∣[(2 : ℤ)] γ) := by
  simpa [rrA] using bilinear5_slash_bdd (c := 1) (d := 1)
    (fun _ ha ↦ rrMono5_scale_slash_bdd r ha γ) (fun _ ha ↦ rrMono5_scale_slash_bdd s ha γ)

theorem rrB5_slash_bdd (r s : ℕ) [NeZero r] [NeZero s] (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty
      ((fun τ : ℍ ↦ rrB r s τ ^ 5 * etaSq (scaleH r τ) * etaSq (scaleH s τ)) ∣[(2 : ℤ)] γ) := by
  have heq : (fun τ : ℍ ↦ rrB r s τ ^ 5 * etaSq (scaleH r τ) * etaSq (scaleH s τ)) =
      fun τ ↦ ((1 : ℂ) * (rrG (scaleH r τ) * rrH (scaleH s τ) +
        (-1 : ℂ) * (rrH (scaleH r τ) * rrG (scaleH s τ)))) ^ 5 *
        etaSq (scaleH r τ) * etaSq (scaleH s τ) := by ext τ; simp only [rrB]; ring
  rw [heq]
  refine bilinear5_slash_bdd (fun _ ha ↦ rrMono5_scale_slash_bdd r ha γ) fun a ha ↦ ?_
  convert rrMono5_scale_slash_bdd s (a := 5 - a) (by omega) γ using 2
  ext τ; rw [show 5 - (5 - a) = a by omega]; ring

theorem rrA07_5_slash_bdd (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty
      ((fun τ : ℍ ↦ rrA07 τ ^ 5 * etaSq (shiftHalfH τ) * etaSq (scaleH 9 τ)) ∣[(2 : ℤ)] γ) := by
  have heq : (fun τ : ℍ ↦ rrA07 τ ^ 5 * etaSq (shiftHalfH τ) * etaSq (scaleH 9 τ)) =
      fun τ ↦ (Complex.exp (↑Real.pi * Complex.I / 60) *
        (rrG (shiftHalfH τ) * rrG (scaleH 9 τ) +
          (Z5.zeta5C ^ 2) * (rrH (shiftHalfH τ) * rrH (scaleH 9 τ)))) ^ 5 *
        etaSq (shiftHalfH τ) * etaSq (scaleH 9 τ) := by ext τ; simp only [rrA07]; ring
  rw [heq]
  exact bilinear5_slash_bdd (fun _ ha ↦ rrMono5_half_slash_bdd ha γ)
    (fun _ ha ↦ rrMono5_scale_slash_bdd 9 ha γ)

end FifthPowerCusp

end LostNotebook.FortyIdentities.SturmP237
