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

/-- Conjugated `SL(2, ℤ)` matrix for scaling `τ ↦ δ τ` under `γ ∈ Γ₀(N)` when `δ ∣ N`. -/
def gamma0ConjMat' {N : ℕ} [NeZero N] (γ : CongruenceSubgroup.Gamma0 N)
    {δ : ℕ} (hδ : δ ∣ N) : SL(2, ℤ) :=
  ⟨!![γ.1 0 0, (δ : ℤ) * γ.1 0 1; ((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N), γ.1 1 1], by
    have hcN : (N : ℤ) ∣ γ.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
    have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
      have h := γ.1.2; rw [Matrix.det_fin_two] at h; exact h
    have h1 : (δ : ℤ) * ((N / δ : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hδ
    have h2 : (N : ℤ) * (γ.1 1 0 / N) = γ.1 1 0 := Int.mul_ediv_cancel' hcN
    have h3 : (δ : ℤ) * (((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N)) = γ.1 1 0 := by
      rw [← mul_assoc, h1, h2]
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hdet - γ.1 0 1 * h3⟩

lemma scaleH_smul_gamma0 {N : ℕ} [NeZero N] (γ : CongruenceSubgroup.Gamma0 N)
    {δ : ℕ} (hδ : δ ∣ N) [NeZero δ] (τ : ℍ) :
    scaleH δ (γ.1 • τ) = gamma0ConjMat' γ hδ • scaleH δ τ := by
  have hcN : (N : ℤ) ∣ γ.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
  have hc_eq : ((δ : ℤ) : ℂ) * ((((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N) : ℤ) : ℂ) = (γ.1 1 0 : ℂ) := by
    have h1 : (δ : ℤ) * ((N / δ : ℕ) : ℤ) = (N : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hδ
    have h2 : (N : ℤ) * (γ.1 1 0 / N) = γ.1 1 0 := Int.mul_ediv_cancel' hcN
    have h3 : (δ : ℤ) * (((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N)) = γ.1 1 0 := by
      rw [← mul_assoc, h1, h2]
    exact_mod_cast h3
  apply UpperHalfPlane.ext
  rw [coe_scaleH]
  change (δ : ℂ) * ((mapGL ℝ γ.1 • τ : ℍ) : ℂ) =
    ((mapGL ℝ (gamma0ConjMat' γ hδ) • scaleH δ τ : ℍ) : ℂ)
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp), UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  have hden : UpperHalfPlane.denom (mapGL ℝ (gamma0ConjMat' γ hδ)) (scaleH δ τ) =
      UpperHalfPlane.denom (mapGL ℝ γ.1) τ := by
    change (((((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N) : ℤ) : ℝ) : ℂ) * ((δ : ℂ) * (τ : ℂ)) +
        ((γ.1 1 1 : ℝ) : ℂ) =
      ((γ.1 1 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 1 1 : ℝ) : ℂ)
    simp only [Complex.ofReal_intCast]
    linear_combination (τ : ℂ) * hc_eq
  have hnum : UpperHalfPlane.num (mapGL ℝ (gamma0ConjMat' γ hδ)) (scaleH δ τ) =
      (δ : ℂ) * UpperHalfPlane.num (mapGL ℝ γ.1) τ := by
    change ((γ.1 0 0 : ℝ) : ℂ) * ((δ : ℂ) * (τ : ℂ)) + ((((δ : ℤ) * γ.1 0 1 : ℤ) : ℝ) : ℂ) =
      (δ : ℂ) * (((γ.1 0 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 0 1 : ℝ) : ℂ))
    push_cast; ring
  rw [hden, hnum, mul_div_assoc]

lemma scaleH_mdiff (r : ℕ) [NeZero r] {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (fun τ : ℍ ↦ f (scaleH r τ)) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  have hlin : DifferentiableOn ℂ (fun z : ℂ ↦ (r : ℂ) * z) upperHalfPlaneSet :=
    (differentiable_const _ |>.mul differentiable_id).differentiableOn
  have hcomp := hf.comp hlin fun z hz ↦ by
    change 0 < z.im at hz
    change 0 < ((r : ℂ) * z).im
    simpa [mul_im] using mul_pos hr hz
  refine hcomp.congr fun z hz ↦ ?_
  change 0 < z.im at hz
  have hz' : 0 < ((r : ℂ) * z).im := by simpa [mul_im] using mul_pos hr hz
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz', scaleH]

lemma shiftHalfH_mdiff {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (fun τ : ℍ ↦ f (shiftHalfH τ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  have hsh : DifferentiableOn ℂ (fun z : ℂ ↦ z + 1 / 2) upperHalfPlaneSet :=
    (differentiable_id.add (differentiable_const _)).differentiableOn
  have hcomp := hf.comp hsh fun z hz ↦ by
    change 0 < z.im at hz
    change 0 < (z + 1 / 2).im
    simpa using hz
  refine hcomp.congr fun z hz ↦ ?_
  change 0 < z.im at hz
  have hz' : 0 < (z + 1 / 2).im := by simpa using hz
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz',
    shiftHalfH]

lemma etaSq_scale_slash_gamma0' {N : ℕ} [NeZero N] (γ : CongruenceSubgroup.Gamma0 N)
    {δ : ℕ} (hδ : δ ∣ N) [NeZero δ] (τ : ℍ) :
    etaSq (scaleH δ (γ.1 • τ)) =
      etaSqChar (gamma0ConjMat' γ hδ) * denom (mapGL ℝ γ.1) τ * etaSq (scaleH δ τ) := by
  have hcN : (N : ℤ) ∣ γ.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
  have hc_eq : ((δ : ℤ) : ℂ) * ((((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N) : ℤ) : ℂ) = (γ.1 1 0 : ℂ) := by
    have h1 : (δ : ℤ) * ((N / δ : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hδ
    have h2 : (N : ℤ) * (γ.1 1 0 / N) = γ.1 1 0 := Int.mul_ediv_cancel' hcN
    have h3 : (δ : ℤ) * (((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N)) = γ.1 1 0 := by
      rw [← mul_assoc, h1, h2]
    exact_mod_cast h3
  have hden : denom (mapGL ℝ (gamma0ConjMat' γ hδ)) (scaleH δ τ) = denom (mapGL ℝ γ.1) τ := by
    change (((((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N) : ℤ) : ℝ) : ℂ) * ((δ : ℂ) * (τ : ℂ)) +
        ((γ.1 1 1 : ℝ) : ℂ) =
      ((γ.1 1 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 1 1 : ℝ) : ℂ)
    simp only [Complex.ofReal_intCast]
    linear_combination (τ : ℂ) * hc_eq
  have h := congrFun (etaSq_slash_SL2Z (gamma0ConjMat' γ hδ)) (scaleH δ τ)
  rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, ← scaleH_smul_gamma0 γ hδ τ] at h
  change etaSq (scaleH δ (γ.1 • τ)) *
      denom (mapGL ℝ (gamma0ConjMat' γ hδ)) (scaleH δ τ) ^ (-1 : ℤ) =
    etaSqChar (gamma0ConjMat' γ hδ) * etaSq (scaleH δ τ) at h
  rw [hden, _root_.zpow_neg_one] at h
  have hden_ne : denom (mapGL ℝ γ.1) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  have hmul := congrArg (· * denom (mapGL ℝ γ.1) τ) h
  rw [mul_assoc, inv_mul_cancel₀ hden_ne, mul_one] at hmul
  linear_combination hmul

private lemma two_dvd_sub_of_det_one {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc2 : (2 : ℤ) ∣ c) :
    (2 : ℤ) ∣ d - a := by
  obtain ⟨k, hk⟩ := hc2
  have h1 : (a * d) % 2 = 1 := by
    have had : a * d = 2 * (b * k) + 1 := by linear_combination hdet + b * hk
    rw [had]; omega
  have ha1 : a % 2 = 1 := by
    by_contra h
    have ha0 : a % 2 = 0 := by omega
    have : (a * d) % 2 = 0 := by rw [Int.mul_emod, ha0]; simp
    omega
  have hd1 : d % 2 = 1 := by
    by_contra h
    have hd0 : d % 2 = 0 := by omega
    have : (a * d) % 2 = 0 := by rw [Int.mul_emod, hd0]; simp
    omega
  omega

/-- Conjugated `SL(2, ℤ)` matrix for the half-shift `τ ↦ τ + 1/2` under `γ ∈ Γ₀(36)`. -/
def gamma0HalfConjMat (γ : CongruenceSubgroup.Gamma0 36) : SL(2, ℤ) :=
  let a : ℤ := γ.1 0 0
  let b : ℤ := γ.1 0 1
  let c : ℤ := γ.1 1 0
  let d : ℤ := γ.1 1 1
  ⟨!![a + c / 2, b + (d - a) / 2 - c / 4; c, d - c / 2], by
    have hc36 : (36 : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
    have hdet : a * d - b * c = 1 := by
      have h := γ.1.2; rw [Matrix.det_fin_two] at h; exact h
    have hc4 : (4 : ℤ) ∣ c := (by decide : (4 : ℤ) ∣ 36).trans hc36
    have hc2 : (2 : ℤ) ∣ c := (by decide : (2 : ℤ) ∣ 4).trans hc4
    have hda2 : (2 : ℤ) ∣ d - a := two_dvd_sub_of_det_one hdet hc2
    have h2c : 2 * (c / 2) = c := Int.mul_ediv_cancel' hc2
    have h4c : 4 * (c / 4) = c := Int.mul_ediv_cancel' hc4
    have h2da : 2 * ((d - a) / 2) = d - a := Int.mul_ediv_cancel' hda2
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul : 4 * ((a + c / 2) * (d - c / 2) - (b + (d - a) / 2 - c / 4) * c) =
        4 * (a * d - b * c) := by
      linear_combination (2 * d - 2 * a - 2 * (c / 2) - c) * h2c - 2 * c * h2da + c * h4c
    omega⟩

lemma shiftHalfH_smul_gamma0 (γ : CongruenceSubgroup.Gamma0 36) (τ : ℍ) :
    shiftHalfH (γ.1 • τ) = gamma0HalfConjMat γ • shiftHalfH τ ∧
    denom (mapGL ℝ (gamma0HalfConjMat γ)) (shiftHalfH τ) = denom (mapGL ℝ γ.1) τ := by
  let a : ℤ := γ.1 0 0
  let b : ℤ := γ.1 0 1
  let c : ℤ := γ.1 1 0
  let d : ℤ := γ.1 1 1
  have hc36 : (36 : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
  have hdet : a * d - b * c = 1 := by
    have h := γ.1.2; rw [Matrix.det_fin_two] at h; exact h
  have hc4 : (4 : ℤ) ∣ c := (by decide : (4 : ℤ) ∣ 36).trans hc36
  have hc2 : (2 : ℤ) ∣ c := (by decide : (2 : ℤ) ∣ 4).trans hc4
  have hda2 : (2 : ℤ) ∣ d - a := two_dvd_sub_of_det_one hdet hc2
  have h2c : (2 : ℂ) * ((c / 2 : ℤ) : ℂ) = (c : ℂ) := by exact_mod_cast Int.mul_ediv_cancel' hc2
  have h4c : (4 : ℂ) * ((c / 4 : ℤ) : ℂ) = (c : ℂ) := by exact_mod_cast Int.mul_ediv_cancel' hc4
  have h2da : (2 : ℂ) * (((d - a) / 2 : ℤ) : ℂ) = (d : ℂ) - (a : ℂ) := by
    exact_mod_cast Int.mul_ediv_cancel' hda2
  have hden : denom (mapGL ℝ (gamma0HalfConjMat γ)) (shiftHalfH τ) = denom (mapGL ℝ γ.1) τ := by
    change ((c : ℝ) : ℂ) * ((τ : ℂ) + 1 / 2) + (((d - c / 2 : ℤ) : ℝ) : ℂ) =
      ((c : ℝ) : ℂ) * (τ : ℂ) + ((d : ℝ) : ℂ)
    push_cast
    linear_combination -(1 / 2 : ℂ) * h2c
  refine ⟨?_, hden⟩
  apply UpperHalfPlane.ext
  rw [coe_shiftHalfH]
  change ((mapGL ℝ γ.1 • τ : ℍ) : ℂ) + 1 / 2 =
    ((mapGL ℝ (gamma0HalfConjMat γ) • shiftHalfH τ : ℍ) : ℂ)
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp), UpperHalfPlane.coe_smul_of_det_pos (by simp),
    hden]
  have hden_ne : denom (mapGL ℝ γ.1) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  have hnum : UpperHalfPlane.num (mapGL ℝ (gamma0HalfConjMat γ)) (shiftHalfH τ) =
      UpperHalfPlane.num (mapGL ℝ γ.1) τ + (1 / 2 : ℂ) * denom (mapGL ℝ γ.1) τ := by
    change (((a + c / 2 : ℤ) : ℝ) : ℂ) * ((τ : ℂ) + 1 / 2) +
        (((b + (d - a) / 2 - c / 4 : ℤ) : ℝ) : ℂ) =
      ((a : ℝ) : ℂ) * (τ : ℂ) + ((b : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (((c : ℝ) : ℂ) * (τ : ℂ) + ((d : ℝ) : ℂ))
    push_cast
    linear_combination ((τ : ℂ) / 2 + 1 / 4) * h2c + (1 / 2 : ℂ) * h2da - (1 / 4 : ℂ) * h4c
  rw [hnum, add_div, mul_div_cancel_right₀ _ hden_ne]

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
  have ha' : (a : ZMod 5) ≠ 0 := fun h0 ↦
    ha (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp h0)
  have h' : ((a * x - a * y : ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr (by simpa using h)
  push_cast at h'
  have hmul : (a : ZMod 5) * ((x : ZMod 5) - (y : ZMod 5)) = 0 := by linear_combination h'
  have hxy : ((x - y : ℤ) : ZMod 5) = 0 := by
    push_cast; exact (mul_eq_zero.mp hmul).resolve_left ha'
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) 5).mp hxy

private lemma rho5_congr_of_dvd5 {γ₁ γ₂ : SL(2, ℤ)}
    (h : ∀ i j : Fin 2, (5 : ℤ) ∣ γ₁ i j - γ₂ i j) : rho5 γ₁ = rho5 γ₂ := by
  have heq : ∀ i j : Fin 2, ((γ₁ i j : ℤ) : ZMod 5) = ((γ₂ i j : ℤ) : ZMod 5) := fun i j ↦ by
    have h0 : ((γ₁ i j - γ₂ i j : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr (by simpa using h i j)
    push_cast at h0
    exact sub_eq_zero.mp h0
  exact rho5_congr_mod5 (heq 0 0) (heq 0 1) (heq 1 0) (heq 1 1)

/-- `rrATilde r s` is strictly `Γ₀(N)`-invariant of weight 10 whenever `r, s ∣ N`, `5 ∣ r + s`,
and `5 ∤ r`. -/
theorem rrATilde_slash_gamma0 {N r s : ℕ} [NeZero N] [NeZero r] [NeZero s]
    (hr : r ∣ N) (hs : s ∣ N) (h5 : 5 ∣ r + s) (hn5 : ¬ 5 ∣ r)
    (γ : CongruenceSubgroup.Gamma0 N) :
    rrATilde r s ∣[(10 : ℤ)] γ.1 = rrATilde r s := by
  let γr := gamma0ConjMat' γ hr
  let γs := gamma0ConjMat' γ hs
  have hcongr : ∀ i j : Fin 2, (5 : ℤ) ∣ γs i j - conjJ γr i j := by
    have hrs5 : (5 : ℤ) ∣ (s : ℤ) + (r : ℤ) := by
      exact_mod_cast (by simpa [add_comm] using h5 : 5 ∣ s + r)
    have hrn5 : ¬ (5 : ℤ) ∣ (r : ℤ) := by exact_mod_cast hn5
    have hq5 : (5 : ℤ) ∣ ((N / s : ℕ) : ℤ) + ((N / r : ℕ) : ℤ) := by
      have h1 : (s : ℤ) * ((N / s : ℕ) : ℤ) = (r : ℤ) * ((N / r : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hs).trans (Nat.mul_div_cancel' hr).symm
      have h2 : (5 : ℤ) ∣ (r : ℤ) * ((N / s : ℕ) : ℤ) - (r : ℤ) * (-((N / r : ℕ) : ℤ)) := by
        have hrew : (r : ℤ) * ((N / s : ℕ) : ℤ) - (r : ℤ) * (-((N / r : ℕ) : ℤ)) =
            ((s : ℤ) + (r : ℤ)) * ((N / s : ℕ) : ℤ) := by linear_combination -h1
        rw [hrew]; exact dvd_mul_of_dvd_left hrs5 _
      simpa [sub_neg_eq_add] using zmod5_cancel hrn5 h2
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [γr, γs, gamma0ConjMat', conjJ, Fin.mk_zero, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, dvd_zero, sub_neg_eq_add]
    · have : (s : ℤ) * γ.1 0 1 + (r : ℤ) * γ.1 0 1 = ((s : ℤ) + (r : ℤ)) * γ.1 0 1 := by ring
      rw [this]; exact dvd_mul_of_dvd_left hrs5 _
    · have : ((N / s : ℕ) : ℤ) * (γ.1 1 0 / ↑N) + ((N / r : ℕ) : ℤ) * (γ.1 1 0 / ↑N) =
          (((N / s : ℕ) : ℤ) + ((N / r : ℕ) : ℤ)) * (γ.1 1 0 / ↑N) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hq5 _
  have hrho : (rho5 γr)ᵀ * rho5 γs = 1 := by
    rw [rho5_congr_of_dvd5 hcongr, rho5_transpose_mul_conjJ]
  ext τ
  rw [SL_slash_apply]
  have hA : rrA r s (γ.1 • τ) =
      etaSqChar γr ^ (-5 : ℤ) * etaSqChar γs ^ (-5 : ℤ) * rrA r s τ := by
    have hvr := rrVec_slash_SL2Z γr (scaleH r τ)
    have hvs := rrVec_slash_SL2Z γs (scaleH s τ)
    rw [← scaleH_smul_gamma0 γ hr τ] at hvr
    rw [← scaleH_smul_gamma0 γ hs τ] at hvs
    have hdot : ∀ u v : Fin 2 → ℂ, u 0 * v 0 + u 1 * v 1 = dotProduct u v := fun u v ↦ by
      simp [dotProduct, Fin.sum_univ_two]
    change rrVec (scaleH r (γ.1 • τ)) 0 * rrVec (scaleH s (γ.1 • τ)) 0 +
        rrVec (scaleH r (γ.1 • τ)) 1 * rrVec (scaleH s (γ.1 • τ)) 1 = _
    rw [hdot, hvr, hvs, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hrho, Matrix.one_mulVec]
    simp only [rrA, rrVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hηr := etaSq_scale_slash_gamma0' γ hr τ
  have hηs := etaSq_scale_slash_gamma0' γ hs τ
  have hden_ne : denom (mapGL ℝ γ.1) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  have hcr : etaSqChar γr ^ (-5 : ℤ) * etaSqChar γr ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero γr)]; simp
  have hcs : etaSqChar γs ^ (-5 : ℤ) * etaSqChar γs ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero γs)]; simp
  have hdn : denom (mapGL ℝ γ.1) τ ^ 5 * denom (mapGL ℝ γ.1) τ ^ 5 *
      denom (mapGL ℝ γ.1) τ ^ (-10 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hden_ne, ← zpow_add₀ hden_ne]; simp
  change rrA r s (γ.1 • τ) * etaSq (scaleH r (γ.1 • τ)) ^ 5 * etaSq (scaleH s (γ.1 • τ)) ^ 5 *
      denom (mapGL ℝ γ.1) τ ^ (-10 : ℤ) = rrATilde r s τ
  rw [hA, hηr, hηs, mul_pow, mul_pow, mul_pow, mul_pow]
  calc (etaSqChar γr ^ (-5 : ℤ) * etaSqChar γs ^ (-5 : ℤ) * rrA r s τ) *
        (etaSqChar γr ^ 5 * denom (mapGL ℝ γ.1) τ ^ 5 * etaSq (scaleH r τ) ^ 5) *
        (etaSqChar γs ^ 5 * denom (mapGL ℝ γ.1) τ ^ 5 * etaSq (scaleH s τ) ^ 5) *
        denom (mapGL ℝ γ.1) τ ^ (-10 : ℤ)
      = (etaSqChar γr ^ (-5 : ℤ) * etaSqChar γr ^ 5) *
        (etaSqChar γs ^ (-5 : ℤ) * etaSqChar γs ^ 5) *
        (denom (mapGL ℝ γ.1) τ ^ 5 * denom (mapGL ℝ γ.1) τ ^ 5 * denom (mapGL ℝ γ.1) τ ^ (-10 : ℤ)) *
        rrATilde r s τ := by simp only [rrATilde]; ring
    _ = rrATilde r s τ := by rw [hcr, hcs, hdn]; ring

/-- `rrBTilde r s` is strictly `Γ₀(N)`-invariant of weight 10 whenever `r, s ∣ N`, `s ≤ r`,
`5 ∣ r - s`, and `5 ∤ r`. -/
theorem rrBTilde_slash_gamma0 {N r s : ℕ} [NeZero N] [NeZero r] [NeZero s]
    (hr : r ∣ N) (hs : s ∣ N) (hle : s ≤ r) (h5 : 5 ∣ r - s) (hn5 : ¬ 5 ∣ r)
    (γ : CongruenceSubgroup.Gamma0 N) :
    rrBTilde r s ∣[(10 : ℤ)] γ.1 = rrBTilde r s := by
  let γr := gamma0ConjMat' γ hr
  let γs := gamma0ConjMat' γ hs
  have hcongr : ∀ i j : Fin 2, (5 : ℤ) ∣ γs i j - γr i j := by
    have hrs5 : (5 : ℤ) ∣ (s : ℤ) - (r : ℤ) := by
      have h1 : (5 : ℤ) ∣ (r : ℤ) - (s : ℤ) := by
        have hcast : ((r - s : ℕ) : ℤ) = (r : ℤ) - (s : ℤ) := Int.ofNat_sub hle
        rw [← hcast]; exact_mod_cast h5
      simpa using h1.neg_right
    have hrn5 : ¬ (5 : ℤ) ∣ (r : ℤ) := by exact_mod_cast hn5
    have hq5 : (5 : ℤ) ∣ ((N / s : ℕ) : ℤ) - ((N / r : ℕ) : ℤ) := by
      have h1 : (s : ℤ) * ((N / s : ℕ) : ℤ) = (r : ℤ) * ((N / r : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hs).trans (Nat.mul_div_cancel' hr).symm
      have h2 : (5 : ℤ) ∣ (r : ℤ) * ((N / s : ℕ) : ℤ) - (r : ℤ) * ((N / r : ℕ) : ℤ) := by
        have hrew : (r : ℤ) * ((N / s : ℕ) : ℤ) - (r : ℤ) * ((N / r : ℕ) : ℤ) =
            -((s : ℤ) - (r : ℤ)) * ((N / s : ℕ) : ℤ) := by linear_combination h1
        rw [hrew]; exact dvd_mul_of_dvd_left hrs5.neg_right _
      exact zmod5_cancel hrn5 h2
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [γr, γs, gamma0ConjMat', Fin.mk_zero, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, dvd_zero]
    · have : (s : ℤ) * γ.1 0 1 - (r : ℤ) * γ.1 0 1 = ((s : ℤ) - (r : ℤ)) * γ.1 0 1 := by ring
      rw [this]; exact dvd_mul_of_dvd_left hrs5 _
    · have : ((N / s : ℕ) : ℤ) * (γ.1 1 0 / ↑N) - ((N / r : ℕ) : ℤ) * (γ.1 1 0 / ↑N) =
          (((N / s : ℕ) : ℤ) - ((N / r : ℕ) : ℤ)) * (γ.1 1 0 / ↑N) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hq5 _
  have hrho : rho5 γs = rho5 γr := rho5_congr_of_dvd5 hcongr
  have hdet : rho5 γr 0 0 * rho5 γr 1 1 - rho5 γr 0 1 * rho5 γr 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using rho5_det γr
  ext τ
  rw [SL_slash_apply]
  have hB : rrB r s (γ.1 • τ) =
      etaSqChar γr ^ (-5 : ℤ) * etaSqChar γs ^ (-5 : ℤ) * rrB r s τ := by
    have hvr := rrVec_slash_SL2Z γr (scaleH r τ)
    have hvs := rrVec_slash_SL2Z γs (scaleH s τ)
    rw [← scaleH_smul_gamma0 γ hr τ] at hvr
    rw [← scaleH_smul_gamma0 γ hs τ, hrho] at hvs
    have hgr : rrG (scaleH r (γ.1 • τ)) = etaSqChar γr ^ (-5 : ℤ) *
        (rho5 γr 0 0 * rrG (scaleH r τ) + rho5 γr 0 1 * rrH (scaleH r τ)) := by
      simpa [rrVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hvr 0
    have hhr : rrH (scaleH r (γ.1 • τ)) = etaSqChar γr ^ (-5 : ℤ) *
        (rho5 γr 1 0 * rrG (scaleH r τ) + rho5 γr 1 1 * rrH (scaleH r τ)) := by
      simpa [rrVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hvr 1
    have hgs : rrG (scaleH s (γ.1 • τ)) = etaSqChar γs ^ (-5 : ℤ) *
        (rho5 γr 0 0 * rrG (scaleH s τ) + rho5 γr 0 1 * rrH (scaleH s τ)) := by
      simpa [rrVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hvs 0
    have hhs : rrH (scaleH s (γ.1 • τ)) = etaSqChar γs ^ (-5 : ℤ) *
        (rho5 γr 1 0 * rrG (scaleH s τ) + rho5 γr 1 1 * rrH (scaleH s τ)) := by
      simpa [rrVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hvs 1
    simp only [rrB, hgr, hhr, hgs, hhs]
    linear_combination (etaSqChar γr ^ (-5 : ℤ) * etaSqChar γs ^ (-5 : ℤ) *
      (rrG (scaleH r τ) * rrH (scaleH s τ) - rrH (scaleH r τ) * rrG (scaleH s τ))) * hdet
  have hηr := etaSq_scale_slash_gamma0' γ hr τ
  have hηs := etaSq_scale_slash_gamma0' γ hs τ
  have hden_ne : denom (mapGL ℝ γ.1) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  have hcr : etaSqChar γr ^ (-5 : ℤ) * etaSqChar γr ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero γr)]; simp
  have hcs : etaSqChar γs ^ (-5 : ℤ) * etaSqChar γs ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero γs)]; simp
  have hdn : denom (mapGL ℝ γ.1) τ ^ 5 * denom (mapGL ℝ γ.1) τ ^ 5 *
      denom (mapGL ℝ γ.1) τ ^ (-10 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hden_ne, ← zpow_add₀ hden_ne]; simp
  change rrB r s (γ.1 • τ) * etaSq (scaleH r (γ.1 • τ)) ^ 5 * etaSq (scaleH s (γ.1 • τ)) ^ 5 *
      denom (mapGL ℝ γ.1) τ ^ (-10 : ℤ) = rrBTilde r s τ
  rw [hB, hηr, hηs, mul_pow, mul_pow, mul_pow, mul_pow]
  calc (etaSqChar γr ^ (-5 : ℤ) * etaSqChar γs ^ (-5 : ℤ) * rrB r s τ) *
        (etaSqChar γr ^ 5 * denom (mapGL ℝ γ.1) τ ^ 5 * etaSq (scaleH r τ) ^ 5) *
        (etaSqChar γs ^ 5 * denom (mapGL ℝ γ.1) τ ^ 5 * etaSq (scaleH s τ) ^ 5) *
        denom (mapGL ℝ γ.1) τ ^ (-10 : ℤ)
      = (etaSqChar γr ^ (-5 : ℤ) * etaSqChar γr ^ 5) *
        (etaSqChar γs ^ (-5 : ℤ) * etaSqChar γs ^ 5) *
        (denom (mapGL ℝ γ.1) τ ^ 5 * denom (mapGL ℝ γ.1) τ ^ 5 * denom (mapGL ℝ γ.1) τ ^ (-10 : ℤ)) *
        rrBTilde r s τ := by simp only [rrBTilde]; ring
    _ = rrBTilde r s τ := by rw [hcr, hcs, hdn]; ring

/-- `rrA07Tilde` is strictly `Γ₀(36)`-invariant of weight 10! -/
theorem rrA07Tilde_slash_gamma0 (γ : CongruenceSubgroup.Gamma0 36) :
    rrA07Tilde ∣[(10 : ℤ)] γ.1 = rrA07Tilde := by
  let γh := gamma0HalfConjMat γ
  let γ9 := gamma0ConjMat' γ (by decide : 9 ∣ 36)
  let T3 : SL(2, ℤ) := ModularGroup.T * ModularGroup.T * ModularGroup.T
  let T2 : SL(2, ℤ) := ModularGroup.T * ModularGroup.T
  have hT3_mat : T3.1 = !![(1 : ℤ), 3; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hT2_mat : T2.1 = !![(1 : ℤ), 2; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hcongr_h : ∀ i j : Fin 2, (5 : ℤ) ∣ γh i j - (T3 * γ.1 * T2) i j := by
    let a : ℤ := γ.1 0 0
    let b : ℤ := γ.1 0 1
    let c : ℤ := γ.1 1 0
    let d : ℤ := γ.1 1 1
    have hc36 : (36 : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
    have hdet : a * d - b * c = 1 := by
      have h := γ.1.2; rw [Matrix.det_fin_two] at h; exact h
    have hc4 : (4 : ℤ) ∣ c := (by decide : (4 : ℤ) ∣ 36).trans hc36
    have hc2 : (2 : ℤ) ∣ c := (by decide : (2 : ℤ) ∣ 4).trans hc4
    have hda2 : (2 : ℤ) ∣ d - a := two_dvd_sub_of_det_one hdet hc2
    have h2c : 2 * (c / 2) = c := Int.mul_ediv_cancel' hc2
    have h4c : 4 * (c / 4) = c := Int.mul_ediv_cancel' hc4
    have h2da : 2 * ((d - a) / 2) = d - a := Int.mul_ediv_cancel' hda2
    intro i j
    fin_cases i <;> fin_cases j
    · change (5 : ℤ) ∣ (a + c / 2) - (T3.1 * γ.1.1 * T2.1) 0 0
      rw [hT3_mat, hT2_mat]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (5 : ℤ) ∣ 2 * ((a + c / 2) - (1 * a + 3 * c)) := by
        have : 2 * ((a + c / 2) - (1 * a + 3 * c)) = -5 * c := by linear_combination h2c
        rw [this]; exact ⟨-c, by ring⟩
      have h2 := zmod5_cancel (a := 2) (by decide) (by rwa [← mul_sub])
      simpa [a, c] using h2
    · change (5 : ℤ) ∣ (b + (d - a) / 2 - c / 4) - (T3.1 * γ.1.1 * T2.1) 0 1
      rw [hT3_mat, hT2_mat]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (5 : ℤ) ∣ 4 * ((b + (d - a) / 2 - c / 4) -
          ((1 * a + 3 * c) * 2 + (1 * b + 3 * d) * 1)) := by
        have : 4 * ((b + (d - a) / 2 - c / 4) - ((1 * a + 3 * c) * 2 + (1 * b + 3 * d) * 1)) =
            5 * (-2 * a - 5 * c - 2 * d) := by linear_combination 2 * h2da - h4c
        rw [this]; exact dvd_mul_right 5 _
      have h2 := zmod5_cancel (a := 4) (by decide) (by rwa [← mul_sub])
      simpa [a, b, c, d] using h2
    · change (5 : ℤ) ∣ c - (T3.1 * γ.1.1 * T2.1) 1 0
      rw [hT3_mat, hT2_mat]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, c]
    · change (5 : ℤ) ∣ (d - c / 2) - (T3.1 * γ.1.1 * T2.1) 1 1
      rw [hT3_mat, hT2_mat]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (5 : ℤ) ∣ 2 * ((d - c / 2) - (c * 2 + d * 1)) := by
        have : 2 * ((d - c / 2) - (c * 2 + d * 1)) = -5 * c := by linear_combination -h2c
        rw [this]; exact ⟨-c, by ring⟩
      have h2 := zmod5_cancel (a := 2) (by decide) (by rwa [← mul_sub])
      simpa [c, d] using h2
  have hcongr_9 : ∀ i j : Fin 2, (5 : ℤ) ∣ γ9 i j - conjJ γ.1 i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [γ9, gamma0ConjMat', conjJ, Fin.mk_zero, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, dvd_zero, sub_neg_eq_add, Nat.cast_ofNat]
    · exact ⟨2 * γ.1 0 1, by ring⟩
    · have : (4 : ℤ) * (γ.1 1 0 / 36) + γ.1 1 0 = 5 * (8 * (γ.1 1 0 / 36)) := by
        have hc36 : (36 : ℤ) ∣ γ.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
        have h36 : 36 * (γ.1 1 0 / 36) = γ.1 1 0 := Int.mul_ediv_cancel' hc36
        linear_combination -h36
      simp [this]
  have hT_mat : rho5 ModularGroup.T = !![Z5.zeta5C ^ 2, 0; 0, Z5.zeta5C ^ 3] := by
    obtain ⟨h00, h01, h10, h11⟩ := rho5_T_entries
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hz5 : Z5.zeta5C ^ 5 = 1 := Z5.zeta5C_pow_five
  have hrhoT3 : rho5 T3 = !![Z5.zeta5C, 0; 0, Z5.zeta5C ^ 4] := by
    simp only [T3, rho5_mul, hT_mat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination Z5.zeta5C * hz5
    · linear_combination Z5.zeta5C ^ 4 * hz5
  have hrhoT2 : rho5 T2 = !![Z5.zeta5C ^ 4, 0; 0, Z5.zeta5C] := by
    simp only [T2, rho5_mul, hT_mat]
    ext i j; fin_cases i <;> fin_cases j <;>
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
    calc ((!![Z5.zeta5C ^ 4, 0; 0, Z5.zeta5C] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *
            ((rho5 γ.1)ᵀ * (!![Z5.zeta5C, 0; 0, Z5.zeta5C ^ 4] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ)) *
            D * rho5 (conjJ γ.1)
        = (!![Z5.zeta5C ^ 4, 0; 0, Z5.zeta5C] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *
          ((rho5 γ.1)ᵀ * ((!![Z5.zeta5C, 0; 0, Z5.zeta5C ^ 4] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * D) *
            rho5 (conjJ γ.1)) := by simp only [Matrix.mul_assoc]
      _ = (!![Z5.zeta5C ^ 4, 0; 0, Z5.zeta5C] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *
          (Z5.zeta5C • ((rho5 γ.1)ᵀ * rho5 (conjJ γ.1))) := by
            rw [hT3D, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = D := by rw [rho5_transpose_mul_conjJ, hT2z]
  ext τ
  rw [SL_slash_apply]
  obtain ⟨hsh_smul, hsh_den⟩ := shiftHalfH_smul_gamma0 γ τ
  have hA07 : rrA07 (γ.1 • τ) =
      etaSqChar γh ^ (-5 : ℤ) * etaSqChar γ9 ^ (-5 : ℤ) * rrA07 τ := by
    have hvh := rrVec_slash_SL2Z γh (shiftHalfH τ)
    have hv9 := rrVec_slash_SL2Z γ9 (scaleH 9 τ)
    rw [← hsh_smul] at hvh
    rw [← scaleH_smul_gamma0 γ (by decide : 9 ∣ 36) τ] at hv9
    have hform : ∀ u v : Fin 2 → ℂ, u 0 * v 0 + Z5.zeta5C ^ 2 * u 1 * v 1 =
        dotProduct u (D.mulVec v) := fun u v ↦ by
      simp [D, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    change Complex.exp (↑Real.pi * Complex.I / 60) *
        (rrVec (shiftHalfH (γ.1 • τ)) 0 * rrVec (scaleH 9 (γ.1 • τ)) 0 +
          Z5.zeta5C ^ 2 * rrVec (shiftHalfH (γ.1 • τ)) 1 * rrVec (scaleH 9 (γ.1 • τ)) 1) = _
    rw [hform, hvh, hv9, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hD_inv]
    rw [← hform]
    simp only [rrA07, rrVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hηh : etaSq (shiftHalfH (γ.1 • τ)) =
      etaSqChar γh * denom (mapGL ℝ γ.1) τ * etaSq (shiftHalfH τ) := by
    have h := congrFun (etaSq_slash_SL2Z γh) (shiftHalfH τ)
    rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, ← hsh_smul] at h
    change etaSq (shiftHalfH (γ.1 • τ)) *
        denom (mapGL ℝ γh) (shiftHalfH τ) ^ (-1 : ℤ) =
      etaSqChar γh * etaSq (shiftHalfH τ) at h
    rw [hsh_den, _root_.zpow_neg_one] at h
    have hden_ne : denom (mapGL ℝ γ.1) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
    have hmul := congrArg (· * denom (mapGL ℝ γ.1) τ) h
    rw [mul_assoc, inv_mul_cancel₀ hden_ne, mul_one] at hmul
    linear_combination hmul
  have hη9 := etaSq_scale_slash_gamma0' γ (by decide : 9 ∣ 36) τ
  have hden_ne : denom (mapGL ℝ γ.1) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  have hch : etaSqChar γh ^ (-5 : ℤ) * etaSqChar γh ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero γh)]; simp
  have hc9 : etaSqChar γ9 ^ (-5 : ℤ) * etaSqChar γ9 ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero γ9)]; simp
  have hdn : denom (mapGL ℝ γ.1) τ ^ 5 * denom (mapGL ℝ γ.1) τ ^ 5 *
      denom (mapGL ℝ γ.1) τ ^ (-10 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hden_ne, ← zpow_add₀ hden_ne]; simp
  change rrA07 (γ.1 • τ) * etaSq (shiftHalfH (γ.1 • τ)) ^ 5 * etaSq (scaleH 9 (γ.1 • τ)) ^ 5 *
      denom (mapGL ℝ γ.1) τ ^ (-10 : ℤ) = rrA07Tilde τ
  rw [hA07, hηh, hη9, mul_pow, mul_pow, mul_pow, mul_pow]
  calc (etaSqChar γh ^ (-5 : ℤ) * etaSqChar γ9 ^ (-5 : ℤ) * rrA07 τ) *
        (etaSqChar γh ^ 5 * denom (mapGL ℝ γ.1) τ ^ 5 * etaSq (shiftHalfH τ) ^ 5) *
        (etaSqChar γ9 ^ 5 * denom (mapGL ℝ γ.1) τ ^ 5 * etaSq (scaleH 9 τ) ^ 5) *
        denom (mapGL ℝ γ.1) τ ^ (-10 : ℤ)
      = (etaSqChar γh ^ (-5 : ℤ) * etaSqChar γh ^ 5) *
        (etaSqChar γ9 ^ (-5 : ℤ) * etaSqChar γ9 ^ 5) *
        (denom (mapGL ℝ γ.1) τ ^ 5 * denom (mapGL ℝ γ.1) τ ^ 5 * denom (mapGL ℝ γ.1) τ ^ (-10 : ℤ)) *
        rrA07Tilde τ := by simp only [rrA07Tilde]; ring
    _ = rrA07Tilde τ := by rw [hch, hc9, hdn]; ring

end RRAandB

/-! ### Section 3: Slash Helpers and 5th-Power Cusp Boundedness -/

section FifthPowerCusp

private lemma isBoundedAtImInfty_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, IsBoundedAtImInfty (F i)) :
    IsBoundedAtImInfty (fun τ : ℍ ↦ ∑ i ∈ s, F i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun τ : ℍ ↦ ∑ i ∈ (∅ : Finset ι), F i τ) = Function.const ℍ (0 : ℂ) := by
      ext τ; simp
    rw [h0]
    exact Filter.const_boundedAtFilter atImInfty (0 : ℂ)
  | insert x s hx ih =>
    have h1 : (fun τ : ℍ ↦ ∑ i ∈ insert x s, F i τ) = fun τ ↦ F x τ + ∑ i ∈ s, F i τ := by
      ext τ; rw [Finset.sum_insert hx]
    rw [h1]
    exact (hF x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma finset_sum_slash_SL2 {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ) (k : ℤ)
    (γ : SL(2, ℤ)) :
    ((fun τ : ℍ ↦ ∑ i ∈ s, F i τ) ∣[k] γ) = fun τ : ℍ ↦ ∑ i ∈ s, (F i ∣[k] γ) τ := by
  ext τ
  simp only [SL_slash_apply, Finset.sum_mul]

lemma mul_slash_SL2 (k₁ k₂ : ℤ) (f g : ℍ → ℂ) (γ : SL(2, ℤ)) :
    ((fun τ ↦ f τ * g τ) ∣[(k₁ + k₂ : ℤ)] γ) = fun τ ↦ (f ∣[k₁] γ) τ * (g ∣[k₂] γ) τ := by
  ext τ
  simp only [SL_slash_apply]
  rw [neg_add, zpow_add₀ (UpperHalfPlane.denom_ne_zero _ τ)]
  ring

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
    ext τ
    simp only [SL_slash_apply]
    have h5 : ∀ z : ℂ, (z ^ (-k)) ^ (5 : ℕ) = z ^ (-(5 * k)) := fun z ↦ by
      rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
    rw [mul_pow, h5]
  rw [hpow] at h
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 1, hC.mono fun τ hτ ↦ ?_⟩
  simp only [Pi.one_apply, norm_one, mul_one, norm_pow] at hτ ⊢
  by_cases h1 : ‖(f ∣[k] γ) τ‖ ≤ 1
  · exact h1.trans (le_max_right C 1)
  · have hle : ‖(f ∣[k] γ) τ‖ ≤ ‖(f ∣[k] γ) τ‖ ^ 5 :=
      le_self_pow₀ (le_of_not_ge h1) (by decide)
    exact (hle.trans hτ).trans (le_max_left C 1)

theorem rrA5_slash_bdd (r s : ℕ) [NeZero r] [NeZero s] (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty
      ((fun τ : ℍ ↦ rrA r s τ ^ 5 * etaSq (scaleH r τ) * etaSq (scaleH s τ)) ∣[(2 : ℤ)] γ) := by
  have hexp : (fun τ : ℍ ↦ rrA r s τ ^ 5 * etaSq (scaleH r τ) * etaSq (scaleH s τ)) =
      fun τ : ℍ ↦ ∑ a ∈ Finset.range 6, (((Nat.choose 5 a : ℕ) : ℂ) *
        ((rrG (scaleH r τ) ^ a * rrH (scaleH r τ) ^ (5 - a) * etaSq (scaleH r τ)) *
         (rrG (scaleH s τ) ^ a * rrH (scaleH s τ) ^ (5 - a) * etaSq (scaleH s τ)))) := by
    ext τ
    simp only [rrA, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_pow, mul_pow]; ring
  rw [hexp, finset_sum_slash_SL2]
  refine isBoundedAtImInfty_finset_sum _ _ fun a ha ↦ ?_
  have ha5 : a ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [const_mul_slash_SL2, show (2 : ℤ) = 1 + 1 by norm_num, mul_slash_SL2]
  exact (Filter.const_boundedAtFilter atImInfty _).mul
    ((rrMono5_scale_slash_bdd r ha5 γ).mul (rrMono5_scale_slash_bdd s ha5 γ))

theorem rrB5_slash_bdd (r s : ℕ) [NeZero r] [NeZero s] (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty
      ((fun τ : ℍ ↦ rrB r s τ ^ 5 * etaSq (scaleH r τ) * etaSq (scaleH s τ)) ∣[(2 : ℤ)] γ) := by
  have hexp : (fun τ : ℍ ↦ rrB r s τ ^ 5 * etaSq (scaleH r τ) * etaSq (scaleH s τ)) =
      fun τ : ℍ ↦ ∑ a ∈ Finset.range 6, (((-1 : ℂ) ^ (5 - a) * ((Nat.choose 5 a : ℕ) : ℂ)) *
        ((rrG (scaleH r τ) ^ a * rrH (scaleH r τ) ^ (5 - a) * etaSq (scaleH r τ)) *
         (rrG (scaleH s τ) ^ (5 - a) * rrH (scaleH s τ) ^ (5 - (5 - a)) * etaSq (scaleH s τ)))) := by
    ext τ
    have hsub : rrB r s τ = rrG (scaleH r τ) * rrH (scaleH s τ) +
        (-1 : ℂ) * (rrH (scaleH r τ) * rrG (scaleH s τ)) := by simp [rrB]; ring
    rw [hsub, add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha5 : a ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [show 5 - (5 - a) = a by omega, mul_pow, mul_pow, mul_pow]; ring
  rw [hexp, finset_sum_slash_SL2]
  refine isBoundedAtImInfty_finset_sum _ _ fun a ha ↦ ?_
  have ha5 : a ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [const_mul_slash_SL2, show (2 : ℤ) = 1 + 1 by norm_num, mul_slash_SL2]
  exact (Filter.const_boundedAtFilter atImInfty _).mul
    ((rrMono5_scale_slash_bdd r ha5 γ).mul (rrMono5_scale_slash_bdd s (by omega) γ))

theorem rrA07_5_slash_bdd (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty
      ((fun τ : ℍ ↦ rrA07 τ ^ 5 * etaSq (shiftHalfH τ) * etaSq (scaleH 9 τ)) ∣[(2 : ℤ)] γ) := by
  let c0 : ℂ := Complex.exp (↑Real.pi * Complex.I / 60)
  have hexp : (fun τ : ℍ ↦ rrA07 τ ^ 5 * etaSq (shiftHalfH τ) * etaSq (scaleH 9 τ)) =
      fun τ : ℍ ↦ ∑ a ∈ Finset.range 6, ((c0 ^ 5 * (Z5.zeta5C ^ 2) ^ (5 - a) * ((Nat.choose 5 a : ℕ) : ℂ)) *
        ((rrG (shiftHalfH τ) ^ a * rrH (shiftHalfH τ) ^ (5 - a) * etaSq (shiftHalfH τ)) *
         (rrG (scaleH 9 τ) ^ a * rrH (scaleH 9 τ) ^ (5 - a) * etaSq (scaleH 9 τ)))) := by
    ext τ
    have hdef : rrA07 τ = c0 * (rrG (shiftHalfH τ) * rrG (scaleH 9 τ) +
        (Z5.zeta5C ^ 2) * (rrH (shiftHalfH τ) * rrH (scaleH 9 τ))) := by simp [rrA07, c0]; ring
    rw [hdef, mul_pow, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_pow, mul_pow, mul_pow]; ring
  rw [hexp, finset_sum_slash_SL2]
  refine isBoundedAtImInfty_finset_sum _ _ fun a ha ↦ ?_
  have ha5 : a ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [const_mul_slash_SL2, show (2 : ℤ) = 1 + 1 by norm_num, mul_slash_SL2]
  exact (Filter.const_boundedAtFilter atImInfty _).mul
    ((rrMono5_half_slash_bdd ha5 γ).mul (rrMono5_scale_slash_bdd 9 ha5 γ))

end FifthPowerCusp

end LostNotebook.FortyIdentities.SturmP237
