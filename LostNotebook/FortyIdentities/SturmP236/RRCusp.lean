/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP236.RRVector

/-!
# Rogers–Ramanujan `U`/`V` Forms on `Γ₀(N)` and Exact Cusp Growth Bounds

Constructs the `Γ₀(N)`-equivariant Rogers–Ramanujan bilinear combinations
* `rrU a b τ = rrG (a τ) * rrG (b τ) + rrH (a τ) * rrH (b τ)` (for `a + b ≡ 0 (mod 5)`),
* `rrV a b τ = rrG (a τ) * rrH (b τ) - rrH (a τ) * rrG (b τ)` (for `a - b ≡ 0 (mod 5)`),
proves their exact transformation laws on `Γ₀(N)` with explicit 12th-root multiplier character
`(etaSqChar γ_a)^(-5) * (etaSqChar γ_b)^(-5)`, and proves the sharp Ligozat-type cusp holomorphy
theorem for `(rrU a b)^p * etaQuotient N (2 * m)` and `(rrV a b)^p * etaQuotient N (2 * m)` at all
cusps of `SL(2, ℤ)`.
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm
open UpperHalfPlane hiding I
open LostNotebook.Core.ModularSturm
open scoped CongruenceSubgroup MatrixGroups Manifold Pointwise Real Topology

namespace LostNotebook.FortyIdentities.SturmP236

/-! ### Section 1: Conjugation Homomorphism `γ ↦ γ_δ` on `Γ₀(N)` -/

/-- Given `γ ∈ Γ₀(N)` and `δ ∣ N`, the conjugated matrix
`γ_δ = [[a, δ b], [(N/δ) * (c/N), d]] ∈ SL(2, ℤ)`. -/
def gamma0Conj {N : ℕ} (γ : CongruenceSubgroup.Gamma0 N) {δ : ℕ} (hδ : δ ∣ N) : SL(2, ℤ) :=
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

/-- `gamma0Conj` as a group homomorphism `Γ₀(N) →* SL(2, ℤ)`. -/
def gamma0ConjHom {N : ℕ} {δ : ℕ} (hδ : δ ∣ N) :
    CongruenceSubgroup.Gamma0 N →* SL(2, ℤ) where
  toFun γ := gamma0Conj γ hδ
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gamma0Conj]
  map_mul' γ₁ γ₂ := by
    by_cases hN0 : N = 0
    · subst hN0
      have hc1 : γ₁.1 1 0 = 0 := zero_dvd_iff.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ₁.2)
      have hc2 : γ₂.1 1 0 = 0 := zero_dvd_iff.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ₂.2)
      ext i j
      change (gamma0Conj (γ₁ * γ₂) hδ).1 i j = ((gamma0Conj γ₁ hδ).1 * (gamma0Conj γ₂ hδ).1) i j
      fin_cases i <;> fin_cases j <;>
        simp [gamma0Conj, Matrix.mul_apply, Fin.sum_univ_two, hc1, hc2]
      ring
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
      have hN_ne : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      have hc1 : (N : ℤ) ∣ γ₁.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ₁.2
      have hc2 : (N : ℤ) ∣ γ₂.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ₂.2
      have h1 : (δ : ℤ) * ((N : ℤ) / (δ : ℤ)) = (N : ℤ) := by
        rw [← Int.natCast_ediv]; exact_mod_cast Nat.mul_div_cancel' hδ
      have hmul1 : (N : ℤ) * (γ₁.1 1 0 / N) = γ₁.1 1 0 := Int.mul_ediv_cancel' hc1
      have hmul2 : (N : ℤ) * (γ₂.1 1 0 / N) = γ₂.1 1 0 := Int.mul_ediv_cancel' hc2
      have hprod_c : (γ₁.1 1 0 * γ₂.1 0 0 + γ₁.1 1 1 * γ₂.1 1 0) / (N : ℤ) =
          (γ₁.1 1 0 / N) * γ₂.1 0 0 + γ₁.1 1 1 * (γ₂.1 1 0 / N) := by
        apply Int.ediv_eq_of_eq_mul_right hN_ne
        linear_combination -γ₂.1 0 0 * hmul1 - γ₁.1 1 1 * hmul2
      ext i j
      change (gamma0Conj (γ₁ * γ₂) hδ).1 i j = ((gamma0Conj γ₁ hδ).1 * (gamma0Conj γ₂ hδ).1) i j
      fin_cases i <;> fin_cases j <;>
        simp [gamma0Conj, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -γ₁.1 0 1 * hmul2 - γ₁.1 0 1 * (γ₂.1 1 0 / N) * h1
      · ring
      · rw [hprod_c]; ring
      · linear_combination -γ₂.1 0 1 * hmul1 - (γ₁.1 1 0 / N) * γ₂.1 0 1 * h1

theorem gamma0Conj_T {N : ℕ} {δ : ℕ} (hδ : δ ∣ N) :
    gamma0Conj ⟨ModularGroup.T, T_mem_gamma0 N⟩ hδ = ModularGroup.T ^ δ := by
  have hTpow : ∀ n : ℕ, (ModularGroup.T ^ n : SL(2, ℤ)) = ⟨!![1, (n : ℤ); 0, 1], by simp⟩ := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      change ((!![1, (n : ℤ); 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) *
        (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)) i j = _
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  rw [hTpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma0Conj, ModularGroup.T]

theorem gamma0Conj_smul_scalePoint {N : ℕ} (γ : CongruenceSubgroup.Gamma0 N)
    {δ : ℕ} (hδ : δ ∣ N) (hδpos : 0 < δ) (τ : ℍ) :
    gamma0Conj γ hδ • scalePoint hδpos τ = scalePoint hδpos (γ.1 • τ) := by
  have hcN : (N : ℤ) ∣ γ.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
  have hc_eq : (δ : ℂ) * ((((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N) : ℤ) : ℂ) = (γ.1 1 0 : ℂ) := by
    have h1 : (δ : ℤ) * ((N / δ : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hδ
    have h2 : (N : ℤ) * (γ.1 1 0 / N) = γ.1 1 0 := Int.mul_ediv_cancel' hcN
    have h3 : (δ : ℤ) * (((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N)) = γ.1 1 0 := by
      rw [← mul_assoc, h1, h2]
    exact_mod_cast h3
  have hden_eq : denom (mapGL ℝ (gamma0Conj γ hδ)) (scalePoint hδpos τ) = denom (mapGL ℝ γ.1) τ := by
    change (((((N / δ : ℕ) : ℤ) * (γ.1 1 0 / N) : ℤ) : ℝ) : ℂ) * ((δ : ℂ) * (τ : ℂ)) +
        ((γ.1 1 1 : ℝ) : ℂ) =
      ((γ.1 1 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 1 1 : ℝ) : ℂ)
    simp only [Complex.ofReal_intCast]
    linear_combination (τ : ℂ) * hc_eq
  ext
  change ((mapGL ℝ (gamma0Conj γ hδ) • scalePoint hδpos τ : ℍ) : ℂ) =
    (δ : ℂ) * ((mapGL ℝ γ.1 • τ : ℍ) : ℂ)
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp), UpperHalfPlane.coe_smul_of_det_pos (by simp),
    hden_eq]
  have hnum : UpperHalfPlane.num (mapGL ℝ (gamma0Conj γ hδ)) (scalePoint hδpos τ) =
      (δ : ℂ) * UpperHalfPlane.num (mapGL ℝ γ.1) τ := by
    change ((γ.1 0 0 : ℝ) : ℂ) * ((δ : ℂ) * (τ : ℂ)) + ((((δ : ℤ) * γ.1 0 1 : ℤ) : ℝ) : ℂ) =
      (δ : ℂ) * (((γ.1 0 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 0 1 : ℝ) : ℂ))
    push_cast; ring
  rw [hnum, mul_div_assoc]

/-! ### Section 2: Analytic Rogers–Ramanujan Combinations `rrU` and `rrV` on `Γ₀(N)` -/

/-- `rrU a b τ = rrG (a τ) * rrG (b τ) + rrH (a τ) * rrH (b τ)`. -/
noncomputable def rrU (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (τ : ℍ) : ℂ :=
  rrG (scalePoint ha τ) * rrG (scalePoint hb τ) +
    rrH (scalePoint ha τ) * rrH (scalePoint hb τ)

/-- `rrV a b τ = rrG (a τ) * rrH (b τ) - rrH (a τ) * rrG (b τ)`. -/
noncomputable def rrV (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (τ : ℍ) : ℂ :=
  rrG (scalePoint ha τ) * rrH (scalePoint hb τ) -
    rrH (scalePoint ha τ) * rrG (scalePoint hb τ)

lemma mdiff_comp_scalePoint {f : ℍ → ℂ} (hf : MDiff f) {d : ℕ} (hd : 0 < d) :
    MDiff (fun τ : ℍ ↦ f (scalePoint hd τ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcomp : DifferentiableOn ℂ (fun z : ℂ ↦ (f ∘ ofComplex) ((d : ℂ) * z)) upperHalfPlaneSet :=
    hf.comp (by fun_prop) fun z hz ↦ by
      simp [upperHalfPlaneSet] at hz ⊢; exact mul_pos hd_pos hz
  refine hcomp.congr fun z hz ↦ ?_
  have hz' : 0 < z.im := hz
  have hdz : 0 < ((d : ℂ) * z).im := by simp [hd_pos, hz']
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz', ofComplex_apply_of_im_pos hdz]
  rfl

theorem rrU_mdifferentiable {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : MDiff (rrU a b ha hb) :=
  ((mdiff_comp_scalePoint rrG_mdifferentiable ha).mul
    (mdiff_comp_scalePoint rrG_mdifferentiable hb)).add
  ((mdiff_comp_scalePoint rrH_mdifferentiable ha).mul
    (mdiff_comp_scalePoint rrH_mdifferentiable hb))

theorem rrV_mdifferentiable {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : MDiff (rrV a b ha hb) :=
  ((mdiff_comp_scalePoint rrG_mdifferentiable ha).mul
    (mdiff_comp_scalePoint rrH_mdifferentiable hb)).sub
  ((mdiff_comp_scalePoint rrH_mdifferentiable ha).mul
    (mdiff_comp_scalePoint rrG_mdifferentiable hb))

/-- Exact `Γ₀(N)` weight-0 transformation law for `rrV a b` when `a ≡ b (mod 5)` and
`N/a ≡ N/b (mod 5)`: `rrV a b (γ • τ) = (etaSqChar γ_a)^(-5) * (etaSqChar γ_b)^(-5) * rrV a b τ`. -/
theorem rrV_slash_gamma0 {N a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (haN : a ∣ N) (hbN : b ∣ N)
    (hab1 : (a : ZMod 5) = (b : ZMod 5))
    (hab2 : ((N / a : ℕ) : ZMod 5) = ((N / b : ℕ) : ZMod 5))
    (γ : CongruenceSubgroup.Gamma0 N) :
    rrV a b ha hb ∣[(0 : ℤ)] γ.1 =
      (etaSqChar (gamma0Conj γ haN) ^ (-5 : ℤ) * etaSqChar (gamma0Conj γ hbN) ^ (-5 : ℤ)) •
        rrV a b ha hb := by
  ext τ
  rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, Pi.smul_apply, smul_eq_mul]
  let γa := gamma0Conj γ haN
  let γb := gamma0Conj γ hbN
  have hrep : rrRep5 γa = rrRep5 γb := by
    apply rrRep5_eq_of_zmod5_eq
    · rfl
    · simp only [γa, γb, gamma0Conj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_mul, Int.cast_natCast, hab1]
    · simp only [γa, γb, gamma0Conj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_mul, Int.cast_natCast, hab2]
    · rfl
  obtain ⟨haG, haH⟩ := rrGH_slash_SL2Z γa (scalePoint ha τ)
  obtain ⟨hbG, hbH⟩ := rrGH_slash_SL2Z γb (scalePoint hb τ)
  rw [gamma0Conj_smul_scalePoint] at haG haH hbG hbH
  rw [← hrep] at hbG hbH
  have hdet : rrRep5 γa 0 0 * rrRep5 γa 1 1 - rrRep5 γa 0 1 * rrRep5 γa 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using rrRep5_det γa
  have hprod : etaSqChar γa ^ 5 * etaSqChar γb ^ 5 * rrV a b ha hb (γ.1 • τ) = rrV a b ha hb τ := by
    dsimp only [rrV]
    calc etaSqChar γa ^ 5 * etaSqChar γb ^ 5 *
          (rrG (scalePoint ha (γ.1 • τ)) * rrH (scalePoint hb (γ.1 • τ)) -
            rrH (scalePoint ha (γ.1 • τ)) * rrG (scalePoint hb (γ.1 • τ)))
        = (etaSqChar γa ^ 5 * rrG (scalePoint ha (γ.1 • τ))) *
            (etaSqChar γb ^ 5 * rrH (scalePoint hb (γ.1 • τ))) -
          (etaSqChar γa ^ 5 * rrH (scalePoint ha (γ.1 • τ))) *
            (etaSqChar γb ^ 5 * rrG (scalePoint hb (γ.1 • τ))) := by ring
      _ = (rrRep5 γa 0 0 * rrG (scalePoint ha τ) + rrRep5 γa 0 1 * rrH (scalePoint ha τ)) *
            (rrRep5 γa 1 0 * rrG (scalePoint hb τ) + rrRep5 γa 1 1 * rrH (scalePoint hb τ)) -
          (rrRep5 γa 1 0 * rrG (scalePoint ha τ) + rrRep5 γa 1 1 * rrH (scalePoint ha τ)) *
            (rrRep5 γa 0 0 * rrG (scalePoint hb τ) + rrRep5 γa 0 1 * rrH (scalePoint hb τ)) := by
          rw [haG, haH, hbG, hbH]
      _ = (rrRep5 γa 0 0 * rrRep5 γa 1 1 - rrRep5 γa 0 1 * rrRep5 γa 1 0) *
            (rrG (scalePoint ha τ) * rrH (scalePoint hb τ) -
              rrH (scalePoint ha τ) * rrG (scalePoint hb τ)) := by ring
      _ = rrG (scalePoint ha τ) * rrH (scalePoint hb τ) -
            rrH (scalePoint ha τ) * rrG (scalePoint hb τ) := by rw [hdet, one_mul]
  have hca : etaSqChar γa ^ (-5 : ℤ) * etaSqChar γa ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero γa)]; simp
  have hcb : etaSqChar γb ^ (-5 : ℤ) * etaSqChar γb ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero γb)]; simp
  calc rrV a b ha hb (γ.1 • τ)
      = (etaSqChar γa ^ (-5 : ℤ) * etaSqChar γa ^ 5) *
          (etaSqChar γb ^ (-5 : ℤ) * etaSqChar γb ^ 5) * rrV a b ha hb (γ.1 • τ) := by
        rw [hca, hcb]; ring
    _ = (etaSqChar γa ^ (-5 : ℤ) * etaSqChar γb ^ (-5 : ℤ)) *
          (etaSqChar γa ^ 5 * etaSqChar γb ^ 5 * rrV a b ha hb (γ.1 • τ)) := by ring
    _ = (etaSqChar γa ^ (-5 : ℤ) * etaSqChar γb ^ (-5 : ℤ)) * rrV a b ha hb τ := by rw [hprod]

/-- Exact `Γ₀(N)` weight-0 transformation law for `rrU a b` when `b ≡ -a (mod 5)` and
`N/b ≡ -(N/a) (mod 5)`: `rrU a b (γ • τ) = (etaSqChar γ_a)^(-5) * (etaSqChar γ_b)^(-5) * rrU a b τ`. -/
theorem rrU_slash_gamma0 {N a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (haN : a ∣ N) (hbN : b ∣ N)
    (hab1 : (b : ZMod 5) = -(a : ZMod 5))
    (hab2 : ((N / b : ℕ) : ZMod 5) = -((N / a : ℕ) : ZMod 5))
    (γ : CongruenceSubgroup.Gamma0 N) :
    rrU a b ha hb ∣[(0 : ℤ)] γ.1 =
      (etaSqChar (gamma0Conj γ haN) ^ (-5 : ℤ) * etaSqChar (gamma0Conj γ hbN) ^ (-5 : ℤ)) •
        rrU a b ha hb := by
  ext τ
  rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, Pi.smul_apply, smul_eq_mul]
  let γa := gamma0Conj γ haN
  let γb := gamma0Conj γ hbN
  have hrep : rrRep5 γb = (rrRep5 γa).map (starRingEnd ℂ) := by
    apply rrRep5_eq_conj_of_zmod5_neg
    · rfl
    · simp only [γa, γb, gamma0Conj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_mul, Int.cast_natCast, hab1, neg_mul]
    · simp only [γa, γb, gamma0Conj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_mul, Int.cast_natCast, hab2, neg_mul]
    · rfl
  obtain ⟨haG, haH⟩ := rrGH_slash_SL2Z γa (scalePoint ha τ)
  obtain ⟨hbG, hbH⟩ := rrGH_slash_SL2Z γb (scalePoint hb τ)
  rw [gamma0Conj_smul_scalePoint] at haG haH hbG hbH
  rw [hrep] at hbG hbH
  have hU := rrRep5_unitary γa
  have h00 : rrRep5 γa 0 0 * ((rrRep5 γa).map (starRingEnd ℂ)) 0 0 +
      rrRep5 γa 1 0 * ((rrRep5 γa).map (starRingEnd ℂ)) 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU 0) 0
  have h01 : rrRep5 γa 0 0 * ((rrRep5 γa).map (starRingEnd ℂ)) 0 1 +
      rrRep5 γa 1 0 * ((rrRep5 γa).map (starRingEnd ℂ)) 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU 0) 1
  have h10 : rrRep5 γa 0 1 * ((rrRep5 γa).map (starRingEnd ℂ)) 0 0 +
      rrRep5 γa 1 1 * ((rrRep5 γa).map (starRingEnd ℂ)) 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU 1) 0
  have h11 : rrRep5 γa 0 1 * ((rrRep5 γa).map (starRingEnd ℂ)) 0 1 +
      rrRep5 γa 1 1 * ((rrRep5 γa).map (starRingEnd ℂ)) 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU 1) 1
  have hprod : etaSqChar γa ^ 5 * etaSqChar γb ^ 5 * rrU a b ha hb (γ.1 • τ) = rrU a b ha hb τ := by
    dsimp only [rrU]
    calc etaSqChar γa ^ 5 * etaSqChar γb ^ 5 *
          (rrG (scalePoint ha (γ.1 • τ)) * rrG (scalePoint hb (γ.1 • τ)) +
            rrH (scalePoint ha (γ.1 • τ)) * rrH (scalePoint hb (γ.1 • τ)))
        = (etaSqChar γa ^ 5 * rrG (scalePoint ha (γ.1 • τ))) *
            (etaSqChar γb ^ 5 * rrG (scalePoint hb (γ.1 • τ))) +
          (etaSqChar γa ^ 5 * rrH (scalePoint ha (γ.1 • τ))) *
            (etaSqChar γb ^ 5 * rrH (scalePoint hb (γ.1 • τ))) := by ring
      _ = (rrRep5 γa 0 0 * rrG (scalePoint ha τ) + rrRep5 γa 0 1 * rrH (scalePoint ha τ)) *
            (((rrRep5 γa).map (starRingEnd ℂ)) 0 0 * rrG (scalePoint hb τ) +
              ((rrRep5 γa).map (starRingEnd ℂ)) 0 1 * rrH (scalePoint hb τ)) +
          (rrRep5 γa 1 0 * rrG (scalePoint ha τ) + rrRep5 γa 1 1 * rrH (scalePoint ha τ)) *
            (((rrRep5 γa).map (starRingEnd ℂ)) 1 0 * rrG (scalePoint hb τ) +
              ((rrRep5 γa).map (starRingEnd ℂ)) 1 1 * rrH (scalePoint hb τ)) := by
          rw [haG, haH, hbG, hbH]
      _ = (rrRep5 γa 0 0 * ((rrRep5 γa).map (starRingEnd ℂ)) 0 0 +
            rrRep5 γa 1 0 * ((rrRep5 γa).map (starRingEnd ℂ)) 1 0) *
            (rrG (scalePoint ha τ) * rrG (scalePoint hb τ)) +
          (rrRep5 γa 0 0 * ((rrRep5 γa).map (starRingEnd ℂ)) 0 1 +
            rrRep5 γa 1 0 * ((rrRep5 γa).map (starRingEnd ℂ)) 1 1) *
            (rrG (scalePoint ha τ) * rrH (scalePoint hb τ)) +
          (rrRep5 γa 0 1 * ((rrRep5 γa).map (starRingEnd ℂ)) 0 0 +
            rrRep5 γa 1 1 * ((rrRep5 γa).map (starRingEnd ℂ)) 1 0) *
            (rrH (scalePoint ha τ) * rrG (scalePoint hb τ)) +
          (rrRep5 γa 0 1 * ((rrRep5 γa).map (starRingEnd ℂ)) 0 1 +
            rrRep5 γa 1 1 * ((rrRep5 γa).map (starRingEnd ℂ)) 1 1) *
            (rrH (scalePoint ha τ) * rrH (scalePoint hb τ)) := by ring
      _ = rrG (scalePoint ha τ) * rrG (scalePoint hb τ) +
            rrH (scalePoint ha τ) * rrH (scalePoint hb τ) := by
          rw [h00, h01, h10, h11]; ring
  have hca : etaSqChar γa ^ (-5 : ℤ) * etaSqChar γa ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero γa)]; simp
  have hcb : etaSqChar γb ^ (-5 : ℤ) * etaSqChar γb ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero γb)]; simp
  calc rrU a b ha hb (γ.1 • τ)
      = (etaSqChar γa ^ (-5 : ℤ) * etaSqChar γa ^ 5) *
          (etaSqChar γb ^ (-5 : ℤ) * etaSqChar γb ^ 5) * rrU a b ha hb (γ.1 • τ) := by
        rw [hca, hcb]; ring
    _ = (etaSqChar γa ^ (-5 : ℤ) * etaSqChar γb ^ (-5 : ℤ)) *
          (etaSqChar γa ^ 5 * etaSqChar γb ^ 5 * rrU a b ha hb (γ.1 • τ)) := by ring
    _ = (etaSqChar γa ^ (-5 : ℤ) * etaSqChar γb ^ (-5 : ℤ)) * rrU a b ha hb τ := by rw [hprod]

/-! ### Section 3: Exact Cusp Asymptotics for `rrG`, `rrH`, `rrU`, `rrV`, and Even `η`-Quotients -/

private lemma norm_rrTheta_le (c : ℤ) (hc : c = 1 ∨ c = 3) :
    ∀ᶠ τ : ℍ in atImInfty, ‖rrTheta c τ‖ ≤ 3 * Real.exp (-(Real.pi * τ.im / 20)) := by
  have hev : ∀ᶠ τ : ℍ in atImInfty, (1 : ℝ) ≤ τ.im :=
    Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop (1 : ℝ))
  filter_upwards [hev] with τ hτ
  have hsum_j : Summable (fun n : ℤ ↦
      Complex.exp ((c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) *
        jacobiTheta₂_term n ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ))) := by
    have him5 : 0 < (5 * (τ : ℂ)).im := by
      have : (5 * (τ : ℂ)).im = 5 * τ.im := by simp [UpperHalfPlane.coe_im]
      rw [this]; linarith [τ.im_pos]
    exact ((summable_jacobiTheta₂_term_iff _ _).mpr him5).mul_left _
  have hterm_norm : ∀ n : ℤ,
      ‖Complex.exp ((c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) *
        jacobiTheta₂_term n ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ))‖ =
      Real.exp (-(Real.pi * τ.im * ((10 * n + c : ℤ) : ℝ) ^ 2 / 20)) := by
    intro n
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    have harg : (c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20 +
        (2 * ↑Real.pi * Complex.I * (n : ℂ) * ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) +
          ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (5 * (τ : ℂ))) =
        (n : ℂ) * ↑Real.pi * Complex.I +
          ↑Real.pi * Complex.I * (τ : ℂ) * ((10 * n + c : ℤ) : ℂ) ^ 2 / 20 := by
      push_cast; ring
    rw [harg, Complex.exp_add, norm_mul,
      show (n : ℂ) * ↑Real.pi * Complex.I = ↑((n : ℝ) * Real.pi) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp]
    congr 1
    rw [show ↑Real.pi * Complex.I * (τ : ℂ) * ((10 * n + c : ℤ) : ℂ) ^ 2 / 20 =
        ((Real.pi * ((10 * n + c : ℤ) : ℝ) ^ 2 / 20 : ℝ) : ℂ) * (Complex.I * (τ : ℂ)) by
          push_cast; ring,
      Complex.re_ofReal_mul]
    have hIt : (Complex.I * (τ : ℂ)).re = -τ.im := by simp [Complex.I_re, Complex.I_im]
    rw [hIt]; ring
  have hbound_n : ∀ n : ℤ,
      Real.exp (-(Real.pi * τ.im * ((10 * n + c : ℤ) : ℝ) ^ 2 / 20)) ≤
      Real.exp (-(Real.pi * τ.im / 20)) * (Real.exp (-Real.pi)) ^ n.natAbs := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : (1 : ℝ) + 20 * (n.natAbs : ℝ) ≤ ((10 * n + c : ℤ) : ℝ) ^ 2 := by
      have hint : (1 : ℤ) + 20 * |n| ≤ (10 * n + c) ^ 2 := by
        rcases hc with rfl | rfl <;>
        · by_cases hn : 0 ≤ n
          · rw [abs_of_nonneg hn]
            rcases eq_or_lt_of_le hn with rfl | hpos <;> nlinarith
          · rw [abs_of_neg (not_le.mp hn)]; nlinarith
      have hcast : ((1 + 20 * |n| : ℤ) : ℝ) ≤ (((10 * n + c) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
      simpa [Int.cast_abs] using hcast
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : Real.pi * τ.im * (1 + 20 * (n.natAbs : ℝ)) / 20 ≤
        Real.pi * τ.im * ((10 * n + c : ℤ) : ℝ) ^ 2 / 20 := by
      have hpos : 0 ≤ Real.pi * τ.im / 20 := by positivity
      nlinarith
    have h2 : (n.natAbs : ℝ) * Real.pi ≤ (n.natAbs : ℝ) * (Real.pi * τ.im) := by
      have hn0 : (0 : ℝ) ≤ (n.natAbs : ℝ) := Nat.cast_nonneg _
      have hpt : Real.pi ≤ Real.pi * τ.im := by nlinarith
      exact mul_le_mul_of_nonneg_left hpt hn0
    linarith
  have hr_le : Real.exp (-Real.pi) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h1 : Real.pi + 1 ≤ Real.exp Real.pi := by linarith [Real.add_one_le_exp Real.pi]
    have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    linarith
  have hr_nonneg : 0 ≤ Real.exp (-Real.pi) := (Real.exp_pos _).le
  have hr_lt1 : Real.exp (-Real.pi) < 1 := by linarith
  have hsum_nat : HasSum (fun m : ℕ ↦ (Real.exp (-Real.pi)) ^ m) (1 - Real.exp (-Real.pi))⁻¹ :=
    hasSum_geometric_of_lt_one hr_nonneg hr_lt1
  have hsum_int : Summable (fun n : ℤ ↦ (Real.exp (-Real.pi)) ^ n.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨by simpa using hsum_nat.summable, ?_⟩
    simpa [Int.natAbs_neg] using hsum_nat.summable
  have htsum_int_le : (∑' n : ℤ, (Real.exp (-Real.pi)) ^ n.natAbs) ≤ 3 := by
    have hsplit : (∑' n : ℤ, (Real.exp (-Real.pi)) ^ n.natAbs) =
        (∑' m : ℕ, (Real.exp (-Real.pi)) ^ m) + (∑' m : ℕ, (Real.exp (-Real.pi)) ^ (m + 1)) := by
      have habs : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n ↦ by omega
      have h1 := tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ (Real.exp (-Real.pi)) ^ n.natAbs)
        (by simpa using hsum_nat.summable)
        (((summable_nat_add_iff 1).mpr hsum_nat.summable).congr fun n ↦
          congrArg (fun k ↦ (Real.exp (-Real.pi)) ^ k) (habs n).symm)
      rw [h1]
      exact congrArg₂ (· + ·) (tsum_congr fun m ↦ by simp)
        (tsum_congr fun m ↦ congrArg (fun k ↦ (Real.exp (-Real.pi)) ^ k) (habs m))
    have h2 : (∑' m : ℕ, (Real.exp (-Real.pi)) ^ (m + 1)) =
        Real.exp (-Real.pi) * (1 - Real.exp (-Real.pi))⁻¹ := by
      simp_rw [pow_succ']
      rw [tsum_mul_left, hsum_nat.tsum_eq]
    rw [hsplit, hsum_nat.tsum_eq, h2]
    have hpos : 0 < 1 - Real.exp (-Real.pi) := by linarith
    rw [show (1 - Real.exp (-Real.pi))⁻¹ + Real.exp (-Real.pi) * (1 - Real.exp (-Real.pi))⁻¹ =
        (1 + Real.exp (-Real.pi)) / (1 - Real.exp (-Real.pi)) by ring, div_le_iff₀ hpos]
    linarith
  rw [rrTheta, jacobiTheta₂, ← tsum_mul_left]
  calc ‖∑' n : ℤ, Complex.exp ((c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) *
          jacobiTheta₂_term n ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ))‖
      ≤ ∑' n : ℤ, ‖Complex.exp ((c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) *
          jacobiTheta₂_term n ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ))‖ :=
        norm_tsum_le_tsum_norm hsum_j.norm
    _ ≤ ∑' n : ℤ, Real.exp (-(Real.pi * τ.im / 20)) * (Real.exp (-Real.pi)) ^ n.natAbs := by
        refine Summable.tsum_le_tsum (fun n ↦ by rw [hterm_norm]; exact hbound_n n)
          hsum_j.norm (hsum_int.mul_left _)
    _ = Real.exp (-(Real.pi * τ.im / 20)) * ∑' n : ℤ, (Real.exp (-Real.pi)) ^ n.natAbs :=
        tsum_mul_left
    _ ≤ 3 * Real.exp (-(Real.pi * τ.im / 20)) := by
        have hexp : 0 < Real.exp (-(Real.pi * τ.im / 20)) := Real.exp_pos _
        nlinarith

private lemma tendsto_eta_tprod_atImInfty :
    Tendsto (fun τ : ℍ ↦ ∏' n : ℕ, (1 - ModularForm.eta_q n (τ : ℂ))) atImInfty (𝓝 1) := by
  have hcont : ContinuousOn (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (Metric.ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have h1 : Tendsto (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    simpa [tprod_one] using (hcont.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto
  have h2 := h1.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  refine h2.congr fun τ ↦ ?_
  exact tprod_congr fun n ↦ by simp [ModularForm.eta_q]

private lemma norm_qParam24 (τ : ℍ) :
    ‖Function.Periodic.qParam 24 (τ : ℂ)‖ = Real.exp (-(Real.pi * τ.im / 12)) := by
  rw [Function.Periodic.qParam, Complex.norm_exp]
  congr 1
  rw [show 2 * ↑Real.pi * Complex.I * (τ : ℂ) / ((24 : ℝ) : ℂ) =
      ↑(Real.pi / 12) * (Complex.I * (τ : ℂ)) by push_cast; ring, Complex.re_ofReal_mul]
  have hIt : (Complex.I * (τ : ℂ)).re = -τ.im := by simp [Complex.I_re, Complex.I_im]
  rw [hIt]; ring

private lemma isTheta_eta_atImInfty :
    (fun τ : ℍ ↦ ModularForm.eta (τ : ℂ)) =Θ[atImInfty]
      fun τ : ℍ ↦ Real.exp (-(Real.pi * τ.im / 12)) := by
  have h1 : ∀ᶠ τ : ℍ in atImInfty,
      (1 / 2 : ℝ) ≤ ‖∏' n : ℕ, (1 - ModularForm.eta_q n (τ : ℂ))‖ ∧
      ‖∏' n : ℕ, (1 - ModularForm.eta_q n (τ : ℂ))‖ ≤ 3 / 2 := by
    have ht := tendsto_eta_tprod_atImInfty.norm
    rw [norm_one] at ht
    exact ht.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨3 / 2, ?_⟩
    filter_upwards [h1] with τ hτ
    rw [ModularForm.eta, norm_mul, norm_qParam24, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : 0 < Real.exp (-(Real.pi * τ.im / 12)) := Real.exp_pos _
    nlinarith [hτ.2]
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [h1] with τ hτ
    rw [ModularForm.eta, norm_mul, norm_qParam24, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : 0 < Real.exp (-(Real.pi * τ.im / 12)) := Real.exp_pos _
    nlinarith [hτ.1]

theorem isBigO_rrG_atImInfty :
    rrG =O[atImInfty] fun τ : ℍ ↦ Real.exp (Real.pi * τ.im / 30) := by
  have hnum : rrTheta 1 =O[atImInfty] fun τ : ℍ ↦ Real.exp (-(Real.pi * τ.im / 20)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨3, ?_⟩
    filter_upwards [norm_rrTheta_le 1 (Or.inl rfl)] with τ hτ
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hτ
  have hdiv := hnum.mul isTheta_eta_atImInfty.inv.1
  refine hdiv.congr' (.of_forall fun τ ↦ by simp [rrG, div_eq_mul_inv]) (.of_forall fun τ ↦ ?_)
  dsimp only
  rw [← Real.exp_neg, ← Real.exp_add]
  congr 1; ring

theorem isBigO_rrH_atImInfty :
    rrH =O[atImInfty] fun τ : ℍ ↦ Real.exp (Real.pi * τ.im / 30) := by
  have hnum : rrTheta 3 =O[atImInfty] fun τ : ℍ ↦ Real.exp (-(Real.pi * τ.im / 20)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨3, ?_⟩
    filter_upwards [norm_rrTheta_le 3 (Or.inr rfl)] with τ hτ
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hτ
  have hdiv := hnum.mul isTheta_eta_atImInfty.inv.1
  refine hdiv.congr' (.of_forall fun τ ↦ by simp [rrH, div_eq_mul_inv]) (.of_forall fun τ ↦ ?_)
  dsimp only
  rw [← Real.exp_neg, ← Real.exp_add]
  congr 1; ring

private lemma im_upperTriangular_smul (U : GL (Fin 2) ℝ)
    (h10 : U 1 0 = 0) (h00 : 0 < U 0 0) (h11 : 0 < U 1 1) (τ : ℍ) :
    (U • τ).im = (U 0 0 / U 1 1) * τ.im := by
  have hdet : 0 < (U.det : ℝ) := by
    change 0 < U.1.det
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero]
    exact mul_pos h00 h11
  rw [UpperHalfPlane.im_smul_eq_div_normSq, UpperHalfPlane.denom, h10]
  simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.normSq_ofReal]
  have hdet_eq : (U.det : ℝ) = U 0 0 * U 1 1 := by
    change U.1.det = U 0 0 * U 1 1
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero]
  rw [hdet_eq, abs_of_pos (mul_pos h00 h11)]
  field_simp [h11.ne']

private lemma tendsto_upperTriangular_atImInfty (U : GL (Fin 2) ℝ)
    (h10 : U 1 0 = 0) (h00 : 0 < U 0 0) (h11 : 0 < U 1 1) :
    Tendsto (fun τ : ℍ ↦ U • τ) atImInfty atImInfty := by
  rw [atImInfty, Filter.tendsto_comap_iff]
  have hratio : 0 < U 0 0 / U 1 1 := div_pos h00 h11
  have hmul : Tendsto (fun x : ℝ ↦ (U 0 0 / U 1 1) * x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hratio tendsto_id
  have hcomp := hmul.comp (Filter.tendsto_comap (f := UpperHalfPlane.im))
  refine hcomp.congr fun τ ↦ ?_
  exact (im_upperTriangular_smul U h10 h00 h11 τ).symm

private lemma scale_gamma_decomp_smul {δ : ℕ} [NeZero δ] (hδpos : 0 < δ) (γ : SL(2, ℤ))
    {σ : SL(2, ℤ)} {U : GL (Fin 2) ℝ}
    (hdecomp : scaleMatGL δ * mapGL ℝ γ = mapGL ℝ σ * U) (τ : ℍ) :
    scalePoint hδpos (γ • τ) = σ • (U • τ) := by
  have h1 : scalePoint hδpos (γ • τ) = scaleMatGL δ • (mapGL ℝ γ • τ) := by
    ext; simp [scaleMatGL_smul]; exact Or.inl rfl
  rw [h1, ← mul_smul, hdecomp, mul_smul]; rfl

theorem isBigO_rrG_scale_slash {δ : ℕ} [NeZero δ] (hδpos : 0 < δ) (γ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ rrG (scalePoint hδpos (γ • τ))) =O[atImInfty]
      fun τ : ℍ ↦ Real.exp ((Real.pi / 30) * τ.im *
        ((Nat.gcd δ (γ 1 0).natAbs : ℝ) ^ 2 / (δ : ℝ))) := by
  obtain ⟨σ, U, hU10, hU00, hU11, hdecomp⟩ := exists_SL2_upperTriangular_decomp δ γ
  have hg_pos : (0 : ℝ) < (Nat.gcd δ (γ 1 0).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hδpos)
  have hδ'_pos : (0 : ℝ) < ((δ / Nat.gcd δ (γ 1 0).natAbs : ℕ) : ℝ) := by
    have hmul : Nat.gcd δ (γ 1 0).natAbs * (δ / Nat.gcd δ (γ 1 0).natAbs) = δ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hne : δ / Nat.gcd δ (γ 1 0).natAbs ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact hδpos.ne' hmul.symm
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have htU : Tendsto (fun τ : ℍ ↦ U • τ) atImInfty atImInfty :=
    tendsto_upperTriangular_atImInfty U hU10 (hU00 ▸ hg_pos) (hU11 ▸ hδ'_pos)
  have hG := isBigO_rrG_atImInfty.comp_tendsto htU
  have hH := isBigO_rrH_atImInfty.comp_tendsto htU
  have hcomb : (fun τ : ℍ ↦ etaSqChar σ ^ (-5 : ℤ) *
        (rrRep5 σ 0 0 * rrG (U • τ) + rrRep5 σ 0 1 * rrH (U • τ))) =O[atImInfty]
      fun τ : ℍ ↦ Real.exp (Real.pi * (U • τ).im / 30) :=
    ((hG.const_mul_left _).add (hH.const_mul_left _)).const_mul_left _
  have heq : ∀ τ : ℍ, rrG (scalePoint hδpos (γ • τ)) =
      etaSqChar σ ^ (-5 : ℤ) * (rrRep5 σ 0 0 * rrG (U • τ) + rrRep5 σ 0 1 * rrH (U • τ)) := by
    intro τ
    rw [scale_gamma_decomp_smul hδpos γ hdecomp τ]
    have hσ := (rrGH_slash_SL2Z σ (U • τ)).1
    have hc : etaSqChar σ ^ (-5 : ℤ) * etaSqChar σ ^ 5 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero σ)]; simp
    rw [← hσ, ← mul_assoc, hc, one_mul]
  have him_eq : ∀ τ : ℍ, Real.pi * (U • τ).im / 30 =
      (Real.pi / 30) * τ.im * ((Nat.gcd δ (γ 1 0).natAbs : ℝ) ^ 2 / (δ : ℝ)) := by
    intro τ
    rw [im_upperTriangular_smul U hU10 (hU00 ▸ hg_pos) (hU11 ▸ hδ'_pos), hU00, hU11]
    have hmul : (Nat.gcd δ (γ 1 0).natAbs : ℝ) * ((δ / Nat.gcd δ (γ 1 0).natAbs : ℕ) : ℝ) =
        (δ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left δ (γ 1 0).natAbs)
    have hδ_ne : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hδpos.ne'
    field_simp [hδ'_pos.ne', hδ_ne]
    nlinarith [hmul]
  exact hcomb.congr' (.of_forall fun τ ↦ (heq τ).symm)
    (.of_forall fun τ ↦ by dsimp only; rw [him_eq])

theorem isBigO_rrH_scale_slash {δ : ℕ} [NeZero δ] (hδpos : 0 < δ) (γ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ rrH (scalePoint hδpos (γ • τ))) =O[atImInfty]
      fun τ : ℍ ↦ Real.exp ((Real.pi / 30) * τ.im *
        ((Nat.gcd δ (γ 1 0).natAbs : ℝ) ^ 2 / (δ : ℝ))) := by
  obtain ⟨σ, U, hU10, hU00, hU11, hdecomp⟩ := exists_SL2_upperTriangular_decomp δ γ
  have hg_pos : (0 : ℝ) < (Nat.gcd δ (γ 1 0).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hδpos)
  have hδ'_pos : (0 : ℝ) < ((δ / Nat.gcd δ (γ 1 0).natAbs : ℕ) : ℝ) := by
    have hmul : Nat.gcd δ (γ 1 0).natAbs * (δ / Nat.gcd δ (γ 1 0).natAbs) = δ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hne : δ / Nat.gcd δ (γ 1 0).natAbs ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact hδpos.ne' hmul.symm
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have htU : Tendsto (fun τ : ℍ ↦ U • τ) atImInfty atImInfty :=
    tendsto_upperTriangular_atImInfty U hU10 (hU00 ▸ hg_pos) (hU11 ▸ hδ'_pos)
  have hG := isBigO_rrG_atImInfty.comp_tendsto htU
  have hH := isBigO_rrH_atImInfty.comp_tendsto htU
  have hcomb : (fun τ : ℍ ↦ etaSqChar σ ^ (-5 : ℤ) *
        (rrRep5 σ 1 0 * rrG (U • τ) + rrRep5 σ 1 1 * rrH (U • τ))) =O[atImInfty]
      fun τ : ℍ ↦ Real.exp (Real.pi * (U • τ).im / 30) :=
    ((hG.const_mul_left _).add (hH.const_mul_left _)).const_mul_left _
  have heq : ∀ τ : ℍ, rrH (scalePoint hδpos (γ • τ)) =
      etaSqChar σ ^ (-5 : ℤ) * (rrRep5 σ 1 0 * rrG (U • τ) + rrRep5 σ 1 1 * rrH (U • τ)) := by
    intro τ
    rw [scale_gamma_decomp_smul hδpos γ hdecomp τ]
    have hσ := (rrGH_slash_SL2Z σ (U • τ)).2
    have hc : etaSqChar σ ^ (-5 : ℤ) * etaSqChar σ ^ 5 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (etaSqChar_ne_zero σ)]; simp
    rw [← hσ, ← mul_assoc, hc, one_mul]
  have him_eq : ∀ τ : ℍ, Real.pi * (U • τ).im / 30 =
      (Real.pi / 30) * τ.im * ((Nat.gcd δ (γ 1 0).natAbs : ℝ) ^ 2 / (δ : ℝ)) := by
    intro τ
    rw [im_upperTriangular_smul U hU10 (hU00 ▸ hg_pos) (hU11 ▸ hδ'_pos), hU00, hU11]
    have hmul : (Nat.gcd δ (γ 1 0).natAbs : ℝ) * ((δ / Nat.gcd δ (γ 1 0).natAbs : ℕ) : ℝ) =
        (δ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left δ (γ 1 0).natAbs)
    have hδ_ne : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hδpos.ne'
    field_simp [hδ'_pos.ne', hδ_ne]
    nlinarith [hmul]
  exact hcomb.congr' (.of_forall fun τ ↦ (heq τ).symm)
    (.of_forall fun τ ↦ by dsimp only; rw [him_eq])

theorem isBigO_rrU_slash {a b : ℕ} [NeZero a] [NeZero b] (ha : 0 < a) (hb : 0 < b) (γ : SL(2, ℤ)) :
    (rrU a b ha hb ∣[(0 : ℤ)] γ) =O[atImInfty]
      fun τ : ℍ ↦ Real.exp ((Real.pi / 30) * τ.im *
        ((Nat.gcd a (γ 1 0).natAbs : ℝ) ^ 2 / (a : ℝ) +
          (Nat.gcd b (γ 1 0).natAbs : ℝ) ^ 2 / (b : ℝ))) := by
  have h1 := (isBigO_rrG_scale_slash ha γ).mul (isBigO_rrG_scale_slash hb γ)
  have h2 := (isBigO_rrH_scale_slash ha γ).mul (isBigO_rrH_scale_slash hb γ)
  refine (h1.add h2).congr' (.of_forall fun τ ↦ by simp [SL_slash_apply, rrU])
    (.of_forall fun τ ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)

theorem isBigO_rrV_slash {a b : ℕ} [NeZero a] [NeZero b] (ha : 0 < a) (hb : 0 < b) (γ : SL(2, ℤ)) :
    (rrV a b ha hb ∣[(0 : ℤ)] γ) =O[atImInfty]
      fun τ : ℍ ↦ Real.exp ((Real.pi / 30) * τ.im *
        ((Nat.gcd a (γ 1 0).natAbs : ℝ) ^ 2 / (a : ℝ) +
          (Nat.gcd b (γ 1 0).natAbs : ℝ) ^ 2 / (b : ℝ))) := by
  have h1 := (isBigO_rrG_scale_slash ha γ).mul (isBigO_rrH_scale_slash hb γ)
  have h2 := (isBigO_rrH_scale_slash ha γ).mul (isBigO_rrG_scale_slash hb γ)
  refine (h1.sub h2).congr' (.of_forall fun τ ↦ by simp [SL_slash_apply, rrV])
    (.of_forall fun τ ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)

/-- Exact asymptotic `=Θ[atImInfty]` rate of `(η(δ ·)^2 ∣[1] γ)` at `i∞`. -/
theorem isTheta_etaSq_scale_slash (δ : ℕ) [NeZero δ] (hδpos : 0 < δ) (γ : SL(2, ℤ)) :
    ((fun τ : ℍ ↦ etaSq (scalePoint hδpos τ)) ∣[(1 : ℤ)] γ) =Θ[atImInfty]
      fun τ : ℍ ↦ Real.exp (-(Real.pi / 6) * τ.im *
        ((Nat.gcd δ (γ 1 0).natAbs : ℝ) ^ 2 / (δ : ℝ))) := by
  obtain ⟨σ, U, hU10, hU00, hU11, hdecomp⟩ := exists_SL2_upperTriangular_decomp δ γ
  have hg_pos : (0 : ℝ) < (Nat.gcd δ (γ 1 0).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hδpos)
  have hδ'_pos : (0 : ℝ) < ((δ / Nat.gcd δ (γ 1 0).natAbs : ℕ) : ℝ) := by
    have hmul : Nat.gcd δ (γ 1 0).natAbs * (δ / Nat.gcd δ (γ 1 0).natAbs) = δ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hne : δ / Nat.gcd δ (γ 1 0).natAbs ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact hδpos.ne' hmul.symm
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hU11_pos : 0 < U 1 1 := hU11 ▸ hδ'_pos
  have hU00_pos : 0 < U 0 0 := hU00 ▸ hg_pos
  have hUdet : 0 < (U.det : ℝ) := by
    change 0 < U.1.det
    rw [Matrix.det_fin_two, hU10, mul_zero, sub_zero]
    exact mul_pos hU00_pos hU11_pos
  have hmat10 : (γ 1 0 : ℝ) = (σ 1 0 : ℝ) * U 0 0 := by
    have h := congrFun (congrFun (congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ))
      hdecomp) 1) 0
    simpa [scaleMatGL, Matrix.mul_apply, Fin.sum_univ_two, hU10] using h
  have hmat11 : (γ 1 1 : ℝ) = (σ 1 0 : ℝ) * U 0 1 + (σ 1 1 : ℝ) * U 1 1 := by
    have h := congrFun (congrFun (congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ))
      hdecomp) 1) 1
    simpa [scaleMatGL, Matrix.mul_apply, Fin.sum_univ_two] using h
  have hden_rel : ∀ τ : ℍ,
      denom (mapGL ℝ σ) ((U • τ : ℍ) : ℂ) * (U 1 1 : ℂ) = denom (mapGL ℝ γ) (τ : ℂ) := by
    intro τ
    have hUsmul : ((U • τ : ℍ) : ℂ) = ((U 0 0 : ℂ) * (τ : ℂ) + (U 0 1 : ℂ)) / (U 1 1 : ℂ) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos hUdet, UpperHalfPlane.num, UpperHalfPlane.denom, hU10]
      simp
    have hU11_ne : (U 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU11_pos.ne'
    change (((σ 1 0 : ℝ) : ℂ) * ((U • τ : ℍ) : ℂ) + ((σ 1 1 : ℝ) : ℂ)) * (U 1 1 : ℂ) =
      ((γ 1 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℝ) : ℂ)
    rw [hUsmul]
    have hm10C : ((γ 1 0 : ℝ) : ℂ) = ((σ 1 0 : ℝ) : ℂ) * (U 0 0 : ℂ) := by exact_mod_cast hmat10
    have hm11C : ((γ 1 1 : ℝ) : ℂ) = ((σ 1 0 : ℝ) : ℂ) * (U 0 1 : ℂ) + ((σ 1 1 : ℝ) : ℂ) * (U 1 1 : ℂ) := by
      exact_mod_cast hmat11
    rw [hm10C, hm11C]
    field_simp [hU11_ne]
    ring
  have hslash_eq : ∀ τ : ℍ,
      ((fun z : ℍ ↦ etaSq (scalePoint hδpos z)) ∣[(1 : ℤ)] γ) τ =
        (etaSqChar σ * (U 1 1 : ℂ)⁻¹) * etaSq (U • τ) := by
    intro τ
    rw [SL_slash_apply, scale_gamma_decomp_smul hδpos γ hdecomp τ, _root_.zpow_neg_one]
    have hσ := congrFun (etaSq_slash_SL2Z σ) (U • τ)
    rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg_one] at hσ
    have hdenσ : denom (mapGL ℝ σ) ((U • τ : ℍ) : ℂ) ≠ 0 := UpperHalfPlane.denom_ne_zero _ (U • τ)
    have hU11_ne : (U 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU11_pos.ne'
    have hσ' : etaSq (σ • (U • τ)) =
        etaSqChar σ * etaSq (U • τ) * denom (mapGL ℝ σ) ((U • τ : ℍ) : ℂ) := by
      have hm := congrArg (· * denom (mapGL ℝ σ) ((U • τ : ℍ) : ℂ)) hσ
      change etaSq (σ • (U • τ)) * (denom (mapGL ℝ σ) ((U • τ : ℍ) : ℂ))⁻¹ *
          denom (mapGL ℝ σ) ((U • τ : ℍ) : ℂ) = _ at hm
      rw [mul_assoc, inv_mul_cancel₀ hdenσ, mul_one] at hm
      exact hm
    change etaSq (σ • (U • τ)) * (denom (mapGL ℝ γ) (τ : ℂ))⁻¹ = _
    rw [hσ', ← hden_rel τ, mul_inv]
    field_simp [hdenσ, hU11_ne]
  have htU : Tendsto (fun τ : ℍ ↦ U • τ) atImInfty atImInfty :=
    tendsto_upperTriangular_atImInfty U hU10 hU00_pos hU11_pos
  have hη2 : (fun τ : ℍ ↦ etaSq (U • τ)) =Θ[atImInfty]
      fun τ : ℍ ↦ Real.exp (-(Real.pi / 6) * τ.im *
        ((Nat.gcd δ (γ 1 0).natAbs : ℝ) ^ 2 / (δ : ℝ))) := by
    have hsq := (isTheta_eta_atImInfty.comp_tendsto htU).pow 2
    refine ⟨hsq.1.congr' (.of_forall fun _ ↦ rfl) (.of_forall fun τ ↦ ?_),
      hsq.2.congr' (.of_forall fun τ ↦ ?_) (.of_forall fun _ ↦ rfl)⟩ <;>
    · dsimp only [Function.comp_apply]
      rw [← Real.exp_nat_mul, im_upperTriangular_smul U hU10 hU00_pos hU11_pos, hU00, hU11]
      have hmul : (Nat.gcd δ (γ 1 0).natAbs : ℝ) * ((δ / Nat.gcd δ (γ 1 0).natAbs : ℕ) : ℝ) =
          (δ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left δ (γ 1 0).natAbs)
      have hδ_ne : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hδpos.ne'
      congr 1; field_simp [hδ'_pos.ne', hδ_ne]; nlinarith [hmul]
  have hc_ne : etaSqChar σ * (U 1 1 : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero (etaSqChar_ne_zero σ) (inv_ne_zero (Complex.ofReal_ne_zero.mpr hU11_pos.ne'))
  have hconst := hη2.const_mul_left hc_ne
  exact ⟨hconst.1.congr' (.of_forall fun τ ↦ (hslash_eq τ).symm) .rfl,
    hconst.2.congr' .rfl (.of_forall fun τ ↦ (hslash_eq τ).symm)⟩

private lemma prod_zpow_eq_zpow_sum' {ι : Type*} (s : Finset ι) {a : ℂ} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ (f i) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

/-- Exact asymptotic `=Θ[atImInfty]` rate of `(etaQuotient N (2 * m) ∣[k] γ)` at `i∞`. -/
theorem isTheta_even_etaQuotient_slash {N : ℕ} [NeZero N] (m : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, m δ = k) (γ : SL(2, ℤ)) :
    (etaQuotient N (fun δ ↦ 2 * m δ) ∣[k] γ) =Θ[atImInfty]
      fun τ : ℍ ↦ Real.exp (-(Real.pi / 12) * τ.im *
        (etaCuspVal24N N (fun δ ↦ 2 * m δ) (Nat.gcd N (γ 1 0).natAbs) : ℝ) / (N : ℝ)) := by
  let c0 : ℕ := Nat.gcd N (γ 1 0).natAbs
  have hgcd_eq : ∀ δ ∈ N.divisors, Nat.gcd δ (γ 1 0).natAbs = Nat.gcd δ c0 := by
    intro δ hδ
    dsimp only [c0]
    rw [← Nat.gcd_assoc, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hδ)]
  have hprod_eq : ∀ τ : ℍ,
      (etaQuotient N (fun δ ↦ 2 * m δ) ∣[k] γ) τ =
        ∏ δ ∈ N.divisors.attach,
          (((fun z : ℍ ↦ etaSq (scalePoint (Nat.pos_of_mem_divisors δ.2) z)) ∣[(1 : ℤ)] γ) τ) ^
            (m δ.1) := by
    intro τ
    rw [SL_slash_apply, etaQuotient, ← Finset.prod_attach N.divisors]
    have hden_ne : denom (mapGL ℝ γ) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
    have hden_prod : ∏ δ ∈ N.divisors.attach, (denom (mapGL ℝ γ) τ ^ (-1 : ℤ)) ^ (m δ.1) =
        denom (mapGL ℝ γ) τ ^ (-k) := by
      simp_rw [← _root_.zpow_mul, prod_zpow_eq_zpow_sum' _ hden_ne]
      congr 1
      rw [Finset.sum_attach N.divisors (fun d ↦ -1 * m d), ← Finset.mul_sum, hk]; ring
    change (∏ δ ∈ N.divisors.attach, ModularForm.eta ((δ.1 : ℂ) * ((γ • τ : ℍ) : ℂ)) ^ (2 * m δ.1)) *
        denom (mapGL ℝ γ) τ ^ (-k) = _
    rw [← hden_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ _ ↦ ?_
    simp only [SL_slash_apply, etaSq, coe_scalePoint, mul_zpow]
    rw [_root_.zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    rfl
  have hfac : ∀ δ ∈ N.divisors.attach,
      (fun τ : ℍ ↦
        (((fun z : ℍ ↦ etaSq (scalePoint (Nat.pos_of_mem_divisors δ.2) z)) ∣[(1 : ℤ)] γ) τ) ^
          (m δ.1)) =Θ[atImInfty]
      fun τ : ℍ ↦ Real.exp (-(Real.pi / 6) * τ.im *
        ((m δ.1 : ℝ) * ((Nat.gcd δ.1 c0 : ℝ) ^ 2 / (δ.1 : ℝ)))) := by
    intro δ _
    have : NeZero δ.1 := ⟨(Nat.pos_of_mem_divisors δ.2).ne'⟩
    have h1 := isTheta_etaSq_scale_slash δ.1 (Nat.pos_of_mem_divisors δ.2) γ
    rw [hgcd_eq δ.1 δ.2] at h1
    refine (h1.zpow (m δ.1)).trans_eventuallyEq (.of_forall fun τ ↦ ?_)
    dsimp only
    rw [← Real.rpow_intCast, ← Real.exp_mul]
    congr 1; ring
  have hθ := Asymptotics.IsTheta.finsetProd hfac
  have hexp_eq : ∀ τ : ℍ,
      (∏ δ ∈ N.divisors.attach, Real.exp (-(Real.pi / 6) * τ.im *
        ((m δ.1 : ℝ) * ((Nat.gcd δ.1 c0 : ℝ) ^ 2 / (δ.1 : ℝ))))) =
      Real.exp (-(Real.pi / 12) * τ.im *
        (etaCuspVal24N N (fun δ ↦ 2 * m δ) c0 : ℝ) / (N : ℝ)) := by
    intro τ
    rw [← Real.exp_sum, ← Finset.mul_sum,
      Finset.sum_attach N.divisors (fun d ↦ (m d : ℝ) * ((Nat.gcd d c0 : ℝ) ^ 2 / (d : ℝ)))]
    congr 1
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hscale : (etaCuspVal24N N (fun δ ↦ 2 * m δ) c0 : ℝ) / (N : ℝ) =
        2 * ∑ δ ∈ N.divisors, (m δ : ℝ) * ((Nat.gcd δ c0 : ℝ) ^ 2 / (δ : ℝ)) := by
      rw [etaCuspVal24N, Int.cast_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ hδ ↦ ?_
      have hδ_ne : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hδ).ne'
      have hdiv : ((δ : ℝ) * ((N / δ : ℕ) : ℝ)) = (N : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hδ)
      have hq_ne : ((N / δ : ℕ) : ℝ) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hdiv; exact hN_ne hdiv.symm
      rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
        ← hdiv]
      field_simp [hδ_ne, hq_ne]
    rw [mul_div_assoc, hscale]; ring
  exact ⟨hθ.1.congr' (.of_forall fun τ ↦ (hprod_eq τ).symm) (.of_forall hexp_eq),
    hθ.2.congr' (.of_forall hexp_eq) (.of_forall fun τ ↦ (hprod_eq τ).symm)⟩

private lemma isBigO_pow_exp {f : ℍ → ℂ} {g : ℍ → ℝ}
    (h : f =O[atImInfty] fun τ ↦ Real.exp (g τ)) (p : ℕ) :
    (fun τ ↦ f τ ^ p) =O[atImInfty] fun τ ↦ Real.exp ((p : ℝ) * g τ) := by
  have hp := h.pow p
  exact hp.congr' (.of_forall fun _ ↦ rfl) (.of_forall fun τ ↦ by dsimp only; rw [← Real.exp_nat_mul])

/-- Sharp Ligozat-type cusp boundedness for `(rrU a b)^p * etaQuotient N (2 * m)` at every cusp
of `SL(2, ℤ)`. -/
theorem isBoundedAtImInfty_rrU_eta_slash {N a b : ℕ} [NeZero N] (ha : 0 < a) (hb : 0 < b)
    (haN : a ∣ N) (hbN : b ∣ N) (p : ℕ) (m : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, m δ = k)
    (hcusp : ∀ c ∈ N.divisors,
      2 * (p : ℤ) * (((Nat.gcd a c) ^ 2 * (N / a) + (Nat.gcd b c) ^ 2 * (N / b) : ℕ) : ℤ) ≤
        5 * etaCuspVal24N N (fun δ ↦ 2 * m δ) c)
    (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (((fun τ ↦ rrU a b ha hb τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)) ∣[k] γ) := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  let c0 : ℕ := Nat.gcd N (γ 1 0).natAbs
  have hc0_mem : c0 ∈ N.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne N⟩
  have hga : Nat.gcd a (γ 1 0).natAbs = Nat.gcd a c0 := by
    dsimp only [c0]; rw [← Nat.gcd_assoc, Nat.gcd_eq_left haN]
  have hgb : Nat.gcd b (γ 1 0).natAbs = Nat.gcd b c0 := by
    dsimp only [c0]; rw [← Nat.gcd_assoc, Nat.gcd_eq_left hbN]
  have hU_p := isBigO_pow_exp (isBigO_rrU_slash ha hb γ) p
  have hη := (isTheta_even_etaQuotient_slash m hk γ).1
  have hmul := hU_p.mul hη
  have hslash_split : ∀ τ : ℍ,
      (((fun z ↦ rrU a b ha hb z ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)) ∣[k] γ) τ =
        ((rrU a b ha hb ∣[(0 : ℤ)] γ) τ) ^ p * (etaQuotient N (fun δ ↦ 2 * m δ) ∣[k] γ) τ := by
    intro τ
    simp [SL_slash_apply, mul_assoc]
  have hcomb : (((fun z ↦ rrU a b ha hb z ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)) ∣[k] γ) =O[atImInfty]
      fun τ : ℍ ↦ Real.exp (Real.pi * τ.im / (60 * (N : ℝ)) *
        ((2 * (p : ℤ) * (((Nat.gcd a c0) ^ 2 * (N / a) + (Nat.gcd b c0) ^ 2 * (N / b) : ℕ) : ℤ) -
          5 * etaCuspVal24N N (fun δ ↦ 2 * m δ) c0 : ℤ) : ℝ)) := by
    refine hmul.congr' (.of_forall fun τ ↦ (hslash_split τ).symm) (.of_forall fun τ ↦ ?_)
    dsimp only
    rw [← Real.exp_add, hga, hgb]
    congr 1
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hda : (a : ℝ) * ((N / a : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.mul_div_cancel' haN
    have hdb : (b : ℝ) * ((N / b : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hbN
    have ha_div : ((Nat.gcd a c0 : ℝ) ^ 2) / (a : ℝ) =
        ((Nat.gcd a c0 : ℝ) ^ 2 * ((N / a : ℕ) : ℝ)) / (N : ℝ) := by
      rw [← hda]; field_simp [ha_ne, hN_ne]
    have hb_div : ((Nat.gcd b c0 : ℝ) ^ 2) / (b : ℝ) =
        ((Nat.gcd b c0 : ℝ) ^ 2 * ((N / b : ℕ) : ℝ)) / (N : ℝ) := by
      rw [← hdb]; field_simp [hb_ne, hN_ne]
    rw [ha_div, hb_div, show Nat.gcd N (γ 1 0).natAbs = c0 from rfl]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    field_simp [hN_ne]
    ring
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
  refine hcomb.trans (.of_bound 1 (.of_forall fun τ ↦ ?_))
  rw [Pi.one_apply, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, one_mul, Real.exp_le_one_iff]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hpre : 0 < Real.pi * τ.im / (60 * (N : ℝ)) := by positivity
  have hle : ((2 * (p : ℤ) * (((Nat.gcd a c0) ^ 2 * (N / a) + (Nat.gcd b c0) ^ 2 * (N / b) : ℕ) : ℤ) -
      5 * etaCuspVal24N N (fun δ ↦ 2 * m δ) c0 : ℤ) : ℝ) ≤ 0 := by
    have h1 := hcusp c0 hc0_mem
    have h2 : (2 * (p : ℤ) * (((Nat.gcd a c0) ^ 2 * (N / a) + (Nat.gcd b c0) ^ 2 * (N / b) : ℕ) : ℤ) -
        5 * etaCuspVal24N N (fun δ ↦ 2 * m δ) c0) ≤ 0 := by omega
    exact_mod_cast h2
  exact mul_nonpos_of_nonneg_of_nonpos hpre.le hle

/-- Sharp Ligozat-type cusp boundedness for `(rrV a b)^p * etaQuotient N (2 * m)` at every cusp
of `SL(2, ℤ)`. -/
theorem isBoundedAtImInfty_rrV_eta_slash {N a b : ℕ} [NeZero N] (ha : 0 < a) (hb : 0 < b)
    (haN : a ∣ N) (hbN : b ∣ N) (p : ℕ) (m : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, m δ = k)
    (hcusp : ∀ c ∈ N.divisors,
      2 * (p : ℤ) * (((Nat.gcd a c) ^ 2 * (N / a) + (Nat.gcd b c) ^ 2 * (N / b) : ℕ) : ℤ) ≤
        5 * etaCuspVal24N N (fun δ ↦ 2 * m δ) c)
    (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (((fun τ ↦ rrV a b ha hb τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)) ∣[k] γ) := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  let c0 : ℕ := Nat.gcd N (γ 1 0).natAbs
  have hc0_mem : c0 ∈ N.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne N⟩
  have hga : Nat.gcd a (γ 1 0).natAbs = Nat.gcd a c0 := by
    dsimp only [c0]; rw [← Nat.gcd_assoc, Nat.gcd_eq_left haN]
  have hgb : Nat.gcd b (γ 1 0).natAbs = Nat.gcd b c0 := by
    dsimp only [c0]; rw [← Nat.gcd_assoc, Nat.gcd_eq_left hbN]
  have hV_p := isBigO_pow_exp (isBigO_rrV_slash ha hb γ) p
  have hη := (isTheta_even_etaQuotient_slash m hk γ).1
  have hmul := hV_p.mul hη
  have hslash_split : ∀ τ : ℍ,
      (((fun z ↦ rrV a b ha hb z ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)) ∣[k] γ) τ =
        ((rrV a b ha hb ∣[(0 : ℤ)] γ) τ) ^ p * (etaQuotient N (fun δ ↦ 2 * m δ) ∣[k] γ) τ := by
    intro τ
    simp [SL_slash_apply, mul_assoc]
  have hcomb : (((fun z ↦ rrV a b ha hb z ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)) ∣[k] γ) =O[atImInfty]
      fun τ : ℍ ↦ Real.exp (Real.pi * τ.im / (60 * (N : ℝ)) *
        ((2 * (p : ℤ) * (((Nat.gcd a c0) ^ 2 * (N / a) + (Nat.gcd b c0) ^ 2 * (N / b) : ℕ) : ℤ) -
          5 * etaCuspVal24N N (fun δ ↦ 2 * m δ) c0 : ℤ) : ℝ)) := by
    refine hmul.congr' (.of_forall fun τ ↦ (hslash_split τ).symm) (.of_forall fun τ ↦ ?_)
    dsimp only
    rw [← Real.exp_add, hga, hgb]
    congr 1
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hda : (a : ℝ) * ((N / a : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.mul_div_cancel' haN
    have hdb : (b : ℝ) * ((N / b : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hbN
    have ha_div : ((Nat.gcd a c0 : ℝ) ^ 2) / (a : ℝ) =
        ((Nat.gcd a c0 : ℝ) ^ 2 * ((N / a : ℕ) : ℝ)) / (N : ℝ) := by
      rw [← hda]; field_simp [ha_ne, hN_ne]
    have hb_div : ((Nat.gcd b c0 : ℝ) ^ 2) / (b : ℝ) =
        ((Nat.gcd b c0 : ℝ) ^ 2 * ((N / b : ℕ) : ℝ)) / (N : ℝ) := by
      rw [← hdb]; field_simp [hb_ne, hN_ne]
    rw [ha_div, hb_div, show Nat.gcd N (γ 1 0).natAbs = c0 from rfl]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    field_simp [hN_ne]
    ring
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
  refine hcomb.trans (.of_bound 1 (.of_forall fun τ ↦ ?_))
  rw [Pi.one_apply, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, one_mul, Real.exp_le_one_iff]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hpre : 0 < Real.pi * τ.im / (60 * (N : ℝ)) := by positivity
  have hle : ((2 * (p : ℤ) * (((Nat.gcd a c0) ^ 2 * (N / a) + (Nat.gcd b c0) ^ 2 * (N / b) : ℕ) : ℤ) -
      5 * etaCuspVal24N N (fun δ ↦ 2 * m δ) c0 : ℤ) : ℝ) ≤ 0 := by
    have h1 := hcusp c0 hc0_mem
    have h2 : (2 * (p : ℤ) * (((Nat.gcd a c0) ^ 2 * (N / a) + (Nat.gcd b c0) ^ 2 * (N / b) : ℕ) : ℤ) -
        5 * etaCuspVal24N N (fun δ ↦ 2 * m δ) c0) ≤ 0 := by omega
    exact_mod_cast h2
  exact mul_nonpos_of_nonneg_of_nonpos hpre.le hle

end LostNotebook.FortyIdentities.SturmP236
