/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Gamma30Full

/-!
# Full 128-Parity Trivial-Character `Γ₀(60)` Modular `η`-Quotient Sturm Engine

Lifts the 4 weight-2 trivial-character `Γ₀(30)` generators from `EtaSturmEngine` and `Gamma30Full`
(`eta15MF`, `eta15DoubleMF`, `eta6MF`, `eta30_p36MF`) together with their `scaleLevel 2` shifts
(`scaleLevel 2 eta15DoubleMF`, `scaleLevel 2 eta6MF`, `scaleLevel 2 eta30_p36MF`) to obtain an
upper-triangular 7-generator `𝔽₂`-basis covering **all 128 trivial-character parity classes** on
`Γ₀(60)` (`dim = 12 - 5 = 7`), with zero new weight-2 modular form constructions required!

Exports:
- `dedekindPsi_sixty : dedekindPsi 60 = 144` (Sturm bound `12 * k`).
- `eta60FullMF` and `EtaTerm60Full.Valid`.
- `etaSum60Full_of_coeff_zero`: proves any valid trivial-character `Γ₀(60)` `η`-quotient sum
  equals `0` in `ℤ⟦X⟧` from coefficient vanishing up to `12 * k`.
- `E60` multiplicative algebra (`E60_mul`, `E60_zero`, `E60_eq_eulerProdPow_nonneg`).
-/

@[expose] public section

open Complex Finset Function ModularForm PowerSeries UpperHalfPlane
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular
open scoped CongruenceSubgroup Manifold MatrixGroups

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: Explicit `Γ₀(60)` Exponent Vectors & `ψ(60) = 144` -/

/-- Explicit exponent function on `divisors 60 = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60}`. -/
def e60 (a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 : ℤ) : ℕ → ℤ
  | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6
  | 10 => a10 | 12 => a12 | 15 => a15 | 20 => a20 | 30 => a30 | 60 => a60 | _ => 0

lemma dedekindPsi_sixty : dedekindPsi 60 = 144 := by
  have h60 : (60 : ℕ) = 2 ^ 2 * (3 * 5) := by decide
  rw [h60, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_prime_pow (by decide) (by decide),
    dedekindPsi_prime (by decide), dedekindPsi_prime (by decide)]
  norm_num

/-! ### Section 2: Seven Weight-2 `Γ₀(60)` Parity Generators (Full `𝔽₂`-Rank 7) -/

section Generators60

private lemma etaQuotient60_mul (r₁ r₂ : ℕ → ℤ) :
    etaQuotient 60 r₁ * etaQuotient 60 r₂ = etaQuotient 60 (fun δ ↦ r₁ δ + r₂ δ) := by
  ext τ
  simp only [Pi.mul_apply, etaQuotient, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  have hδpos : (0 : ℝ) < δ := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hδ)
  exact (zpow_add₀ (ModularForm.eta_ne_zero (by simp [upperHalfPlaneSet, hδpos, τ.im_pos]))
    (r₁ δ) (r₂ δ)).symm

private lemma etaQuotient60_zero : etaQuotient 60 (fun _ ↦ 0) = (1 : ℍ → ℂ) := by
  ext τ; simp [etaQuotient]

def r15_60 : ℕ → ℤ := e60 1 0 1 0 1 0 0 0 1 0 0 0
def r30_60 : ℕ → ℤ := e60 0 1 0 0 0 1 1 0 0 0 1 0
def r60_60 : ℕ → ℤ := e60 0 0 0 1 0 0 0 1 0 1 0 1
def r6_60  : ℕ → ℤ := e60 (-1) (-1) 3 0 0 3 0 0 0 0 0 0
def r12_60 : ℕ → ℤ := e60 0 (-1) 0 (-1) 0 3 0 3 0 0 0 0
def r36_60 : ℕ → ℤ := e60 (-2) 4 (-1) 0 0 1 0 0 3 0 (-1) 0
def r72_60 : ℕ → ℤ := e60 0 (-2) 0 4 0 (-1) 0 1 0 0 3 (-1)

private lemma divs60_eq : (60 : ℕ).divisors = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} := by
  decide

private lemma slash_r15_60 (γ : CongruenceSubgroup.Gamma0 60) :
    etaQuotient 60 r15_60 ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 60 r15_60 := by
  have hfun : etaQuotient 60 r15_60 = etaQuotient 15 (fun _ ↦ 1) := by
    ext τ; unfold etaQuotient
    rw [divs60_eq, show (15 : ℕ).divisors = {1, 3, 5, 15} by decide]
    simp [r15_60, e60]
  rw [hfun, ← coe_eta15MF]
  exact (restrictGamma0 (by decide : 15 ∣ 60) eta15MF).slash_action_eq'
    (Matrix.SpecialLinearGroup.mapGL ℝ γ.1) ⟨γ.1, γ.2, rfl⟩

private lemma slash_r30_60 (γ : CongruenceSubgroup.Gamma0 60) :
    etaQuotient 60 r30_60 ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 60 r30_60 := by
  have hfun : etaQuotient 60 r30_60 = (eta15DoubleMF : ℍ → ℂ) := by
    ext τ
    rw [eta15DoubleMF, scaleLevel_apply, coe_eta15MF]
    unfold etaQuotient
    rw [divs60_eq, show (15 : ℕ).divisors = {1, 3, 5, 15} by decide]
    simp only [r30_60, e60, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, zpow_zero, zpow_one,
      one_mul, mul_one, Nat.cast_one, Nat.cast_ofNat]
    have h3 : (3 : ℂ) * (2 * (τ : ℂ)) = 6 * (τ : ℂ) := by ring
    have h5 : (5 : ℂ) * (2 * (τ : ℂ)) = 10 * (τ : ℂ) := by ring
    have h15 : (15 : ℂ) * (2 * (τ : ℂ)) = 30 * (τ : ℂ) := by ring
    rw [h3, h5, h15]
  rw [hfun]
  exact (restrictGamma0 (by decide : 30 ∣ 60) eta15DoubleMF).slash_action_eq'
    (Matrix.SpecialLinearGroup.mapGL ℝ γ.1) ⟨γ.1, γ.2, rfl⟩

private lemma slash_r60_60 (γ : CongruenceSubgroup.Gamma0 60) :
    etaQuotient 60 r60_60 ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 60 r60_60 := by
  have hfun : etaQuotient 60 r60_60 = (scaleLevel 2 eta15DoubleMF : ℍ → ℂ) := by
    ext τ
    rw [scaleLevel_apply, eta15DoubleMF, scaleLevel_apply, coe_eta15MF]
    unfold etaQuotient
    rw [divs60_eq, show (15 : ℕ).divisors = {1, 3, 5, 15} by decide]
    simp only [r60_60, e60, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, zpow_zero, zpow_one,
      one_mul, Nat.cast_one, Nat.cast_ofNat]
    have h1 : (2 : ℂ) * (2 * (τ : ℂ)) = 4 * (τ : ℂ) := by ring
    have h3 : (3 : ℂ) * (4 * (τ : ℂ)) = 12 * (τ : ℂ) := by ring
    have h5 : (5 : ℂ) * (4 * (τ : ℂ)) = 20 * (τ : ℂ) := by ring
    have h15 : (15 : ℂ) * (4 * (τ : ℂ)) = 60 * (τ : ℂ) := by ring
    rw [h1, h3, h5, h15]
  rw [hfun]
  exact (scaleLevel 2 eta15DoubleMF).slash_action_eq'
    (Matrix.SpecialLinearGroup.mapGL ℝ γ.1) ⟨γ.1, γ.2, rfl⟩

private lemma slash_r6_60 (γ : CongruenceSubgroup.Gamma0 60) :
    etaQuotient 60 r6_60 ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 60 r6_60 := by
  have hfun : etaQuotient 60 r6_60 = (eta6MF : ℍ → ℂ) := by
    ext τ; rw [coe_eta6MF]; unfold etaQuotient
    rw [divs60_eq, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
    simp [r6_60, r6_gen, e60]
  rw [hfun]
  exact (restrictGamma0 (by decide : 6 ∣ 60) eta6MF).slash_action_eq'
    (Matrix.SpecialLinearGroup.mapGL ℝ γ.1) ⟨γ.1, γ.2, rfl⟩

private lemma slash_r12_60 (γ : CongruenceSubgroup.Gamma0 60) :
    etaQuotient 60 r12_60 ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 60 r12_60 := by
  have hfun : etaQuotient 60 r12_60 = (scaleLevel 2 eta6MF : ℍ → ℂ) := by
    ext τ; rw [scaleLevel_apply, coe_eta6MF]; unfold etaQuotient
    rw [divs60_eq, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
    simp only [r12_60, r6_gen, e60, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, zpow_zero,
      one_mul, mul_one, Nat.cast_one, Nat.cast_ofNat]
    have h2 : (2 : ℂ) * (2 * (τ : ℂ)) = 4 * (τ : ℂ) := by ring
    have h3 : (3 : ℂ) * (2 * (τ : ℂ)) = 6 * (τ : ℂ) := by ring
    have h6 : (6 : ℂ) * (2 * (τ : ℂ)) = 12 * (τ : ℂ) := by ring
    rw [h2, h3, h6]
  rw [hfun]
  exact (restrictGamma0 (by decide : 12 ∣ 60) (scaleLevel 2 eta6MF)).slash_action_eq'
    (Matrix.SpecialLinearGroup.mapGL ℝ γ.1) ⟨γ.1, γ.2, rfl⟩

private lemma slash_r36_60 (γ : CongruenceSubgroup.Gamma0 60) :
    etaQuotient 60 r36_60 ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 60 r36_60 := by
  have hfun : etaQuotient 60 r36_60 = (eta30_p36MF : ℍ → ℂ) := by
    ext τ; rw [coe_eta30_p36MF]; unfold etaQuotient
    rw [divs60_eq, show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide]
    simp [r36_60, r36_gen, e60, e30]
  rw [hfun]
  exact (restrictGamma0 (by decide : 30 ∣ 60) eta30_p36MF).slash_action_eq'
    (Matrix.SpecialLinearGroup.mapGL ℝ γ.1) ⟨γ.1, γ.2, rfl⟩

private lemma slash_r72_60 (γ : CongruenceSubgroup.Gamma0 60) :
    etaQuotient 60 r72_60 ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 60 r72_60 := by
  have hfun : etaQuotient 60 r72_60 = (scaleLevel 2 eta30_p36MF : ℍ → ℂ) := by
    ext τ; rw [scaleLevel_apply, coe_eta30_p36MF]; unfold etaQuotient
    rw [divs60_eq, show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide]
    simp only [r72_60, r36_gen, e60, e30, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, ↓reduceIte, zpow_zero,
      one_mul, Nat.cast_one, Nat.cast_ofNat]
    have h2 : (2 : ℂ) * (2 * (τ : ℂ)) = 4 * (τ : ℂ) := by ring
    have h3 : (3 : ℂ) * (2 * (τ : ℂ)) = 6 * (τ : ℂ) := by ring
    have h6 : (6 : ℂ) * (2 * (τ : ℂ)) = 12 * (τ : ℂ) := by ring
    have h15 : (15 : ℂ) * (2 * (τ : ℂ)) = 30 * (τ : ℂ) := by ring
    have h30 : (30 : ℂ) * (2 * (τ : ℂ)) = 60 * (τ : ℂ) := by ring
    rw [h2, h3, h6, h15, h30]
  rw [hfun]
  exact (scaleLevel 2 eta30_p36MF).slash_action_eq'
    (Matrix.SpecialLinearGroup.mapGL ℝ γ.1) ⟨γ.1, γ.2, rfl⟩

/-- Canonical upper-triangular 7-generator parity offset on `Γ₀(60)` for any exponent vector `r`. -/
def fullOffset60 (r : ℕ → ℤ) (δ : ℕ) : ℤ :=
  (if r 5 % 2 ≠ 0 then r15_60 δ else 0) +
  (if r 20 % 2 ≠ 0 then r60_60 δ else 0) +
  (if r 10 % 2 ≠ 0 then r30_60 δ else 0) +
  (if (r 15 + r 5) % 2 ≠ 0 then r36_60 δ else 0) +
  (if (r 60 + r 20) % 2 ≠ 0 then r72_60 δ else 0) +
  (if (r 3 + r 15) % 2 ≠ 0 then r6_60 δ else 0) +
  (if (r 12 + r 60) % 2 ≠ 0 then r12_60 δ else 0)

/-- Weight of the canonical 7-generator parity form for `r`. -/
def fullWeight60 (r : ℕ → ℤ) : ℤ :=
  (if r 5 % 2 ≠ 0 then 2 else 0) +
  (if r 20 % 2 ≠ 0 then 2 else 0) +
  (if r 10 % 2 ≠ 0 then 2 else 0) +
  (if (r 15 + r 5) % 2 ≠ 0 then 2 else 0) +
  (if (r 60 + r 20) % 2 ≠ 0 then 2 else 0) +
  (if (r 3 + r 15) % 2 ≠ 0 then 2 else 0) +
  (if (r 12 + r 60) % 2 ≠ 0 then 2 else 0)

private lemma slash_cond_eta60 (b : Prop) [Decidable b] (g : ℕ → ℤ)
    (hg : ∀ γ : CongruenceSubgroup.Gamma0 60, etaQuotient 60 g ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 60 g)
    (γ : CongruenceSubgroup.Gamma0 60) :
    etaQuotient 60 (fun δ ↦ if b then g δ else 0) ∣[(if b then (2 : ℤ) else 0)] (γ : SL(2, ℤ)) =
      etaQuotient 60 (fun δ ↦ if b then g δ else 0) := by
  by_cases hb : b
  · simp only [hb, ↓reduceIte]; exact hg γ
  · simp only [hb, ↓reduceIte, etaQuotient60_zero]
    ext τ; simp [SL_slash_apply]

private lemma slash_fullOffset60 (r : ℕ → ℤ) (γ : CongruenceSubgroup.Gamma0 60) :
    etaQuotient 60 (fullOffset60 r) ∣[fullWeight60 r] (γ : SL(2, ℤ)) =
      etaQuotient 60 (fullOffset60 r) := by
  have h1 := slash_cond_eta60 (r 5 % 2 ≠ 0) r15_60 slash_r15_60 γ
  have h2 := slash_cond_eta60 (r 20 % 2 ≠ 0) r60_60 slash_r60_60 γ
  have h3 := slash_cond_eta60 (r 10 % 2 ≠ 0) r30_60 slash_r30_60 γ
  have h4 := slash_cond_eta60 ((r 15 + r 5) % 2 ≠ 0) r36_60 slash_r36_60 γ
  have h5 := slash_cond_eta60 ((r 60 + r 20) % 2 ≠ 0) r72_60 slash_r72_60 γ
  have h6 := slash_cond_eta60 ((r 3 + r 15) % 2 ≠ 0) r6_60 slash_r6_60 γ
  have h7 := slash_cond_eta60 ((r 12 + r 60) % 2 ≠ 0) r12_60 slash_r12_60 γ
  unfold fullOffset60 fullWeight60
  rw [← etaQuotient60_mul, ← etaQuotient60_mul, ← etaQuotient60_mul,
    ← etaQuotient60_mul, ← etaQuotient60_mul, ← etaQuotient60_mul,
    ModularForm.mul_slash_SL2, ModularForm.mul_slash_SL2, ModularForm.mul_slash_SL2,
    ModularForm.mul_slash_SL2, ModularForm.mul_slash_SL2, ModularForm.mul_slash_SL2,
    h1, h2, h3, h4, h5, h6, h7]

/-- **Universal `ModularForm (Gamma0 60) k` for ANY of the 128 Trivial-Character Parities!** -/
noncomputable def eta60FullMF (r : ℕ → ℤ) {k : ℤ}
    (heven : ∀ δ ∈ (60 : ℕ).divisors, r δ - fullOffset60 r δ = 2 * ((r δ - fullOffset60 r δ) / 2))
    (hk : ∑ δ ∈ (60 : ℕ).divisors, (r δ - fullOffset60 r δ) / 2 = k - fullWeight60 r)
    (hk_even : Even (k - fullWeight60 r))
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ (60 : ℕ).divisors, (δ : ℤ) * ((r δ - fullOffset60 r δ) / 2))
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ (60 : ℕ).divisors, ((60 / δ : ℕ) : ℤ) * ((r δ - fullOffset60 r δ) / 2))
    (hcusp : ∀ c ∈ (60 : ℕ).divisors, 0 ≤ etaCuspVal24N 60 r c) :
    ModularForm (CongruenceSubgroup.Gamma0 60) k where
  toFun := etaQuotient 60 r
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    have hsplit : etaQuotient 60 r =
        etaQuotient 60 (fullOffset60 r) * etaQuotient 60 (fun δ ↦ 2 * ((r δ - fullOffset60 r δ) / 2)) := by
      rw [etaQuotient60_mul]
      ext τ; unfold etaQuotient
      refine Finset.prod_congr rfl fun δ hδ ↦ ?_
      dsimp only
      rw [show fullOffset60 r δ + 2 * ((r δ - fullOffset60 r δ) / 2) = r δ by linarith [heven δ hδ]]
    change etaQuotient 60 r ∣[k] γ = etaQuotient 60 r
    rw [hsplit, show k = fullWeight60 r + (k - fullWeight60 r) by ring, ModularForm.mul_slash_SL2,
      slash_fullOffset60 r ⟨γ, hγ⟩, etaQuotient_even_slash_gamma0 hk hk_even h1 h2 ⟨γ, hγ⟩]
  holo' := etaQuotient_mdifferentiable 60 r
  bdd_at_cusps' := fun {c} hc ↦ by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have hsum_off : ∑ δ ∈ (60 : ℕ).divisors, fullOffset60 r δ = 2 * fullWeight60 r := by
      unfold fullOffset60 fullWeight60
      simp only [Finset.sum_add_distrib]
      have h15 : (∑ δ ∈ (60 : ℕ).divisors, if r 5 % 2 ≠ 0 then r15_60 δ else 0) =
          2 * (if r 5 % 2 ≠ 0 then 2 else 0) := by split_ifs <;> decide
      have h60 : (∑ δ ∈ (60 : ℕ).divisors, if r 20 % 2 ≠ 0 then r60_60 δ else 0) =
          2 * (if r 20 % 2 ≠ 0 then 2 else 0) := by split_ifs <;> decide
      have h30 : (∑ δ ∈ (60 : ℕ).divisors, if r 10 % 2 ≠ 0 then r30_60 δ else 0) =
          2 * (if r 10 % 2 ≠ 0 then 2 else 0) := by split_ifs <;> decide
      have h36 : (∑ δ ∈ (60 : ℕ).divisors, if (r 15 + r 5) % 2 ≠ 0 then r36_60 δ else 0) =
          2 * (if (r 15 + r 5) % 2 ≠ 0 then 2 else 0) := by split_ifs <;> decide
      have h72 : (∑ δ ∈ (60 : ℕ).divisors, if (r 60 + r 20) % 2 ≠ 0 then r72_60 δ else 0) =
          2 * (if (r 60 + r 20) % 2 ≠ 0 then 2 else 0) := by split_ifs <;> decide
      have h6 : (∑ δ ∈ (60 : ℕ).divisors, if (r 3 + r 15) % 2 ≠ 0 then r6_60 δ else 0) =
          2 * (if (r 3 + r 15) % 2 ≠ 0 then 2 else 0) := by split_ifs <;> decide
      have h12 : (∑ δ ∈ (60 : ℕ).divisors, if (r 12 + r 60) % 2 ≠ 0 then r12_60 δ else 0) =
          2 * (if (r 12 + r 60) % 2 ≠ 0 then 2 else 0) := by split_ifs <;> decide
      linarith
    have hsum : ∑ δ ∈ (60 : ℕ).divisors, r δ = 2 * k := by
      have h1' : ∑ δ ∈ (60 : ℕ).divisors, r δ =
          ∑ δ ∈ (60 : ℕ).divisors, (fullOffset60 r δ + 2 * ((r δ - fullOffset60 r δ) / 2)) :=
        Finset.sum_congr rfl fun δ hδ ↦ by linarith [heven δ hδ]
      rw [h1', Finset.sum_add_distrib, ← Finset.mul_sum, hsum_off, hk]
      ring
    exact etaQuotient_cusp_bdd hsum hcusp γ

/-- A parity-free term `(c, r, v)` representing `c * q^v * ∏_{δ∣60} J_δ^{r δ}` on `Γ₀(60)`. -/
structure EtaTerm60Full where
  coeff : ℤ
  exp : ℕ → ℤ
  shift : ℕ

/-- Decidable validity of an `EtaTerm60Full` of even weight `k` on `Γ₀(60)` (ALL 128 parities!). -/
def EtaTerm60Full.Valid (k : ℕ) (t : EtaTerm60Full) : Prop :=
  (∑ δ ∈ (60 : ℕ).divisors, (δ : ℤ) * t.exp δ = 24 * (t.shift : ℤ)) ∧
  (∀ c ∈ (60 : ℕ).divisors, 0 ≤ etaCuspVal24N 60 t.exp c) ∧
  (∀ δ ∈ (60 : ℕ).divisors, t.exp δ - fullOffset60 t.exp δ = 2 * ((t.exp δ - fullOffset60 t.exp δ) / 2)) ∧
  (∑ δ ∈ (60 : ℕ).divisors, (t.exp δ - fullOffset60 t.exp δ) / 2 = (k : ℤ) - fullWeight60 t.exp) ∧
  Even ((k : ℤ) - fullWeight60 t.exp) ∧
  ((12 : ℤ) ∣ ∑ δ ∈ (60 : ℕ).divisors, (δ : ℤ) * ((t.exp δ - fullOffset60 t.exp δ) / 2)) ∧
  ((12 : ℤ) ∣ ∑ δ ∈ (60 : ℕ).divisors, ((60 / δ : ℕ) : ℤ) * ((t.exp δ - fullOffset60 t.exp δ) / 2))

instance (k : ℕ) (t : EtaTerm60Full) : Decidable (t.Valid k) := by
  unfold EtaTerm60Full.Valid; infer_instance

private noncomputable def EtaTerm60Full.toMF {k : ℕ} (t : EtaTerm60Full) (ht : t.Valid k) :
    ModularForm (CongruenceSubgroup.Gamma0 60) (k : ℤ) :=
  (t.coeff : ℂ) • eta60FullMF t.exp ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1
    ht.2.2.2.2.2.1 ht.2.2.2.2.2.2 ht.2.1

private lemma EtaTerm60Full.qExp_toMF {k : ℕ} (t : EtaTerm60Full) (ht : t.Valid k) :
    qExpansion 1 (t.toMF ht : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 60 t.exp)) := by
  unfold EtaTerm60Full.toMF
  rw [show (((t.coeff : ℂ) • eta60FullMF t.exp _ _ _ _ _ _ : ModularForm _ _) : ℍ → ℂ) =
      (t.coeff : ℂ) • (eta60FullMF t.exp _ _ _ _ _ _ : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 60),
    show (eta60FullMF t.exp _ _ _ _ _ _ : ℍ → ℂ) = etaQuotient 60 t.exp from rfl,
    qExpansion_etaQuotient_eq_eulerProd ht.1, map_mul, map_mul, map_pow, PowerSeries.map_X,
    map_etaFormalProd, map_intCast, Algebra.smul_def, map_intCast]

private lemma qExp_list_sum_60 {k : ℤ}
    (fs : List (ModularForm (CongruenceSubgroup.Gamma0 60) k)) :
    qExpansion 1 (fs.sum : ℍ → ℂ) =
      (fs.map fun f : ModularForm (CongruenceSubgroup.Gamma0 60) k ↦ qExpansion 1 (f : ℍ → ℂ)).sum := by
  induction fs with
  | nil => simp [UpperHalfPlane.qExpansion_zero]
  | cons f fs ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons,
      show ((f + fs.sum : ModularForm (CongruenceSubgroup.Gamma0 60) k) : ℍ → ℂ) =
        (f : ℍ → ℂ) + (fs.sum : ℍ → ℂ) from rfl,
      ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma0 60) f fs.sum, ih]

private lemma powerSeries_eq_of_map_intCast_complex_60 {f : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom ℂ) f = 0) : f = 0 := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, map_zero] at hn
  rw [map_zero]
  exact Int.cast_eq_zero.mp hn

/-- **General `Γ₀(60)` Sturm Theorem from Coefficient Vanishing**: proves any valid trivial-character
`η`-quotient sum equals `0` once its coefficients up to `12 * k` vanish! -/
theorem etaSum60Full_of_coeff_zero (k : ℕ) (ts : List EtaTerm60Full)
    (hval : ∀ t ∈ ts, t.Valid k)
    (hcz : ∀ i ≤ 12 * k,
      ((ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 60 t.exp)).sum).coeff i = 0) :
    (ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 60 t.exp)).sum = 0 := by
  let fs : List (ModularForm (CongruenceSubgroup.Gamma0 60) (k : ℤ)) :=
    ts.attach.map fun x ↦ x.1.toMF (hval x.1 x.2)
  have hq : qExpansion 1 (fs.sum : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 60 t.exp)).sum) := by
    rw [qExp_list_sum_60 fs, map_list_sum]
    congr 1
    simp only [fs, List.map_map]
    have hstep : List.map ((fun f : ModularForm (CongruenceSubgroup.Gamma0 60) (k : ℤ) ↦ qExpansion 1 (f : ℍ → ℂ)) ∘
        fun x : {t // t ∈ ts} ↦ x.1.toMF (hval x.1 x.2)) ts.attach =
        List.map (fun x : {t // t ∈ ts} ↦ PowerSeries.map (Int.castRingHom ℂ)
          ((x.1.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ x.1.shift * etaFormalProd ℤ 60 x.1.exp))) ts.attach :=
      List.map_congr_left fun x _ ↦ x.1.qExp_toMF (hval x.1 x.2)
    rw [hstep]
    exact List.attach_map_val (f := fun t : EtaTerm60Full ↦ PowerSeries.map (Int.castRingHom ℂ)
      ((t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 60 t.exp)))
  have hB : (k * dedekindPsi 60) / 12 = 12 * k := by rw [dedekindPsi_sixty]; omega
  have hf0 : fs.sum = 0 := eq_zero_of_gamma0_sturm (N := 60) (k := k) fun i hi ↦ by
    rw [hq, PowerSeries.coeff_map, hcz i (hB ▸ hi), map_zero]
  rw [hf0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero] at hq
  exact powerSeries_eq_of_map_intCast_complex_60 (by simpa using hq.symm)

/-! ### Section 3: Multiplicative Algebra of `E60` -/

/-- Shorthand for `etaFormalProd ℤ 60 (e60 a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60)`. -/
noncomputable def E60 (a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 : ℤ) : ℤ⟦X⟧ :=
  etaFormalProd ℤ 60 (e60 a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60)

lemma etaFormalProd60_mul (r s : ℕ → ℤ) :
    etaFormalProd ℤ 60 r * etaFormalProd ℤ 60 s = etaFormalProd ℤ 60 (fun δ ↦ r δ + s δ) := by
  unfold etaFormalProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun δ _ ↦ ?_
  split_ifs with h
  · simp
  · rw [← Units.val_mul, ← zpow_add]

lemma E60_mul (a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60
    b1 b2 b3 b4 b5 b6 b10 b12 b15 b20 b30 b60 : ℤ) :
    E60 a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 *
      E60 b1 b2 b3 b4 b5 b6 b10 b12 b15 b20 b30 b60 =
    E60 (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6)
      (a10 + b10) (a12 + b12) (a15 + b15) (a20 + b20) (a30 + b30) (a60 + b60) := by
  unfold E60
  rw [etaFormalProd60_mul]
  unfold etaFormalProd
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  rw [divs60_eq] at hδ
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_singleton.mp hδ with rfl; simp [e60]

lemma E60_zero : E60 0 0 0 0 0 0 0 0 0 0 0 0 = 1 := by
  unfold E60 etaFormalProd
  refine Finset.prod_eq_one fun δ hδ ↦ ?_
  rw [divs60_eq] at hδ
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_insert.mp hδ with rfl | hδ; · simp [e60]
  rcases Finset.mem_singleton.mp hδ with rfl; simp [e60]

lemma isUnit_E60 (a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 : ℤ) :
    IsUnit (E60 a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60) :=
  isUnit_iff_exists_inv.mpr ⟨E60 (-a1) (-a2) (-a3) (-a4) (-a5) (-a6) (-a10) (-a12) (-a15) (-a20) (-a30) (-a60), by
    rw [E60_mul]; simp [E60_zero]⟩

lemma E60_eq_eulerProdPow_nonneg {a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 : ℕ} :
    E60 a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 =
      eulerProdPow ℤ 1 ^ a1 * eulerProdPow ℤ 2 ^ a2 * eulerProdPow ℤ 3 ^ a3 *
      eulerProdPow ℤ 4 ^ a4 * eulerProdPow ℤ 5 ^ a5 * eulerProdPow ℤ 6 ^ a6 *
      eulerProdPow ℤ 10 ^ a10 * eulerProdPow ℤ 12 ^ a12 * eulerProdPow ℤ 15 ^ a15 *
      eulerProdPow ℤ 20 ^ a20 * eulerProdPow ℤ 30 ^ a30 * eulerProdPow ℤ 60 ^ a60 := by
  unfold E60 etaFormalProd
  rw [divs60_eq]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceDIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, e60, zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]
  ring

lemma E30_eq_E60 (a1 a2 a3 a5 a6 a10 a15 a30 : ℤ) :
    E30 a1 a2 a3 a5 a6 a10 a15 a30 = E60 a1 a2 a3 0 a5 a6 a10 0 a15 0 a30 0 := by
  unfold E30 E60 etaFormalProd
  rw [divs60_eq, show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceDIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, e30, e60, ↓reduceIte, zpow_zero, Units.val_one, one_mul, mul_one]

end Generators60

end LostNotebook.MockTheta.TenthOrder
