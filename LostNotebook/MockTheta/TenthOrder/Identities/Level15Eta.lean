/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.EtaSturmEngine
public import LostNotebook.Wave3.Level5Dissections
public import LostNotebook.ContinuedFractions.RogersRamanujanCF.Modular

/-!
# Level-15 and Level-30 Core Modular `η`-Quotient Identities (`ξ₁`, `S₁₅`, `u₀v₀ - q u₁v₂`, `R₀`, `W`)
-/

@[expose] public section

open PowerSeries LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular
open LostNotebook.Wave3.Level5Dissections LostNotebook.Core.BilateralTheta

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 4: The Five Core Level-15 & Level-30 Identities -/

section FiveCoreIdentities

/-- **Helper**: sign-disambiguation of `A^2 = B^2` in `ℤ⟦X⟧` via coefficient at index `n`. -/
lemma eq_of_sq_eq_of_coeff_ne_neg {A B : ℤ⟦X⟧} (hsq : A ^ 2 = B ^ 2) {n : ℕ}
    (hne : A.coeff n ≠ -B.coeff n) : A = B := by
  have hfac : (A - B) * (A + B) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hn := congrArg (PowerSeries.coeff n) h2
    rw [map_add, map_zero] at hn
    exact hne (eq_neg_of_add_eq_zero_left hn)

/-- **Identity 1 (`Γ₀(15)`, weight 4, `Sturm = 8`)**:
`((J₃⁵ J₅ - J₁⁵ J₁₅) / (5 q J₁ J₃ J₅² J₁₅²))² = 1 - 4 q² J₁ J₁₅⁵ / (J₃ J₅⁵)`. -/
lemma xi1_sq_cleared_eta :
    let f1 := eulerProdPow ℤ 1
    let f3 := eulerProdPow ℤ 3
    let f5 := eulerProdPow ℤ 5
    let f15 := eulerProdPow ℤ 15
    f3 * f5 ^ 5 * (f3 ^ 5 * f5 - f1 ^ 5 * f15) ^ 2 =
      25 * (X : ℤ⟦X⟧) ^ 2 * f1 ^ 2 * f3 ^ 2 * f5 ^ 4 * f15 ^ 4 *
        (f3 * f5 ^ 5 - 4 * X ^ 2 * f1 * f15 ^ 5) := by
  let ts : List EtaTerm15 := [
    ⟨1,    e15 0 10 0 (-2), false, 0⟩,
    ⟨-2,   e15 5 5 (-1) (-1), true, 0⟩,
    ⟨1,    e15 10 0 (-2) 0, false, 0⟩,
    ⟨-25,  e15 2 2 2 2, false, 2⟩,
    ⟨100,  e15 3 1 (-3) 7, true, 4⟩
  ]
  have h0 := etaSum15_eq_zero 4 ts (by decide) (by decide)
  let C : ℤ⟦X⟧ := eulerProdPow ℤ 1 ^ 0 * eulerProdPow ℤ 3 ^ 0 *
      eulerProdPow ℤ 5 ^ 3 * eulerProdPow ℤ 15 ^ 2
  have hm := congrArg (· * C) h0
  simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_mul,
    add_mul, mul_assoc] at hm
  dsimp only [C] at hm
  simp (discharger := decide) only [etaFormalProd15_mul_clear] at hm
  dsimp only [e15] at hm
  norm_num at hm
  simp only [eulerProdPow_one]
  linear_combination (eulerProdPow ℤ 3 * eulerProdPow ℤ 5 ^ 4) * hm

/-- **Theorem 1 (`ξ₁ = (1 - v₁)/(1 + v₁)`)** in cleared `ℤ⟦X⟧` form:
`5 q J₁ J₃ J₅² J₁₅² (1 - q² R₁ R₃³) = (1 + q² R₁ R₃³) (J₃⁵ J₅ - J₁⁵ J₁₅)`. -/
theorem xi1_eta_cleared :
    let f1 := eulerProdPow ℤ 1
    let f3 := eulerProdPow ℤ 3
    let f5 := eulerProdPow ℤ 5
    let f15 := eulerProdPow ℤ 15
    let R1 := rogersCF ℤ
    let R3 := R1.expand 3 (by decide)
    5 * (X : ℤ⟦X⟧) * f1 * f3 * f5 ^ 2 * f15 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3) =
      (1 + X ^ 2 * R1 * R3 ^ 3) * (f3 ^ 5 * f5 - f1 ^ 5 * f15) := by
  intro f1 f3 f5 f15 R1 R3
  have hw : f5 ^ 5 * f3 * (R1 * R3 ^ 3) = f1 * f15 ^ 5 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 := by
    simpa [f1, f3, f5, f15, eulerProdPow_one] using level15_eta_W ℤ
  have hsq_eta := xi1_sq_cleared_eta
  have hsq : (5 * (X : ℤ⟦X⟧) * f1 * f3 * f5 ^ 2 * f15 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3)) ^ 2 =
      ((1 + X ^ 2 * R1 * R3 ^ 3) * (f3 ^ 5 * f5 - f1 ^ 5 * f15)) ^ 2 := by
    apply (isUnit_eulerProdPow ℤ (k := 3) (by decide)).mul_left_cancel
    apply ((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 5).mul_left_cancel
    calc f5 ^ 5 * (f3 * (5 * X * f1 * f3 * f5 ^ 2 * f15 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3)) ^ 2)
        = 25 * X ^ 2 * f1 ^ 2 * f3 ^ 2 * f5 ^ 4 * f15 ^ 4 *
            (f3 * f5 ^ 5 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 - 4 * X ^ 2 * (f5 ^ 5 * f3 * (R1 * R3 ^ 3))) := by ring
      _ = 25 * X ^ 2 * f1 ^ 2 * f3 ^ 2 * f5 ^ 4 * f15 ^ 4 *
            (f3 * f5 ^ 5 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 -
             4 * X ^ 2 * (f1 * f15 ^ 5 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2)) := by rw [hw]
      _ = (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 *
            (25 * X ^ 2 * f1 ^ 2 * f3 ^ 2 * f5 ^ 4 * f15 ^ 4 * (f3 * f5 ^ 5 - 4 * X ^ 2 * f1 * f15 ^ 5)) := by ring
      _ = (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 * (f3 * f5 ^ 5 * (f3 ^ 5 * f5 - f1 ^ 5 * f15) ^ 2) := by
            rw [← hsq_eta]
      _ = _ := by ring
  refine eq_of_sq_eq_of_coeff_ne_neg hsq (n := 1) ?_
  have hcL : (5 * (X : ℤ⟦X⟧) * f1 * f3 * f5 ^ 2 * f15 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3)).coeff 1 = 5 := by
    rw [show 5 * (X : ℤ⟦X⟧) * f1 * f3 * f5 ^ 2 * f15 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3) =
        X * (5 * f1 * f3 * f5 ^ 2 * f15 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3)) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
    simp [f1, f3, f5, f15, constantCoeff_eulerProdPow, map_ofNat]
  have hcR : ((1 + X ^ 2 * R1 * R3 ^ 3) * (f3 ^ 5 * f5 - f1 ^ 5 * f15)).coeff 1 = 5 := by
    have hm1 : MatchesUpTo 1 (f3 ^ 5 * f5 - f1 ^ 5 * f15)
        (ztSub 1 (ztMul 1 (ztPow 1 (ztEulerProdPow 1 3) 5) (ztEulerProdPow 1 5))
          (ztMul 1 (ztPow 1 (ztEulerProdPow 1 1) 5) (ztEulerProdPow 1 15))) :=
      matchesUpTo_sub
        (matchesUpTo_mul (matchesUpTo_pow (matchesUpTo_eulerProdPow 1 (by decide)) 5)
          (matchesUpTo_eulerProdPow 1 (by decide)))
        (matchesUpTo_mul (matchesUpTo_pow (matchesUpTo_eulerProdPow 1 (by decide)) 5)
          (matchesUpTo_eulerProdPow 1 (by decide)))
    have h1 : (f3 ^ 5 * f5 - f1 ^ 5 * f15).coeff 1 = 5 := by rw [hm1 1 (by decide)]; decide
    rw [show (1 + (X : ℤ⟦X⟧) ^ 2 * R1 * R3 ^ 3) * (f3 ^ 5 * f5 - f1 ^ 5 * f15) =
        (f3 ^ 5 * f5 - f1 ^ 5 * f15) + X * (X * (R1 * R3 ^ 3 * (f3 ^ 5 * f5 - f1 ^ 5 * f15))) by ring,
      map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, add_zero]
    exact h1
  rw [hcL, hcR]; decide

/-- **Identity 2 (`Γ₀(15)`, weight 4, `Sturm = 8`)**:
`S₁₅ := J₃³ J₅³ / (q J₁³ J₁₅³) - 9 q J₃² J₁₅² / (J₁² J₅²) - 1` satisfies
`S₁₅² - 3 S₁₅ - E₁₅ + 4 + 9 / E₁₅ = 0`. -/
lemma S15_quad_cleared_eta :
    let f1 := eulerProdPow ℤ 1
    let f3 := eulerProdPow ℤ 3
    let f5 := eulerProdPow ℤ 5
    let f15 := eulerProdPow ℤ 15
    let numS : ℤ⟦X⟧ := f3 ^ 3 * f5 ^ 5 - 9 * X ^ 2 * f1 * f3 ^ 2 * f15 ^ 5 - X * f1 ^ 3 * f5 ^ 2 * f15 ^ 3
    let denS : ℤ⟦X⟧ := f1 ^ 3 * f5 ^ 2 * f15 ^ 3
    f3 * f5 ^ 5 * numS ^ 2 - 3 * X * f3 * f5 ^ 5 * denS * numS -
      f3 ^ 2 * f5 ^ 10 * f1 ^ 5 * f5 ^ 4 * f15 +
      4 * X ^ 2 * f3 * f5 ^ 5 * denS ^ 2 +
      9 * X ^ 4 * f1 * f15 ^ 5 * denS ^ 2 = 0 := by
  let ts : List EtaTerm15 := [
    ⟨1,   e15 (-4) 8 8 (-4), false, 0⟩,
    ⟨-18, e15 (-3) 7 3 1, true, 2⟩,
    ⟨81,  e15 (-2) 6 (-2) 6, false, 4⟩,
    ⟨-5,  e15 (-1) 5 5 (-1), true, 1⟩,
    ⟨45,  e15 0 4 0 4, false, 3⟩,
    ⟨8,   e15 2 2 2 2, false, 2⟩,
    ⟨-1,  e15 1 3 7 (-3), true, 0⟩,
    ⟨9,   e15 3 1 (-3) 7, true, 4⟩
  ]
  have h0 := etaSum15_eq_zero 4 ts (by decide) (by decide)
  let C : ℤ⟦X⟧ := eulerProdPow ℤ 1 ^ 4 * eulerProdPow ℤ 3 ^ 0 *
      eulerProdPow ℤ 5 ^ 3 * eulerProdPow ℤ 15 ^ 4
  have hm := congrArg (· * C) h0
  simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_mul,
    add_mul, mul_assoc] at hm
  dsimp only [C] at hm
  simp (discharger := decide) only [etaFormalProd15_mul_clear] at hm
  dsimp only [e15] at hm
  norm_num at hm
  apply (isUnit_eulerProdPow ℤ (k := 3) (by decide)).mul_left_cancel
  rw [mul_zero]
  simp only [eulerProdPow_one]
  linear_combination (eulerProdPow ℤ 5 ^ 4) * hm

/-- **Theorem 2 (`S₁₅ = 1/s₁ - s₁`)** in cleared `ℤ⟦X⟧` form:
`J₁³ J₅² J₁₅³ (1 - q² R₁⁴ R₃²) = R₁² R₃ (J₃³ J₅⁵ - 9 q² J₁ J₃² J₁₅⁵ - q J₁³ J₅² J₁₅³)`. -/
theorem S15_eta_cleared :
    let f1 := eulerProdPow ℤ 1
    let f3 := eulerProdPow ℤ 3
    let f5 := eulerProdPow ℤ 5
    let f15 := eulerProdPow ℤ 15
    let R1 := rogersCF ℤ
    let R3 := R1.expand 3 (by decide)
    f1 ^ 3 * f5 ^ 2 * f15 ^ 3 * (1 - X ^ 2 * R1 ^ 4 * R3 ^ 2) =
      R1 ^ 2 * R3 * (f3 ^ 3 * f5 ^ 5 - 9 * X ^ 2 * f1 * f3 ^ 2 * f15 ^ 5 - X * f1 ^ 3 * f5 ^ 2 * f15 ^ 3) := by
  intro f1 f3 f5 f15 R1 R3
  set numS : ℤ⟦X⟧ := f3 ^ 3 * f5 ^ 5 - 9 * X ^ 2 * f1 * f3 ^ 2 * f15 ^ 5 - X * f1 ^ 3 * f5 ^ 2 * f15 ^ 3
  set denS : ℤ⟦X⟧ := f1 ^ 3 * f5 ^ 2 * f15 ^ 3
  -- First show `qS_act := (1 - X^2 R1^4 R3^2) / (R1^2 R3)` satisfies the EXACT same quadratic!
  have heq11 : (R3 - R1 ^ 3) * (1 + X ^ 2 * R1 * R3 ^ 3) = 3 * X * R1 ^ 2 * R3 ^ 2 := LN_p365_eq11 ℤ
  have hw : f5 ^ 5 * f3 * (R1 * R3 ^ 3) = f1 * f15 ^ 5 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 := by
    simpa [f1, f3, f5, f15, eulerProdPow_one] using level15_eta_W ℤ
  have hq_act : f3 * f5 ^ 5 * (denS * (1 - X ^ 2 * R1 ^ 4 * R3 ^ 2)) ^ 2 -
      3 * X * f3 * f5 ^ 5 * (R1 ^ 2 * R3 * denS) * (denS * (1 - X ^ 2 * R1 ^ 4 * R3 ^ 2)) -
      f3 ^ 2 * f5 ^ 10 * f1 ^ 5 * f5 ^ 4 * f15 * (R1 ^ 2 * R3) ^ 2 +
      4 * X ^ 2 * f3 * f5 ^ 5 * (R1 ^ 2 * R3 * denS) ^ 2 +
      9 * X ^ 4 * f1 * f15 ^ 5 * (R1 ^ 2 * R3 * denS) ^ 2 = 0 := by
    -- Divide out `denS^2`: we need `(f3 f5^5) ((1 - s^2)^2 - 3 s (1 - s^2) + 4 s^2) - (f3 f5^5 / (f1 f15^5)) (f3 f5^5) s^2/X^2 + 9 X^2 f1 f15^5 s^2 = 0`!
    -- Algebraically: from `(1 + v1) * (1 - s1^2) = ...` wait: `(R3 - R1^3)(1 + v1) = 3 s1 R3`,
    -- so `R3^2 - R1^3 R3 = 3 X R1^2 R3^3 / (1 + v1)` -> multiply by `X R1`: `X R1 R3^2 - X R1^4 R3 = ...`!
    -- Even better: `s1 = X R1^2 R3`, `v1 = X^2 R1 R3^3`, so `R3^3 * s1 = X R1^2 R3^4 = R1 R3 * v1 / X`,
    -- and `(1 + v1) (R3 - R1^3) = 3 X R1^2 R3^2` => `(1 + v1) * (v1 - s1^2) = 3 X^2 R1^3 R3^5 = 3 v1 s1`!
    -- Thus `v1 (1 + v1) - (1 + v1) s1^2 = 3 v1 s1`, so `(1 + v1) (1 - s1^2) - (1 + v1) (1 - v1) = 3 v1 s1` -> wait:
    -- `s1^2 - v1 = -3 v1 s1 / (1 + v1)`!
    -- Square `(v1 - s1^2) (1 + v1) = 3 v1 s1`: wait we need `S = 1/s1 - s1`!
    -- Notice `v1 (1/s1 - s1) = v1/s1 - v1 s1` and `(1/s1 - s1)^2 = (1/s1)^2 - 2 + s1^2`!
    -- Wait: from `(1 + v1) (s1^2 - v1) = -3 v1 s1`: divide by `s1`: `(1 + v1) (s1 - v1/s1) = -3 v1`!
    -- Now square `(1 + v1) (1 - s1^2)`: NO, we have `E15 = (1 + v1)^2 / v1`!
    -- Check `E15 (1 - s1^2)^2 - 3 E15 s1 (1 - s1^2) - E15^2 s1^2 + 4 E15 s1^2 + 9 s1^2`:
    -- Substitute `E15 = (1 + v1)^2 / v1`: multiply by `v1^2`:
    --   `v1 (1 + v1)^2 (1 - s1^2)^2 - 3 v1 (1 + v1)^2 s1 (1 - s1^2) - (1 + v1)^4 s1^2 + 4 v1 (1 + v1)^2 s1^2 + 9 v1^2 s1^2`
    --   `= (1 + v1)^2 [ v1 (1 + s1^2)^2 - 3 v1 s1 (1 - s1^2) - (1 + v1)^2 s1^2 ] + 9 v1^2 s1^2`
    --   `= (1 + v1)^2 [ v1 + 2 v1 s1^2 + v1 s1^4 - 3 v1 s1 + 3 v1 s1^3 - s1^2 - 2 v1 s1^2 - v1^2 s1^2 ] + 9 v1^2 s1^2`
    --   `= (1 + v1)^2 [ (v1 - s1^2)(1 - v1 s1^2) - 3 v1 s1 (1 - s1^2) ] + 9 v1^2 s1^2`
    --   wait `(v1 - s1^2) = 3 v1 s1 / (1 + v1)`! Plug in:
    --   `= (1 + v1) * 3 v1 s1 * (1 - v1 s1^2) - 3 v1 s1 (1 + v1)^2 (1 - s1^2) + 9 v1^2 s1^2`
    --   `= 3 v1 s1 [ (1 + v1)(1 - v1 s1^2) - (1 + v1)^2 (1 - s1^2) + 3 v1 s1 ]`
    --   `= 3 v1 s1 [ (1 + v1) (1 - v1 s1^2 - 1 - v1 + s1^2 + v1 s1^2) + 3 v1 s1 ]`
    --   `= 3 v1 s1 [ (1 + v1) (s1^2 - v1) + 3 v1 s1 ] = 3 v1 s1 * 0 = 0`!!
    -- PURE RING FROM `heq11` + `hw`!!
    have hrel : (1 + X ^ 2 * R1 * R3 ^ 3) * (X ^ 2 * R1 * R3 ^ 3 - X ^ 2 * R1 ^ 4 * R3 ^ 2) =
        3 * X ^ 3 * R1 ^ 3 * R3 ^ 4 := by
      linear_combination (X ^ 2 * R1 * R3 ^ 2) * heq11
    apply ((isUnit_eulerProdPow ℤ (k := 1) (by decide)).mul
      ((isUnit_eulerProdPow ℤ (k := 15) (by decide)).pow 5)).mul_left_cancel
    rw [mul_zero]
    set v1 := X ^ 2 * R1 * R3 ^ 3
    set s1 := X * R1 ^ 2 * R3
    have hrel' : (1 + v1) * (v1 - s1 ^ 2) = 3 * v1 * s1 := by
      dsimp only [v1, s1]; linear_combination hrel
    have hw' : f3 * f5 ^ 5 * v1 = X ^ 2 * f1 * f15 ^ 5 * (1 + v1) ^ 2 := by
      dsimp only [v1]; linear_combination X ^ 2 * hw
    -- Multiply by `v1^2` (cancel `X^4 * R1^2 * R3^6` via `s1^2`? Even simpler: cancel `f1 * f15^5` via `hw'`!):
    -- Wait: multiply by `X^4 * R1^2 * R3^6`? `X^4 ≠ 0`, `R1, R3` are units!
    have hv_ne : v1 ^ 2 ≠ 0 := by
      have hX : (X : ℤ⟦X⟧) ≠ 0 := fun h ↦ by simpa using congrArg (PowerSeries.coeff 1) h
      have hR1 : R1 ≠ 0 := fun h ↦ by simpa [R1] using congrArg PowerSeries.constantCoeff h
      have hR3 : R3 ≠ 0 := fun h ↦ by simpa [R3, R1] using congrArg PowerSeries.constantCoeff h
      exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hX) hR1) (pow_ne_zero 3 hR3))
    apply mul_left_cancel₀ hv_ne
    rw [mul_zero]
    have hmain_alg2 : (1 + v1) ^ 2 * (v1 * (1 - s1 ^ 2) ^ 2 - 3 * v1 * s1 * (1 - s1 ^ 2) + 4 * v1 * s1 ^ 2) -
        (1 + v1) ^ 4 * s1 ^ 2 + 9 * v1 ^ 2 * s1 ^ 2 = 0 := by
      have hfac : (1 + v1) ^ 2 * (v1 * (1 - s1 ^ 2) ^ 2 - 3 * v1 * s1 * (1 - s1 ^ 2) + 4 * v1 * s1 ^ 2) -
          (1 + v1) ^ 4 * s1 ^ 2 + 9 * v1 ^ 2 * s1 ^ 2 =
          ((1 + v1) * (1 - v1 * s1 ^ 2) - 3 * v1 * s1) * ((1 + v1) * (v1 - s1 ^ 2) - 3 * v1 * s1) := by ring
      rw [hfac, hrel', sub_self, mul_zero]
    calc v1 ^ 2 * (f1 * f15 ^ 5 *
          (f3 * f5 ^ 5 * (denS * (1 - X ^ 2 * R1 ^ 4 * R3 ^ 2)) ^ 2 -
           3 * X * f3 * f5 ^ 5 * (R1 ^ 2 * R3 * denS) * (denS * (1 - X ^ 2 * R1 ^ 4 * R3 ^ 2)) -
           f3 ^ 2 * f5 ^ 10 * f1 ^ 5 * f5 ^ 4 * f15 * (R1 ^ 2 * R3) ^ 2 +
           4 * X ^ 2 * f3 * f5 ^ 5 * (R1 ^ 2 * R3 * denS) ^ 2 +
           9 * X ^ 4 * f1 * f15 ^ 5 * (R1 ^ 2 * R3 * denS) ^ 2))
        = denS ^ 2 * (f1 * f15 ^ 5) * (f3 * f5 ^ 5 * v1) * v1 *
            ((1 - s1 ^ 2) ^ 2 - 3 * s1 * (1 - s1 ^ 2) + 4 * s1 ^ 2) -
          denS ^ 2 * (f3 * f5 ^ 5 * v1) ^ 2 * (R1 ^ 2 * R3) ^ 2 +
          9 * X ^ 2 * denS ^ 2 * (f1 * f15 ^ 5) ^ 2 * v1 ^ 2 * s1 ^ 2 := by
            dsimp only [denS, s1]; ring
      _ = denS ^ 2 * (f1 * f15 ^ 5) ^ 2 * X ^ 2 *
            ((1 + v1) ^ 2 * (v1 * (1 - s1 ^ 2) ^ 2 - 3 * v1 * s1 * (1 - s1 ^ 2) + 4 * v1 * s1 ^ 2) -
             (1 + v1) ^ 4 * s1 ^ 2 + 9 * v1 ^ 2 * s1 ^ 2) := by
            rw [hw']; dsimp only [s1]; ring
      _ = 0 := by rw [hmain_alg2, mul_zero]
  -- Subtract `hq_act` and `(R1^2 R3)^2 * S15_quad_cleared_eta`:
  have hdiff : f3 * f5 ^ 5 * (denS * (1 - X ^ 2 * R1 ^ 4 * R3 ^ 2) - R1 ^ 2 * R3 * numS) *
      (denS * (1 - X ^ 2 * R1 ^ 4 * R3 ^ 2) + R1 ^ 2 * R3 * numS - 3 * X * R1 ^ 2 * R3 * denS) = 0 := by
    linear_combination hq_act - (R1 ^ 2 * R3) ^ 2 * S15_quad_cleared_eta
  rcases mul_eq_zero.mp hdiff with hL | hR
  · rcases mul_eq_zero.mp hL with hη | hgoal
    · exfalso
      have hcc := congrArg PowerSeries.constantCoeff hη
      simp [f3, f5, constantCoeff_eulerProdPow] at hcc
    · exact sub_eq_zero.mp hgoal
  · exfalso
    have hc0 := congrArg PowerSeries.constantCoeff hR
    simp [denS, numS, f1, f3, f5, f15, R1, R3, constantCoeff_eulerProdPow] at hc0

private lemma fTheta_multisect3_prod (R : Type*) [CommRing R] {a b : ℕ} (hab : a + b = 5) :
    fTheta (-(X ^ (a + 5)) : R⟦X⟧) (-(X ^ (b + 5))) * fTheta (-(X ^ a)) (-(X ^ (b + 10))) *
      fTheta (-(X ^ b)) (-(X ^ (a + 10))) * eulerProdPow R 5 =
    fTheta (-(X ^ a)) (-(X ^ b)) * (eulerProdPow R 15) ^ 3 := by
  have hm : ∀ c : ℕ, qPochhammerInf ((X : R⟦X⟧) ^ c) (X ^ 5) =
      qPochhammerInf (X ^ c) (X ^ 15) * qPochhammerInf (X ^ (c + 5)) (X ^ 15) *
        qPochhammerInf (X ^ (c + 10)) (X ^ 15) := fun c ↦ by
    have h := qPochhammerInf_multisection (a := (X : R⟦X⟧) ^ c) (q := X ^ 5) (by simp) (m := 3) (by decide)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one] at h
    simpa only [← pow_mul, ← pow_add] using h
  unfold fTheta
  have h15 : ∀ m n : ℕ, m + n = 15 → (-(X ^ m) : R⟦X⟧) * -(X ^ n) = X ^ 15 := fun m n h ↦ by
    rw [neg_mul_neg, ← pow_add, h]
  rw [h15 (a + 5) (b + 5) (by omega), h15 a (b + 10) (by omega), h15 b (a + 10) (by omega),
    show (-(X ^ a) : R⟦X⟧) * -(X ^ b) = X ^ 5 by rw [neg_mul_neg, ← pow_add, hab]]
  simp only [neg_neg]
  rw [show qPochhammerInf ((X : R⟦X⟧) ^ 15) (X ^ 15) = eulerProdPow R 15 from rfl,
    show qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) = eulerProdPow R 5 from rfl, hm a, hm b]
  ring

/-- **Book p. 54 product & squares of `u₁ = f(-q⁴,-q¹¹) + q f(-q,-q¹⁴)` and `v₀ = f(-q⁷,-q⁸) - q f(-q²,-q¹³)`**:
`u₁ * v₀ * (1 + q² R₁ R₃³) = J₅² * (1 - q² R₁ R₃³)`. -/
theorem u1_mul_v0_eq :
    let u1 : ℤ⟦X⟧ := fTheta (-(X ^ 4)) (-(X ^ 11)) + X * fTheta (-X) (-(X ^ 14))
    let v0 : ℤ⟦X⟧ := fTheta (-(X ^ 7)) (-(X ^ 8)) - X * fTheta (-(X ^ 2)) (-(X ^ 13))
    let R1 := rogersCF ℤ
    let R3 := R1.expand 3 (by decide)
    u1 * v0 * (1 + X ^ 2 * R1 * R3 ^ 3) = (eulerProdPow ℤ 5) ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3) := by
  intro u1 v0 R1 R3
  set A := fTheta (-(X ^ 7) : ℤ⟦X⟧) (-(X ^ 8))
  set B := X * fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 13))
  set C := fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 11))
  set D := X * fTheta (-X : ℤ⟦X⟧) (-(X ^ 14))
  set G1 := rogersG ℤ; set H1 := rogersH ℤ
  set G3 := G1.expand 3 (by decide); set H3 := H1.expand 3 (by decide)
  set f1 := eulerProd ℤ; set f3 := eulerProdPow ℤ 3
  set f5 := eulerProdPow ℤ 5; set f15 := eulerProdPow ℤ 15
  have hRG1 : R1 * G1 = H1 := rogersCF_eq_rogersH_div_rogersG ℤ
  have hRG3 : R3 * G3 = H3 := by simpa only [map_mul] using congrArg (PowerSeries.expand 3 (by decide)) hRG1
  have hGH1 : G1 * H1 * f1 = f5 := rogersG_mul_rogersH_mul_eulerProd ℤ
  have hGH3 : G3 * H3 * f3 = f15 := by
    simpa only [map_mul, f1, f5, expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] using congrArg (PowerSeries.expand 3 (by decide)) hGH1
  have hf3_12 : fTheta (-(X ^ 3) : ℤ⟦X⟧) (-(X ^ 12)) = f3 * H3 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg_one_four ℤ)
    rw [expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, PowerSeries.expand_X,
      map_mul, ← eulerProdPow_eq_expand ℤ (k := 3) (by decide), ← pow_mul] at h; exact h
  have hf6_9 : fTheta (-(X ^ 6) : ℤ⟦X⟧) (-(X ^ 9)) = f3 * G3 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg_two_three ℤ)
    rw [expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, map_pow, PowerSeries.expand_X,
      map_mul, ← eulerProdPow_eq_expand ℤ (k := 3) (by decide), ← pow_mul, ← pow_mul] at h; exact h
  have hAB_sum : R1 * (A + B) = f5 := by
    apply (isUnit_of_constantCoeff_eq_one (by simp [f1, G1, constantCoeff_rogersG] : (f1 * G1).constantCoeff = 1)).mul_left_cancel
    have h := LN_p054_mod_cub1_cleared ℤ
    rw [fTheta_neg_one_four, fTheta_neg_two_three, ← rogersCF_eq_rogersH_div_rogersG ℤ] at h
    linear_combination h
  have hCD_diff : C - D = R1 * f5 := by
    apply (isUnit_of_constantCoeff_eq_one (by simp [f1, G1, constantCoeff_rogersG] : (f1 * G1).constantCoeff = 1)).mul_left_cancel
    have h := LN_p054_mod_cub3_cleared ℤ
    rw [fTheta_neg_one_four, fTheta_neg_two_three, ← rogersCF_eq_rogersH_div_rogersG ℤ] at h
    linear_combination h
  have hAB_prod : (1 + X ^ 2 * R1 * R3 ^ 3) * (A * B) = X * R3 * f5 ^ 2 := by
    have h1 : A * B * H1 = X * f15 ^ 2 * G3 := by
      apply (isUnit_of_constantCoeff_eq_one (by simp [f3, H3, H1, f5, constantCoeff_rogersH] : (f3 * H3 * f5).constantCoeff = 1)).mul_right_cancel
      have hp := fTheta_multisect3_prod ℤ (a := 2) (b := 3) rfl
      rw [hf3_12, fTheta_neg_two_three] at hp
      calc A * B * H1 * (f3 * H3 * f5) = X * H1 * (A * fTheta (-(X ^ 2)) (-(X ^ 13)) * (f3 * H3) * f5) := by dsimp [A, B]; ring
        _ = X * (G1 * H1 * f1) * f15 ^ 2 * f15 := by rw [hp]; ring
        _ = X * f15 ^ 2 * G3 * (f3 * H3 * f5) := by rw [hGH1, ← hGH3]; ring
    apply (isUnit_of_constantCoeff_eq_one
      (by simp [G1, H1, G3, f1, f3, f15, constantCoeff_rogersG, constantCoeff_rogersH] : (G1 * H1 * G3 ^ 3 * f1 * f3 * f15).constantCoeff = 1)).mul_left_cancel
    calc _ = ((G1 * G3 ^ 3 + X ^ 2 * ((R1 * G1) * (R3 * G3) ^ 3)) * f1 * f3 * f15) * (A * B * H1) := by ring
      _ = f5 ^ 3 * (X * f15 ^ 2 * G3) := by rw [hRG1, hRG3, h1, level15_rogersG_cube_identity ℤ]
      _ = X * (G1 * H1 * f1) * (G3 * (R3 * G3) * f3) * f15 * G3 * f5 ^ 2 := by rw [hRG3, hGH1, hGH3]; ring
      _ = _ := by ring
  have hCD_prod : (1 + X ^ 2 * R1 * R3 ^ 3) * (C * D) = X * R1 * R3 ^ 2 * f5 ^ 2 := by
    have h1 : C * D * G1 = X * f15 ^ 2 * H3 := by
      apply (isUnit_of_constantCoeff_eq_one (by simp [f3, G3, G1, f5, constantCoeff_rogersG] : (f3 * G3 * f5).constantCoeff = 1)).mul_right_cancel
      have hp : C * fTheta (-X : ℤ⟦X⟧) (-(X ^ 14)) * fTheta (-(X ^ 6)) (-(X ^ 9)) * f5 =
          fTheta (-X) (-(X ^ 4)) * f15 ^ 3 := by
        have h := fTheta_multisect3_prod ℤ (a := 1) (b := 4) rfl
        simp only [pow_one] at h; linear_combination h
      rw [hf6_9, fTheta_neg_one_four] at hp
      calc C * D * G1 * (f3 * G3 * f5) = X * G1 * (C * fTheta (-X) (-(X ^ 14)) * (f3 * G3) * f5) := by dsimp [C, D]; ring
        _ = X * (G1 * H1 * f1) * f15 ^ 2 * f15 := by rw [hp]; ring
        _ = X * f15 ^ 2 * H3 * (f3 * G3 * f5) := by rw [hGH1, ← hGH3]; ring
    apply (isUnit_of_constantCoeff_eq_one
      (by simp [G1, G3, f1, f3, f15, constantCoeff_rogersG] : (G1 ^ 2 * G3 ^ 3 * f1 * f3 * f15).constantCoeff = 1)).mul_left_cancel
    calc _ = ((G1 * G3 ^ 3 + X ^ 2 * ((R1 * G1) * (R3 * G3) ^ 3)) * f1 * f3 * f15) * (C * D * G1) := by ring
      _ = f5 ^ 3 * (X * f15 ^ 2 * H3) := by rw [hRG1, hRG3, h1, level15_rogersG_cube_identity ℤ]
      _ = X * (G1 * (R1 * G1) * f1) * (G3 * (R3 * G3) * f3) * f15 * (R3 * G3) * f5 ^ 2 := by rw [hRG1, hRG3, hGH1, hGH3]; ring
      _ = _ := by ring
  have hv0_sq : R1 ^ 2 * (1 + X ^ 2 * R1 * R3 ^ 3) * v0 ^ 2 =
      f5 ^ 2 * ((1 + X ^ 2 * R1 * R3 ^ 3) - 4 * X * R1 ^ 2 * R3) := by
    calc R1 ^ 2 * (1 + X ^ 2 * R1 * R3 ^ 3) * v0 ^ 2
        = (1 + X ^ 2 * R1 * R3 ^ 3) * (R1 * (A + B)) ^ 2 - 4 * R1 ^ 2 * ((1 + X ^ 2 * R1 * R3 ^ 3) * (A * B)) := by
            dsimp only [v0, A, B]; ring
      _ = _ := by rw [hAB_sum, hAB_prod]; ring
  have hu1_sq : (1 + X ^ 2 * R1 * R3 ^ 3) * u1 ^ 2 =
      R1 * f5 ^ 2 * (R1 * (1 + X ^ 2 * R1 * R3 ^ 3) + 4 * X * R3 ^ 2) := by
    calc (1 + X ^ 2 * R1 * R3 ^ 3) * u1 ^ 2
        = (1 + X ^ 2 * R1 * R3 ^ 3) * (C - D) ^ 2 + 4 * ((1 + X ^ 2 * R1 * R3 ^ 3) * (C * D)) := by
            dsimp only [u1, C, D]; ring
      _ = _ := by rw [hCD_diff, hCD_prod]; ring
  have hsq : (u1 * v0 * (1 + X ^ 2 * R1 * R3 ^ 3)) ^ 2 =
      (f5 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3)) ^ 2 := by
    apply (isUnit_of_constantCoeff_eq_one (by simp [R1] : (R1 ^ 2).constantCoeff = 1)).mul_left_cancel
    have heq11 := LN_p365_eq11 ℤ
    calc R1 ^ 2 * (u1 * v0 * (1 + X ^ 2 * R1 * R3 ^ 3)) ^ 2
        = (R1 ^ 2 * (1 + X ^ 2 * R1 * R3 ^ 3) * v0 ^ 2) * ((1 + X ^ 2 * R1 * R3 ^ 3) * u1 ^ 2) := by ring
      _ = f5 ^ 2 * ((1 + X ^ 2 * R1 * R3 ^ 3) - 4 * X * R1 ^ 2 * R3) *
            (R1 * f5 ^ 2 * (R1 * (1 + X ^ 2 * R1 * R3 ^ 3) + 4 * X * R3 ^ 2)) := by rw [hv0_sq, hu1_sq]
      _ = R1 ^ 2 * (f5 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3)) ^ 2 +
            4 * X * R1 * R3 * f5 ^ 4 * ((R3 - R1 ^ 3) * (1 + X ^ 2 * R1 * R3 ^ 3) - 3 * X * R1 ^ 2 * R3 ^ 2) := by ring
      _ = R1 ^ 2 * (f5 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3)) ^ 2 := by rw [heq11, sub_self, mul_zero, add_zero]
  refine eq_of_sq_eq_of_coeff_ne_neg hsq (n := 0) ?_
  have hcc1 : (fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 11))).constantCoeff = 1 :=
    constantCoeff_fTheta_eq_one (by simp) (by simp)
  have hcc2 : (fTheta (-(X ^ 7) : ℤ⟦X⟧) (-(X ^ 8))).constantCoeff = 1 :=
    constantCoeff_fTheta_eq_one (by simp) (by simp)
  simp [PowerSeries.coeff_zero_eq_constantCoeff, u1, v0, f5, hcc1, hcc2,
    constantCoeff_eulerProdPow ℤ (by decide : (5 : ℕ) ≠ 0)]

/-- **Identity 3 (`Γ₀(15)`, weight 4, `Sturm = 8`)**:
`(6 A - B)² = 25 (S₁₅² + 4)`, where `A = J₃⁴ / (J₁ J₅ J₁₅²)`, `B = J₁⁴ / (J₃ J₅² J₁₅)`. -/
lemma sixA_sub_B_sq_cleared_eta :
    let f1 := eulerProdPow ℤ 1
    let f3 := eulerProdPow ℤ 3
    let f5 := eulerProdPow ℤ 5
    let f15 := eulerProdPow ℤ 15
    let numS : ℤ⟦X⟧ := f3 ^ 3 * f5 ^ 5 - 9 * X ^ 2 * f1 * f3 ^ 2 * f15 ^ 5 - X * f1 ^ 3 * f5 ^ 2 * f15 ^ 3
    let denS : ℤ⟦X⟧ := f1 ^ 3 * f5 ^ 2 * f15 ^ 3
    f1 ^ 4 * f15 ^ 2 * (6 * f3 ^ 5 * f5 - f1 ^ 5 * f15) ^ 2 =
      25 * f3 ^ 2 * (numS ^ 2 + 4 * X ^ 2 * denS ^ 2) := by
  let ts : List EtaTerm15 := [
    ⟨36,    e15 0 10 0 (-2), false, 0⟩,
    ⟨-12,   e15 5 5 (-1) (-1), true, 0⟩,
    ⟨1,     e15 10 0 (-2) 0, false, 0⟩,
    ⟨-25,   e15 (-4) 8 8 (-4), false, 0⟩,
    ⟨450,   e15 (-3) 7 3 1, true, 2⟩,
    ⟨50,    e15 (-1) 5 5 (-1), true, 1⟩,
    ⟨-2025, e15 (-2) 6 (-2) 6, false, 4⟩,
    ⟨-450,  e15 0 4 0 4, false, 3⟩,
    ⟨-125,  e15 2 2 2 2, false, 2⟩
  ]
  have h0 := etaSum15_eq_zero 4 ts (by decide) (by decide)
  let C : ℤ⟦X⟧ := eulerProdPow ℤ 1 ^ 4 * eulerProdPow ℤ 3 ^ 0 *
      eulerProdPow ℤ 5 ^ 2 * eulerProdPow ℤ 15 ^ 4
  have hm := congrArg (· * C) h0
  simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_mul,
    add_mul, mul_assoc] at hm
  dsimp only [C] at hm
  simp (discharger := decide) only [etaFormalProd15_mul_clear] at hm
  dsimp only [e15] at hm
  norm_num at hm
  simp only [eulerProdPow_one]
  linear_combination hm

/-- **Theorem 3 (`u₀ v₀ - q u₁ v₂ = J₁²`)** in `ℤ⟦X⟧`! -/
theorem u0v0_sub_qu1v2_eq :
    let u0 : ℤ⟦X⟧ := fTheta (-(X ^ 6)) (-(X ^ 9))
    let u1 : ℤ⟦X⟧ := fTheta (-(X ^ 4)) (-(X ^ 11)) + X * fTheta (-X) (-(X ^ 14))
    let v2 : ℤ⟦X⟧ := fTheta (-(X ^ 3)) (-(X ^ 12))
    let v0 : ℤ⟦X⟧ := fTheta (-(X ^ 7)) (-(X ^ 8)) - X * fTheta (-(X ^ 2)) (-(X ^ 13))
    u0 * v0 - X * u1 * v2 = (eulerProdPow ℤ 1) ^ 2 := by
  intro u0 u1 v2 v0
  set f1 := eulerProdPow ℤ 1; set f3 := eulerProdPow ℤ 3
  set f5 := eulerProdPow ℤ 5; set f15 := eulerProdPow ℤ 15
  set R1 := rogersCF ℤ; set R3 := R1.expand 3 (by decide)
  set G1 := rogersG ℤ; set H1 := rogersH ℤ
  set G3 := G1.expand 3 (by decide); set H3 := H1.expand 3 (by decide)
  have hRG1 : R1 * G1 = H1 := rogersCF_eq_rogersH_div_rogersG ℤ
  have hRG3 : R3 * G3 = H3 := by simpa only [map_mul] using congrArg (PowerSeries.expand 3 (by decide)) hRG1
  have hGH1 : G1 * H1 * f1 = f5 := by simpa [f1, eulerProdPow_one] using rogersG_mul_rogersH_mul_eulerProd ℤ
  have hGH3 : G3 * H3 * f3 = f15 := by
    simpa only [map_mul, f1, f5, eulerProdPow_one, expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] using congrArg (PowerSeries.expand 3 (by decide)) hGH1
  have hu0 : u0 = f3 * G3 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg_two_three ℤ)
    rw [expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, map_pow, PowerSeries.expand_X,
      map_mul, ← eulerProdPow_eq_expand ℤ (k := 3) (by decide), ← pow_mul, ← pow_mul] at h; exact h
  have hv2 : v2 = f3 * H3 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg_one_four ℤ)
    rw [expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, PowerSeries.expand_X,
      map_mul, ← eulerProdPow_eq_expand ℤ (k := 3) (by decide), ← pow_mul] at h; exact h
  have hu0v2 : u0 * v2 = f3 * f15 := by rw [hu0, hv2]; linear_combination f3 * hGH3
  have hv2_R3 : v2 = R3 * u0 := by rw [hu0, hv2, ← hRG3]; ring
  -- Express `(u0 v0 - X u1 v2)^2` in terms of `1 + X^2 R1^4 R3^2` and `1 - X^2 R1 R3^3`!
  set A := fTheta (-(X ^ 7) : ℤ⟦X⟧) (-(X ^ 8))
  set B := X * fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 13))
  set C := fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 11))
  set D := X * fTheta (-X : ℤ⟦X⟧) (-(X ^ 14))
  have hAB_sum : R1 * (A + B) = f5 := by
    apply (isUnit_of_constantCoeff_eq_one (by simp [f1, G1, eulerProdPow_one, constantCoeff_rogersG] : (f1 * G1).constantCoeff = 1)).mul_left_cancel
    have h := LN_p054_mod_cub1_cleared ℤ
    rw [fTheta_neg_one_four, fTheta_neg_two_three, ← rogersCF_eq_rogersH_div_rogersG ℤ, ← eulerProdPow_one] at h; linear_combination h
  have hCD_diff : C - D = R1 * f5 := by
    apply (isUnit_of_constantCoeff_eq_one (by simp [f1, G1, eulerProdPow_one, constantCoeff_rogersG] : (f1 * G1).constantCoeff = 1)).mul_left_cancel
    have h := LN_p054_mod_cub3_cleared ℤ
    rw [fTheta_neg_one_four, fTheta_neg_two_three, ← rogersCF_eq_rogersH_div_rogersG ℤ, ← eulerProdPow_one] at h; linear_combination h
  have hAB_prod : (1 + X ^ 2 * R1 * R3 ^ 3) * (A * B) = X * R3 * f5 ^ 2 := by
    have h1 : A * B * H1 = X * f15 ^ 2 * G3 := by
      apply (isUnit_of_constantCoeff_eq_one (by simp [f3, H3, H1, f5, constantCoeff_rogersH] : (f3 * H3 * f5).constantCoeff = 1)).mul_right_cancel
      have hp := fTheta_multisect3_prod ℤ (a := 2) (b := 3) rfl
      rw [show fTheta (-(X ^ 3) : ℤ⟦X⟧) (-(X ^ 12)) = f3 * H3 from hv2, fTheta_neg_two_three,
        ← eulerProdPow_one] at hp
      calc A * B * H1 * (f3 * H3 * f5) = X * H1 * (A * fTheta (-(X ^ 2)) (-(X ^ 13)) * (f3 * H3) * f5) := by dsimp [A, B]; ring
        _ = X * (G1 * H1 * f1) * f15 ^ 2 * f15 := by rw [hp]; ring
        _ = X * f15 ^ 2 * G3 * (f3 * H3 * f5) := by rw [hGH1, ← hGH3]; ring
    apply (isUnit_of_constantCoeff_eq_one
      (by simp [G1, H1, G3, f1, f3, f15, eulerProdPow_one, constantCoeff_rogersG, constantCoeff_rogersH] : (G1 * H1 * G3 ^ 3 * f1 * f3 * f15).constantCoeff = 1)).mul_left_cancel
    calc _ = ((G1 * G3 ^ 3 + X ^ 2 * ((R1 * G1) * (R3 * G3) ^ 3)) * f1 * f3 * f15) * (A * B * H1) := by ring
      _ = f5 ^ 3 * (X * f15 ^ 2 * G3) := by
            rw [hRG1, hRG3, h1, show f1 = eulerProd ℤ from eulerProdPow_one ℤ, level15_rogersG_cube_identity ℤ]
      _ = X * (G1 * H1 * f1) * (G3 * (R3 * G3) * f3) * f15 * G3 * f5 ^ 2 := by rw [hRG3, hGH1, hGH3]; ring
      _ = _ := by ring
  have hCD_prod : (1 + X ^ 2 * R1 * R3 ^ 3) * (C * D) = X * R1 * R3 ^ 2 * f5 ^ 2 := by
    have h1 : C * D * G1 = X * f15 ^ 2 * H3 := by
      apply (isUnit_of_constantCoeff_eq_one (by simp [f3, G3, G1, f5, constantCoeff_rogersG] : (f3 * G3 * f5).constantCoeff = 1)).mul_right_cancel
      have hp : C * fTheta (-X : ℤ⟦X⟧) (-(X ^ 14)) * fTheta (-(X ^ 6)) (-(X ^ 9)) * f5 =
          fTheta (-X) (-(X ^ 4)) * f15 ^ 3 := by
        have h := fTheta_multisect3_prod ℤ (a := 1) (b := 4) rfl
        simp only [pow_one] at h; linear_combination h
      rw [show fTheta (-(X ^ 6) : ℤ⟦X⟧) (-(X ^ 9)) = f3 * G3 from hu0, fTheta_neg_one_four,
        ← eulerProdPow_one] at hp
      calc C * D * G1 * (f3 * G3 * f5) = X * G1 * (C * fTheta (-X) (-(X ^ 14)) * (f3 * G3) * f5) := by dsimp [C, D]; ring
        _ = X * (G1 * H1 * f1) * f15 ^ 2 * f15 := by rw [hp]; ring
        _ = X * f15 ^ 2 * H3 * (f3 * G3 * f5) := by rw [hGH1, ← hGH3]; ring
    apply (isUnit_of_constantCoeff_eq_one
      (by simp [G1, G3, f1, f3, f15, eulerProdPow_one, constantCoeff_rogersG] : (G1 ^ 2 * G3 ^ 3 * f1 * f3 * f15).constantCoeff = 1)).mul_left_cancel
    calc _ = ((G1 * G3 ^ 3 + X ^ 2 * ((R1 * G1) * (R3 * G3) ^ 3)) * f1 * f3 * f15) * (C * D * G1) := by ring
      _ = f5 ^ 3 * (X * f15 ^ 2 * H3) := by
            rw [hRG1, hRG3, h1, show f1 = eulerProd ℤ from eulerProdPow_one ℤ, level15_rogersG_cube_identity ℤ]
      _ = X * (G1 * (R1 * G1) * f1) * (G3 * (R3 * G3) * f3) * f15 * (R3 * G3) * f5 ^ 2 := by rw [hRG1, hRG3, hGH1, hGH3]; ring
      _ = _ := by ring
  have hsq_alg : R1 ^ 2 * R3 * (1 + X ^ 2 * R1 * R3 ^ 3) * (u0 * v0 - X * u1 * v2) ^ 2 =
      f3 * f15 * f5 ^ 2 * ((1 + X ^ 2 * R1 * R3 ^ 3) * (1 + X ^ 2 * R1 ^ 4 * R3 ^ 2) -
        6 * X * R1 ^ 2 * R3 * (1 - X ^ 2 * R1 * R3 ^ 3)) := by
    have hv0_sq : R1 ^ 2 * (1 + X ^ 2 * R1 * R3 ^ 3) * v0 ^ 2 =
        f5 ^ 2 * ((1 + X ^ 2 * R1 * R3 ^ 3) - 4 * X * R1 ^ 2 * R3) := by
      calc R1 ^ 2 * (1 + X ^ 2 * R1 * R3 ^ 3) * v0 ^ 2
          = (1 + X ^ 2 * R1 * R3 ^ 3) * (R1 * (A + B)) ^ 2 - 4 * R1 ^ 2 * ((1 + X ^ 2 * R1 * R3 ^ 3) * (A * B)) := by
              dsimp only [v0, A, B]; ring
        _ = _ := by rw [hAB_sum, hAB_prod]; ring
    have hu1_sq : (1 + X ^ 2 * R1 * R3 ^ 3) * u1 ^ 2 =
        R1 * f5 ^ 2 * (R1 * (1 + X ^ 2 * R1 * R3 ^ 3) + 4 * X * R3 ^ 2) := by
      calc (1 + X ^ 2 * R1 * R3 ^ 3) * u1 ^ 2
          = (1 + X ^ 2 * R1 * R3 ^ 3) * (C - D) ^ 2 + 4 * ((1 + X ^ 2 * R1 * R3 ^ 3) * (C * D)) := by
              dsimp only [u1, C, D]; ring
        _ = _ := by rw [hCD_diff, hCD_prod]; ring
    have huv : u1 * v0 * (1 + X ^ 2 * R1 * R3 ^ 3) = f5 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3) := u1_mul_v0_eq
    calc R1 ^ 2 * R3 * (1 + X ^ 2 * R1 * R3 ^ 3) * (u0 * v0 - X * u1 * v2) ^ 2
        = (u0 * (R3 * u0)) * (R1 ^ 2 * (1 + X ^ 2 * R1 * R3 ^ 3) * v0 ^ 2) +
          X ^ 2 * R1 ^ 2 * R3 * v2 ^ 2 * ((1 + X ^ 2 * R1 * R3 ^ 3) * u1 ^ 2) -
          2 * X * R1 ^ 2 * R3 * (u0 * v2) * (u1 * v0 * (1 + X ^ 2 * R1 * R3 ^ 3)) := by ring
      _ = (u0 * v2) * (f5 ^ 2 * ((1 + X ^ 2 * R1 * R3 ^ 3) - 4 * X * R1 ^ 2 * R3)) +
          X ^ 2 * R1 ^ 2 * R3 * (R3 * (u0 * v2)) * (R1 * f5 ^ 2 * (R1 * (1 + X ^ 2 * R1 * R3 ^ 3) + 4 * X * R3 ^ 2)) -
          2 * X * R1 ^ 2 * R3 * (u0 * v2) * (f5 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3)) := by
            rw [hv0_sq, hu1_sq, huv, show R3 * u0 = v2 from hv2_R3.symm,
              show v2 ^ 2 = R3 * (u0 * v2) by rw [hv2_R3]; ring]
      _ = _ := by rw [hu0v2]; ring
  -- Now prove `1/s1 + s1 = (6 A - B) / 5` (cleared):
  have hs_plus : 5 * f1 * f3 * f5 ^ 2 * f15 ^ 2 * (1 + X ^ 2 * R1 ^ 4 * R3 ^ 2) =
      R1 ^ 2 * R3 * (6 * f3 ^ 5 * f5 - f1 ^ 5 * f15) := by
    have hS := S15_eta_cleared
    have h6 := sixA_sub_B_sq_cleared_eta
    have hsq_p : (5 * f1 * f3 * f5 ^ 2 * f15 ^ 2 * (1 + X ^ 2 * R1 ^ 4 * R3 ^ 2)) ^ 2 =
        (R1 ^ 2 * R3 * (6 * f3 ^ 5 * f5 - f1 ^ 5 * f15)) ^ 2 := by
      apply (isUnit_of_constantCoeff_eq_one
        (by simp [f1, f15, constantCoeff_eulerProdPow] : (f1 ^ 4 * f15 ^ 2).constantCoeff = 1)).mul_left_cancel
      calc f1 ^ 4 * f15 ^ 2 * (5 * f1 * f3 * f5 ^ 2 * f15 ^ 2 * (1 + X ^ 2 * R1 ^ 4 * R3 ^ 2)) ^ 2
          = 25 * f3 ^ 2 * ((f1 ^ 3 * f5 ^ 2 * f15 ^ 3 * (1 - X ^ 2 * R1 ^ 4 * R3 ^ 2)) ^ 2 +
              4 * X ^ 2 * (R1 ^ 2 * R3) ^ 2 * (f1 ^ 3 * f5 ^ 2 * f15 ^ 3) ^ 2) := by ring
        _ = (R1 ^ 2 * R3) ^ 2 * (25 * f3 ^ 2 *
              ((f3 ^ 3 * f5 ^ 5 - 9 * X ^ 2 * f1 * f3 ^ 2 * f15 ^ 5 - X * f1 ^ 3 * f5 ^ 2 * f15 ^ 3) ^ 2 +
                4 * X ^ 2 * (f1 ^ 3 * f5 ^ 2 * f15 ^ 3) ^ 2)) := by rw [hS]; ring
        _ = (R1 ^ 2 * R3) ^ 2 * (f1 ^ 4 * f15 ^ 2 * (6 * f3 ^ 5 * f5 - f1 ^ 5 * f15) ^ 2) := by rw [← h6]
        _ = _ := by ring
    refine eq_of_sq_eq_of_coeff_ne_neg hsq_p (n := 0) ?_
    simp [PowerSeries.coeff_zero_eq_constantCoeff, f1, f3, f5, f15, R1, R3,
      constantCoeff_rogersCF, PowerSeries.constantCoeff_expand, map_ofNat]
  -- Combine `hsq_alg`, `hs_plus`, and `xi1_eta_cleared` to get `(u0 v0 - X u1 v2)^2 = (f1^2)^2`!
  have hsq_final : (u0 * v0 - X * u1 * v2) ^ 2 = (f1 ^ 2) ^ 2 := by
    have h5ne : (5 : ℤ⟦X⟧) ≠ 0 := fun hc ↦ by
      have := congrArg PowerSeries.constantCoeff hc; simp [map_ofNat] at this
    have hu_cc : (f1 * f3 * f5 ^ 2 * f15 ^ 2 * (R1 ^ 2 * R3 * (1 + X ^ 2 * R1 * R3 ^ 3))).constantCoeff = 1 := by
      simp [f1, f3, f5, f15, R1, R3, constantCoeff_rogersCF, PowerSeries.constantCoeff_expand]
    have hu_ne : f1 * f3 * f5 ^ 2 * f15 ^ 2 * (R1 ^ 2 * R3 * (1 + X ^ 2 * R1 * R3 ^ 3)) ≠ 0 :=
      (isUnit_of_constantCoeff_eq_one hu_cc).ne_zero
    apply mul_left_cancel₀ (mul_ne_zero h5ne hu_ne)
    have hxi := xi1_eta_cleared
    calc 5 * (f1 * f3 * f5 ^ 2 * f15 ^ 2 * (R1 ^ 2 * R3 * (1 + X ^ 2 * R1 * R3 ^ 3))) *
          (u0 * v0 - X * u1 * v2) ^ 2
        = (5 * f1 * f3 * f5 ^ 2 * f15 ^ 2) *
            (R1 ^ 2 * R3 * (1 + X ^ 2 * R1 * R3 ^ 3) * (u0 * v0 - X * u1 * v2) ^ 2) := by ring
      _ = (5 * f1 * f3 * f5 ^ 2 * f15 ^ 2) *
            (f3 * f15 * f5 ^ 2 * ((1 + X ^ 2 * R1 * R3 ^ 3) * (1 + X ^ 2 * R1 ^ 4 * R3 ^ 2) -
              6 * X * R1 ^ 2 * R3 * (1 - X ^ 2 * R1 * R3 ^ 3))) := by rw [hsq_alg]
      _ = f3 * f15 * f5 ^ 2 * (1 + X ^ 2 * R1 * R3 ^ 3) *
            (5 * f1 * f3 * f5 ^ 2 * f15 ^ 2 * (1 + X ^ 2 * R1 ^ 4 * R3 ^ 2)) -
          6 * f3 * f15 * f5 ^ 2 * (R1 ^ 2 * R3) *
            (5 * X * f1 * f3 * f5 ^ 2 * f15 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3)) := by ring
      _ = f3 * f15 * f5 ^ 2 * (1 + X ^ 2 * R1 * R3 ^ 3) *
            (R1 ^ 2 * R3 * (6 * f3 ^ 5 * f5 - f1 ^ 5 * f15)) -
          6 * f3 * f15 * f5 ^ 2 * (R1 ^ 2 * R3) *
            ((1 + X ^ 2 * R1 * R3 ^ 3) * (f3 ^ 5 * f5 - f1 ^ 5 * f15)) := by rw [hs_plus, hxi]
      _ = _ := by ring
  refine eq_of_sq_eq_of_coeff_ne_neg hsq_final (n := 0) ?_
  have hcc1 : (fTheta (-(X ^ 6) : ℤ⟦X⟧) (-(X ^ 9))).constantCoeff = 1 :=
    constantCoeff_fTheta_eq_one (by simp) (by simp)
  have hcc2 : (fTheta (-(X ^ 7) : ℤ⟦X⟧) (-(X ^ 8))).constantCoeff = 1 :=
    constantCoeff_fTheta_eq_one (by simp) (by simp)
  simp [PowerSeries.coeff_zero_eq_constantCoeff, u0, v0, f1, hcc1, hcc2]

/-- **Identity 4 (`Γ₀(15)`, weight 4, `Sturm = 8`)**:
`(1 + 4 J₃⁵ J₅ / (J₁⁵ J₁₅)) * (1 - 4 / E₁₅) = 5 (1 + 2 q J₃² J₁₅² / (J₁² J₅²))²`. -/
lemma R0_sq_xi1_sq_cleared_eta :
    let f1 := eulerProdPow ℤ 1
    let f3 := eulerProdPow ℤ 3
    let f5 := eulerProdPow ℤ 5
    let f15 := eulerProdPow ℤ 15
    (f1 ^ 5 * f15 + 4 * f3 ^ 5 * f5) * (f3 * f5 ^ 5 - 4 * X ^ 2 * f1 * f15 ^ 5) =
      5 * f1 * f3 * f5 * f15 * (f1 ^ 2 * f5 ^ 2 + 2 * X * f3 ^ 2 * f15 ^ 2) ^ 2 := by
  let ts : List EtaTerm15 := [
    ⟨1,  e15 (-3) 7 3 1, true, 2⟩,
    ⟨-1, e15 3 1 (-3) 7, true, 4⟩,
    ⟨-4, e15 (-2) 6 (-2) 6, false, 4⟩,
    ⟨-1, e15 2 2 2 2, false, 2⟩,
    ⟨-5, e15 0 4 0 4, false, 3⟩,
    ⟨-5, e15 (-2) 6 (-2) 6, false, 4⟩
  ]
  have h0 := etaSum15_eq_zero 4 ts (by decide) (by decide)
  let C : ℤ⟦X⟧ := eulerProdPow ℤ 1 ^ 3 * eulerProdPow ℤ 3 ^ 0 *
      eulerProdPow ℤ 5 ^ 3 * eulerProdPow ℤ 15 ^ 0
  have hm := congrArg (· * C) h0
  simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_mul,
    add_mul, mul_assoc] at hm
  dsimp only [C] at hm
  simp (discharger := decide) only [etaFormalProd15_mul_clear] at hm
  dsimp only [e15] at hm
  norm_num at hm
  have hX2 : (X : ℤ⟦X⟧) ^ 2 ≠ 0 := fun hc ↦ by
    have := congrArg (PowerSeries.coeff 2) hc; simp at this
  apply mul_left_cancel₀ hX2
  apply ((isUnit_eulerProdPow ℤ (k := 3) (by decide)).mul
    (isUnit_eulerProdPow ℤ (k := 15) (by decide))).mul_left_cancel
  simp only [eulerProdPow_one]
  linear_combination 4 * hm

/-- **Theorem 4 (`(u₀ v₀ + q u₁ v₂) ξ₁ = J₁² (1 + 2 q J₃² J₁₅² / (J₁² J₅²))`)** in cleared `ℤ⟦X⟧` form:
`(u₀ v₀ + q u₁ v₂) (1 - q² R₁ R₃³) J₅² = (1 + q² R₁ R₃³) (J₁² J₅² + 2 q J₃² J₁₅²)`. -/
theorem R0_mul_xi1_cleared :
    let u0 : ℤ⟦X⟧ := fTheta (-(X ^ 6)) (-(X ^ 9))
    let u1 : ℤ⟦X⟧ := fTheta (-(X ^ 4)) (-(X ^ 11)) + X * fTheta (-X) (-(X ^ 14))
    let v2 : ℤ⟦X⟧ := fTheta (-(X ^ 3)) (-(X ^ 12))
    let v0 : ℤ⟦X⟧ := fTheta (-(X ^ 7)) (-(X ^ 8)) - X * fTheta (-(X ^ 2)) (-(X ^ 13))
    let f1 := eulerProdPow ℤ 1
    let f3 := eulerProdPow ℤ 3
    let f5 := eulerProdPow ℤ 5
    let f15 := eulerProdPow ℤ 15
    let R1 := rogersCF ℤ
    let R3 := R1.expand 3 (by decide)
    (u0 * v0 + X * u1 * v2) * (1 - X ^ 2 * R1 * R3 ^ 3) * f5 ^ 2 =
      (1 + X ^ 2 * R1 * R3 ^ 3) * (f1 ^ 2 * f5 ^ 2 + 2 * X * f3 ^ 2 * f15 ^ 2) := by
  intro u0 u1 v2 v0 f1 f3 f5 f15 R1 R3
  have hdiff : u0 * v0 - X * u1 * v2 = f1 ^ 2 := u0v0_sub_qu1v2_eq
  have huv : u1 * v0 * (1 + X ^ 2 * R1 * R3 ^ 3) = f5 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3) := u1_mul_v0_eq
  have hu0v2 : u0 * v2 = f3 * f15 := by
    have hGH3 : (rogersG ℤ).expand 3 (by decide) * (rogersH ℤ).expand 3 (by decide) * f3 = f15 := by
      simpa only [map_mul, eulerProdPow_one, expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] using
        congrArg (PowerSeries.expand 3 (by decide)) (rogersG_mul_rogersH_mul_eulerProd ℤ)
    have hu0 : u0 = f3 * (rogersG ℤ).expand 3 (by decide) := by
      have h := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg_two_three ℤ)
      rw [expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, map_pow, PowerSeries.expand_X,
        map_mul, ← eulerProdPow_eq_expand ℤ (k := 3) (by decide), ← pow_mul, ← pow_mul] at h; exact h
    have hv2 : v2 = f3 * (rogersH ℤ).expand 3 (by decide) := by
      have h := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg_one_four ℤ)
      rw [expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, PowerSeries.expand_X,
        map_mul, ← eulerProdPow_eq_expand ℤ (k := 3) (by decide), ← pow_mul] at h; exact h
    rw [hu0, hv2]; linear_combination f3 * hGH3
  have hxi := xi1_eta_cleared
  have hw : f5 ^ 5 * f3 * (R1 * R3 ^ 3) = f1 * f15 ^ 5 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 := by
    simpa [f1, f3, f5, f15, eulerProdPow_one] using level15_eta_W ℤ
  have hR0_sq : 5 * f1 * f15 * (1 + X ^ 2 * R1 * R3 ^ 3) * (u0 * v0 + X * u1 * v2) ^ 2 =
      (1 + X ^ 2 * R1 * R3 ^ 3) * (f1 ^ 5 * f15 + 4 * f3 ^ 5 * f5) := by
    apply (isUnit_of_constantCoeff_eq_one
      (by simp [f3, f5, f15, constantCoeff_eulerProdPow] : (f3 * f5 ^ 2 * f15).constantCoeff = 1)).mul_left_cancel
    have hsum_sq : (1 + X ^ 2 * R1 * R3 ^ 3) * (u0 * v0 + X * u1 * v2) ^ 2 =
        (1 + X ^ 2 * R1 * R3 ^ 3) * f1 ^ 4 + 4 * X * f3 * f15 * f5 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3) := by
      calc (1 + X ^ 2 * R1 * R3 ^ 3) * (u0 * v0 + X * u1 * v2) ^ 2
          = (1 + X ^ 2 * R1 * R3 ^ 3) * (u0 * v0 - X * u1 * v2) ^ 2 +
            4 * X * (u0 * v2) * (u1 * v0 * (1 + X ^ 2 * R1 * R3 ^ 3)) := by ring
        _ = _ := by rw [hdiff, hu0v2, huv]; ring
    calc (f3 * f5 ^ 2 * f15) * (5 * f1 * f15 * (1 + X ^ 2 * R1 * R3 ^ 3) * (u0 * v0 + X * u1 * v2) ^ 2)
        = (5 * f1 * f3 * f5 ^ 2 * f15 ^ 2) * ((1 + X ^ 2 * R1 * R3 ^ 3) * (u0 * v0 + X * u1 * v2) ^ 2) := by ring
      _ = 5 * f1 ^ 5 * f3 * f5 ^ 2 * f15 ^ 2 * (1 + X ^ 2 * R1 * R3 ^ 3) +
          4 * f3 * f15 * f5 ^ 2 * (5 * X * f1 * f3 * f5 ^ 2 * f15 ^ 2 * (1 - X ^ 2 * R1 * R3 ^ 3)) := by
            rw [hsum_sq]; ring
      _ = 5 * f1 ^ 5 * f3 * f5 ^ 2 * f15 ^ 2 * (1 + X ^ 2 * R1 * R3 ^ 3) +
          4 * f3 * f15 * f5 ^ 2 * ((1 + X ^ 2 * R1 * R3 ^ 3) * (f3 ^ 5 * f5 - f1 ^ 5 * f15)) := by rw [hxi]
      _ = _ := by ring
  have hsq : ((u0 * v0 + X * u1 * v2) * (1 - X ^ 2 * R1 * R3 ^ 3) * f5 ^ 2) ^ 2 =
      ((1 + X ^ 2 * R1 * R3 ^ 3) * (f1 ^ 2 * f5 ^ 2 + 2 * X * f3 ^ 2 * f15 ^ 2)) ^ 2 := by
    have h5ne : (5 : ℤ⟦X⟧) ≠ 0 := fun hc ↦ by
      have := congrArg PowerSeries.constantCoeff hc; simp [map_ofNat] at this
    have hu_cc : (f1 * f3 * f5 ^ 5 * f15 * (1 + X ^ 2 * R1 * R3 ^ 3)).constantCoeff = 1 := by
      simp [f1, f3, f5, f15, R1, R3, constantCoeff_rogersCF, PowerSeries.constantCoeff_expand]
    have hu_ne : f1 * f3 * f5 ^ 5 * f15 * (1 + X ^ 2 * R1 * R3 ^ 3) ≠ 0 :=
      (isUnit_of_constantCoeff_eq_one hu_cc).ne_zero
    apply mul_left_cancel₀ (mul_ne_zero h5ne hu_ne)
    have h4 := R0_sq_xi1_sq_cleared_eta
    have hxi_sq : f3 * f5 ^ 5 * (1 - X ^ 2 * R1 * R3 ^ 3) ^ 2 =
        (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 * (f3 * f5 ^ 5 - 4 * X ^ 2 * f1 * f15 ^ 5) := by
      calc f3 * f5 ^ 5 * (1 - X ^ 2 * R1 * R3 ^ 3) ^ 2
          = f3 * f5 ^ 5 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 - 4 * X ^ 2 * (f5 ^ 5 * f3 * (R1 * R3 ^ 3)) := by ring
        _ = f3 * f5 ^ 5 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 -
            4 * X ^ 2 * (f1 * f15 ^ 5 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2) := by rw [hw]
        _ = _ := by ring
    calc 5 * (f1 * f3 * f5 ^ 5 * f15 * (1 + X ^ 2 * R1 * R3 ^ 3)) *
          ((u0 * v0 + X * u1 * v2) * (1 - X ^ 2 * R1 * R3 ^ 3) * f5 ^ 2) ^ 2
        = f5 ^ 4 * (5 * f1 * f15 * (1 + X ^ 2 * R1 * R3 ^ 3) * (u0 * v0 + X * u1 * v2) ^ 2) *
            (f3 * f5 ^ 5 * (1 - X ^ 2 * R1 * R3 ^ 3) ^ 2) := by ring
      _ = f5 ^ 4 * ((1 + X ^ 2 * R1 * R3 ^ 3) * (f1 ^ 5 * f15 + 4 * f3 ^ 5 * f5)) *
            ((1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 * (f3 * f5 ^ 5 - 4 * X ^ 2 * f1 * f15 ^ 5)) := by
              rw [hR0_sq, hxi_sq]
      _ = f5 ^ 4 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 3 *
            ((f1 ^ 5 * f15 + 4 * f3 ^ 5 * f5) * (f3 * f5 ^ 5 - 4 * X ^ 2 * f1 * f15 ^ 5)) := by ring
      _ = f5 ^ 4 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 3 *
            (5 * f1 * f3 * f5 * f15 * (f1 ^ 2 * f5 ^ 2 + 2 * X * f3 ^ 2 * f15 ^ 2) ^ 2) := by rw [h4]
      _ = _ := by ring
  refine eq_of_sq_eq_of_coeff_ne_neg hsq (n := 0) ?_
  have hcc1 : (fTheta (-(X ^ 6) : ℤ⟦X⟧) (-(X ^ 9))).constantCoeff = 1 :=
    constantCoeff_fTheta_eq_one (by simp) (by simp)
  have hcc2 : (fTheta (-(X ^ 7) : ℤ⟦X⟧) (-(X ^ 8))).constantCoeff = 1 :=
    constantCoeff_fTheta_eq_one (by simp) (by simp)
  simp [PowerSeries.coeff_zero_eq_constantCoeff, u0, v0, f1, f5, hcc1, hcc2]

/-- **Identity 5 (`Γ₀(30)`, weight 4, `Sturm = 24`)**:
`W := J₂ J₃² J₅ J₁₅² / (q J₁ J₆ J₁₀³ J₃₀) + 2 q J₅² J₆² J₃₀² / (J₃ J₁₀⁴ J₁₅)` satisfies
`W² = (Q₁/q - 1)² + 4`, where `Q₁/q = J₂⁴ J₅² / (q J₁² J₁₀⁴)`. -/
lemma W_sq_cleared_eta :
    let f1 := eulerProdPow ℤ 1
    let f2 := eulerProdPow ℤ 2
    let f3 := eulerProdPow ℤ 3
    let f5 := eulerProdPow ℤ 5
    let f6 := eulerProdPow ℤ 6
    let f10 := eulerProdPow ℤ 10
    let f15 := eulerProdPow ℤ 15
    let f30 := eulerProdPow ℤ 30
    f1 ^ 2 * (f2 * f3 ^ 3 * f5 * f10 * f15 ^ 3 + 2 * X ^ 2 * f1 * f5 ^ 2 * f6 ^ 3 * f30 ^ 3) ^ 2 =
      f3 ^ 2 * f6 ^ 2 * f15 ^ 2 * f30 ^ 2 *
        ((f2 ^ 4 * f5 ^ 2 - X * f1 ^ 2 * f10 ^ 4) ^ 2 + 4 * X ^ 2 * f1 ^ 4 * f10 ^ 8) := by
  let ts : List EtaTerm30 := [
    ⟨1,  e30 4 0 2 2 (-2) (-2) 4 0, .even, 2⟩,
    ⟨4,  e30 5 (-1) (-1) 3 1 (-3) 1 3, .allOdd, 4⟩,
    ⟨4,  e30 6 (-2) (-4) 4 4 (-4) (-2) 6, .even, 6⟩,
    ⟨-1, e30 2 6 (-2) 4 0 (-4) 0 2, .even, 2⟩,
    ⟨2,  e30 4 2 (-2) 2 0 0 0 2, .even, 3⟩,
    ⟨-5, e30 6 (-2) (-2) 0 0 4 0 2, .even, 4⟩
  ]
  have h0 := etaSum30_eq_zero 4 ts (by decide) (by decide +kernel)
  let C : ℤ⟦X⟧ := eulerProdPow ℤ 1 ^ 0 * eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 3 ^ 4 *
      eulerProdPow ℤ 5 ^ 0 * eulerProdPow ℤ 6 ^ 2 * eulerProdPow ℤ 10 ^ 4 *
      eulerProdPow ℤ 15 ^ 2 * eulerProdPow ℤ 30 ^ 0
  have hm := congrArg (· * C) h0
  simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_mul,
    add_mul, mul_assoc] at hm
  dsimp only [C] at hm
  simp (discharger := decide) only [etaFormalProd30_mul_clear] at hm
  dsimp only [e30] at hm
  norm_num at hm
  have hX2 : (X : ℤ⟦X⟧) ^ 2 ≠ 0 := fun hc ↦ by
    have := congrArg (PowerSeries.coeff 2) hc; simp at this
  apply mul_left_cancel₀ hX2
  apply ((isUnit_eulerProdPow ℤ (k := 1) (by decide)).pow 2).mul_left_cancel
  simp only [eulerProdPow_one]
  linear_combination hm

/-- **Theorem 5 (`W = 1/k₁ + k₁`)** in cleared `ℤ⟦X⟧` form:
`J₁ J₃ J₆ J₁₀⁴ J₁₅ J₃₀ (1 + q² R₁² R₂⁴) = R₁ R₂² (J₂ J₃³ J₅ J₁₀ J₁₅³ + 2 q² J₁ J₅² J₆³ J₃₀³)`. -/
theorem W_eta_cleared :
    let f1 := eulerProdPow ℤ 1
    let f2 := eulerProdPow ℤ 2
    let f3 := eulerProdPow ℤ 3
    let f5 := eulerProdPow ℤ 5
    let f6 := eulerProdPow ℤ 6
    let f10 := eulerProdPow ℤ 10
    let f15 := eulerProdPow ℤ 15
    let f30 := eulerProdPow ℤ 30
    let R1 := rogersCF ℤ
    let R2 := R1.expand 2 (by decide)
    f1 * f3 * f6 * f10 ^ 4 * f15 * f30 * (1 + X ^ 2 * R1 ^ 2 * R2 ^ 4) =
      R1 * R2 ^ 2 * (f2 * f3 ^ 3 * f5 * f10 * f15 ^ 3 + 2 * X ^ 2 * f1 * f5 ^ 2 * f6 ^ 3 * f30 ^ 3) := by
  intro f1 f2 f3 f5 f6 f10 f15 f30 R1 R2
  -- Step 1: `1/k₁ - k₁ = Q₁/q - 1` (cleared) directly from `rr_param_k_master_int`!
  have hk_diff : f1 ^ 2 * f10 ^ 4 * (1 - X ^ 2 * R1 ^ 2 * R2 ^ 4) =
      R1 * R2 ^ 2 * (f2 ^ 4 * f5 ^ 2 - X * f1 ^ 2 * f10 ^ 4) := by
    have hmaster := rr_param_k_master_int
    have hk_eq := hmaster.1
    have hpsi_eq := hmaster.2.2.2.2.1
    -- `hpsi_eq : (1 + k - k^2) ψ₅² = R1 R2^2 ψ₁²`, where `ψ₁ = f2^2/f1`, `ψ₅ = f10^2/f5`!
    have hpsi1 : f1 * ramanujanPsi ℤ = f2 ^ 2 := by
      simpa [f1, f2, eulerProdPow_one] using ramanujanPsi_mul_eulerProd ℤ
    have hpsi5 : f5 * (ramanujanPsi ℤ).expand 5 (by decide) = f10 ^ 2 := by
      have h := congrArg (PowerSeries.expand 5 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
      simpa only [map_mul, map_pow, f5, f10, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] using h
    calc f1 ^ 2 * f10 ^ 4 * (1 - X ^ 2 * R1 ^ 2 * R2 ^ 4)
        = f1 ^ 2 * (f5 * (ramanujanPsi ℤ).expand 5 (by decide)) ^ 2 *
            (1 + X * R1 * R2 ^ 2 - (X * R1 * R2 ^ 2) ^ 2) -
          X * R1 * R2 ^ 2 * f1 ^ 2 * f10 ^ 4 := by rw [hpsi5]; ring
      _ = f1 ^ 2 * f5 ^ 2 * ((1 + X * R1 * R2 ^ 2 - (X * R1 * R2 ^ 2) ^ 2) *
            ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2) -
          X * R1 * R2 ^ 2 * f1 ^ 2 * f10 ^ 4 := by ring
      _ = f1 ^ 2 * f5 ^ 2 * (R1 * R2 ^ 2 * (ramanujanPsi ℤ) ^ 2) -
          X * R1 * R2 ^ 2 * f1 ^ 2 * f10 ^ 4 := by rw [hpsi_eq]
      _ = R1 * R2 ^ 2 * (f5 ^ 2 * (f1 * ramanujanPsi ℤ) ^ 2 - X * f1 ^ 2 * f10 ^ 4) := by ring
      _ = _ := by rw [hpsi1]; ring
  -- Step 2: Square both sides using `W_sq_cleared_eta`!
  have hsq : (f1 * f3 * f6 * f10 ^ 4 * f15 * f30 * (1 + X ^ 2 * R1 ^ 2 * R2 ^ 4)) ^ 2 =
      (R1 * R2 ^ 2 * (f2 * f3 ^ 3 * f5 * f10 * f15 ^ 3 + 2 * X ^ 2 * f1 * f5 ^ 2 * f6 ^ 3 * f30 ^ 3)) ^ 2 := by
    apply (isUnit_of_constantCoeff_eq_one (by simp [f1] : (f1 ^ 2).constantCoeff = 1)).mul_left_cancel
    have hW := W_sq_cleared_eta
    calc f1 ^ 2 * (f1 * f3 * f6 * f10 ^ 4 * f15 * f30 * (1 + X ^ 2 * R1 ^ 2 * R2 ^ 4)) ^ 2
        = f3 ^ 2 * f6 ^ 2 * f15 ^ 2 * f30 ^ 2 *
            ((f1 ^ 2 * f10 ^ 4 * (1 - X ^ 2 * R1 ^ 2 * R2 ^ 4)) ^ 2 +
              4 * X ^ 2 * (R1 * R2 ^ 2) ^ 2 * f1 ^ 4 * f10 ^ 8) := by ring
      _ = (R1 * R2 ^ 2) ^ 2 * (f3 ^ 2 * f6 ^ 2 * f15 ^ 2 * f30 ^ 2 *
            ((f2 ^ 4 * f5 ^ 2 - X * f1 ^ 2 * f10 ^ 4) ^ 2 + 4 * X ^ 2 * f1 ^ 4 * f10 ^ 8)) := by
              rw [hk_diff]; ring
      _ = (R1 * R2 ^ 2) ^ 2 * (f1 ^ 2 *
            (f2 * f3 ^ 3 * f5 * f10 * f15 ^ 3 + 2 * X ^ 2 * f1 * f5 ^ 2 * f6 ^ 3 * f30 ^ 3) ^ 2) := by
              rw [← hW]
      _ = _ := by ring
  refine eq_of_sq_eq_of_coeff_ne_neg hsq (n := 0) ?_
  simp [PowerSeries.coeff_zero_eq_constantCoeff, f1, f2, f3, f5, f6, f10, f15, f30, R1, R2,
    constantCoeff_rogersCF, PowerSeries.constantCoeff_expand]

end FiveCoreIdentities

end LostNotebook.MockTheta.TenthOrder
