/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm
public import LostNotebook.Wave3.SturmLambert
public import LostNotebook.Wave3.SturmModular.ZTrunc
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# Wave 3B Level-7 Weight-3 Legendre–Lambert Identity (`LN_p053_qs_leg1`)

Proves Book p. 53, `LN_p053_qs_leg1`:
`8 f(-q)⁷ / f(-q⁷) + 49 q f(-q)³ f(-q⁷)³ = 8 - 7 ∑_{n ≥ 1} (n / 7) n² qⁿ / (1 - qⁿ)`
by constructing the level-7 weight-3 character Eisenstein series `E*(τ)` whose square lies in
`M_6(Γ₀(7))` (Sturm bound 4), matching it against `leg7BasisMF`, and extracting the `q⁵` term
to force `7 c₀ + 8 c₁ = 0`.
-/

@[expose] public section

open Finset Function PowerSeries UpperHalfPlane ModularForm EisensteinSeries
open CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Real BigOperators Manifold Nat Matrix
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmLambert
open LostNotebook.Wave3.SturmModular

namespace LostNotebook.Wave3.SturmLambertLeg1

/-! ### Section 1: Quadratic Character `χ₋₇` on `ZMod 7` and Quadratic Gauss Sum -/

section CharacterAndGauss

private def leg7ZModZ (x : ZMod 7) : ℤ :=
  match x.val with | 1 | 2 | 4 => 1 | 3 | 5 | 6 => -1 | _ => 0

private def leg7ZMod (x : ZMod 7) : ℂ := (leg7ZModZ x : ℂ)

private lemma leg7ZMod_zero : leg7ZMod 0 = 0 := by
  simp [leg7ZMod, show leg7ZModZ 0 = 0 by decide]

private lemma leg7ZMod_neg (x : ZMod 7) : leg7ZMod (-x) = -leg7ZMod x := by
  have h : ∀ y : ZMod 7, leg7ZModZ (-y) = -leg7ZModZ y := by decide
  simp only [leg7ZMod, h x, Int.cast_neg]

private lemma leg7ZMod_mul (x y : ZMod 7) : leg7ZMod (x * y) = leg7ZMod x * leg7ZMod y := by
  have h : ∀ a b : ZMod 7, leg7ZModZ (a * b) = leg7ZModZ a * leg7ZModZ b := by decide
  simp only [leg7ZMod, h x y, Int.cast_mul]

private lemma leg7ZMod_sq_of_ne_zero {x : ZMod 7} (hx : x ≠ 0) : leg7ZMod x ^ 2 = 1 := by
  have h : ∀ y : ZMod 7, y ≠ 0 → leg7ZModZ y ^ 2 = 1 := by decide
  simp only [leg7ZMod]; exact_mod_cast h x hx

private lemma norm_leg7ZMod_le_one (x : ZMod 7) : ‖leg7ZMod x‖ ≤ 1 := by
  have h : ∀ y : ZMod 7, leg7ZModZ y = 0 ∨ leg7ZModZ y = 1 ∨ leg7ZModZ y = -1 := by decide
  rcases h x with hx | hx | hx <;> simp [leg7ZMod, hx]

private lemma leg7ZMod_natCast (n : ℕ) : leg7ZMod (n : ZMod 7) = (leg7 n : ℂ) := by
  have h : ∀ r : Fin 7, leg7ZModZ (r.1 : ZMod 7) = leg7 r.1 := by decide
  have hm : leg7ZModZ (n : ZMod 7) = leg7 n := by
    rw [← ZMod.natCast_mod n 7, show leg7 n = leg7 (n % 7) by simp [leg7]]
    exact h ⟨n % 7, Nat.mod_lt n (by decide)⟩
  simp only [leg7ZMod, hm]

private noncomputable def zeta7 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

private lemma zeta7_pow_seven : zeta7 ^ 7 = 1 := by
  change Complex.exp (2 * Real.pi * Complex.I / 7) ^ 7 = 1
  rw [← Complex.exp_nat_mul]; push_cast
  rw [show (7 : ℂ) * (2 * ↑Real.pi * Complex.I / 7) = 2 * ↑Real.pi * Complex.I by ring]
  exact Complex.exp_two_pi_mul_I

private lemma zeta7_ne_one : zeta7 ≠ 1 := by
  intro h; have him := congrArg Complex.im h
  rw [show zeta7 = Complex.exp (↑(2 * Real.pi / 7) * Complex.I) by
    simp only [zeta7]; congr 1; push_cast; ring, Complex.exp_mul_I] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, mul_one, zero_add, add_zero] at him
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne' him

private lemma zeta7_cyclo :
    1 + zeta7 + zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5 + zeta7 ^ 6 = 0 :=
  (mul_eq_zero.mp (show (zeta7 - 1) * _ = 0 by linear_combination zeta7_pow_seven)).resolve_left
    (sub_ne_zero.mpr zeta7_ne_one)

private lemma zeta7_pow_mod (k : ℕ) : zeta7 ^ k = zeta7 ^ (k % 7) := by
  conv_lhs => rw [← Nat.div_add_mod k 7, pow_add, pow_mul, zeta7_pow_seven, one_pow, one_mul]

private noncomputable def gauss7 : ℂ :=
  ∑ b : Fin 7, leg7ZMod (b.val : ZMod 7) * zeta7 ^ b.val

private lemma gauss7_eq :
    gauss7 = zeta7 + zeta7 ^ 2 - zeta7 ^ 3 + zeta7 ^ 4 - zeta7 ^ 5 - zeta7 ^ 6 := by
  unfold gauss7; rw [Fin.sum_univ_seven]; simp_rw [leg7ZMod_natCast]; norm_num [leg7]; ring

private lemma gauss7_sq : gauss7 ^ 2 = -7 := by
  rw [gauss7_eq]
  linear_combination (zeta7 ^ 5 + 2 * zeta7 ^ 4 - zeta7 ^ 3 + zeta7 - 6) * zeta7_pow_seven + zeta7_cyclo

private lemma gauss7_ne_zero : gauss7 ≠ 0 := fun h ↦ by
  have := gauss7_sq; rw [h] at this; norm_num at this

private lemma gauss7_mul (d : ℕ) :
    ∑ b : Fin 7, leg7ZMod (b.val : ZMod 7) * zeta7 ^ (d * b.val) =
      leg7ZMod (d : ZMod 7) * gauss7 := by
  have hpow : ∀ b : Fin 7, zeta7 ^ (d * b.val) = zeta7 ^ ((d % 7 * b.val) % 7) := fun b ↦ by
    rw [zeta7_pow_mod, Nat.mul_mod, Nat.mod_eq_of_lt b.isLt]
  simp_rw [hpow]
  rw [Fin.sum_univ_seven, leg7ZMod_natCast d, show leg7 d = leg7 (d % 7) by simp [leg7], gauss7_eq]
  simp_rw [leg7ZMod_natCast]
  have : d % 7 < 7 := Nat.mod_lt d (by decide)
  interval_cases (d % 7) <;> norm_num [leg7] <;> ring

end CharacterAndGauss

/-! ### Section 2: Level-7 Weight-3 Eisenstein Form `E*(τ)` and Its Weight-6 Square on `Γ₀(7)` -/

section Level7EisensteinWeight3

private noncomputable def eis7Star (τ : ℍ) : ℂ :=
  ∑ b : ZMod 7, leg7ZMod b * eisensteinSeries (N := 7) ![0, b] 3 τ

private lemma eis7Star_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) eis7Star := by
  suffices ∀ s : Finset (ZMod 7), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ : ℍ ↦
      ∑ b ∈ s, leg7ZMod b * eisensteinSeries (N := 7) ![0, b] 3 τ from this Finset.univ
  intro s; classical
  induction s using Finset.induction with
  | empty => simpa using mdifferentiable_const
  | insert a s ha ih =>
    have hterm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ leg7ZMod a * eisensteinSeries (N := 7) ![0, a] 3 τ) :=
      mdifferentiable_const.mul (eisensteinSeriesSIF_mdifferentiable (k := 3) (N := 7) (by decide) ![0, a])
    have hadd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ leg7ZMod a * eisensteinSeries (N := 7) ![0, a] 3 τ +
        ∑ b ∈ s, leg7ZMod b * eisensteinSeries (N := 7) ![0, b] 3 τ) := hterm.add ih
    simpa [Finset.sum_insert ha] using hadd

private lemma eis7Star_slash_eq (γ : SL(2, ℤ)) :
    (eis7Star ∣[(3 : ℤ)] γ) =
      fun τ : ℍ ↦ ∑ b : ZMod 7, leg7ZMod b * ((eisensteinSeries (N := 7) ![0, b] 3 ∣[(3 : ℤ)] γ) τ) := by
  ext τ; simp only [eis7Star, SL_slash_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eis7Star_bdd (γ : SL(2, ℤ)) :
    UpperHalfPlane.IsBoundedAtImInfty (eis7Star ∣[(3 : ℤ)] γ) := by
  rw [eis7Star_slash_eq]
  suffices ∀ s : Finset (ZMod 7), UpperHalfPlane.IsBoundedAtImInfty fun τ : ℍ ↦
      ∑ b ∈ s, leg7ZMod b * ((eisensteinSeries (N := 7) ![0, b] 3 ∣[(3 : ℤ)] γ) τ) from this Finset.univ
  intro s; classical
  induction s using Finset.induction with
  | empty =>
    have h0 : UpperHalfPlane.IsBoundedAtImInfty (fun _ : ℍ ↦ (0 : ℂ)) :=
      Filter.const_boundedAtFilter atImInfty (0 : ℂ)
    simpa using h0
  | insert a s ha ih =>
    have ha_bdd : UpperHalfPlane.IsBoundedAtImInfty
        (fun τ : ℍ ↦ leg7ZMod a * ((eisensteinSeries (N := 7) ![0, a] 3 ∣[(3 : ℤ)] γ) τ)) :=
      (Filter.const_boundedAtFilter atImInfty (leg7ZMod a)).mul
        (isBoundedAtImInfty_eisensteinSeriesSIF (N := 7) ![0, a] (by decide : (3 : ℤ) ≤ 3) γ)
    have hadd : UpperHalfPlane.IsBoundedAtImInfty
        (fun τ : ℍ ↦ leg7ZMod a * ((eisensteinSeries (N := 7) ![0, a] 3 ∣[(3 : ℤ)] γ) τ) +
          ∑ b ∈ s, leg7ZMod b * ((eisensteinSeries (N := 7) ![0, b] 3 ∣[(3 : ℤ)] γ) τ)) := ha_bdd.add ih
    simpa [Finset.sum_insert ha] using hadd

private lemma eis7Star_slash_gamma0 (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 7) :
    (eis7Star ∣[(3 : ℤ)] γ) = fun τ : ℍ ↦ leg7ZMod (γ 1 1 : ZMod 7) * eis7Star τ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hc0 : (γ 1 0 : ZMod 7) = 0 := CongruenceSubgroup.Gamma0_mem.mp hγ
  have hdet : (γ 0 0 : ZMod 7) * (γ 1 1 : ZMod 7) = 1 := by
    have hd := congrArg (Int.castRingHom (ZMod 7)) γ.prop
    rw [Matrix.det_fin_two] at hd; simpa [hc0] using hd
  have hd_ne : (γ 1 1 : ZMod 7) ≠ 0 := fun h ↦ by rw [h, mul_zero] at hdet; exact zero_ne_one hdet
  rw [eis7Star_slash_eq]; ext τ; simp_rw [eisensteinSeries_slash_apply]
  have hvec (b : ZMod 7) : eisensteinSeries (N := 7) ((![0, b] : Fin 2 → ZMod 7) ᵥ* γ) 3 τ =
      eisensteinSeries (N := 7) ![0, b * (γ 1 1 : ZMod 7)] 3 τ := by
    congr 1; ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hc0]
  simp_rw [hvec]; rw [eis7Star, Finset.mul_sum]
  let e : ZMod 7 ≃ ZMod 7 := Equiv.mulRight₀ (γ 1 1 : ZMod 7) hd_ne
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [e, Equiv.mulRight₀_apply, leg7ZMod_mul]
  linear_combination -(leg7ZMod b * eisensteinSeries (N := 7) ![0, b * (γ 1 1 : ZMod 7)] 3 τ) *
    leg7ZMod_sq_of_ne_zero hd_ne

private noncomputable def eis7StarSqMF : ModularForm (CongruenceSubgroup.Gamma0 7) 6 where
  toFun := eis7Star * eis7Star
  slash_action_eq' := by
    intro γ hγ; obtain ⟨g, hg, rfl⟩ := hγ
    have hdet : (g 0 0 : ZMod 7) * (g 1 1 : ZMod 7) = 1 := by
      have hc0 : (g 1 0 : ZMod 7) = 0 := CongruenceSubgroup.Gamma0_mem.mp hg
      have hd := congrArg (Int.castRingHom (ZMod 7)) g.prop
      rw [Matrix.det_fin_two] at hd; simpa [hc0] using hd
    have hd_ne : (g 1 1 : ZMod 7) ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hdet; exact (by decide : (0 : ZMod 7) ≠ 1) hdet
    change (eis7Star * eis7Star) ∣[(6 : ℤ)] g = eis7Star * eis7Star
    rw [show (6 : ℤ) = 3 + 3 by decide, ModularForm.mul_slash_SL2, eis7Star_slash_gamma0 g hg]
    ext τ; simp only [Pi.mul_apply]
    linear_combination (eis7Star τ * eis7Star τ) * leg7ZMod_sq_of_ne_zero hd_ne
  holo' := eis7Star_mdiff.mul eis7Star_mdiff
  bdd_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [show (6 : ℤ) = 3 + 3 by decide, ModularForm.mul_slash_SL2]
    exact (eis7Star_bdd γ).mul (eis7Star_bdd γ)

end Level7EisensteinWeight3

/-! ### Section 3: Uncoprime Sum `E_full(τ) = L(3, χ₋₇) E*(τ)` and Explicit `q`-Expansion -/

section FullSumAndQExpansion

private noncomputable def L3Val : ℂ :=
  ∑' n : ℕ, leg7ZMod (n : ZMod 7) * ((n : ℂ) ^ 3)⁻¹

private lemma summable_norm_L3 :
    Summable fun n : ℕ ↦ ‖leg7ZMod (n : ZMod 7) * ((n : ℂ) ^ 3)⁻¹‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((Real.summable_nat_pow_inv (p := 3)).mpr (by decide : 1 < 3))
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  simpa using mul_le_mul_of_nonneg_right (norm_leg7ZMod_le_one (n : ZMod 7)) (inv_nonneg.mpr (by positivity))

private noncomputable def eis7Full (τ : ℍ) : ℂ :=
  ∑' v : Fin 2 → ℤ, if (7 : ℤ) ∣ v 0 then leg7ZMod (v 1 : ZMod 7) * eisSummand 3 v τ else 0

private lemma summable_norm_eis7Full (τ : ℍ) :
    Summable fun v : Fin 2 → ℤ ↦
      ‖if (7 : ℤ) ∣ v 0 then leg7ZMod (v 1 : ZMod 7) * eisSummand 3 v τ else 0‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    (summable_norm_eisSummand (k := 3) (by decide) τ)
  split_ifs
  · rw [norm_mul]; simpa using mul_le_mul_of_nonneg_right (norm_leg7ZMod_le_one _) (norm_nonneg _)
  · simp

private lemma norm_sum_leg7_sq_le_sigma (n : ℕ) :
    ‖∑ d ∈ n.divisors, (leg7 d : ℂ) * (d : ℂ) ^ 2‖ ≤ ‖(ArithmeticFunction.sigma 2 n : ℂ)‖ := by
  rw [Complex.norm_natCast, ArithmeticFunction.sigma_apply, Nat.cast_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_natCast, Nat.cast_pow]
  have hle : ‖(leg7 d : ℂ)‖ ≤ 1 := by rw [← leg7ZMod_natCast]; exact norm_leg7ZMod_le_one _
  simpa using mul_le_mul_of_nonneg_right hle (sq_nonneg (d : ℝ))

/-- **Euler-Factor Factorization**: `eis7Full τ = L(3, χ₋₇) * eis7Star τ`. -/
private lemma eis7Full_eq_L3_mul_eis7Star (τ : ℍ) :
    eis7Full τ = L3Val * eis7Star τ := by
  unfold eis7Full
  set F : (Fin 2 → ℤ) → ℂ := fun v ↦
    if (7 : ℤ) ∣ v 0 then leg7ZMod (v 1 : ZMod 7) * eisSummand 3 v τ else 0
  have hF_norm : Summable fun v ↦ ‖F v‖ := summable_norm_eis7Full τ
  have hsig_summ : Summable fun p : Σ n : ℕ, gammaSet 1 n 0 ↦ F (gammaSetDivGcdSigmaEquiv.symm p) :=
    gammaSetDivGcdSigmaEquiv.symm.summable_iff.mpr hF_norm.of_norm
  rw [← gammaSetDivGcdSigmaEquiv.symm.tsum_eq, Summable.tsum_sigma hsig_summ]
  have hfiber : ∀ n : ℕ,
      (∑' v : gammaSet 1 n 0, F (gammaSetDivGcdSigmaEquiv.symm ⟨n, v⟩)) =
        (leg7ZMod (n : ZMod 7) * ((n : ℂ) ^ 3)⁻¹) * eis7Star τ := by
    intro n; simp only [gammaSetDivGcdSigmaEquiv_symm_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.cast_zero, leg7ZMod_zero, zero_mul]
      rw [tsum_congr fun v : gammaSet 1 0 0 ↦ show F v.1 = 0 by
        simp [F, (Int.gcd_eq_zero_iff.mp v.2.2).2, leg7ZMod_zero], tsum_zero]
    · have : NeZero n := ⟨hn⟩
      by_cases h7n : 7 ∣ n
      · have hleg0 : leg7ZMod (n : ZMod 7) = 0 := by
          rw [← ZMod.natCast_mod n 7, Nat.dvd_iff_mod_eq_zero.mp h7n]; exact leg7ZMod_zero
        rw [hleg0, zero_mul, zero_mul, tsum_congr fun v : gammaSet 1 n 0 ↦ show F v.1 = 0 by
          have hdiv1 : (n : ℤ) ∣ v.1 1 := ⟨divIntMap n v.1 1, by simpa using congrFun (gammaSet_eq_gcd_mul_divIntMap v.2) 1⟩
          have hv1z : (v.1 1 : ZMod 7) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (dvd_trans (Int.ofNat_dvd.mpr h7n) hdiv1)
          simp [F, hv1z, leg7ZMod_zero], tsum_zero]
      · have hterm (v : gammaSet 1 n 0) :
            F v.1 = (leg7ZMod (n : ZMod 7) * ((n : ℂ) ^ 3)⁻¹) * F (gammaSetDivGcdEquiv n v).1 := by
          have hEq := gammaSet_eq_gcd_mul_divIntMap v.2
          have h0 : v.1 0 = (n : ℤ) * divIntMap n v.1 0 := by simpa using congrFun hEq 0
          have h1 : v.1 1 = (n : ℤ) * divIntMap n v.1 1 := by simpa using congrFun hEq 1
          have h7_iff : ((7 : ℤ) ∣ v.1 0) ↔ ((7 : ℤ) ∣ divIntMap n v.1 0) := by
            rw [h0]; have hp : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
            exact ⟨fun h ↦ (hp.dvd_mul.mp h).resolve_left fun h7 ↦ h7n (Int.ofNat_dvd.mp h7),
              fun h ↦ dvd_mul_of_dvd_right h _⟩
          change F v.1 = _ * F (divIntMap n v.1)
          simp only [F]
          by_cases hdvd : (7 : ℤ) ∣ divIntMap n v.1 0
          · rw [ite_eq_left (h7_iff.mpr hdvd), ite_eq_left hdvd, h1, Int.cast_mul, Int.cast_natCast,
              leg7ZMod_mul, eisSummand_of_gammaSet_eq_divIntMap 3 τ v, zpow_ofNat]; ring
          · rw [ite_eq_right (mt h7_iff.mp hdvd), ite_eq_right hdvd, mul_zero]
        simp_rw [hterm, tsum_mul_left]; congr 1
        rw [(gammaSetDivGcdEquiv n).tsum_eq (fun w : gammaSet 1 1 0 ↦ F w.1)]
        have hpart : (∑' w : gammaSet 1 1 0, F w.1) =
            ∑ b : ZMod 7, ∑' w : gammaSet 1 1 0, if (w.1 1 : ZMod 7) = b then F w.1 else 0 := by
          rw [← Summable.tsum_finsetSum]
          · exact tsum_congr fun w ↦ by rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
          · exact fun b _ ↦ Summable.of_norm_bounded (hF_norm.subtype _) fun w ↦ by split_ifs <;> simp
        rw [hpart, eis7Star]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [eisensteinSeries, ← tsum_mul_left]
        let incl : gammaSet 7 1 ![0, b] → gammaSet 1 1 0 := fun w ↦
          ⟨w.1, ⟨by ext i; exact Subsingleton.elim _ _, w.2.2⟩⟩
        refine tsum_eq_tsum_of_ne_zero_bij (fun w ↦ incl w.1)
          (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : gammaSet 1 1 0 ↦ z.1) h))) ?_ ?_
        · intro w hw
          simp only [Function.mem_support, ne_eq, F, ite_eq_right_iff, Classical.not_imp] at hw
          obtain ⟨hb, h7, hne⟩ := hw
          refine ⟨⟨⟨w.1, ?_, w.2.2⟩, fun h0 ↦ hne (by rwa [hb])⟩, Subtype.ext rfl⟩
          ext i; fin_cases i
          · simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h7
          · simpa using hb
        · intro w
          have h0z : (w.1.1 0 : ZMod 7) = 0 := by simpa using congrFun w.1.2.1 0
          have h1z : (w.1.1 1 : ZMod 7) = b := by simpa using congrFun w.1.2.1 1
          have h7 : (7 : ℤ) ∣ w.1.1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h0z
          simp [incl, F, h1z, h7]
  simp_rw [hfiber, tsum_mul_right, L3Val]

private noncomputable def c0Val : ℂ := 2 * L3Val
private noncomputable def c1Val : ℂ :=
  2 * ((7 : ℂ) ^ 3)⁻¹ * ((-2 * Real.pi * Complex.I) ^ 3 / (2 : ℕ)!) * gauss7

private lemma c1Val_ne_zero : c1Val ≠ 0 := by
  unfold c1Val
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) ?_) gauss7_ne_zero
  exact div_ne_zero (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)) (by norm_num)

private def pnatMulFiberEquiv (n : ℕ+) :
    {p : ℕ+ × ℕ+ // p.1 * p.2 = n} ≃ {d : ℕ // d ∈ (n : ℕ).divisors} where
  toFun p := ⟨p.1.2.1, Nat.mem_divisors.mpr
    ⟨⟨p.1.1.1, (congrArg PNat.val p.2).symm.trans (Nat.mul_comm _ _)⟩, n.pos.ne'⟩⟩
  invFun d :=
    have hdpos := Nat.pos_of_mem_divisors d.2
    have hdiv := Nat.dvd_of_mem_divisors d.2
    ⟨(⟨n.1 / d.1, Nat.div_pos (Nat.le_of_dvd n.pos hdiv) hdpos⟩, ⟨d.1, hdpos⟩),
      PNat.eq (Nat.div_mul_cancel hdiv)⟩
  left_inv p := by
    have hp : p.1.1.1 * p.1.2.1 = n.1 := congrArg PNat.val p.2
    exact Subtype.ext (Prod.ext (PNat.eq (by dsimp; rw [← hp]; exact Nat.mul_div_cancel _ p.1.2.pos)) (PNat.eq rfl))
  right_inv _ := Subtype.ext rfl

/-- **Explicit `q`-Expansion of `eis7Full τ`** via `qExpansion_identity_pnat` and `gauss7_mul`. -/
private lemma eis7Full_hasSum (τ : ℍ) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.C c0Val + PowerSeries.C c1Val * leg7Lambert ℂ 2).coeff n) •
      (Periodic.qParam (1 : ℝ) τ) ^ n) (eis7Full τ) := by
  have hF_norm := summable_norm_eis7Full τ
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hq_eq : Periodic.qParam (1 : ℝ) τ = q := by simp [Periodic.qParam, q]
  have hq_norm : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one τ
  have heval : eis7Full τ = c0Val + c1Val *
      ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, (leg7 d : ℂ) * (d : ℂ) ^ 2) * q ^ (n : ℕ) := by
    unfold eis7Full
    rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hprod_norm : Summable fun p : ℤ × ℤ ↦
        ‖if (7 : ℤ) ∣ p.1 then leg7ZMod (p.2 : ZMod 7) * eisSummand 3 ![p.1, p.2] τ else 0‖ :=
      (finTwoArrowEquiv ℤ).symm.summable_iff.mpr hF_norm
    rw [Summable.tsum_prod hprod_norm.of_norm]
    have h7mul : (∑' m : ℤ, ∑' n : ℤ,
        if (7 : ℤ) ∣ m then leg7ZMod (n : ZMod 7) * eisSummand 3 ![m, n] τ else 0) =
        ∑' k : ℤ, ∑' n : ℤ, leg7ZMod (n : ZMod 7) * eisSummand 3 ![7 * k, n] τ := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ 7 * k.1)
        (fun _ _ h ↦ Subtype.ext (by dsimp at h; omega)) (fun m hm ↦ ?_) (fun k ↦ by simp)
      simp only [Function.mem_support, ne_eq] at hm
      obtain ⟨k, rfl⟩ : (7 : ℤ) ∣ m := by by_contra hnd; exact hm (by simp [hnd])
      exact ⟨⟨k, by simpa using hm⟩, rfl⟩
    rw [h7mul]
    have houter_summ : Summable fun k : ℤ ↦ ∑' n : ℤ, leg7ZMod (n : ZMod 7) * eisSummand 3 ![7 * k, n] τ := by
      have hinj : Function.Injective (fun k : ℤ ↦ 7 * k) := fun _ _ h ↦ by dsimp at h; omega
      exact (hprod_norm.of_norm.prod.comp_injective hinj).congr fun _ ↦ by simp
    have hneg3 (z : ℂ) : (-z) ^ (-3 : ℤ) = -(z ^ (-3 : ℤ)) := by
      rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
        show (-z) ^ (3 : ℕ) = -(z ^ 3) by ring, inv_neg]
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun k ↦ by
        nth_rewrite 1 [← tsum_comp_neg]
        refine tsum_congr fun n ↦ ?_
        simp only [eisSummand, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_neg, Int.cast_mul, Int.cast_ofNat, leg7ZMod_neg]
        rw [show 7 * -(k : ℂ) * (τ : ℂ) + -(n : ℂ) = -(7 * (k : ℂ) * (τ : ℂ) + (n : ℂ)) by ring, hneg3]; ring) houter_summ]
    have hk0 : (∑' n : ℤ, leg7ZMod (n : ZMod 7) * eisSummand 3 ![7 * 0, n] τ) = c0Val := by
      rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun n ↦ by
          simp only [eisSummand, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_zero, Int.cast_zero, zero_mul, zero_add, Int.cast_neg, leg7ZMod_neg]
          rw [hneg3]; ring) (by simpa using hprod_norm.of_norm.prod_factor (0 : ℤ))]
      simp only [eisSummand, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, Int.cast_zero, zero_mul, zero_add, leg7ZMod_zero, nsmul_eq_mul, Nat.cast_ofNat]
      rw [c0Val, L3Val, ← tsum_zero_pnat_eq_tsum_nat summable_norm_L3.of_norm]
      simp only [Nat.cast_zero, leg7ZMod_zero, zero_mul, zero_add]; congr 1
    have hkpos (k : ℕ+) :
        (∑' n : ℤ, leg7ZMod (n : ZMod 7) * eisSummand 3 ![7 * (k : ℤ), n] τ) =
          ((7 : ℂ) ^ 3)⁻¹ * ((-2 * Real.pi * Complex.I) ^ 3 / (2 : ℕ)!) * gauss7 *
            ∑' d : ℕ+, (leg7 d : ℂ) * (d : ℂ) ^ 2 * q ^ ((k : ℕ) * (d : ℕ)) := by
      let e7 : Fin 7 × ℤ ≃ ℤ :=
        { toFun := fun p ↦ 7 * p.2 + p.1.val
          invFun := fun n ↦ (⟨(n % 7).toNat, by omega⟩, n / 7)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> dsimp <;> omega
          right_inv := fun _ ↦ by dsimp; omega }
      have hsn : Summable fun n : ℤ ↦ ‖leg7ZMod (n : ZMod 7) * eisSummand 3 ![7 * (k : ℤ), n] τ‖ := by
        simpa using hprod_norm.prod_factor (7 * (k : ℤ))
      have hs7 : Summable fun p : Fin 7 × ℤ ↦
          leg7ZMod (e7 p : ZMod 7) * eisSummand 3 ![7 * (k : ℤ), e7 p] τ :=
        (e7.summable_iff.mpr hsn).of_norm
      rw [← e7.tsum_eq, Summable.tsum_prod hs7, tsum_fintype]
      have hb_eval (b : Fin 7) :
          (∑' j : ℤ, leg7ZMod (e7 (b, j) : ZMod 7) * eisSummand 3 ![7 * (k : ℤ), e7 (b, j)] τ) =
            ((7 : ℂ) ^ 3)⁻¹ * ((-2 * Real.pi * Complex.I) ^ 3 / (2 : ℕ)!) *
              (leg7ZMod (b.val : ZMod 7) * ∑' d : ℕ+, (d : ℂ) ^ 2 * zeta7 ^ ((d : ℕ) * b.val) *
                q ^ ((k : ℕ) * (d : ℕ))) := by
        have hmod (j : ℤ) : (e7 (b, j) : ZMod 7) = (b.val : ZMod 7) := by
          simp only [e7, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
          rw [show (7 : ZMod 7) = 0 by decide, zero_mul, zero_add]
        simp_rw [hmod, tsum_mul_left]
        set z : ℍ := ⟨(k : ℂ) * (τ : ℂ) + (b.val : ℂ) / 7, by
          simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
            Complex.div_ofNat_im, zero_mul, zero_div, add_zero]
          exact mul_pos (Nat.cast_pos.mpr k.pos) τ.im_pos⟩
        have hterm (j : ℤ) : eisSummand 3 ![7 * (k : ℤ), e7 (b, j)] τ =
            ((7 : ℂ) ^ 3)⁻¹ * (1 / ((z : ℂ) + (j : ℂ)) ^ 3) := by
          simp only [eisSummand, Matrix.cons_val_zero, Matrix.cons_val_one,
            e7, Equiv.coe_fn_mk, z, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, one_div]
          rw [show (7 : ℂ) * (k : ℂ) * (τ : ℂ) + (7 * (j : ℂ) + (b.val : ℂ)) =
            7 * ((k : ℂ) * (τ : ℂ) + (b.val : ℂ) / 7 + (j : ℂ)) by ring,
            mul_zpow, zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]
        simp_rw [hterm, tsum_mul_left]
        have hq := EisensteinSeries.qExpansion_identity_pnat (k := 2) (by decide) z
        simp only [show (2 : ℕ) + 1 = 3 by decide] at hq
        rw [hq]
        have hqterm (d : ℕ+) : (d : ℂ) ^ 2 * Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (d : ℕ) =
            (d : ℂ) ^ 2 * zeta7 ^ ((d : ℕ) * b.val) * q ^ ((k : ℕ) * (d : ℕ)) := by
          conv_rhs => rw [mul_assoc]
          congr 1
          simp only [zeta7, q, ← Complex.exp_nat_mul]; rw [← Complex.exp_add]; congr 1; simp only [z]; push_cast; ring
        simp_rw [hqterm]; ring
      simp_rw [hb_eval, ← Finset.mul_sum]
      rw [mul_assoc (((7 : ℂ) ^ 3)⁻¹ * ((-2 * Real.pi * Complex.I) ^ 3 / (2 : ℕ)!))]; congr 1
      have hdsumm (b : Fin 7) : Summable fun d : ℕ+ ↦ leg7ZMod (b.val : ZMod 7) *
          ((d : ℂ) ^ 2 * zeta7 ^ ((d : ℕ) * b.val) * q ^ ((k : ℕ) * (d : ℕ))) := by
        have hnorm_q : ‖q ^ (k : ℕ)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq_norm k.pos.ne'
        have hbase : Summable fun d : ℕ ↦ (d : ℝ) ^ 2 * ‖q ^ (k : ℕ)‖ ^ d :=
          summable_pow_mul_geometric_of_norm_lt_one 2 (by simpa [abs_of_nonneg (norm_nonneg _)] using hnorm_q)
        refine Summable.of_norm_bounded (hbase.comp_injective PNat.coe_injective) fun d ↦ ?_
        have hzeta_norm : ‖zeta7‖ = 1 := by
          rw [show zeta7 = Complex.exp (↑(2 * Real.pi / 7) * Complex.I) by
            simp only [zeta7]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        simp only [Function.comp_apply, norm_mul, norm_pow, Complex.norm_natCast, hzeta_norm, one_pow, mul_one]
        rw [pow_mul]
        simpa using mul_le_mul_of_nonneg_right (norm_leg7ZMod_le_one (b.val : ZMod 7))
          (mul_nonneg (sq_nonneg _) (pow_nonneg (pow_nonneg (norm_nonneg q) _) _))
      simp_rw [← tsum_mul_left]; rw [← Summable.tsum_finsetSum (fun b _ ↦ hdsumm b)]
      refine tsum_congr fun d ↦ ?_
      have hfac : (∑ b : Fin 7, leg7ZMod (b.val : ZMod 7) *
            ((d : ℂ) ^ 2 * zeta7 ^ ((d : ℕ) * b.val) * q ^ ((k : ℕ) * (d : ℕ)))) =
          (∑ b : Fin 7, leg7ZMod (b.val : ZMod 7) * zeta7 ^ ((d : ℕ) * b.val)) *
            ((d : ℂ) ^ 2 * q ^ ((k : ℕ) * (d : ℕ))) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfac, gauss7_mul d, leg7ZMod_natCast d]; ring
    rw [hk0]; simp_rw [hkpos, tsum_mul_left, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show 2 * (((7 : ℂ) ^ 3)⁻¹ * ((-2 * Real.pi * Complex.I) ^ 3 / (2 : ℕ)!) * gauss7 *
        ∑' k : ℕ+, ∑' d : ℕ+, (leg7 d : ℂ) * (d : ℂ) ^ 2 * q ^ ((k : ℕ) * (d : ℕ))) =
      c1Val * ∑' k : ℕ+, ∑' d : ℕ+, (leg7 d : ℂ) * (d : ℂ) ^ 2 * q ^ ((k : ℕ) * (d : ℕ)) by
      unfold c1Val; ring]
    congr 2
    have h2d_norm : Summable fun p : ℕ+ × ℕ+ ↦
        ‖(leg7 p.2 : ℂ) * (p.2 : ℂ) ^ 2 * q ^ ((p.1 : ℕ) * (p.2 : ℕ))‖ := by
      have hsig : Summable fun n : ℕ ↦ (ArithmeticFunction.sigma 2 n : ℝ) * ‖q‖ ^ n :=
        ((EisensteinSeries.summable_sigma_mul_cexp_pow (k := 3) (by decide) τ).norm).congr fun n ↦ by simp [q]
      have hpos : Summable fun n : ℕ+ ↦ ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ 2 * ‖q‖ ^ (n : ℕ) := by
        refine (hsig.comp_injective PNat.coe_injective).congr fun n ↦ ?_
        simp only [Function.comp_apply, ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.sum_mul]
      have hdom : Summable fun p : ℕ+ × ℕ+ ↦ ((p.2 : ℝ) ^ 2 * ‖q‖ ^ ((p.1 : ℕ) * (p.2 : ℕ))) := by
        have hfib (n : ℕ+) : Summable fun p : {p : ℕ+ × ℕ+ // p.1 * p.2 = n} ↦
            (p.1.2 : ℝ) ^ 2 * ‖q‖ ^ ((p.1.1 : ℕ) * (p.1.2 : ℕ)) := by
          have : Finite {p : ℕ+ × ℕ+ // p.1 * p.2 = n} := Finite.of_equiv _ (pnatMulFiberEquiv n).symm
          exact Summable.of_finite
        have hsum_fib (n : ℕ+) : (∑' p : {p : ℕ+ × ℕ+ // p.1 * p.2 = n},
              (p.1.2 : ℝ) ^ 2 * ‖q‖ ^ ((p.1.1 : ℕ) * (p.1.2 : ℕ))) =
            ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ 2 * ‖q‖ ^ (n : ℕ) := by
          have h1 : (∑' p : {p : ℕ+ × ℕ+ // p.1 * p.2 = n}, (p.1.2 : ℝ) ^ 2 * ‖q‖ ^ ((p.1.1 : ℕ) * (p.1.2 : ℕ))) =
              ∑' p : {p : ℕ+ × ℕ+ // p.1 * p.2 = n}, ((pnatMulFiberEquiv n p).1 : ℝ) ^ 2 * ‖q‖ ^ (n : ℕ) :=
            tsum_congr fun p ↦ by
              have hp : (p.1.1 : ℕ) * (p.1.2 : ℕ) = (n : ℕ) := congrArg PNat.val p.2
              rw [hp]; rfl
          rw [h1, (pnatMulFiberEquiv n).tsum_eq (fun d : {d : ℕ // d ∈ (n : ℕ).divisors} ↦ (d.1 : ℝ) ^ 2 * ‖q‖ ^ (n : ℕ)),
            tsum_fintype]
          exact Finset.sum_coe_sort (n : ℕ).divisors (fun d : ℕ ↦ (d : ℝ) ^ 2 * ‖q‖ ^ (n : ℕ))
        rw [← Equiv.summable_iff (Equiv.sigmaFiberEquiv (fun p : ℕ+ × ℕ+ ↦ p.1 * p.2))]
        change Summable fun c : (y : ℕ+) × {p : ℕ+ × ℕ+ // p.1 * p.2 = y} ↦
          (c.2.1.2 : ℝ) ^ 2 * ‖q‖ ^ ((c.2.1.1 : ℕ) * (c.2.1.2 : ℕ))
        rw [summable_sigma_of_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))]
        exact ⟨hfib, by simpa [hsum_fib] using hpos⟩
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hdom
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
      have hleg_le : ‖(leg7 p.2 : ℂ)‖ ≤ 1 := by rw [← leg7ZMod_natCast]; exact norm_leg7ZMod_le_one _
      calc ‖(leg7 p.2 : ℂ)‖ * (p.2 : ℝ) ^ 2 * ‖q‖ ^ ((p.1 : ℕ) * (p.2 : ℕ))
          ≤ 1 * (p.2 : ℝ) ^ 2 * ‖q‖ ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by gcongr
        _ = _ := by ring
    let eSig := Equiv.sigmaFiberEquiv (fun p : ℕ+ × ℕ+ ↦ p.1 * p.2)
    have hsig_s : Summable fun c : (y : ℕ+) × {p : ℕ+ × ℕ+ // p.1 * p.2 = y} ↦
        (leg7 (eSig c).2 : ℂ) * ((eSig c).2 : ℂ) ^ 2 * q ^ (((eSig c).1 : ℕ) * ((eSig c).2 : ℕ)) :=
      eSig.summable_iff.mpr h2d_norm.of_norm
    rw [← Summable.tsum_prod h2d_norm.of_norm, ← eSig.tsum_eq, Summable.tsum_sigma hsig_s]
    refine tsum_congr fun n ↦ ?_
    have hfib_eq : (∑' p : {p : ℕ+ × ℕ+ // p.1 * p.2 = n},
          (leg7 (eSig ⟨n, p⟩).2 : ℂ) * ((eSig ⟨n, p⟩).2 : ℂ) ^ 2 *
            q ^ (((eSig ⟨n, p⟩).1 : ℕ) * ((eSig ⟨n, p⟩).2 : ℕ))) =
        ∑' d : {d : ℕ // d ∈ (n : ℕ).divisors}, (leg7 d.1 : ℂ) * (d.1 : ℂ) ^ 2 * q ^ (n : ℕ) := by
      rw [← (pnatMulFiberEquiv n).tsum_eq (fun d : {d : ℕ // d ∈ (n : ℕ).divisors} ↦ (leg7 d.1 : ℂ) * (d.1 : ℂ) ^ 2 * q ^ (n : ℕ))]
      exact tsum_congr fun p ↦ by
        have hp : p.1.1.1 * p.1.2.1 = n.1 := congrArg PNat.val p.2
        change (leg7 p.1.2.1 : ℂ) * (p.1.2.1 : ℂ) ^ 2 * q ^ (p.1.1.1 * p.1.2.1) = _
        rw [hp]; rfl
    rw [hfib_eq, tsum_fintype,
      Finset.sum_coe_sort (n : ℕ).divisors (fun d : ℕ ↦ (leg7 d : ℂ) * (d : ℂ) ^ 2 * q ^ (n : ℕ)),
      Finset.sum_mul]
  have hS : Summable fun n : ℕ ↦
      (∑ d ∈ (n + 1).divisors, (leg7 d : ℂ) * (d : ℂ) ^ 2) * q ^ (n + 1) := by
    refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr
      (EisensteinSeries.summable_sigma_mul_cexp_pow (k := 3) (by decide) τ).norm) fun n ↦ ?_
    rw [norm_mul, norm_pow, norm_mul, norm_pow]
    simpa [q] using mul_le_mul_of_nonneg_right (norm_sum_leg7_sq_le_sigma (n + 1))
      (pow_nonneg (norm_nonneg q) (n + 1))
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, map_add, PowerSeries.coeff_C,
    PowerSeries.coeff_C_mul, coeff_leg7Lambert ℂ 2 0, ite_true, mul_zero, add_zero,
    pow_zero, smul_eq_mul, mul_one]
  rw [show eis7Full τ - c0Val = c1Val * ∑' n : ℕ,
      (∑ d ∈ (n + 1).divisors, (leg7 d : ℂ) * (d : ℂ) ^ 2) * q ^ (n + 1) by
    rw [heval, tsum_pnat_eq_tsum_succ (f := fun n ↦ (∑ d ∈ n.divisors, (leg7 d : ℂ) * (d : ℂ) ^ 2) * q ^ n)]; ring]
  convert (hS.mul_left c1Val).hasSum using 1
  · ext n; simp only [ite_eq_right (Nat.succ_ne_zero n), zero_add, coeff_leg7Lambert ℂ 2 (n + 1), hq_eq]; ring
  · rw [tsum_mul_left]

private lemma eis7Full_summable_norm (τ : ℍ) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.C c0Val + PowerSeries.C c1Val * leg7Lambert ℂ 2).coeff n) *
      (Periodic.qParam (1 : ℝ) τ) ^ n‖ := by
  rw [← summable_nat_add_iff 1]
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hq_eq : Periodic.qParam (1 : ℝ) τ = q := by simp [Periodic.qParam, q]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((summable_nat_add_iff 1).mpr
      (EisensteinSeries.summable_sigma_mul_cexp_pow (k := 3) (by decide) τ).norm).mul_left ‖c1Val‖)
  simp only [map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n), zero_add,
    PowerSeries.coeff_C_mul, coeff_leg7Lambert ℂ 2 (n + 1), hq_eq, norm_mul, norm_pow]
  rw [mul_assoc]; gcongr; exact norm_sum_leg7_sq_le_sigma (n + 1)

private noncomputable def eis7FullSqMF : ModularForm (CongruenceSubgroup.Gamma0 7) 6 :=
  (L3Val ^ 2) • eis7StarSqMF

private lemma qExpansion_eis7FullSqMF :
    qExpansion 1 (eis7FullSqMF : ℍ → ℂ) =
      (PowerSeries.C c0Val + PowerSeries.C c1Val * leg7Lambert ℂ 2) ^ 2 := by
  set S : ℂ⟦X⟧ := PowerSeries.C c0Val + PowerSeries.C c1Val * leg7Lambert ℂ 2
  ext m
  exact (ModularFormClass.qExpansion_coeff_unique (f := eis7FullSqMF)
    (c := fun n ↦ (S ^ 2).coeff n) one_pos (one_mem_strictPeriods_gamma0 7) (fun τ ↦ by
      rw [show (eis7FullSqMF : ℍ → ℂ) τ = eis7Full τ * eis7Full τ by
        change L3Val ^ 2 * (eis7Star τ * eis7Star τ) = _; rw [eis7Full_eq_L3_mul_eis7Star τ]; ring]
      have hN := eis7Full_summable_norm τ
      have hts : (∑' n, S.coeff n * Periodic.qParam (1 : ℝ) τ ^ n) = eis7Full τ := by
        simpa [S, smul_eq_mul] using (eis7Full_hasSum τ).tsum_eq
      have hprod : HasSum (fun n ↦ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (S.coeff p.1 * Periodic.qParam (1 : ℝ) τ ^ p.1) *
            (S.coeff p.2 * Periodic.qParam (1 : ℝ) τ ^ p.2)) (eis7Full τ * eis7Full τ) := by
        rw [← hts, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hN hN]
        exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hN hN).of_norm.hasSum
      convert hprod using 1; ext n
      rw [sq, PowerSeries.coeff_mul, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]; ring) m).symm

end FullSumAndQExpansion

/-! ### Section 4: Sturm-Bound Proof & `q⁵` Disambiguation for `LN_p053_qs_leg1` -/

section SturmDisambiguation

private lemma leg7_sq_algebra {f1 f7 L : ℤ⟦X⟧} {c1 : ℂ} (hc1 : c1 ≠ 0)
    (h10 : f1.constantCoeff = 1)
    (h : (0 : ℂ⟦X⟧) =
      PowerSeries.C ((-(8 / 7 : ℂ) * c1) ^ 2) * PowerSeries.map (Int.castRingHom ℂ) (f1 ^ 2 * f7 ^ 2) +
      PowerSeries.C (2 * (-(8 / 7 : ℂ) * c1) * c1) * PowerSeries.map (Int.castRingHom ℂ) (f1 ^ 2 * f7 ^ 2 * L) +
      PowerSeries.C (c1 ^ 2) * PowerSeries.map (Int.castRingHom ℂ) (f1 ^ 2 * f7 ^ 2 * L ^ 2) -
      PowerSeries.C ((64 / 49 : ℂ) * c1 ^ 2) * PowerSeries.map (Int.castRingHom ℂ) (f1 ^ 16) -
      PowerSeries.C ((784 / 49 : ℂ) * c1 ^ 2) * PowerSeries.map (Int.castRingHom ℂ) (X * f1 ^ 12 * f7 ^ 4) -
      PowerSeries.C ((2401 / 49 : ℂ) * c1 ^ 2) * PowerSeries.map (Int.castRingHom ℂ) (X ^ 2 * f1 ^ 8 * f7 ^ 8)) :
    PowerSeries.map (Int.castRingHom ℂ) ((8 * f1 ^ 7 + 49 * X * f1 ^ 3 * f7 ^ 4) ^ 2) =
      PowerSeries.map (Int.castRingHom ℂ) ((f7 * (8 - 7 * L)) ^ 2) := by
  have hc (a b : ℂ) (hab : a = c1 ^ 2 / 49 * b) : PowerSeries.C a = PowerSeries.C (c1 ^ 2 / 49) * PowerSeries.C b := by
    rw [← map_mul, hab]
  rw [hc ((-(8 / 7 : ℂ) * c1) ^ 2) 64 (by ring), hc (2 * (-(8 / 7 : ℂ) * c1) * c1) (-112) (by ring),
    hc (c1 ^ 2) 49 (by ring), hc ((64 / 49 : ℂ) * c1 ^ 2) 64 (by ring),
    hc ((784 / 49 : ℂ) * c1 ^ 2) 784 (by ring), hc ((2401 / 49 : ℂ) * c1 ^ 2) 2401 (by ring)] at h
  simp only [map_neg, map_ofNat, map_mul, map_pow, map_add, map_sub, PowerSeries.map_X] at h ⊢
  set E1 : ℂ⟦X⟧ := PowerSeries.map (Int.castRingHom ℂ) f1
  set E7 : ℂ⟦X⟧ := PowerSeries.map (Int.castRingHom ℂ) f7
  set EL : ℂ⟦X⟧ := PowerSeries.map (Int.castRingHom ℂ) L
  have hfac : PowerSeries.C (c1 ^ 2 / 49) * (E1 ^ 2 * ((E7 * (8 - 7 * EL)) ^ 2 -
      (8 * E1 ^ 7 + 49 * X * E1 ^ 3 * E7 ^ 4) ^ 2)) = 0 := by linear_combination -h
  have hU1 : IsUnit (PowerSeries.C (c1 ^ 2 / 49)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C, isUnit_iff_ne_zero]
    exact div_ne_zero (pow_ne_zero 2 hc1) (by norm_num)
  have hU2 : IsUnit (E1 ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, h10]; simp
  exact (sub_eq_zero.mp (hU2.mul_left_cancel ((hU1.mul_left_cancel (hfac.trans (mul_zero _).symm)).trans (mul_zero _).symm))).symm

private theorem leg7_weight3_cleared_int :
    8 * (eulerProd ℤ) ^ 7 + 49 * X * (eulerProd ℤ) ^ 3 * (eulerProdPow ℤ 7) ^ 4 =
      eulerProdPow ℤ 7 * (8 - 7 * leg7Lambert ℤ 2) := by
  set f1 : ℤ⟦X⟧ := eulerProd ℤ; set f7 : ℤ⟦X⟧ := eulerProdPow ℤ 7; set L : ℤ⟦X⟧ := leg7Lambert ℤ 2
  let a0 : ℂ := c0Val ^ 2
  let a1 : ℂ := 2 * c0Val * (7 * c0Val + c1Val)
  let a2 : ℂ := 63 * c0Val ^ 2 + 30 * c0Val * c1Val + c1Val ^ 2
  let a3 : ℂ := 2 * (5 * c0Val + c1Val) * (7 * c0Val + 8 * c1Val)
  let a4 : ℂ := -(c0Val - 4 * c1Val) * (7 * c0Val + 8 * c1Val)
  let ac : Fin 5 → ℂ := ![a0, a1, a2, a3, a4]
  let F_diff : ModularForm (CongruenceSubgroup.Gamma0 7) 6 :=
    eis7FullSqMF - ∑ j : Fin 5, ac j • leg7BasisMF j
  set P0 : ℤ⟦X⟧ := f1 ^ 16; set P1 : ℤ⟦X⟧ := X * f1 ^ 12 * f7 ^ 4
  set P2 : ℤ⟦X⟧ := X ^ 2 * f1 ^ 8 * f7 ^ 8; set P3 : ℤ⟦X⟧ := X ^ 3 * f1 ^ 4 * f7 ^ 12
  set P4 : ℤ⟦X⟧ := X ^ 4 * f7 ^ 16
  set Q0 : ℤ⟦X⟧ := f1 ^ 2 * f7 ^ 2; set Q1 : ℤ⟦X⟧ := f1 ^ 2 * f7 ^ 2 * L
  set Q2 : ℤ⟦X⟧ := f1 ^ 2 * f7 ^ 2 * L ^ 2
  have hqDiff_mul : ((eulerProd ℂ) ^ 2 * (eulerProdPow ℂ 7) ^ 2) * qExpansion 1 (F_diff : ℍ → ℂ) =
      PowerSeries.C (c0Val ^ 2) * PowerSeries.map (Int.castRingHom ℂ) Q0 +
      PowerSeries.C (2 * c0Val * c1Val) * PowerSeries.map (Int.castRingHom ℂ) Q1 +
      PowerSeries.C (c1Val ^ 2) * PowerSeries.map (Int.castRingHom ℂ) Q2 -
      PowerSeries.C a0 * PowerSeries.map (Int.castRingHom ℂ) P0 -
      PowerSeries.C a1 * PowerSeries.map (Int.castRingHom ℂ) P1 -
      PowerSeries.C a2 * PowerSeries.map (Int.castRingHom ℂ) P2 -
      PowerSeries.C a3 * PowerSeries.map (Int.castRingHom ℂ) P3 -
      PowerSeries.C a4 * PowerSeries.map (Int.castRingHom ℂ) P4 := by
    have hqSub : qExpansion 1 (F_diff : ℍ → ℂ) =
        qExpansion 1 (eis7FullSqMF : ℍ → ℂ) - ∑ j : Fin 5, ac j • qExpansion 1 (leg7BasisMF j : ℍ → ℂ) := by
      have hsub : qExpansion 1 (F_diff : ℍ → ℂ) =
          qExpansion 1 (eis7FullSqMF : ℍ → ℂ) -
            qExpansion 1 ((∑ j : Fin 5, ac j • leg7BasisMF j : ModularForm _ 6) : ℍ → ℂ) := by
        simpa [F_diff, FunLike.coe_sub] using
          ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_gamma0 7)
            eis7FullSqMF (∑ j : Fin 5, ac j • leg7BasisMF j)
      rw [hsub, qExp_sum_gamma0]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa [FunLike.coe_smul] using
        ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 7) (ac j) (leg7BasisMF j)
    rw [hqSub, qExpansion_eis7FullSqMF, mul_sub, Finset.mul_sum]
    simp_rw [mul_smul_comm, qExpansion_leg7BasisMF_cleared]
    simp only [Fin.sum_univ_five, ac, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      P0, P1, P2, P3, P4, Q0, Q1, Q2, f1, f7, L, map_mul, map_pow, PowerSeries.map_X,
      map_eulerProd, map_eulerProdPow, map_leg7Lambert, PowerSeries.smul_eq_C_mul, map_ofNat]
    norm_num; ring
  let zf1 := ztEulerProdPow 5 1; let zf7 := ztEulerProdPow 5 7; let zL := ztLeg7Lambert 2 5
  let zP0 := ztPow 5 zf1 16
  let zP1 := ztShift 5 1 (ztMul 5 (ztPow 5 zf1 12) (ztPow 5 zf7 4))
  let zP2 := ztShift 5 2 (ztMul 5 (ztPow 5 zf1 8) (ztPow 5 zf7 8))
  let zP3 := ztShift 5 3 (ztMul 5 (ztPow 5 zf1 4) (ztPow 5 zf7 12))
  let zP4 := ztShift 5 4 (ztPow 5 zf7 16)
  let zQ0 := ztMul 5 (ztPow 5 zf1 2) (ztPow 5 zf7 2)
  let zQ1 := ztMul 5 zQ0 zL; let zQ2 := ztMul 5 zQ0 (ztPow 5 zL 2)
  have hm1 : MatchesUpTo 5 f1 zf1 := matchesUpTo_eulerProd 5
  have hm7 : MatchesUpTo 5 f7 zf7 := matchesUpTo_eulerProdPow 5 (by decide : 7 ≠ 0)
  have hmL : MatchesUpTo 5 L zL := matchesUpTo_leg7Lambert 2 5
  have hmP0 : MatchesUpTo 5 P0 zP0 := matchesUpTo_pow hm1 16
  have hmP1 : MatchesUpTo 5 P1 zP1 := by
    simpa only [P1, pow_one, mul_assoc] using matchesUpTo_X_pow_mul (k := 1) (matchesUpTo_mul (matchesUpTo_pow hm1 12) (matchesUpTo_pow hm7 4))
  have hmP2 : MatchesUpTo 5 P2 zP2 := by
    simpa only [P2, mul_assoc] using matchesUpTo_X_pow_mul (k := 2) (matchesUpTo_mul (matchesUpTo_pow hm1 8) (matchesUpTo_pow hm7 8))
  have hmP3 : MatchesUpTo 5 P3 zP3 := by
    simpa only [P3, mul_assoc] using matchesUpTo_X_pow_mul (k := 3) (matchesUpTo_mul (matchesUpTo_pow hm1 4) (matchesUpTo_pow hm7 12))
  have hmP4 : MatchesUpTo 5 P4 zP4 := matchesUpTo_X_pow_mul (k := 4) (matchesUpTo_pow hm7 16)
  have hmQ0 : MatchesUpTo 5 Q0 zQ0 := matchesUpTo_mul (matchesUpTo_pow hm1 2) (matchesUpTo_pow hm7 2)
  have hmQ1 : MatchesUpTo 5 Q1 zQ1 := matchesUpTo_mul hmQ0 hmL
  have hmQ2 : MatchesUpTo 5 Q2 zQ2 := matchesUpTo_mul hmQ0 (matchesUpTo_pow hmL 2)
  have hC00 : ∀ i : Fin 5, ztCoeff zQ0 i.1 - (ztCoeff zP0 i.1 + 14 * ztCoeff zP1 i.1 +
      63 * ztCoeff zP2 i.1 + 70 * ztCoeff zP3 i.1 - 7 * ztCoeff zP4 i.1) = 0 := by decide
  have hC01 : ∀ i : Fin 5, 2 * ztCoeff zQ1 i.1 - (2 * ztCoeff zP1 i.1 + 30 * ztCoeff zP2 i.1 +
      94 * ztCoeff zP3 i.1 + 20 * ztCoeff zP4 i.1) = 0 := by decide
  have hC11 : ∀ i : Fin 5, ztCoeff zQ2 i.1 - (ztCoeff zP2 i.1 + 16 * ztCoeff zP3 i.1 +
      32 * ztCoeff zP4 i.1) = 0 := by decide
  have h5_00 : ztCoeff zQ0 5 - (ztCoeff zP0 5 + 14 * ztCoeff zP1 5 + 63 * ztCoeff zP2 5 +
      70 * ztCoeff zP3 5 - 7 * ztCoeff zP4 5) = 0 := by decide
  have h5_01 : 2 * ztCoeff zQ1 5 - (2 * ztCoeff zP1 5 + 30 * ztCoeff zP2 5 +
      94 * ztCoeff zP3 5 + 20 * ztCoeff zP4 5) = -84 := by decide
  have h5_11 : ztCoeff zQ2 5 - (ztCoeff zP2 5 + 16 * ztCoeff zP3 5 + 32 * ztCoeff zP4 5) = -96 := by decide
  have hRHS_coeff : ∀ i ≤ 5,
      (((eulerProd ℂ) ^ 2 * (eulerProdPow ℂ 7) ^ 2) * qExpansion 1 (F_diff : ℍ → ℂ)).coeff i =
      c0Val ^ 2 * ((ztCoeff zQ0 i - (ztCoeff zP0 i + 14 * ztCoeff zP1 i + 63 * ztCoeff zP2 i +
          70 * ztCoeff zP3 i - 7 * ztCoeff zP4 i) : ℤ) : ℂ) +
      c0Val * c1Val * ((2 * ztCoeff zQ1 i - (2 * ztCoeff zP1 i + 30 * ztCoeff zP2 i +
          94 * ztCoeff zP3 i + 20 * ztCoeff zP4 i) : ℤ) : ℂ) +
      c1Val ^ 2 * ((ztCoeff zQ2 i - (ztCoeff zP2 i + 16 * ztCoeff zP3 i + 32 * ztCoeff zP4 i) : ℤ) : ℂ) := by
    intro i hi; rw [hqDiff_mul]
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      hmP0 i hi, hmP1 i hi, hmP2 i hi, hmP3 i hi, hmP4 i hi, hmQ0 i hi, hmQ1 i hi, hmQ2 i hi,
      Int.coe_castRingHom]
    push_cast; dsimp only [a0, a1, a2, a3, a4]; ring
  have hF0 : F_diff = 0 := eq_zero_of_gamma0_sturm (N := 7) (k := 6) (by
    rw [show (6 * dedekindPsi 7) / 12 = 4 by rw [dedekindPsi_seven]]
    exact coeff_eq_zero_of_unit_mul_le (u := (eulerProd ℂ) ^ 2 * (eulerProdPow ℂ 7) ^ 2)
      (by simp [constantCoeff_eulerProdPow ℂ (k := 7) (by decide)])
      fun i hi ↦ by
        rw [hRHS_coeff i (by omega), hC00 ⟨i, by omega⟩, hC01 ⟨i, by omega⟩, hC11 ⟨i, by omega⟩]
        simp)
  have hq0 : qExpansion 1 (F_diff : ℍ → ℂ) = 0 := by rw [hF0]; exact UpperHalfPlane.qExpansion_zero 1
  have hlin : 7 * c0Val + 8 * c1Val = 0 := by
    have h5 := hRHS_coeff 5 le_rfl
    rw [hq0, mul_zero, map_zero, h5_00, h5_01, h5_11] at h5
    have hfac : -12 * c1Val * (7 * c0Val + 8 * c1Val) = 0 := by push_cast at h5; linear_combination -h5
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) c1Val_ne_zero)
  have hsq_C : PowerSeries.map (Int.castRingHom ℂ) ((8 * f1 ^ 7 + 49 * X * f1 ^ 3 * f7 ^ 4) ^ 2) =
      PowerSeries.map (Int.castRingHom ℂ) ((f7 * (8 - 7 * L)) ^ 2) := by
    rw [hq0, mul_zero] at hqDiff_mul
    have hc0 : c0Val = -(8 / 7 : ℂ) * c1Val := by linear_combination (1 / 7 : ℂ) * hlin
    have ha3_0 : a3 = 0 := by dsimp only [a3]; rw [hlin, mul_zero]
    have ha4_0 : a4 = 0 := by dsimp only [a4]; rw [hlin, mul_zero]
    have ha0_v : a0 = (64 / 49 : ℂ) * c1Val ^ 2 := by dsimp only [a0]; rw [hc0]; ring
    have ha1_v : a1 = (784 / 49 : ℂ) * c1Val ^ 2 := by dsimp only [a1]; rw [hc0]; ring
    have ha2_v : a2 = (2401 / 49 : ℂ) * c1Val ^ 2 := by dsimp only [a2]; rw [hc0]; ring
    rw [ha0_v, ha1_v, ha2_v, ha3_0, ha4_0, hc0] at hqDiff_mul
    simp only [map_zero, zero_mul, sub_zero] at hqDiff_mul
    exact leg7_sq_algebra c1Val_ne_zero (constantCoeff_eulerProd ℤ) hqDiff_mul
  have hsq_Z : (8 * f1 ^ 7 + 49 * X * f1 ^ 3 * f7 ^ 4) ^ 2 = (f7 * (8 - 7 * L)) ^ 2 :=
    powerSeries_eq_of_map_intCast_complex (by
      simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X] using hsq_C)
  have hsum_cc : ((8 * f1 ^ 7 + 49 * X * f1 ^ 3 * f7 ^ 4) + f7 * (8 - 7 * L)).constantCoeff ≠ 0 := by
    have hL0 : L.constantCoeff = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_leg7Lambert ℤ 2 0]; rfl
    simp [f1, f7, hL0, constantCoeff_eulerProdPow ℤ (by decide : 7 ≠ 0), map_ofNat]
  exact sub_eq_zero.mp (mul_left_cancel_of_constantCoeff_ne_zero hsum_cc (by linear_combination hsq_Z))

/-- Cleared-denominator form of `LN_p053_qs_leg1` over any commutative ring `R`:
`8 f(-q)⁷ + 49 q f(-q)³ f(-q⁷)⁴ = f(-q⁷) * (8 - 7 ∑_{n≥1} (n/7) n² qⁿ/(1-qⁿ))`. -/
theorem LN_p053_qs_leg1_cleared (R : Type*) [CommRing R] :
    8 * (eulerProd R) ^ 7 + 49 * X * (eulerProd R) ^ 3 * (eulerProdPow R 7) ^ 4 =
      eulerProdPow R 7 * (8 - 7 * leg7Lambert R 2) := by
  simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
    map_eulerProd, map_eulerProdPow, map_leg7Lambert] using
    congrArg (PowerSeries.map (Int.castRingHom R)) leg7_weight3_cleared_int

/-- Catalog ID: LN_p053_qs_leg1
Book p. 53, level-7 weight-3 Legendre–Lambert identity (field form):
`8 f(-q)⁷ / f(-q⁷) + 49 q f(-q)³ f(-q⁷)³ = 8 - 7 ∑_{n≥1} (n/7) n² qⁿ/(1-qⁿ)`. -/
theorem LN_p053_qs_leg1 {K : Type*} [Field K] :
    8 * (eulerProd K) ^ 7 * (eulerProdPow K 7)⁻¹ +
      49 * X * (eulerProd K) ^ 3 * (eulerProdPow K 7) ^ 3 =
    8 - 7 * leg7Lambert K 2 := by
  have h7 : (eulerProdPow K 7).constantCoeff ≠ 0 := by
    simp [constantCoeff_eulerProdPow K (by decide : 7 ≠ 0)]
  have hi7 : eulerProdPow K 7 * (eulerProdPow K 7)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ h7
  refine (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h7)).mul_left_cancel ?_
  linear_combination LN_p053_qs_leg1_cleared K + 8 * (eulerProd K) ^ 7 * hi7

end SturmDisambiguation

end LostNotebook.Wave3.SturmLambertLeg1
