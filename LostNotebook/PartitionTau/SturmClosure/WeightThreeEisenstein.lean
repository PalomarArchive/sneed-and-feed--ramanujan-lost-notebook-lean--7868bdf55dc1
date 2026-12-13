/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm
public import LostNotebook.PartitionTau.SturmClosure.AlgebraicClosures
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Weight-3 Twisted Eisenstein Engine & Level-3 Identity (`LN_p152_eq12_2`)

This module builds reusable weight-3 twisted Eisenstein series `E3Type1 N χ` and `E3Type2 N χ`
atop Mathlib's `eisensteinSeries` and closes Ramanujan's level-3 weight-3 identity:

* `LN_p152_eq12_2`:
  `x (x^3; x^3)_∞^9 / (x; x)_∞^3 = ∑_{n ≥ 1} n^2 x^n / (1 + x^n + x^{2n})`

The exported weight-3 Eisenstein series and divisor-series helpers are reused by
`LostNotebook.PartitionTau.SturmClosure.Level7WeightThree` for `LN_p145_eq8_1` and `LN_p145_eq8_2`.
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm PowerSeries
open UpperHalfPlane hiding I
open LostNotebook LostNotebook.Core.ModularSturm
open scoped CongruenceSubgroup MatrixGroups Manifold Pointwise Real Topology

namespace LostNotebook.PartitionTau.SturmClosure

/-! ### Section 1: Formal Legendre-Lambert Power Series Definitions -/

section LambertDefs

/-- Formal power series `∑_{n ≥ 1} (∑_{d ∣ n} (d / 3) (n / d)^2) X^n` in `R⟦X⟧`, equal to both
`∑_{n ≥ 1} n^2 X^n / (1 + X^n + X^{2n})` and `∑_{m ≥ 1} (m / 3) X^m (1 + X^m) / (1 - X^m)^3`. -/
def lambertMod3Weight3 (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else ∑ d ∈ n.divisors, (legendre3 d : R) * ((n / d : ℕ) : R) ^ 2

/-- Formal power series `∑_{n ≥ 1} (∑_{d ∣ n} (d / 7) (n / d)^2) X^n` in `R⟦X⟧`, equal to
`∑_{m ≥ 1} (m / 7) X^m (1 + X^m) / (1 - X^m)^3`. -/
def lambertMod7Type1 (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else ∑ d ∈ n.divisors, (legendre7 d : R) * ((n / d : ℕ) : R) ^ 2

/-- Formal power series `∑_{n ≥ 1} (∑_{d ∣ n} (d / 7) d^2) X^n` in `R⟦X⟧`, equal to
`∑_{m ≥ 1} (m / 7) m^2 X^m / (1 - X^m)`. -/
def lambertMod7Type2 (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else ∑ d ∈ n.divisors, (legendre7 d : R) * (d : R) ^ 2

theorem map_lambertMod3Weight3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (lambertMod3Weight3 R) = lambertMod3Weight3 S := by
  ext n
  rw [PowerSeries.coeff_map, lambertMod3Weight3, lambertMod3Weight3, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  split_ifs
  · simp
  · simp [map_sum, map_mul, map_pow, map_intCast, map_natCast]

theorem map_lambertMod7Type1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (lambertMod7Type1 R) = lambertMod7Type1 S := by
  ext n
  rw [PowerSeries.coeff_map, lambertMod7Type1, lambertMod7Type1, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  split_ifs
  · simp
  · simp [map_sum, map_mul, map_pow, map_intCast, map_natCast]

theorem map_lambertMod7Type2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (lambertMod7Type2 R) = lambertMod7Type2 S := by
  ext n
  rw [PowerSeries.coeff_map, lambertMod7Type2, lambertMod7Type2, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  split_ifs
  · simp
  · simp [map_sum, map_mul, map_pow, map_intCast, map_natCast]

/-- Constant coefficient of `eulerProd R` is `1`. -/
theorem constantCoeff_eulerProd' (R : Type*) [CommRing R] :
    (eulerProd R).constantCoeff = 1 := by
  have h := congrArg PowerSeries.constantCoeff (eulerProd_mul_partitionGenFun R)
  rw [map_mul, constantCoeff_partitionGenFun, mul_one, map_one] at h
  exact h

/-- Constant coefficient of `eulerProdPow R δ` is `1` for `δ ≠ 0`. -/
theorem constantCoeff_eulerProdPow' (R : Type*) [CommRing R] {δ : ℕ} (hδ : δ ≠ 0) :
    (eulerProdPow R δ).constantCoeff = 1 := by
  rw [eulerProdPow_eq_expand R hδ, PowerSeries.constantCoeff_expand, constantCoeff_eulerProd']

/-- Equivalence of the two divisor-sum forms of `lambertMod3Weight3`:
`∑_{d ∣ n} (d / 3) (n / d)^2 = ∑_{k ∣ n} k^2 ((n / k) / 3)` (matching `∑ k^2 x^k / (1 + x^k + x^{2k})`). -/
theorem coeff_lambertMod3Weight3_eq_sum_sq_mul_legendre3 (R : Type*) [CommRing R] (n : ℕ) :
    (lambertMod3Weight3 R).coeff n =
      if n = 0 then 0 else ∑ k ∈ n.divisors, (k : R) ^ 2 * (legendre3 (n / k) : R) := by
  rw [lambertMod3Weight3, PowerSeries.coeff_mk]
  split_ifs with hn
  · rfl
  · refine Finset.sum_bij (fun d _ ↦ n / d)
      (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩)
      (fun d₁ hd₁ d₂ hd₂ h ↦ by
        have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
        have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
        have hq : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
          (Nat.dvd_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hd₁)
        rw [h] at h1
        exact Nat.eq_of_mul_eq_mul_right (h ▸ hq) (h1.trans h2.symm))
      (fun k hk ↦ ⟨n / k, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), hn⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hk) hn⟩)
      (fun d hd ↦ by
        rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn, mul_comm])

end LambertDefs

/-! ### Section 2: Weighted Divisor-Sum Fiber Rearrangement & `q`-Expansion Helper -/

section DivisorSeries

private def mulFiberEquivDivisors (m : ℕ) :
    {p : ℕ+ × ℕ+ // (p.1 : ℕ) * (p.2 : ℕ) = m} ≃ m.divisors where
  toFun := fun ⟨p, hp⟩ ↦
    ⟨p.1, Nat.mem_divisors.mpr ⟨⟨p.2, hp.symm⟩, Nat.ne_of_gt (hp ▸ Nat.mul_pos p.1.pos p.2.pos)⟩⟩
  invFun := fun ⟨d, hd⟩ ↦
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hm_ne : m ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) hdvd) hd_pos
    ⟨(⟨d, hd_pos⟩, ⟨m / d, hq_pos⟩), Nat.mul_div_cancel' hdvd⟩
  left_inv := fun ⟨p, hp⟩ ↦ by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change m / (p.1 : ℕ) = (p.2 : ℕ)
      rw [← hp, Nat.mul_div_cancel_left _ p.1.pos]
  right_inv := fun ⟨_, _⟩ ↦ rfl

theorem summable_and_hasSum_divisor_series (g : ℕ → ℕ → ℂ)
    (hg : ∀ a b : ℕ, ‖g a b‖ ≤ ((a * b : ℕ) : ℝ) ^ 2) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ+ × ℕ+ ↦ g p.1 p.2 * q ^ ((p.1 : ℕ) * (p.2 : ℕ))) ∧
      HasSum (fun m : ℕ ↦ (∑ d ∈ m.divisors, g d (m / d)) * q ^ m)
        (∑' a : ℕ+, ∑' b : ℕ+, g a b * q ^ ((a : ℕ) * (b : ℕ))) := by
  let f : ℕ+ × ℕ+ → ℂ := fun p ↦ g p.1 p.2 * q ^ ((p.1 : ℕ) * (p.2 : ℕ))
  let proj : ℕ+ × ℕ+ → ℕ := fun p ↦ (p.1 : ℕ) * (p.2 : ℕ)
  have : ∀ m : ℕ, Fintype {p : ℕ+ × ℕ+ // proj p = m} :=
    fun m ↦ Fintype.ofEquiv m.divisors (mulFiberEquivDivisors m).symm
  have hfiber_sum : ∀ m : ℕ,
      ∑' x : {p : ℕ+ × ℕ+ // proj p = m}, f x.1 = (∑ d ∈ m.divisors, g d (m / d)) * q ^ m := by
    intro m
    rw [← (mulFiberEquivDivisors m).symm.tsum_eq, tsum_fintype, Finset.sum_mul, Finset.univ_eq_attach]
    rw [← Finset.sum_attach m.divisors (fun d ↦ g d (m / d) * q ^ m)]
    refine Finset.sum_congr rfl fun ⟨d, hd⟩ _ ↦ ?_
    simp [f, mulFiberEquivDivisors, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have hfiber_norm_le : ∀ m : ℕ,
      ∑' x : {p : ℕ+ × ℕ+ // proj p = m}, ‖f x.1‖ ≤ (m : ℝ) ^ 3 * ‖q‖ ^ m := by
    intro m
    rw [← (mulFiberEquivDivisors m).symm.tsum_eq, tsum_fintype]
    have hcard : (m.divisors.card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show m.divisors.card ≤ m by
        by_cases hm : m = 0
        · simp [hm]
        · have hsub : m.divisors ⊆ Finset.Icc 1 m := fun d hd ↦
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
              Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.dvd_of_mem_divisors hd)⟩
          exact (Finset.card_le_card hsub).trans (by simp))
    calc ∑ d : m.divisors, ‖f ((mulFiberEquivDivisors m).symm d).1‖
        ≤ ∑ _d : m.divisors, ((m : ℝ) ^ 2 * ‖q‖ ^ m) := by
          refine Finset.sum_le_sum fun ⟨d, hd⟩ _ ↦ ?_
          have hmul : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          change ‖g d (m / d) * q ^ (d * (m / d))‖ ≤ (m : ℝ) ^ 2 * ‖q‖ ^ m
          rw [hmul, norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (by simpa [hmul] using hg d (m / d))
            (pow_nonneg (norm_nonneg q) m)
      _ = (m.divisors.card : ℝ) * ((m : ℝ) ^ 2 * ‖q‖ ^ m) := by simp
      _ ≤ (m : ℝ) * ((m : ℝ) ^ 2 * ‖q‖ ^ m) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg q) m))
      _ = (m : ℝ) ^ 3 * ‖q‖ ^ m := by ring
  have hmaj : Summable fun m : ℕ ↦ (m : ℝ) ^ 3 * ‖q‖ ^ m := by
    simpa [norm_norm] using
      summable_pow_mul_geometric_of_norm_lt_one (k := 3) (r := ‖q‖) (by simpa using hq)
  have hnorm_sigma : Summable fun x : Σ m : ℕ, {p : ℕ+ × ℕ+ // proj p = m} ↦ ‖f x.2.1‖ := by
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun m ↦ Summable.of_finite, ?_⟩
    exact Summable.of_nonneg_of_le (fun m ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hfiber_norm_le hmaj
  have hf_sigma : Summable fun x : Σ m : ℕ, {p : ℕ+ × ℕ+ // proj p = m} ↦ f x.2.1 :=
    hnorm_sigma.of_norm
  have hf_prod : Summable f := (Equiv.sigmaFiberEquiv proj).summable_iff.mp hf_sigma
  refine ⟨hf_prod, ?_⟩
  have h1 : HasSum (fun m : ℕ ↦ ∑' x : {p : ℕ+ × ℕ+ // proj p = m}, f x.1) (∑' p : ℕ+ × ℕ+, f p) := by
    rw [← (Equiv.sigmaFiberEquiv proj).tsum_eq]
    simp only [Equiv.sigmaFiberEquiv_apply]
    have hs : Summable fun m : ℕ ↦ ∑' x : {p : ℕ+ × ℕ+ // proj p = m}, f x.1 := by
      refine Summable.of_norm_bounded hmaj fun m ↦ ?_
      calc ‖∑' x : {p : ℕ+ × ℕ+ // proj p = m}, f x.1‖
          ≤ ∑' x : {p : ℕ+ × ℕ+ // proj p = m}, ‖f x.1‖ := by
            rw [tsum_fintype, tsum_fintype]; exact norm_sum_le _ _
        _ ≤ (m : ℝ) ^ 3 * ‖q‖ ^ m := hfiber_norm_le m
    rw [hf_sigma.tsum_sigma]
    exact hs.hasSum
  rw [hf_prod.tsum_prod] at h1
  simpa only [hfiber_sum] using h1

theorem qExpansion_eq_of_hasSum {F : ℍ → ℂ} {S : ℂ⟦X⟧}
    (han : AnalyticAt ℂ (cuspFunction 1 F) 0)
    (hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ S.coeff m • Function.Periodic.qParam 1 τ ^ m) (F τ)) :
    qExpansion 1 F = S := by
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 F)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 F).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) (h2.eq_formalMultilinearSeries h1)

end DivisorSeries

/-! ### Section 3: Twisted Weight-3 Eisenstein Series `E3Type1` and `E3Type2` -/

section TwistedEisenstein3

open EisensteinSeries

/-- The twisted weight-3 Eisenstein series `E_{3,1}(N, χ; τ) = ∑'_{v ∈ ℤ²} χ(v₀) (v₀ τ + v₁)^{-3}`. -/
noncomputable def E3Type1 (N : ℕ) (χ : ZMod N → ℂ) (τ : ℍ) : ℂ :=
  ∑' v : Fin 2 → ℤ, χ (v 0 : ZMod N) * eisSummand 3 v τ

/-- The allied twisted weight-3 Eisenstein series
`E_{3,2}(N, χ; τ) = ∑'_{v ∈ ℤ², N ∣ v₀} χ(v₁) (v₀ τ + v₁)^{-3}`. -/
noncomputable def E3Type2 (N : ℕ) (χ : ZMod N → ℂ) (τ : ℍ) : ℂ :=
  ∑' v : Fin 2 → ℤ, if (N : ℤ) ∣ v 0 then χ (v 1 : ZMod N) * eisSummand 3 v τ else 0

/-- The Dirichlet `L`-series constant `L(3, χ) = ∑'_{b : ℕ} χ(b) / b^3`. -/
noncomputable def L3Val (N : ℕ) (χ : ZMod N → ℂ) : ℂ :=
  ∑' b : ℕ, χ (b : ZMod N) * ((b : ℂ) ^ 3)⁻¹

theorem summable_norm_E3Type1 {N : ℕ} {χ : ZMod N → ℂ} (hχ_norm : ∀ a, ‖χ a‖ ≤ 1) (τ : ℍ) :
    Summable fun v : Fin 2 → ℤ ↦ ‖χ (v 0 : ZMod N) * eisSummand 3 v τ‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    (summable_norm_eisSummand (by decide : (3 : ℤ) ≤ 3) τ)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ_norm _)

theorem summable_norm_E3Type2 {N : ℕ} {χ : ZMod N → ℂ} (hχ_norm : ∀ a, ‖χ a‖ ≤ 1) (τ : ℍ) :
    Summable fun v : Fin 2 → ℤ ↦
      ‖if (N : ℤ) ∣ v 0 then χ (v 1 : ZMod N) * eisSummand 3 v τ else 0‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    (summable_norm_eisSummand (by decide : (3 : ℤ) ≤ 3) τ)
  split_ifs
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ_norm _)
  · simp

private def gammaSet11FiberEquiv (N : ℕ) (a : Fin 2 → ZMod N) :
    {w : gammaSet 1 1 0 // ((↑) ∘ w.1 : Fin 2 → ZMod N) = a} ≃ gammaSet N 1 a where
  toFun := fun ⟨⟨v, hv⟩, ha⟩ ↦ ⟨v, ha, hv.2⟩
  invFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, Subsingleton.eq_zero _, hv.2⟩, hv.1⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

theorem E3Type1_eq_L3_mul_sum {N : ℕ} [NeZero N] {χ : ZMod N → ℂ}
    (hχ0 : χ 0 = 0) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b) (hχ_norm : ∀ a, ‖χ a‖ ≤ 1) (τ : ℍ) :
    E3Type1 N χ τ = L3Val N χ * ∑ a : Fin 2 → ZMod N, χ (a 0) * eisensteinSeries a 3 τ := by
  have hE_norm := summable_norm_E3Type1 hχ_norm τ
  have h11_norm : Summable fun w : gammaSet 1 1 0 ↦ ‖χ (w.1 0 : ZMod N) * eisSummand 3 w.1 τ‖ :=
    hE_norm.subtype _
  have hsplit : E3Type1 N χ τ =
      L3Val N χ * ∑' w : gammaSet 1 1 0, χ (w.1 0 : ZMod N) * eisSummand 3 w.1 τ := by
    rw [E3Type1, ← gammaSetDivGcdSigmaEquiv.symm.tsum_eq]
    have hsig : Summable fun p : Σ r : ℕ, gammaSet 1 r 0 ↦
        χ ((gammaSetDivGcdSigmaEquiv.symm p) 0 : ZMod N) *
          eisSummand 3 (gammaSetDivGcdSigmaEquiv.symm p) τ :=
      (gammaSetDivGcdSigmaEquiv.symm.summable_iff.mpr hE_norm.of_norm)
    rw [hsig.tsum_sigma, L3Val, ← tsum_mul_right]
    refine tsum_congr fun r ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr
    · simp only [Nat.cast_zero, hχ0, zero_mul]
      simp_rw [gammaSetDivGcdSigmaEquiv_symm_eq]
      have hz : ∀ v : gammaSet 1 0 0,
          χ (v.1 0 : ZMod N) * eisSummand 3 v.1 τ = 0 := by
        intro v
        have hv0 : v.1 0 = 0 := (Int.gcd_eq_zero_iff.mp v.2.2).1
        simp [hv0, hχ0]
      simp [hz]
    · have : NeZero r := ⟨hr⟩
      have hterm : ∀ v : gammaSet 1 r 0,
          χ (v.1 0 : ZMod N) * eisSummand 3 v.1 τ =
            (χ (r : ZMod N) * ((r : ℂ) ^ 3)⁻¹) *
              (χ (((gammaSetDivGcdEquiv r v).1) 0 : ZMod N) *
                eisSummand 3 (gammaSetDivGcdEquiv r v).1 τ) := by
        intro v
        have hv := gammaSet_eq_gcd_mul_divIntMap v.2
        have hv0 : v.1 0 = (r : ℤ) * (divIntMap r v.1) 0 := by
          simpa [Pi.smul_apply, nsmul_eq_mul] using congrFun hv 0
        have heis := eisSummand_of_gammaSet_eq_divIntMap 3 τ v
        rw [hv0, Int.cast_mul, Int.cast_natCast, hχ_mul, heis]
        change χ ↑r * χ ↑(divIntMap (↑r) v.1 0) * (((r : ℂ) ^ (3 : ℤ))⁻¹ * _) = _
        rw [zpow_ofNat]
        simp only [gammaSetDivGcdEquiv_eq]
        ring
      simp_rw [gammaSetDivGcdSigmaEquiv_symm_eq, hterm, tsum_mul_left]
      congr 1
      exact (gammaSetDivGcdEquiv r).tsum_eq fun w ↦ χ (w.1 0 : ZMod N) * eisSummand 3 w.1 τ
  rw [hsplit]
  congr 1
  let proj : gammaSet 1 1 0 → (Fin 2 → ZMod N) := fun w ↦ ((↑) ∘ w.1)
  have hfib : Summable fun x : Σ a : Fin 2 → ZMod N, {w : gammaSet 1 1 0 // proj w = a} ↦
      χ (x.2.1.1 0 : ZMod N) * eisSummand 3 x.2.1.1 τ :=
    (Equiv.sigmaFiberEquiv proj).summable_iff.mpr h11_norm.of_norm
  rw [← (Equiv.sigmaFiberEquiv proj).tsum_eq]
  simp only [Equiv.sigmaFiberEquiv_apply]
  rw [hfib.tsum_sigma, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [eisensteinSeries, ← tsum_mul_left]
  rw [← (gammaSet11FiberEquiv N a).tsum_eq (fun w ↦ χ (a 0) * eisSummand 3 w.1 τ)]
  refine tsum_congr fun w ↦ ?_
  have hw0 : (w.1.1 0 : ZMod N) = a 0 := congrFun w.2 0
  simp [gammaSet11FiberEquiv, hw0]

theorem E3Type2_eq_L3_mul_sum {N : ℕ} [NeZero N] (hN : N.Prime) {χ : ZMod N → ℂ}
    (hχ0 : χ 0 = 0) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b) (hχ_norm : ∀ a, ‖χ a‖ ≤ 1) (τ : ℍ) :
    E3Type2 N χ τ = L3Val N χ * ∑ b : ZMod N, χ b * eisensteinSeries ![0, b] 3 τ := by
  have hE_norm := summable_norm_E3Type2 hχ_norm τ
  have h11_norm : Summable fun w : gammaSet 1 1 0 ↦
      ‖if (N : ℤ) ∣ w.1 0 then χ (w.1 1 : ZMod N) * eisSummand 3 w.1 τ else 0‖ :=
    hE_norm.subtype _
  have hsplit : E3Type2 N χ τ =
      L3Val N χ * ∑' w : gammaSet 1 1 0,
        if (N : ℤ) ∣ w.1 0 then χ (w.1 1 : ZMod N) * eisSummand 3 w.1 τ else 0 := by
    rw [E3Type2, ← gammaSetDivGcdSigmaEquiv.symm.tsum_eq]
    have hsig : Summable fun p : Σ r : ℕ, gammaSet 1 r 0 ↦
        if (N : ℤ) ∣ (gammaSetDivGcdSigmaEquiv.symm p) 0 then
          χ ((gammaSetDivGcdSigmaEquiv.symm p) 1 : ZMod N) *
            eisSummand 3 (gammaSetDivGcdSigmaEquiv.symm p) τ
        else 0 :=
      (gammaSetDivGcdSigmaEquiv.symm.summable_iff.mpr hE_norm.of_norm)
    rw [hsig.tsum_sigma, L3Val, ← tsum_mul_right]
    refine tsum_congr fun r ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr
    · simp only [Nat.cast_zero, hχ0, zero_mul]
      refine (tsum_congr fun v ↦ ?_).trans tsum_zero
      change (if (N : ℤ) ∣ v.1 0 then χ (v.1 1 : ZMod N) * eisSummand 3 v.1 τ else 0) = 0
      have hv1 : v.1 1 = 0 := (Int.gcd_eq_zero_iff.mp v.2.2).2
      simp [hv1, hχ0]
    · have : NeZero r := ⟨hr⟩
      have hterm : ∀ v : gammaSet 1 r 0,
          (if (N : ℤ) ∣ (gammaSetDivGcdSigmaEquiv.symm ⟨r, v⟩) 0 then
            χ ((gammaSetDivGcdSigmaEquiv.symm ⟨r, v⟩) 1 : ZMod N) *
              eisSummand 3 (gammaSetDivGcdSigmaEquiv.symm ⟨r, v⟩) τ
          else 0) =
            (χ (r : ZMod N) * ((r : ℂ) ^ 3)⁻¹) *
              (if (N : ℤ) ∣ (gammaSetDivGcdEquiv r v).1 0 then
                χ (((gammaSetDivGcdEquiv r v).1) 1 : ZMod N) *
                  eisSummand 3 (gammaSetDivGcdEquiv r v).1 τ
              else 0) := by
        intro v
        dsimp only [gammaSetDivGcdSigmaEquiv_symm_eq]
        have hv := gammaSet_eq_gcd_mul_divIntMap v.2
        have hv0 : v.1 0 = (r : ℤ) * (divIntMap r v.1) 0 := by
          simpa [Pi.smul_apply, nsmul_eq_mul] using congrFun hv 0
        have hv1 : v.1 1 = (r : ℤ) * (divIntMap r v.1) 1 := by
          simpa [Pi.smul_apply, nsmul_eq_mul] using congrFun hv 1
        have heis := eisSummand_of_gammaSet_eq_divIntMap 3 τ v
        by_cases hNr : N ∣ r
        · have hrZ : (r : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff r N).mpr hNr
          have hv1Z : (v.1 1 : ZMod N) = 0 := by rw [hv1, Int.cast_mul, Int.cast_natCast, hrZ, zero_mul]
          simp [hrZ, hv1Z, hχ0]
        · have hNrZ : ¬ (N : ℤ) ∣ (r : ℤ) := fun h ↦ hNr (Int.natCast_dvd_natCast.mp h)
          have hprimeZ : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hN
          have hdvd_iff : (N : ℤ) ∣ v.1 0 ↔ (N : ℤ) ∣ (divIntMap r v.1) 0 := by
            rw [hv0]
            exact ⟨fun h ↦ (hprimeZ.dvd_or_dvd h).resolve_left hNrZ, fun h ↦ dvd_mul_of_dvd_right h _⟩
          change (if (N : ℤ) ∣ v.1 0 then _ else 0) =
            (χ ↑r * ((r : ℂ) ^ 3)⁻¹) * (if (N : ℤ) ∣ divIntMap r v.1 0 then _ else 0)
          by_cases hd0 : (N : ℤ) ∣ divIntMap r v.1 0
          · simp only [hd0, hdvd_iff.mpr hd0, ↓reduceIte]
            rw [hv1, Int.cast_mul, Int.cast_natCast, hχ_mul, heis]
            change χ ↑r * χ ↑(divIntMap (↑r) v.1 1) * (((r : ℂ) ^ (3 : ℤ))⁻¹ * _) = _
            rw [zpow_ofNat]
            simp only [gammaSetDivGcdEquiv_eq]
            ring
          · simp only [hd0, mt hdvd_iff.mp hd0, ↓reduceIte, mul_zero]
      rw [tsum_congr hterm, tsum_mul_left]
      congr 1
      exact (gammaSetDivGcdEquiv r).tsum_eq fun w ↦
        if (N : ℤ) ∣ w.1 0 then χ (w.1 1 : ZMod N) * eisSummand 3 w.1 τ else 0
  rw [hsplit]
  congr 1
  let proj : gammaSet 1 1 0 → (Fin 2 → ZMod N) := fun w ↦ ((↑) ∘ w.1)
  have hfib : Summable fun x : Σ a : Fin 2 → ZMod N, {w : gammaSet 1 1 0 // proj w = a} ↦
      if (N : ℤ) ∣ x.2.1.1 0 then χ (x.2.1.1 1 : ZMod N) * eisSummand 3 x.2.1.1 τ else 0 :=
    (Equiv.sigmaFiberEquiv proj).summable_iff.mpr h11_norm.of_norm
  rw [← (Equiv.sigmaFiberEquiv proj).tsum_eq]
  simp only [Equiv.sigmaFiberEquiv_apply]
  rw [hfib.tsum_sigma, tsum_fintype]
  have hpart : ∑ a : Fin 2 → ZMod N,
        ∑' w : {w : gammaSet 1 1 0 // proj w = a},
          (if (N : ℤ) ∣ w.1.1 0 then χ (w.1.1 1 : ZMod N) * eisSummand 3 w.1.1 τ else 0) =
      ∑ a : Fin 2 → ZMod N,
        if a 0 = 0 then χ (a 1) * eisensteinSeries a 3 τ else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha0 : a 0 = 0
    · simp only [ha0, ↓reduceIte]
      rw [eisensteinSeries, ← tsum_mul_left,
        ← (gammaSet11FiberEquiv N a).tsum_eq (fun w ↦ χ (a 1) * eisSummand 3 w.1 τ)]
      refine tsum_congr fun w ↦ ?_
      have hw0 : (w.1.1 0 : ZMod N) = 0 := (congrFun w.2 0).trans ha0
      have hw0_dvd : (N : ℤ) ∣ w.1.1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hw0
      have hw1 : (w.1.1 1 : ZMod N) = a 1 := congrFun w.2 1
      simp [gammaSet11FiberEquiv, hw0_dvd, hw1]
    · simp only [ha0, ↓reduceIte]
      have hz : ∀ w : {w : gammaSet 1 1 0 // proj w = a},
          (if (N : ℤ) ∣ w.1.1 0 then χ (w.1.1 1 : ZMod N) * eisSummand 3 w.1.1 τ else 0) = 0 := by
        intro w
        have hndvd : ¬ (N : ℤ) ∣ w.1.1 0 := fun h ↦ ha0 <|
          (congrFun w.2 0).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr h)
        simp [hndvd]
      simp [hz]
  rw [hpart, ← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ ↦ a 1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    ext i; fin_cases i
    · exact ha₁.trans ha₂.symm
    · exact h1
  · intro b _
    refine ⟨![0, b], by simp, rfl⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have ha_eq : a = ![0, a 1] := by
      ext i; fin_cases i
      · exact ha
      · rfl
    conv_lhs => rw [ha_eq]
    rfl

theorem mdiff_finset_sum' {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, MDiff (F i)) : MDiff (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact mdifferentiable_const (c := (0 : ℂ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem isBoundedAtImInfty_finset_sum' {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, IsBoundedAtImInfty (F i)) : IsBoundedAtImInfty (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.const_boundedAtFilter atImInfty (0 : ℂ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem slash_finset_sum_SL' {ι : Type*} (s : Finset ι) (k : ℤ)
    (F : ι → ℍ → ℂ) (γ : SL(2, ℤ)) :
    (∑ i ∈ s, F i) ∣[k] γ = ∑ i ∈ s, (F i ∣[k] γ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SlashAction.zero_slash]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SlashAction.add_slash, ih]

theorem E3Type1_mdiff {N : ℕ} [NeZero N] {χ : ZMod N → ℂ}
    (hχ0 : χ 0 = 0) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b) (hχ_norm : ∀ a, ‖χ a‖ ≤ 1) :
    MDiff (E3Type1 N χ) := by
  have heq : E3Type1 N χ =
      L3Val N χ • ∑ a : Fin 2 → ZMod N, χ (a 0) • eisensteinSeries a 3 := by
    ext τ
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact E3Type1_eq_L3_mul_sum hχ0 hχ_mul hχ_norm τ
  rw [heq]
  exact (mdifferentiable_const (c := L3Val N χ)).mul <|
    mdiff_finset_sum' Finset.univ _ fun a _ ↦
      (mdifferentiable_const (c := χ (a 0))).mul
        (eisensteinSeriesSIF_mdifferentiable (by decide : (3 : ℤ) ≤ 3) a)

theorem E3Type1_bdd_at_cusps {N : ℕ} [NeZero N] {χ : ZMod N → ℂ}
    (hχ0 : χ 0 = 0) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b) (hχ_norm : ∀ a, ‖χ a‖ ≤ 1)
    (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (E3Type1 N χ ∣[(3 : ℤ)] γ) := by
  have heq : E3Type1 N χ =
      L3Val N χ • ∑ a : Fin 2 → ZMod N, χ (a 0) • eisensteinSeries a 3 := by
    ext τ
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact E3Type1_eq_L3_mul_sum hχ0 hχ_mul hχ_norm τ
  rw [heq, SL_smul_slash, slash_finset_sum_SL']
  refine (Filter.const_boundedAtFilter atImInfty (L3Val N χ)).mul ?_
  refine isBoundedAtImInfty_finset_sum' Finset.univ _ fun a _ ↦ ?_
  rw [SL_smul_slash]
  exact (Filter.const_boundedAtFilter atImInfty (χ (a 0))).mul
    (isBoundedAtImInfty_eisensteinSeriesSIF a (by decide : (3 : ℤ) ≤ 3) γ)

theorem E3Type1_slash_gamma0 {N : ℕ} [NeZero N] {χ : ZMod N → ℂ}
    (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (γ : CongruenceSubgroup.Gamma0 N) :
    E3Type1 N χ ∣[(3 : ℤ)] γ.1 = χ (γ.1 1 1 : ZMod N) • E3Type1 N χ := by
  ext τ
  rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, E3Type1, E3Type1, ← tsum_mul_right,
    ← tsum_mul_left]
  have hmul1 : (γ.1 : Matrix (Fin 2) (Fin 2) ℤ) * ((γ.1⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel γ.1)
  have hmul2 : ((γ.1⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (γ.1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel γ.1)
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun v ↦ v ᵥ* (γ.1 : Matrix (Fin 2) (Fin 2) ℤ)
      invFun := fun v ↦ v ᵥ* ((γ.1⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      left_inv := fun v ↦ by dsimp only; rw [vecMul_vecMul, hmul1, vecMul_one]
      right_inv := fun v ↦ by dsimp only; rw [vecMul_vecMul, hmul2, vecMul_one] }
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have hden_ne : denom (mapGL ℝ γ.1) τ ≠ 0 := denom_ne_zero γ.1 τ
  have heis := eisSummand_SL2_apply 3 v γ.1 τ
  have hc0 : (γ.1 1 0 : ZMod N) = 0 := CongruenceSubgroup.Gamma0_mem.mp γ.2
  have hdet : (γ.1 0 0 : ZMod N) * (γ.1 1 1 : ZMod N) = 1 := by
    have h1 : (γ.1.1.det : ZMod N) = 1 := by simp [γ.1.2]
    rw [Matrix.det_fin_two] at h1
    simpa [hc0] using h1
  have hv0 : ((e v) 0 : ZMod N) * (γ.1 1 1 : ZMod N) = (v 0 : ZMod N) := by
    have he0 : (e v) 0 = v 0 * γ.1 0 0 + v 1 * γ.1 1 0 := by
      simp [e, vecMul, vec2_dotProduct]
    rw [he0]
    push_cast
    rw [hc0, mul_zero, add_zero, mul_assoc, hdet, mul_one]
  have hχv : χ (v 0 : ZMod N) = χ (γ.1 1 1 : ZMod N) * χ ((e v) 0 : ZMod N) := by
    rw [← hv0, hχ_mul, mul_comm]
  rw [heis, hχv]
  have hcancel : (denom (mapGL ℝ γ.1) τ) ^ (3 : ℤ) * (denom (mapGL ℝ γ.1) τ) ^ (-3 : ℤ) = 1 := by
    rw [← _root_.zpow_add₀ hden_ne]; simp
  calc χ ↑(γ.1 1 1) * χ ↑(e v 0) * (denom (mapGL ℝ γ.1) τ ^ (3 : ℤ) * eisSummand 3 (e v) τ) *
        denom (mapGL ℝ γ.1) τ ^ (-3 : ℤ)
      = χ ↑(γ.1 1 1) * (χ ↑(e v 0) * eisSummand 3 (e v) τ) *
          (denom (mapGL ℝ γ.1) τ ^ (3 : ℤ) * denom (mapGL ℝ γ.1) τ ^ (-3 : ℤ)) := by ring
    _ = χ ↑(γ.1 1 1) * (χ ↑(e v 0) * eisSummand 3 (e v) τ) := by rw [hcancel, mul_one]

/-- Exact `q`-expansion sum of `E3Type1 N χ` for an odd character `χ` on `ZMod N`. -/
theorem E3Type1_hasSum_qExpansion {N : ℕ} {χ : ZMod N → ℂ}
    (hχ0 : χ 0 = 0) (hχ_neg : ∀ a, χ (-a) = -χ a) (hχ_norm : ∀ a, ‖χ a‖ ≤ 1) (τ : ℍ) :
    HasSum (fun m : ℕ ↦
        ((8 * (Real.pi : ℂ) ^ 3 * Complex.I) *
          ∑ d ∈ m.divisors, χ (d : ZMod N) * ((m / d : ℕ) : ℂ) ^ 2) •
          Function.Periodic.qParam 1 τ ^ m)
      (E3Type1 N χ τ) := by
  have hprod_summ : Summable fun x : ℤ × ℤ ↦ χ (x.1 : ZMod N) * eisSummand 3 ![x.1, x.2] τ := by
    refine (finTwoArrowEquiv ℤ).summable_iff.mp <| (summable_norm_E3Type1 hχ_norm τ).of_norm.congr fun v ↦ ?_
    simp [show ![v 0, v 1] = v from List.ofFn_inj.mp rfl]
  have hval : E3Type1 N χ τ =
      (8 * (Real.pi : ℂ) ^ 3 * Complex.I) *
        ∑' a : ℕ+, ∑' b : ℕ+, (χ (a : ZMod N) * ((b : ℕ) : ℂ) ^ 2) *
          Function.Periodic.qParam 1 τ ^ ((a : ℕ) * (b : ℕ)) := by
    rw [E3Type1, ← (finTwoArrowEquiv ℤ).symm.tsum_eq]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero]
    rw [hprod_summ.tsum_prod]
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun a ↦ ?heven) (by simpa using hprod_summ.prod)]
    case heven =>
      nth_rewrite 1 [← tsum_comp_neg]
      refine tsum_congr fun b ↦ ?_
      have hneg : (-((a : ℂ) * (τ : ℂ) + (b : ℂ))) ^ (-3 : ℤ) =
          -((a : ℂ) * (τ : ℂ) + (b : ℂ)) ^ (-3 : ℤ) := by
        rw [_root_.zpow_neg, _root_.zpow_neg, zpow_ofNat, zpow_ofNat]
        have : (-((a : ℂ) * (τ : ℂ) + (b : ℂ))) ^ 3 = -((a : ℂ) * (τ : ℂ) + (b : ℂ)) ^ 3 := by ring
        rw [this, inv_neg]
      simp only [eisSummand, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_neg, hχ_neg]
      rw [show -(a : ℂ) * (τ : ℂ) + -(b : ℂ) = -((a : ℂ) * (τ : ℂ) + (b : ℂ)) by ring, hneg]
      ring
    have hzero : ∑' b : ℤ, χ ((0 : ℤ) : ZMod N) * eisSummand 3 ![0, b] τ = 0 := by
      simp [hχ0]
    rw [hzero, zero_add, nsmul_eq_mul, Nat.cast_ofNat]
    have hinner : ∀ a : ℕ+,
        ∑' b : ℤ, χ ((a : ℤ) : ZMod N) * eisSummand 3 ![(a : ℤ), b] τ =
          χ (a : ZMod N) * (((-2 * (Real.pi : ℂ) * Complex.I) ^ 3 / (Nat.factorial 2 : ℂ)) *
            ∑' b : ℕ+, ((b : ℕ) : ℂ) ^ 2 * Function.Periodic.qParam 1 τ ^ ((a : ℕ) * (b : ℕ))) := by
      intro a
      rw [tsum_mul_left, Int.cast_natCast]
      congr 1
      have ha_im : 0 < (((a : ℕ) : ℂ) * (τ : ℂ)).im := by
        simpa [Nat.cast_pos.mpr a.pos] using mul_pos (Nat.cast_pos.mpr a.pos) τ.im_pos
      have H := EisensteinSeries.qExpansion_identity_pnat (k := 2) (by decide) ⟨(a : ℂ) * (τ : ℂ), ha_im⟩
      have heq1 : (∑' b : ℤ, eisSummand 3 ![(a : ℤ), b] τ) =
          ∑' b : ℤ, 1 / (((a : ℂ) * (τ : ℂ)) + (b : ℂ)) ^ (2 + 1) := by
        refine tsum_congr fun b ↦ ?_
        simp [eisSummand, _root_.zpow_neg, one_div]
      rw [heq1, H]
      congr 1
      refine tsum_congr fun b ↦ ?_
      congr 1
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hinner]
    have hconst : (2 : ℂ) * ((-2 * (Real.pi : ℂ) * Complex.I) ^ 3 / (Nat.factorial 2 : ℂ)) =
        8 * (Real.pi : ℂ) ^ 3 * Complex.I := by
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, sq, Complex.I_mul_I]; ring
      rw [show (Nat.factorial 2 : ℂ) = 2 by norm_num [Nat.factorial]]
      calc (2 : ℂ) * ((-2 * ↑Real.pi * Complex.I) ^ 3 / 2)
          = -8 * (Real.pi : ℂ) ^ 3 * Complex.I ^ 3 := by ring
        _ = 8 * (Real.pi : ℂ) ^ 3 * Complex.I := by rw [hI3]; ring
    have hpull : (∑' a : ℕ+, χ (a : ZMod N) *
          (((-2 * (Real.pi : ℂ) * Complex.I) ^ 3 / (Nat.factorial 2 : ℂ)) *
            ∑' b : ℕ+, ((b : ℕ) : ℂ) ^ 2 * Function.Periodic.qParam 1 τ ^ ((a : ℕ) * (b : ℕ)))) =
        ((-2 * (Real.pi : ℂ) * Complex.I) ^ 3 / (Nat.factorial 2 : ℂ)) *
          ∑' a : ℕ+, ∑' b : ℕ+, (χ (a : ZMod N) * ((b : ℕ) : ℂ) ^ 2) *
            Function.Periodic.qParam 1 τ ^ ((a : ℕ) * (b : ℕ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun a ↦ ?_
      rw [← mul_assoc, mul_comm (χ (a : ZMod N)), mul_assoc]
      congr 1
      rw [← tsum_mul_left]
      refine tsum_congr fun b ↦ by ring
    rw [hpull, ← mul_assoc, hconst]
  rw [hval]
  have hq_lt : ‖Function.Periodic.qParam 1 τ‖ < 1 := by
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  have hdiv := (summable_and_hasSum_divisor_series
    (fun a b ↦ χ (a : ZMod N) * (b : ℂ) ^ 2)
    (fun a b ↦ by
      rcases eq_or_ne a 0 with rfl | ha
      · simp [hχ0]
      · rw [norm_mul, norm_pow, Complex.norm_natCast, Nat.cast_mul, mul_pow]
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
        have hsq1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
        calc ‖χ (a : ZMod N)‖ * (b : ℝ) ^ 2
            ≤ 1 * (b : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (hχ_norm _) (sq_nonneg _)
          _ ≤ (a : ℝ) ^ 2 * (b : ℝ) ^ 2 := by nlinarith [hsq1, sq_nonneg (b : ℝ)])
    hq_lt).2
  convert hdiv.mul_left (8 * (Real.pi : ℂ) ^ 3 * Complex.I) using 1
  ext m
  rw [smul_eq_mul, mul_assoc]

/-- Normalized weight-3 twisted Eisenstein series `(8 π^3 i)^{-1} E_{3,1}(N, χ)`. -/
noncomputable def E3Norm (N : ℕ) (χ : ZMod N → ℂ) (τ : ℍ) : ℂ :=
  (8 * (Real.pi : ℂ) ^ 3 * Complex.I)⁻¹ * E3Type1 N χ τ

theorem eight_pi_cube_I_ne_zero : (8 * (Real.pi : ℂ) ^ 3 * Complex.I) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

noncomputable def E3Norm_sq_modularForm {N : ℕ} [NeZero N] {χ : ZMod N → ℂ}
    (hχ0 : χ 0 = 0) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hχ_norm : ∀ a, ‖χ a‖ ≤ 1) (hχ_quad : ∀ a : ZMod N, IsUnit a → χ a ^ 2 = 1) :
    ModularForm (CongruenceSubgroup.Gamma0 N) 6 :=
  { toFun := (E3Norm N χ) ^ 2
    slash_action_eq' := by
      rintro _ ⟨γ, hγ, rfl⟩
      change (E3Norm N χ ^ 2) ∣[(6 : ℤ)] γ = E3Norm N χ ^ 2
      have h3 : E3Norm N χ ∣[(3 : ℤ)] γ = χ (γ 1 1 : ZMod N) • E3Norm N χ := by
        change ((8 * (Real.pi : ℂ) ^ 3 * Complex.I)⁻¹ • E3Type1 N χ) ∣[(3 : ℤ)] γ = _
        rw [SL_smul_slash, E3Type1_slash_gamma0 hχ_mul ⟨γ, hγ⟩, smul_comm]
        rfl
      have hunit : IsUnit (γ 1 1 : ZMod N) := by
        have hc0 : (γ 1 0 : ZMod N) = 0 := CongruenceSubgroup.Gamma0_mem.mp hγ
        have hdet : (γ 0 0 : ZMod N) * (γ 1 1 : ZMod N) = 1 := by
          have h1 : (γ.1.det : ZMod N) = 1 := by simp [γ.2]
          rw [Matrix.det_fin_two] at h1; simpa [hc0] using h1
        exact isUnit_iff_exists_inv'.mpr ⟨(γ 0 0 : ZMod N), hdet⟩
      rw [show (6 : ℤ) = (2 : ℕ) * (3 : ℤ) by decide, pow_slash_SL2 2 3 (E3Norm N χ) γ, h3]
      ext τ
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow, hχ_quad _ hunit, one_mul]
    holo' := ((mdifferentiable_const (c := _)).mul (E3Type1_mdiff hχ0 hχ_mul hχ_norm)).pow 2
    bdd_at_cusps' := fun {c} hc ↦ by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
      intro γ _
      rw [show (6 : ℤ) = (2 : ℕ) * (3 : ℤ) by decide, pow_slash_SL2 2 3 (E3Norm N χ) γ]
      have hb : IsBoundedAtImInfty (E3Norm N χ ∣[(3 : ℤ)] γ) := by
        change IsBoundedAtImInfty (((8 * (Real.pi : ℂ) ^ 3 * Complex.I)⁻¹ • E3Type1 N χ) ∣[(3 : ℤ)] γ)
        rw [SL_smul_slash]
        exact (Filter.const_boundedAtFilter atImInfty _).mul (E3Type1_bdd_at_cusps hχ0 hχ_mul hχ_norm γ)
      rw [sq]
      exact hb.mul hb }

theorem E3Norm_sq_modularForm_coe {N : ℕ} [NeZero N] {χ : ZMod N → ℂ}
    (hχ0 : χ 0 = 0) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hχ_norm : ∀ a, ‖χ a‖ ≤ 1) (hχ_quad : ∀ a : ZMod N, IsUnit a → χ a ^ 2 = 1) :
    ((E3Norm_sq_modularForm hχ0 hχ_mul hχ_norm hχ_quad :
      ModularForm (CongruenceSubgroup.Gamma0 N) 6) : ℍ → ℂ) = (E3Norm N χ) ^ 2 := rfl

theorem E3Norm_qExpansion {N : ℕ} [NeZero N] {χ : ZMod N → ℂ}
    (hχ0 : χ 0 = 0) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hχ_neg : ∀ a, χ (-a) = -χ a) (hχ_norm : ∀ a, ‖χ a‖ ≤ 1) (hχ1 : χ 1 = 1) :
    AnalyticAt ℂ (cuspFunction 1 (E3Norm N χ)) 0 ∧
      qExpansion 1 (E3Norm N χ) =
        PowerSeries.mk fun m ↦ ∑ d ∈ m.divisors, χ (d : ZMod N) * ((m / d : ℕ) : ℂ) ^ 2 := by
  have hT : E3Norm N χ ∣[(3 : ℤ)] ModularGroup.T = E3Norm N χ := by
    change ((8 * (Real.pi : ℂ) ^ 3 * Complex.I)⁻¹ • E3Type1 N χ) ∣[(3 : ℤ)] ModularGroup.T = _
    rw [SL_smul_slash, E3Type1_slash_gamma0 hχ_mul ⟨ModularGroup.T, T_mem_gamma0 N⟩]
    have hT11 : (ModularGroup.T 1 1 : ZMod N) = 1 := by simp [ModularGroup.T]
    rw [hT11, hχ1, one_smul]
    rfl
  have hper : Periodic (E3Norm N χ ∘ ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
      have h1 := congrFun hT ⟨z, hz⟩
      rw [SL_slash_apply, modular_T_smul] at h1
      change E3Norm N χ ((1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ)) *
          denom (mapGL ℝ ModularGroup.T) (⟨z, hz⟩ : ℍ) ^ (-3 : ℤ) = E3Norm N χ ⟨z, hz⟩ at h1
      have hden : denom (mapGL ℝ ModularGroup.T) (⟨z, hz⟩ : ℍ) = 1 := by
        simp [denom, ModularGroup.T]
      rw [hden, _root_.one_zpow, mul_one] at h1
      have hv : ((1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ)) = ⟨z + 1, hz1⟩ := by ext; simp [add_comm]
      rwa [hv] at h1
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  have hhol : MDiff (E3Norm N χ) :=
    (mdifferentiable_const (c := _)).mul (E3Type1_mdiff hχ0 hχ_mul hχ_norm)
  have hbdd : IsBoundedAtImInfty (E3Norm N χ) := by
    have h1 := E3Type1_bdd_at_cusps hχ0 hχ_mul hχ_norm 1
    rw [SlashAction.slash_one] at h1
    exact (Filter.const_boundedAtFilter atImInfty _).mul h1
  have han : AnalyticAt ℂ (cuspFunction 1 (E3Norm N χ)) 0 :=
    analyticAt_cuspFunction_zero one_pos hper hhol hbdd
  refine ⟨han, qExpansion_eq_of_hasSum han fun τ ↦ ?_⟩
  have h1 := (E3Type1_hasSum_qExpansion hχ0 hχ_neg hχ_norm τ).mul_left
    (8 * (Real.pi : ℂ) ^ 3 * Complex.I)⁻¹
  rw [E3Norm]
  convert h1 using 1
  ext m
  rw [PowerSeries.coeff_mk, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ eight_pi_cube_I_ne_zero, one_mul]

end TwistedEisenstein3

/-! ### Section 4: `LN_p152_eq12_2` (Level-3 Weight-3 Eta-Quotient Identity) -/

section Level3Closure

private def χ3Z (a : ZMod 3) : ℤ := legendre3 a.val
private def χ3 (a : ZMod 3) : ℂ := (χ3Z a : ℂ)

private lemma χ3Z_zero : χ3Z 0 = 0 := by decide
private lemma χ3Z_one : χ3Z 1 = 1 := by decide
private lemma χ3Z_mul : ∀ a b : ZMod 3, χ3Z (a * b) = χ3Z a * χ3Z b := by decide
private lemma χ3Z_neg : ∀ a : ZMod 3, χ3Z (-a) = -χ3Z a := by decide
private lemma χ3Z_abs_le : ∀ a : ZMod 3, |χ3Z a| ≤ 1 := by decide
private lemma χ3Z_sq : ∀ a : ZMod 3, a ≠ 0 → χ3Z a ^ 2 = 1 := by decide

private lemma χ3_zero : χ3 0 = 0 := by simp [χ3, χ3Z_zero]
private lemma χ3_one : χ3 1 = 1 := by simp [χ3, χ3Z_one]
private lemma χ3_mul (a b : ZMod 3) : χ3 (a * b) = χ3 a * χ3 b := by
  simp only [χ3, χ3Z_mul, Int.cast_mul]
private lemma χ3_neg (a : ZMod 3) : χ3 (-a) = -χ3 a := by
  simp only [χ3, χ3Z_neg, Int.cast_neg]
private lemma χ3_norm (a : ZMod 3) : ‖χ3 a‖ ≤ 1 := by
  rw [χ3, Complex.norm_intCast]
  exact_mod_cast χ3Z_abs_le a
private lemma χ3_quad (a : ZMod 3) (ha : IsUnit a) : χ3 a ^ 2 = 1 := by
  have hne : a ≠ 0 := ha.ne_zero
  simp only [χ3, ← Int.cast_pow, χ3Z_sq a hne, Int.cast_one]
private lemma χ3_natCast (n : ℕ) : χ3 (n : ZMod 3) = (legendre3 n : ℂ) := by
  rw [χ3, χ3Z, ZMod.val_natCast, legendre3_mod]

private def r_eq12_2 (δ : ℕ) : ℤ :=
  if δ = 1 then -3 else if δ = 3 then 9 else 0

/-- **Ramanujan's Level-3 Weight-3 Identity** (clear-denominator form, MS p. 18, eq. `(12.2)`):
`x (x^3; x^3)_∞^9 = (x; x)_∞^3 · ∑_{n ≥ 1} n^2 x^n / (1 + x^n + x^{2n})` in `ℤ⟦X⟧`.

Catalog ID: LN_p152_eq12_2 -/
theorem eulerProdPow3_pow9_eq_mul_lambertMod3Weight3_int :
    X * (eulerProdPow ℤ 3) ^ 9 = (eulerProd ℤ) ^ 3 * lambertMod3Weight3 ℤ := by
  let A_fn : ℍ → ℂ := etaQuotient 3 r_eq12_2
  let A_sq : ModularForm (CongruenceSubgroup.Gamma0 3) 6 :=
    etaQuotientMF r_eq12_2 (k := 6) (by decide) ⟨3, rfl⟩ (by decide) (by decide)
      (fun c hc ↦ by
        have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
        rw [hdiv] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> decide)
  let E_sq : ModularForm (CongruenceSubgroup.Gamma0 3) 6 :=
    E3Norm_sq_modularForm χ3_zero χ3_mul χ3_norm χ3_quad
  have hA_q : qExpansion 1 A_fn = (X : ℂ⟦X⟧) ^ 1 * etaFormalProd ℂ 3 r_eq12_2 :=
    qExpansion_etaQuotient_eq_eulerProd (N := 3) (r := r_eq12_2) (v := 1) (by decide)
  have hA_sq_eq : (A_sq : ℍ → ℂ) = A_fn ^ 2 := by
    ext τ
    change etaQuotient 3 (fun δ ↦ 2 * r_eq12_2 δ) τ = (etaQuotient 3 r_eq12_2 τ) ^ 2
    simp only [etaQuotient, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun δ _ ↦ ?_
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm (r_eq12_2 δ)]; norm_cast
  have hA_an : AnalyticAt ℂ (cuspFunction 1 A_fn) 0 := by
    have hper : Periodic (A_fn ∘ ofComplex) 1 := by
      obtain ⟨χ, _, hT, hslash⟩ := etaQuotient_char_of_newman (N := 3) (r := r_eq12_2) (k := 3)
        (by decide) (by decide) (by decide)
      have hAT : A_fn ∣[(3 : ℤ)] ModularGroup.T = A_fn := by
        simpa [hT] using hslash ⟨ModularGroup.T, T_mem_gamma0 3⟩
      intro z
      by_cases hz : 0 < z.im
      · have hz1 : 0 < (z + 1).im := by simpa using hz
        simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
        have h1 := congrFun hAT ⟨z, hz⟩
        rw [SL_slash_apply, modular_T_smul] at h1
        change A_fn ((1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ)) *
            denom (mapGL ℝ ModularGroup.T) (⟨z, hz⟩ : ℍ) ^ (-3 : ℤ) = A_fn ⟨z, hz⟩ at h1
        have hden : denom (mapGL ℝ ModularGroup.T) (⟨z, hz⟩ : ℍ) = 1 := by
          simp [denom, ModularGroup.T]
        rw [hden, _root_.one_zpow, mul_one] at h1
        have hv : ((1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ)) = ⟨z + 1, hz1⟩ := by ext; simp [add_comm]
        rwa [hv] at h1
      · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
        simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
          ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
    have hbdd : IsBoundedAtImInfty A_fn := by
      have h1 := etaQuotient_cusp_bdd (N := 3) (r := r_eq12_2) (k := 3) (by decide)
        (fun c hc ↦ by
          have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
          rw [hdiv] at hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl <;> decide) 1
      rwa [SlashAction.slash_one] at h1
    exact analyticAt_cuspFunction_zero one_pos hper (etaQuotient_mdifferentiable 3 r_eq12_2) hbdd
  have hE_an_q := E3Norm_qExpansion χ3_zero χ3_mul χ3_neg χ3_norm χ3_one
  have hE_q : qExpansion 1 (E3Norm 3 χ3) = lambertMod3Weight3 ℂ := by
    rw [hE_an_q.2]
    ext m
    rw [PowerSeries.coeff_mk, lambertMod3Weight3, PowerSeries.coeff_mk]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_congr rfl fun d _ ↦ by rw [χ3_natCast]
  have hq_Asq : qExpansion 1 (A_sq : ℍ → ℂ) = (qExpansion 1 A_fn) ^ 2 := by
    rw [hA_sq_eq, sq, UpperHalfPlane.qExpansion_mul hA_an hA_an, ← sq]
  have hq_Esq : qExpansion 1 (E_sq : ℍ → ℂ) = (lambertMod3Weight3 ℂ) ^ 2 := by
    rw [E3Norm_sq_modularForm_coe, sq, UpperHalfPlane.qExpansion_mul hE_an_q.1 hE_an_q.1, hE_q, ← sq]
  have hA_cc : (etaFormalProd ℂ 3 r_eq12_2).constantCoeff = 1 := by
    rw [etaFormalProd, map_prod]
    refine Finset.prod_eq_one fun δ hδ ↦ ?_
    have hδne : δ ≠ 0 := (Nat.pos_of_mem_divisors hδ).ne'
    rw [dite_eq_right hδne]
    have hunit1 : Units.map PowerSeries.constantCoeff.toMonoidHom (eulerProdUnit ℂ hδne) = 1 := by
      apply Units.ext
      change (eulerProdPow ℂ δ).constantCoeff = 1
      exact constantCoeff_eulerProdPow' ℂ hδne
    have hmap : PowerSeries.constantCoeff ((eulerProdUnit ℂ hδne ^ r_eq12_2 δ : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) =
        ((Units.map PowerSeries.constantCoeff.toMonoidHom (eulerProdUnit ℂ hδne) ^ r_eq12_2 δ : ℂˣ) : ℂ) := by
      rw [← map_zpow]; rfl
    rw [hmap, hunit1, _root_.one_zpow, Units.val_one]
  have hL0 : (lambertMod3Weight3 ℂ).coeff 0 = 0 := by simp [lambertMod3Weight3]
  have hL1 : (lambertMod3Weight3 ℂ).coeff 1 = 1 := by simp [lambertMod3Weight3, legendre3]
  have hdiff_zero : A_sq - E_sq = 0 := by
    refine eq_zero_of_gamma0_sturm (N := 3) (k := 6) (f := A_sq - E_sq) ?_
    intro n hn
    have hpsi : dedekindPsi 3 = 4 := dedekindPsi_three
    rw [hpsi] at hn
    have hn2 : n ≤ 2 := by omega
    have han_G3 : ∀ g : ModularForm (CongruenceSubgroup.Gamma0 3) 6,
        AnalyticAt ℂ (cuspFunction 1 (g : ℍ → ℂ)) 0 := fun g ↦
      ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_strictPeriods_gamma0 3)
    change (qExpansion 1 ((A_sq : ℍ → ℂ) - (E_sq : ℍ → ℂ))).coeff n = 0
    rw [UpperHalfPlane.qExpansion_sub (han_G3 A_sq) (han_G3 E_sq), map_sub, hq_Asq, hq_Esq,
      hA_q, pow_one, mul_pow, sub_eq_zero]
    interval_cases n
    · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide), sq, PowerSeries.coeff_mul]
      simp [hL0]
    · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide), sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
          (lambertMod3Weight3 ℂ).coeff i * (lambertMod3Weight3 ℂ).coeff j)]
      simp [Finset.sum_range_succ, hL0]
    · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hA_cc, one_pow,
        sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
          (lambertMod3Weight3 ℂ).coeff i * (lambertMod3Weight3 ℂ).coeff j)]
      simp [Finset.sum_range_succ, hL0, hL1]
  have hsq_q : (qExpansion 1 A_fn) ^ 2 = (lambertMod3Weight3 ℂ) ^ 2 := by
    have h0 := congrArg (fun g : ModularForm (CongruenceSubgroup.Gamma0 3) 6 ↦
      qExpansion 1 (g : ℍ → ℂ)) hdiff_zero
    have han_G3 : ∀ g : ModularForm (CongruenceSubgroup.Gamma0 3) 6,
        AnalyticAt ℂ (cuspFunction 1 (g : ℍ → ℂ)) 0 := fun g ↦
      ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_strictPeriods_gamma0 3)
    change qExpansion 1 ((A_sq : ℍ → ℂ) - (E_sq : ℍ → ℂ)) = qExpansion 1 (0 : ℍ → ℂ) at h0
    rw [UpperHalfPlane.qExpansion_sub (han_G3 A_sq) (han_G3 E_sq), hq_Asq, hq_Esq,
      UpperHalfPlane.qExpansion_zero, sub_eq_zero] at h0
    exact h0
  have hq_eq : qExpansion 1 A_fn = lambertMod3Weight3 ℂ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_q with hpos | hneg
    · exact hpos
    · exfalso
      have h1 := congrArg (PowerSeries.coeff 1) hneg
      have hA1 : (qExpansion 1 A_fn).coeff 1 = 1 := by
        rw [hA_q, pow_one, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, hA_cc]
      rw [hA1, map_neg, hL1] at h1
      norm_num at h1
  have hC : (X : ℂ⟦X⟧) * (eulerProdPow ℂ 3) ^ 9 = (eulerProd ℂ) ^ 3 * lambertMod3Weight3 ℂ := by
    rw [← hq_eq, hA_q, pow_one, etaFormalProd]
    have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
    rw [hdiv, Finset.prod_pair (by decide : (1 : ℕ) ≠ 3)]
    simp only [dite_eq_right (by decide : (1 : ℕ) ≠ 0), dite_eq_right (by decide : (3 : ℕ) ≠ 0), r_eq12_2,
      ↓reduceIte, show (3 : ℕ) ≠ 1 by decide]
    have hu1 : (eulerProd ℂ) ^ 3 * ((eulerProdUnit ℂ (by decide : (1 : ℕ) ≠ 0) ^ (-3 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = 1 := by
      have h1 : (eulerProd ℂ) ^ 3 = ((eulerProdUnit ℂ (by decide : (1 : ℕ) ≠ 0) ^ (3 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := by
        rw [zpow_ofNat, Units.val_pow_eq_pow_val, coe_eulerProdUnit, eulerProdPow_one]
      rw [h1, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    have hu3 : ((eulerProdUnit ℂ (by decide : (3 : ℕ) ≠ 0) ^ (9 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) =
        (eulerProdPow ℂ 3) ^ 9 := by
      rw [zpow_ofNat, Units.val_pow_eq_pow_val, coe_eulerProdUnit]
    rw [hu3]
    calc X * eulerProdPow ℂ 3 ^ 9
        = X * (1 * eulerProdPow ℂ 3 ^ 9) := by ring
      _ = X * (((eulerProd ℂ) ^ 3 * ((eulerProdUnit ℂ (by decide : (1 : ℕ) ≠ 0) ^ (-3 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)) *
            eulerProdPow ℂ 3 ^ 9) := by rw [hu1]
      _ = (eulerProd ℂ) ^ 3 * (X * (((eulerProdUnit ℂ (by decide : (1 : ℕ) ≠ 0) ^ (-3 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
            eulerProdPow ℂ 3 ^ 9)) := by ring
  ext n
  have hn := congrArg (PowerSeries.coeff n) hC
  have hL : PowerSeries.map (Int.castRingHom ℂ) (X * (eulerProdPow ℤ 3) ^ 9) =
      (X : ℂ⟦X⟧) * (eulerProdPow ℂ 3) ^ 9 := by
    simp [map_eulerProdPow]
  have hR : PowerSeries.map (Int.castRingHom ℂ) ((eulerProd ℤ) ^ 3 * lambertMod3Weight3 ℤ) =
      (eulerProd ℂ) ^ 3 * lambertMod3Weight3 ℂ := by
    simp [map_eulerProd, map_lambertMod3Weight3]
  rw [← hL, ← hR, PowerSeries.coeff_map, PowerSeries.coeff_map] at hn
  exact Int.cast_injective hn

/-- **Ramanujan's Level-3 Weight-3 Identity** (quotient form, MS p. 18, eq. `(12.2)`):
`x (x^3; x^3)_∞^9 / (x; x)_∞^3 = ∑_{n ≥ 1} n^2 x^n / (1 + x^n + x^{2n})` in `ℤ⟦X⟧`.

Catalog ID: LN_p152_eq12_2 -/
theorem eulerProdPow3_pow9_div_eulerProd_cube_eq_lambertMod3Weight3 :
    X * (eulerProdPow ℤ 3) ^ 9 * (PowerSeries.invOfUnit (eulerProd ℤ) 1) ^ 3 =
      lambertMod3Weight3 ℤ := by
  have hmul : (eulerProd ℤ) ^ 3 * (PowerSeries.invOfUnit (eulerProd ℤ) 1) ^ 3 = 1 := by
    rw [← mul_pow, mul_invOfUnit_of_eq_one (constantCoeff_eulerProd' ℤ), one_pow]
  calc X * (eulerProdPow ℤ 3) ^ 9 * (PowerSeries.invOfUnit (eulerProd ℤ) 1) ^ 3
      = ((eulerProd ℤ) ^ 3 * lambertMod3Weight3 ℤ) * (PowerSeries.invOfUnit (eulerProd ℤ) 1) ^ 3 := by
        rw [eulerProdPow3_pow9_eq_mul_lambertMod3Weight3_int]
    _ = ((eulerProd ℤ) ^ 3 * (PowerSeries.invOfUnit (eulerProd ℤ) 1) ^ 3) * lambertMod3Weight3 ℤ := by ring
    _ = lambertMod3Weight3 ℤ := by rw [hmul, one_mul]

end Level3Closure

end LostNotebook.PartitionTau.SturmClosure
