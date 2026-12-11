/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP236.RRCusp
public import LostNotebook.FortyIdentities.SturmP236.PolyCheck
public import LostNotebook.FortyIdentities.Basic.ThetaEngine

/-!
# `q`-Expansion Bridge for Rogers–Ramanujan / `η`-Quotient Products (`QExpBridge`)

Connects the analytic Rogers–Ramanujan vector modular functions `rrU`, `rrV` and Dedekind
`η`-quotients `etaQuotient N (2 * m)` to their formal `ℤ⟦X⟧` `q`-expansions (`formalU`, `formalV`,
`etaFormalProd`), and provides additional Dedekind `ψ` evaluations (`39, 84, 124`).
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm PowerSeries
open UpperHalfPlane hiding I
open LostNotebook.Core.ModularSturm
open scoped CongruenceSubgroup MatrixGroups Manifold Pointwise Real Topology

namespace LostNotebook.FortyIdentities.SturmP236

/-! ### Section 1: Additional Dedekind `ψ` Evaluations -/

section ExtraDedekindPsi

theorem dedekindPsi_thirtyNine : dedekindPsi 39 = 56 := by
  rw [show (39 : ℕ) = 3 * 13 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_three, dedekindPsi_thirteen]

theorem dedekindPsi_eightyFour : dedekindPsi 84 = 192 := by
  rw [show (84 : ℕ) = 12 * 7 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_twelve, dedekindPsi_seven]

theorem dedekindPsi_oneHundredTwentyFour : dedekindPsi 124 = 192 := by
  rw [show (124 : ℕ) = 4 * 31 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_four, dedekindPsi_thirtyOne]

end ExtraDedekindPsi

/-! ### Section 2: `q`-Expansion Bridge for `rrG0`, `rrH0`, `rrU`, `rrV`, and Products with `η` -/

section QExpansionBridge

private lemma qA_injective : Function.Injective qA := by
  intro m n h
  have hm := two_mul_qA m
  have hn := two_mul_qA n
  have h1 : (m - n) * (5 * (m + n) + 1) = 0 := by
    have : m * (5 * m + 1) = n * (5 * n + 1) := by omega
    linarith
  rcases mul_eq_zero.mp h1 with hmn | h5
  · omega
  · omega

private lemma qB_injective : Function.Injective qB := by
  intro m n h
  have hm := two_mul_qB m
  have hn := two_mul_qB n
  have h1 : (m - n) * (5 * (m + n) + 3) = 0 := by
    have : m * (5 * m + 3) = n * (5 * n + 3) := by omega
    linarith
  rcases mul_eq_zero.mp h1 with hmn | h5
  · omega
  · omega

private lemma natAbs_le_qA (m : ℤ) : m.natAbs ≤ qA m := by
  have hm := two_mul_qA m
  zify
  rcases le_or_gt 0 m with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]; nlinarith

private lemma natAbs_le_qB (m : ℤ) : m.natAbs ≤ qB m := by
  have hm := two_mul_qB m
  zify
  rcases le_or_gt 0 m with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]; nlinarith

private lemma sAlt_cast_eq (n : ℤ) : ((sAlt n : ℤ) : ℂ) = (-1 : ℂ) ^ n := by
  rw [sAlt, Int.negOnePow_def]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (-1 : ℤˣ) ^ (k + k) = 1 := by
      rw [← two_mul, _root_.zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, _root_.one_zpow]
    have h2 : (-1 : ℂ) ^ (k + k) = 1 := by
      rw [← two_mul, _root_.zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow]
    rw [h1, h2]; simp
  · have h1 : (-1 : ℤˣ) ^ (2 * k + 1) = -1 := by
      rw [_root_.zpow_add, _root_.zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide,
        _root_.one_zpow, zpow_one, one_mul]
    have h2 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), _root_.zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
        _root_.one_zpow, zpow_one, one_mul]
    rw [h1, h2]; simp

private lemma summable_pow_natAbs_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ ↦ ‖q‖ ^ n.natAbs) := by
  have hn : Summable (fun m : ℕ ↦ ‖q‖ ^ m) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hq).summable
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hn, by simpa [Int.natAbs_neg] using hn⟩

private lemma qExpansion_of_hasSum {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) {P : ℂ⟦X⟧}
    (hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ P.coeff m • Function.Periodic.qParam 1 τ ^ m) (f τ)) :
    qExpansion 1 f = P := by
  have han : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    analyticAt_cuspFunction_zero one_pos hper hhol hbdd
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 f)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 f).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  have heq := h2.eq_formalMultilinearSeries h1
  ext m
  have hm := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) heq
  simpa [FormalMultilinearSeries.coeff_ofScalars] using hm

private lemma qExpansion_theta_of_injective {Q : ℤ → ℕ}
    (hQ_inj : Function.Injective Q) (hQ_le : ∀ m : ℤ, m.natAbs ≤ Q m)
    {f : ℍ → ℂ} (hhol : MDiff f)
    (hf : ∀ τ : ℍ, f τ = ∑' m : ℤ, ((sAlt m : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ Q m) :
    Periodic (f ∘ ofComplex) 1 ∧ IsBoundedAtImInfty f ∧
      qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) (theta1D Q sAlt) := by
  have hQ_bound : ∀ m : ℤ, m.natAbs ≤ Q m + 1 := fun m ↦ Nat.le_succ_of_le (hQ_le m)
  have hterm_le : ∀ (q : ℂ), ‖q‖ < 1 → ∀ m : ℤ,
      ‖((sAlt m : ℤ) : ℂ) * q ^ Q m‖ ≤ ‖q‖ ^ m.natAbs := fun q hq m ↦ by
    rw [norm_mul, norm_pow, sAlt_cast_eq, norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (hQ_le m)
  have hper : Periodic (f ∘ ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1,
        hf]
      have hq1 : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
        simp [Function.Periodic.qParam, mul_add, Complex.exp_add]
      simp_rw [hq1]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  have hbdd : IsBoundedAtImInfty f := by
    rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
    refine Asymptotics.IsBigO.of_bound 3 ?_
    have hev : ∀ᶠ τ : ℍ in atImInfty, (1 : ℝ) ≤ τ.im :=
      Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop (1 : ℝ))
    filter_upwards [hev] with τ hτ
    rw [Pi.one_apply, norm_one, mul_one, hf τ]
    have hq_norm : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ ≤ 1 / 2 := by
      rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp]
      have hre : (2 * ↑Real.pi * Complex.I * (τ : ℂ)).re = -(2 * Real.pi * τ.im) := by
        rw [show 2 * ↑Real.pi * Complex.I * (τ : ℂ) = ↑(2 * Real.pi) * (Complex.I * (τ : ℂ)) by
          push_cast; ring, Complex.re_ofReal_mul]
        have hIt : (Complex.I * (τ : ℂ)).re = -τ.im := by simp [Complex.I_re, Complex.I_im]
        rw [hIt]; ring
      rw [hre, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h1 : 2 * Real.pi * τ.im + 1 ≤ Real.exp (2 * Real.pi * τ.im) := by
        linarith [Real.add_one_le_exp (2 * Real.pi * τ.im)]
      have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      nlinarith
    have hq_lt1 : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 := by linarith
    have hsum_half : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      rwa [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h
    have hsum_int : Summable (fun m : ℤ ↦ (1 / 2 : ℝ) ^ m.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using hsum_half.summable, by simpa [Int.natAbs_neg] using hsum_half.summable⟩
    have htsum_half : (∑' m : ℤ, (1 / 2 : ℝ) ^ m.natAbs) = 3 := by
      have habs : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n ↦ by omega
      have h1 := tsum_of_nat_of_neg_add_one (f := fun m : ℤ ↦ (1 / 2 : ℝ) ^ m.natAbs)
        (by simpa using hsum_half.summable)
        (((summable_nat_add_iff 1).mpr hsum_half.summable).congr fun n ↦
          congrArg (fun k ↦ (1 / 2 : ℝ) ^ k) (habs n).symm)
      have h2 : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) = 1 := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, hsum_half.tsum_eq]; norm_num
      rw [h1]
      have ha : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m : ℤ).natAbs) = 2 := by
        simpa using hsum_half.tsum_eq
      have hb : (∑' m : ℕ, (1 / 2 : ℝ) ^ (-((m : ℤ) + 1)).natAbs) = 1 := by
        rw [tsum_congr fun m ↦ congrArg (fun k ↦ (1 / 2 : ℝ) ^ k) (habs m), h2]
      linarith
    have hsum_f : Summable (fun m : ℤ ↦ ‖((sAlt m : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ Q m‖) :=
      hsum_int.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
        (hterm_le _ hq_lt1 m).trans (pow_le_pow_left₀ (norm_nonneg _) hq_norm _)
    calc ‖∑' m : ℤ, ((sAlt m : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ Q m‖
        ≤ ∑' m : ℤ, ‖((sAlt m : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ Q m‖ :=
          norm_tsum_le_tsum_norm hsum_f
      _ ≤ ∑' m : ℤ, (1 / 2 : ℝ) ^ m.natAbs :=
          Summable.tsum_le_tsum (fun m ↦ (hterm_le _ hq_lt1 m).trans
            (pow_le_pow_left₀ (norm_nonneg _) hq_norm _)) hsum_f hsum_int
      _ = 3 := htsum_half
  refine ⟨hper, hbdd, qExpansion_of_hasSum hper hhol hbdd fun τ ↦ ?_⟩
  have hq_lt1 : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 := by
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  have hsum_m : Summable (fun m : ℤ ↦ ((sAlt m : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ Q m) :=
    Summable.of_norm ((summable_pow_natAbs_of_norm_lt_one hq_lt1).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (hterm_le _ hq_lt1))
  rw [hf τ]
  refine (Function.Injective.hasSum_iff hQ_inj ?_).mp ?_
  · intro d hd
    rw [PowerSeries.coeff_map, coeff_theta1D_eq_finsum hQ_bound]
    have hzero : (∑ᶠ m : ℤ, if Q m = d then sAlt m else 0) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun m ↦ ite_eq_right fun h ↦ hd ⟨m, h⟩
    rw [hzero, map_zero, zero_smul]
  · convert hsum_m.hasSum using 1
    ext m
    simp only [Function.comp_apply, PowerSeries.coeff_map, coeff_theta1D_eq_finsum hQ_bound,
      smul_eq_mul]
    rw [finsum_eq_single _ m (fun n hn ↦ ite_eq_right fun h ↦ hn (hQ_inj h))]
    simp

/-- Normalized Rogers–Ramanujan analytic function `rrG0 τ = q^{1/60} rrG τ = G(q)`. -/
noncomputable def rrG0 (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 60 (τ : ℂ) * rrG τ

/-- Normalized Rogers–Ramanujan analytic function `rrH0 τ = q^{-11/60} rrH τ = H(q)`. -/
noncomputable def rrH0 (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 60 (τ : ℂ) ^ (-11 : ℤ) * rrH τ

private lemma tendsto_eulerFunction_zero' : Tendsto eulerFunction (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := by
  have hcont : ContinuousAt (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) 0 :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  have hval : (∏' n : ℕ, (1 - (0 : ℂ) ^ (n + 1))) = 1 := by simp
  have h1 : Tendsto (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    simpa [hval] using hcont.tendsto
  refine h1.congr' ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 by simp)] with
    q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  exact (eulerFunction_eq_tprod hq).symm

private lemma eta_eq_qParam24_mul_euler (τ : ℍ) :
    ModularForm.eta (τ : ℂ) =
      Function.Periodic.qParam 24 (τ : ℂ) * eulerFunction (Function.Periodic.qParam 1 τ) := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 := by
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  rw [ModularForm.eta, eulerFunction_eq_tprod hq]

private lemma eulerFn1_props :
    let e1 : ℍ → ℂ := fun τ ↦ eulerFunction (Function.Periodic.qParam 1 τ)
    Periodic (e1 ∘ ofComplex) 1 ∧ MDiff e1 ∧ Tendsto e1 atImInfty (𝓝 1) ∧
      (∀ τ : ℍ, e1 τ ≠ 0) ∧ qExpansion 1 e1 = eulerProd ℂ := by
  let e1 : ℍ → ℂ := fun τ ↦ eulerFunction (Function.Periodic.qParam 1 τ)
  have heq : e1 = fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ 1) := by
    ext τ; simp [e1]
  have hper : Periodic (e1 ∘ ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [e1, Function.comp_apply, ofComplex_apply_of_im_pos hz,
        ofComplex_apply_of_im_pos hz1]
      have hq : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
        simp [Function.Periodic.qParam, mul_add, Complex.exp_add]
      rw [hq]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [e1, Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  have hhol : MDiff e1 := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hd : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∏' n : ℕ, (1 - (Function.Periodic.qParam 1 z) ^ (n + 1)))
        upperHalfPlaneSet :=
      ModularForm.differentiableOn_tprod_one_sub_pow.comp (by fun_prop) fun z hz ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩
    refine hd.congr fun z hz ↦ ?_
    have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩
    simp [e1, Function.comp_apply, ofComplex_apply_of_im_pos hz, eulerFunction_eq_tprod hq]
  have htend : Tendsto e1 atImInfty (𝓝 1) :=
    tendsto_eulerFunction_zero'.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  have hne : ∀ τ : ℍ, e1 τ ≠ 0 := fun τ ↦ by
    have hprod : Function.Periodic.qParam 24 (τ : ℂ) * e1 τ ≠ 0 := by
      rw [← eta_eq_qParam24_mul_euler τ]
      exact ModularForm.eta_ne_zero τ.im_pos
    exact right_ne_zero_of_mul hprod
  have hqexp : qExpansion 1 e1 = eulerProd ℂ := by
    rw [heq, qExpansion_eulerFunction_pow one_ne_zero, eulerProdPow_one]
  exact ⟨hper, hhol, htend, hne, hqexp⟩

private lemma jacobiTheta_rr_eq_tsum (c : ℤ) (Q : ℤ → ℕ)
    (hQ : ∀ n : ℤ, 2 * (Q n : ℤ) = n * (5 * n + c)) (τ : ℍ) :
    jacobiTheta₂ ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) =
      ∑' n : ℤ, ((sAlt n : ℤ) : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ Q n := by
  rw [jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, sAlt_cast_eq, Function.Periodic.qParam, Complex.ofReal_one, div_one,
    ← Complex.exp_nat_mul]
  have hneg1 : (-1 : ℂ) ^ n = Complex.exp ((n : ℂ) * ↑Real.pi * Complex.I) := by
    rw [show (n : ℂ) * ↑Real.pi * Complex.I = (n : ℂ) * (↑Real.pi * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hneg1, ← Complex.exp_add]
  congr 1
  have hQC : (2 : ℂ) * (Q n : ℂ) = (n : ℂ) * (5 * (n : ℂ) + (c : ℂ)) := by exact_mod_cast hQ n
  linear_combination -↑Real.pi * Complex.I * (τ : ℂ) * hQC

private lemma rrG0_mul_euler (τ : ℍ) :
    rrG0 τ * eulerFunction (Function.Periodic.qParam 1 τ) =
      jacobiTheta₂ (((1 : ℤ) : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) := by
  have heta := eta_eq_qParam24_mul_euler τ
  have hene : eulerFunction (Function.Periodic.qParam 1 τ) ≠ 0 := eulerFn1_props.2.2.2.1 τ
  have hpre : Function.Periodic.qParam 60 (τ : ℂ) *
      Complex.exp ((1 : ℤ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) /
      Function.Periodic.qParam 24 (τ : ℂ) = 1 := by
    simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, ← Complex.exp_add, ← Complex.exp_sub]
    rw [show 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 60 +
        (1 : ℤ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20 -
        2 * ↑Real.pi * Complex.I * (τ : ℂ) / 24 = 0 by push_cast; ring, Complex.exp_zero]
  rw [rrG0, rrG, rrTheta, heta]
  have hq24 : Function.Periodic.qParam 24 (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  calc Function.Periodic.qParam 60 (τ : ℂ) *
        (Complex.exp ((1 : ℤ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) *
          jacobiTheta₂ (((1 : ℤ) : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) /
          (Function.Periodic.qParam 24 (τ : ℂ) * eulerFunction (Function.Periodic.qParam 1 τ))) *
        eulerFunction (Function.Periodic.qParam 1 τ)
      = (Function.Periodic.qParam 60 (τ : ℂ) *
          Complex.exp ((1 : ℤ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) /
          Function.Periodic.qParam 24 (τ : ℂ)) *
        jacobiTheta₂ (((1 : ℤ) : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) := by
          field_simp [hq24, hene]
    _ = jacobiTheta₂ (((1 : ℤ) : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) := by rw [hpre, one_mul]

private lemma rrH0_mul_euler (τ : ℍ) :
    rrH0 τ * eulerFunction (Function.Periodic.qParam 1 τ) =
      jacobiTheta₂ (((3 : ℤ) : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) := by
  have heta := eta_eq_qParam24_mul_euler τ
  have hene : eulerFunction (Function.Periodic.qParam 1 τ) ≠ 0 := eulerFn1_props.2.2.2.1 τ
  have hpre : Function.Periodic.qParam 60 (τ : ℂ) ^ (-11 : ℤ) *
      Complex.exp ((3 : ℤ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) /
      Function.Periodic.qParam 24 (τ : ℂ) = 1 := by
    simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, ← Complex.exp_int_mul,
      ← Complex.exp_add, ← Complex.exp_sub]
    rw [show ((-11 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 60) +
        (3 : ℤ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20 -
        2 * ↑Real.pi * Complex.I * (τ : ℂ) / 24 = 0 by push_cast; ring, Complex.exp_zero]
  rw [rrH0, rrH, rrTheta, heta]
  have hq24 : Function.Periodic.qParam 24 (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  calc Function.Periodic.qParam 60 (τ : ℂ) ^ (-11 : ℤ) *
        (Complex.exp ((3 : ℤ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) *
          jacobiTheta₂ (((3 : ℤ) : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) /
          (Function.Periodic.qParam 24 (τ : ℂ) * eulerFunction (Function.Periodic.qParam 1 τ))) *
        eulerFunction (Function.Periodic.qParam 1 τ)
      = (Function.Periodic.qParam 60 (τ : ℂ) ^ (-11 : ℤ) *
          Complex.exp ((3 : ℤ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) /
          Function.Periodic.qParam 24 (τ : ℂ)) *
        jacobiTheta₂ (((3 : ℤ) : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) := by
          field_simp [hq24, hene]
    _ = jacobiTheta₂ (((3 : ℤ) : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) := by rw [hpre, one_mul]

private lemma mdiff_jacobiTheta_rr (c : ℤ) :
    MDiff (fun τ : ℍ ↦ jacobiTheta₂ ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ))) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hd : DifferentiableOn ℂ
      (fun z : ℂ ↦ jacobiTheta₂ ((c : ℂ) * z / 2 + 1 / 2) (5 * z)) upperHalfPlaneSet := by
    intro z hz
    have h5z : 0 < (5 * z).im := by
      have hz' : 0 < z.im := hz
      have : (5 * z).im = 5 * z.im := by simp
      linarith
    have hpair : DifferentiableAt ℂ (fun w : ℂ ↦ ((c : ℂ) * w / 2 + 1 / 2, 5 * w)) z :=
      (((differentiableAt_const _).mul differentiableAt_id).div_const 2 |>.add
        (differentiableAt_const _)).prodMk ((differentiableAt_const _).mul differentiableAt_id)
    exact ((hasFDerivAt_jacobiTheta₂ _ h5z).differentiableAt.comp z hpair).differentiableWithinAt
  exact hd.congr fun z hz ↦ by simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]

private lemma rrG0_or_H0_props {f th : ℍ → ℂ} {P : ℤ⟦X⟧}
    (hmul : ∀ τ : ℍ, f τ * eulerFunction (Function.Periodic.qParam 1 τ) = th τ)
    (hper_th : Periodic (th ∘ ofComplex) 1) (hhol_th : MDiff th) (hbdd_th : IsBoundedAtImInfty th)
    (hq_th : qExpansion 1 th = PowerSeries.map (Int.castRingHom ℂ) (P * eulerProd ℤ)) :
    Periodic (f ∘ ofComplex) 1 ∧ MDiff f ∧ IsBoundedAtImInfty f ∧
      qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) P := by
  obtain ⟨hper_e, hhol_e, htend_e, hne_e, hq_e⟩ := eulerFn1_props
  have hf_div : ∀ τ : ℍ, f τ = th τ / eulerFunction (Function.Periodic.qParam 1 τ) := fun τ ↦ by
    rw [← hmul τ, mul_div_cancel_right₀ _ (hne_e τ)]
  have hper_f : Periodic (f ∘ ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1,
        hf_div]
      have h1 := hper_th z
      have h2 := hper_e z
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz,
        ofComplex_apply_of_im_pos hz1] at h1 h2
      rw [h1, h2]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply,
        ofComplex_apply_of_im_nonpos (not_lt.mp hz), ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  have hhol_f : MDiff f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h1 := UpperHalfPlane.mdifferentiable_iff.mp hhol_th
    have h2 := UpperHalfPlane.mdifferentiable_iff.mp hhol_e
    refine (h1.div h2 fun z hz ↦ ?_).congr fun z hz ↦ ?_
    · simpa [Function.comp_apply, ofComplex_apply_of_im_pos hz] using hne_e ⟨z, hz⟩
    · simp [Function.comp_apply, ofComplex_apply_of_im_pos hz, hf_div]
  have hbdd_f : IsBoundedAtImInfty f := by
    have hinv_e : IsBoundedAtImInfty (fun τ : ℍ ↦ (eulerFunction (Function.Periodic.qParam 1 τ))⁻¹) :=
      (htend_e.inv₀ one_ne_zero).isBigO_one ℝ
    have hprod := hbdd_th.mul hinv_e
    exact hprod.congr' (.of_forall fun τ ↦ by simp [hf_div, div_eq_mul_inv])
      (.of_forall fun _ ↦ by simp)
  have han_f : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    analyticAt_cuspFunction_zero one_pos hper_f hhol_f hbdd_f
  have han_e : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ))) 0 :=
    analyticAt_cuspFunction_zero one_pos hper_e hhol_e (htend_e.isBigO_one ℝ)
  have hmul_q : qExpansion 1 f * eulerProd ℂ = PowerSeries.map (Int.castRingHom ℂ) P * eulerProd ℂ := by
    conv_lhs =>
      rw [← hq_e, ← UpperHalfPlane.qExpansion_mul han_f han_e,
        show f * (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ)) = th from funext hmul,
        hq_th, map_mul, map_eulerProd]
  exact ⟨hper_f, hhol_f, hbdd_f, (isUnit_eulerProd ℂ).mul_right_cancel hmul_q⟩

theorem rrG0_props :
    Periodic (rrG0 ∘ ofComplex) 1 ∧ MDiff rrG0 ∧ IsBoundedAtImInfty rrG0 ∧
      qExpansion 1 rrG0 = PowerSeries.map (Int.castRingHom ℂ) (rogersG ℤ) := by
  have hth := qExpansion_theta_of_injective qA_injective natAbs_le_qA (mdiff_jacobiTheta_rr 1)
    (jacobiTheta_rr_eq_tsum 1 qA two_mul_qA)
  refine rrG0_or_H0_props rrG0_mul_euler hth.1 (mdiff_jacobiTheta_rr 1) hth.2.1 ?_
  rw [hth.2.2, rogersG_mul_eulerProd_eq_theta1D]

theorem rrH0_props :
    Periodic (rrH0 ∘ ofComplex) 1 ∧ MDiff rrH0 ∧ IsBoundedAtImInfty rrH0 ∧
      qExpansion 1 rrH0 = PowerSeries.map (Int.castRingHom ℂ) (rogersH ℤ) := by
  have hth := qExpansion_theta_of_injective qB_injective natAbs_le_qB (mdiff_jacobiTheta_rr 3)
    (jacobiTheta_rr_eq_tsum 3 qB two_mul_qB)
  refine rrG0_or_H0_props rrH0_mul_euler hth.1 (mdiff_jacobiTheta_rr 3) hth.2.1 ?_
  rw [hth.2.2, rogersH_mul_eulerProd_eq_theta1D]

private lemma periodic_comp_scalePoint {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    {d : ℕ} (hd : 0 < d) :
    Periodic ((fun τ : ℍ ↦ f (scalePoint hd τ)) ∘ ofComplex) 1 := by
  have hnat : ∀ (n : ℕ) (z : ℂ), (f ∘ ofComplex) (z + (n : ℂ)) = (f ∘ ofComplex) z := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Nat.cast_succ, ← add_assoc]
      have h1 := hper (z + (n : ℂ))
      rw [h1, ih z]
  intro z
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hdz : 0 < ((d : ℂ) * z).im := by simp [hdp, hz]
    have hdz1 : 0 < ((d : ℂ) * (z + 1)).im := by simp [hdp, hz]
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
    have h1 : f (scalePoint hd ⟨z + 1, hz1⟩) = (f ∘ ofComplex) ((d : ℂ) * z + (d : ℂ)) := by
      simp only [Function.comp_apply]
      rw [show (d : ℂ) * z + (d : ℂ) = (d : ℂ) * (z + 1) by ring,
        ofComplex_apply_of_im_pos hdz1]; rfl
    have h2 : f (scalePoint hd ⟨z, hz⟩) = (f ∘ ofComplex) ((d : ℂ) * z) := by
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hdz]; rfl
    rw [h1, h2, hnat d ((d : ℂ) * z)]
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]

private lemma mdiff_comp_scalePoint' {f : ℍ → ℂ} (hf : MDiff f) {d : ℕ} (hd : 0 < d) :
    MDiff (fun τ : ℍ ↦ f (scalePoint hd τ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcomp : DifferentiableOn ℂ (fun z : ℂ ↦ (f ∘ ofComplex) ((d : ℂ) * z)) upperHalfPlaneSet :=
    hf.comp ((differentiableOn_const (d : ℂ)).mul differentiableOn_id) fun z hz ↦ by
      have hz' : 0 < z.im := hz
      change 0 < ((d : ℂ) * z).im
      simp [hd_pos, hz']
  refine hcomp.congr fun z hz ↦ ?_
  have hz' : 0 < z.im := hz
  have hdz : 0 < ((d : ℂ) * z).im := by simp [hd_pos, hz']
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz', ofComplex_apply_of_im_pos hdz]
  rfl

private lemma isBoundedAtImInfty_comp_scalePoint {f : ℍ → ℂ} (hbdd : IsBoundedAtImInfty f)
    {d : ℕ} (hd : 0 < d) :
    IsBoundedAtImInfty (fun τ : ℍ ↦ f (scalePoint hd τ)) := by
  have ht : Tendsto (scalePoint hd) atImInfty atImInfty := by
    rw [atImInfty, Filter.tendsto_comap_iff]
    have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hmul : Tendsto (fun x : ℝ ↦ (d : ℝ) * x) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hdp tendsto_id
    have hcomp := hmul.comp (Filter.tendsto_comap (f := UpperHalfPlane.im))
    refine hcomp.congr fun τ ↦ ?_
    change (d : ℝ) * τ.im = ((d : ℂ) * (τ : ℂ)).im
    simp
  exact hbdd.comp_tendsto ht

theorem qExpansion_comp_scalePoint {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) {d : ℕ} (hd : 0 < d) :
    Periodic ((fun τ ↦ f (scalePoint hd τ)) ∘ ofComplex) 1 ∧
    MDiff (fun τ ↦ f (scalePoint hd τ)) ∧
    IsBoundedAtImInfty (fun τ ↦ f (scalePoint hd τ)) ∧
    qExpansion 1 (fun τ ↦ f (scalePoint hd τ)) = (qExpansion 1 f).expand d hd.ne' := by
  have hper' := periodic_comp_scalePoint hper hd
  have hhol' := mdiff_comp_scalePoint' hhol hd
  have hbdd' := isBoundedAtImInfty_comp_scalePoint hbdd hd
  refine ⟨hper', hhol', hbdd', qExpansion_of_hasSum hper' hhol' hbdd' fun τ ↦ ?_⟩
  have h0 := UpperHalfPlane.hasSum_qExpansion one_pos hper hhol hbdd (scalePoint hd τ)
  have hqd : Function.Periodic.qParam 1 (scalePoint hd τ) =
      (Function.Periodic.qParam 1 τ) ^ d := by
    simp only [Function.Periodic.qParam, coe_scalePoint, Complex.ofReal_one, div_one,
      ← Complex.exp_nat_mul]
    congr 1; ring
  have h0' : HasSum (fun n : ℕ ↦ (qExpansion 1 f).coeff n •
      Function.Periodic.qParam 1 τ ^ (d * n)) (f (scalePoint hd τ)) := by
    convert h0 using 1
    ext n
    rw [hqd, ← pow_mul]
  refine (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ d * n)
    (fun a b h ↦ Nat.eq_of_mul_eq_mul_left hd h) ?_).mp ?_
  · intro m hm
    have hndvd : ¬ d ∣ m := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
    rw [PowerSeries.coeff_expand_of_not_dvd d hd.ne' _ hndvd, zero_smul]
  · convert h0' using 1
    ext n
    rw [Function.comp_apply, PowerSeries.coeff_expand_mul]

lemma periodic_mul {f g : ℍ → ℂ} (hf : Periodic (f ∘ ofComplex) 1)
    (hg : Periodic (g ∘ ofComplex) 1) : Periodic ((f * g) ∘ ofComplex) 1 := fun z ↦ by
  simp only [Function.comp_apply, Pi.mul_apply]
  exact congrArg₂ (· * ·) (hf z) (hg z)

lemma periodic_add {f g : ℍ → ℂ} (hf : Periodic (f ∘ ofComplex) 1)
    (hg : Periodic (g ∘ ofComplex) 1) : Periodic ((f + g) ∘ ofComplex) 1 := fun z ↦ by
  simp only [Function.comp_apply, Pi.add_apply]
  exact congrArg₂ (· + ·) (hf z) (hg z)

lemma periodic_sub {f g : ℍ → ℂ} (hf : Periodic (f ∘ ofComplex) 1)
    (hg : Periodic (g ∘ ofComplex) 1) : Periodic ((f - g) ∘ ofComplex) 1 := fun z ↦ by
  simp only [Function.comp_apply, Pi.sub_apply]
  exact congrArg₂ (· - ·) (hf z) (hg z)

lemma periodic_pow {f : ℍ → ℂ} (hf : Periodic (f ∘ ofComplex) 1) (p : ℕ) :
    Periodic ((f ^ p) ∘ ofComplex) 1 := fun z ↦ by
  simp only [Function.comp_apply, Pi.pow_apply]
  exact congrArg (· ^ p) (hf z)

lemma periodic_smul {f : ℍ → ℂ} (c : ℂ) (hf : Periodic (f ∘ ofComplex) 1) :
    Periodic ((c • f) ∘ ofComplex) 1 := fun z ↦ by
  simp only [Function.comp_apply, Pi.smul_apply]
  exact congrArg (c • ·) (hf z)

lemma isBoundedAtImInfty_pow' {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (p : ℕ) :
    IsBoundedAtImInfty (f ^ p) := by
  induction p with
  | zero => exact Filter.const_boundedAtFilter atImInfty (1 : ℂ)
  | succ p ih => rw [pow_succ]; exact ih.mul hf

lemma qExpansion_add_of_props {f g : ℍ → ℂ}
    (hpf : Periodic (f ∘ ofComplex) 1) (hhf : MDiff f) (hbf : IsBoundedAtImInfty f)
    (hpg : Periodic (g ∘ ofComplex) 1) (hhg : MDiff g) (hbg : IsBoundedAtImInfty g) :
    qExpansion 1 (f + g) = qExpansion 1 f + qExpansion 1 g := by
  refine qExpansion_of_hasSum (periodic_add hpf hpg) (hhf.add hhg) (hbf.add hbg) fun τ ↦ ?_
  have h1 := UpperHalfPlane.hasSum_qExpansion one_pos hpf hhf hbf τ
  have h2 := UpperHalfPlane.hasSum_qExpansion one_pos hpg hhg hbg τ
  simpa [map_add, add_mul, smul_eq_mul] using h1.add h2

lemma qExpansion_sub_of_props {f g : ℍ → ℂ}
    (hpf : Periodic (f ∘ ofComplex) 1) (hhf : MDiff f) (hbf : IsBoundedAtImInfty f)
    (hpg : Periodic (g ∘ ofComplex) 1) (hhg : MDiff g) (hbg : IsBoundedAtImInfty g) :
    qExpansion 1 (f - g) = qExpansion 1 f - qExpansion 1 g := by
  refine qExpansion_of_hasSum (periodic_sub hpf hpg) (hhf.sub hhg) (hbf.sub hbg) fun τ ↦ ?_
  have h1 := UpperHalfPlane.hasSum_qExpansion one_pos hpf hhf hbf τ
  have h2 := UpperHalfPlane.hasSum_qExpansion one_pos hpg hhg hbg τ
  simpa [map_sub, sub_mul, smul_eq_mul] using h1.sub h2

lemma qExpansion_smul_of_props {f : ℍ → ℂ} (c : ℂ)
    (hpf : Periodic (f ∘ ofComplex) 1) (hhf : MDiff f) (hbf : IsBoundedAtImInfty f) :
    qExpansion 1 (c • f) = PowerSeries.C c * qExpansion 1 f := by
  refine qExpansion_of_hasSum (periodic_smul c hpf) (hhf.const_smul c)
    (hbf.const_smul_left c) fun τ ↦ ?_
  have h1 := (UpperHalfPlane.hasSum_qExpansion one_pos hpf hhf hbf τ).const_smul c
  simpa [PowerSeries.coeff_C_mul, smul_eq_mul, mul_assoc] using h1

lemma qExpansion_pow_of_props {f : ℍ → ℂ}
    (hpf : Periodic (f ∘ ofComplex) 1) (hhf : MDiff f) (hbf : IsBoundedAtImInfty f) (p : ℕ) :
    qExpansion 1 (f ^ p) = (qExpansion 1 f) ^ p := by
  induction p with
  | zero =>
    rw [pow_zero, pow_zero]
    refine qExpansion_of_hasSum (fun _ ↦ rfl) mdifferentiable_const
      (Filter.const_boundedAtFilter atImInfty (1 : ℂ)) fun τ ↦ ?_
    have hfun : (fun m : ℕ ↦ ((1 : ℂ⟦X⟧).coeff m) • Function.Periodic.qParam 1 τ ^ m) =
        fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0 := by
      ext m; rw [PowerSeries.coeff_one]; split_ifs with h <;> simp [h]
    rw [hfun]; exact hasSum_ite_eq 0 (1 : ℂ)
  | succ p ih =>
    rw [pow_succ, pow_succ, UpperHalfPlane.qExpansion_mul
      (analyticAt_cuspFunction_zero one_pos (periodic_pow hpf p) (hhf.pow p)
        (isBoundedAtImInfty_pow' hbf p))
      (analyticAt_cuspFunction_zero one_pos hpf hhf hbf), ih]

private lemma qParam_pow_props (v : ℕ) :
    let f : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam 1 τ ^ v
    Periodic (f ∘ ofComplex) 1 ∧ MDiff f ∧ IsBoundedAtImInfty f ∧
      qExpansion 1 f = (X : ℂ⟦X⟧) ^ v := by
  refine ⟨?_, ?_, ((UpperHalfPlane.qParam_tendsto_atImInfty one_pos).pow v).isBigO_one ℝ,
    qExpansion_qParam_pow v⟩
  · intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
      have hq : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
        simp [Function.Periodic.qParam, mul_add, Complex.exp_add]
      rw [hq]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  · rw [UpperHalfPlane.mdifferentiable_iff]
    exact (show DifferentiableOn ℂ (fun z : ℂ ↦ Function.Periodic.qParam 1 z ^ v) upperHalfPlaneSet
      by fun_prop).congr fun z hz ↦ by simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-- Normalized `rrU0 a b τ = q^{(a+b)/60} rrU a b τ = G(q^a) G(q^b) + q^{(a+b)/5} H(q^a) H(q^b)`. -/
noncomputable def rrU0 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 60 (τ : ℂ) ^ (a + b) * rrU a b ha hb τ

/-- Normalized `rrV0 a b τ = q^{(a - 11 b)/60} rrV a b τ = G(q^a) H(q^b) - q^{(a-b)/5} G(q^b) H(q^a)`. -/
noncomputable def rrV0 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 60 (τ : ℂ) ^ ((a : ℤ) - 11 * (b : ℤ)) * rrV a b ha hb τ

private lemma rrU0_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h5 : 5 ∣ (a + b)) (τ : ℍ) :
    rrU0 a b ha hb τ =
      rrG0 (scalePoint ha τ) * rrG0 (scalePoint hb τ) +
        Function.Periodic.qParam 1 (τ : ℂ) ^ ((a + b) / 5) *
          (rrH0 (scalePoint ha τ) * rrH0 (scalePoint hb τ)) := by
  have h5eq : 5 * ((a + b) / 5) = a + b := Nat.mul_div_cancel' h5
  have h1 : Function.Periodic.qParam 60 (τ : ℂ) ^ (a + b) =
      Function.Periodic.qParam 60 (scalePoint ha τ) *
        Function.Periodic.qParam 60 (scalePoint hb τ) := by
    simp only [Function.Periodic.qParam, coe_scalePoint, Complex.ofReal_ofNat,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : Function.Periodic.qParam 60 (τ : ℂ) ^ (a + b) =
      Function.Periodic.qParam 1 (τ : ℂ) ^ ((a + b) / 5) *
        (Function.Periodic.qParam 60 (scalePoint ha τ) ^ (-11 : ℤ) *
          Function.Periodic.qParam 60 (scalePoint hb τ) ^ (-11 : ℤ)) := by
    simp only [Function.Periodic.qParam, coe_scalePoint, Complex.ofReal_ofNat, Complex.ofReal_one,
      div_one, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    have h5C : (5 : ℂ) * (((a + b) / 5 : ℕ) : ℂ) = (a : ℂ) + (b : ℂ) := by exact_mod_cast h5eq
    push_cast
    linear_combination (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 5) * h5C.symm
  rw [rrU0, rrU, mul_add]
  congr 1
  · rw [h1, rrG0, rrG0]; ring
  · rw [h2, rrH0, rrH0]; ring

private lemma rrV0_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (h5 : 5 ∣ (a - b))
    (τ : ℍ) :
    rrV0 a b ha hb τ =
      rrG0 (scalePoint ha τ) * rrH0 (scalePoint hb τ) -
        Function.Periodic.qParam 1 (τ : ℂ) ^ ((a - b) / 5) *
          (rrG0 (scalePoint hb τ) * rrH0 (scalePoint ha τ)) := by
  have h5eq : 5 * ((a - b) / 5) = a - b := Nat.mul_div_cancel' h5
  have h5Z : (5 : ℤ) * (((a - b) / 5 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
  have h1 : Function.Periodic.qParam 60 (τ : ℂ) ^ ((a : ℤ) - 11 * (b : ℤ)) =
      Function.Periodic.qParam 60 (scalePoint ha τ) *
        Function.Periodic.qParam 60 (scalePoint hb τ) ^ (-11 : ℤ) := by
    simp only [Function.Periodic.qParam, coe_scalePoint, Complex.ofReal_ofNat,
      ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : Function.Periodic.qParam 60 (τ : ℂ) ^ ((a : ℤ) - 11 * (b : ℤ)) =
      Function.Periodic.qParam 1 (τ : ℂ) ^ ((a - b) / 5) *
        (Function.Periodic.qParam 60 (scalePoint hb τ) *
          Function.Periodic.qParam 60 (scalePoint ha τ) ^ (-11 : ℤ)) := by
    simp only [Function.Periodic.qParam, coe_scalePoint, Complex.ofReal_ofNat, Complex.ofReal_one,
      div_one, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    have h5C : (5 : ℂ) * (((a - b) / 5 : ℕ) : ℂ) = (a : ℂ) - (b : ℂ) := by exact_mod_cast h5Z
    push_cast
    linear_combination (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 5) * h5C.symm
  rw [rrV0, rrV, mul_sub]
  congr 1
  · rw [h1, rrG0, rrH0]; ring
  · rw [h2, rrG0, rrH0]; ring

private lemma rrU0_props {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h5 : 5 ∣ (a + b)) :
    Periodic (rrU0 a b ha hb ∘ ofComplex) 1 ∧ MDiff (rrU0 a b ha hb) ∧
    IsBoundedAtImInfty (rrU0 a b ha hb) ∧
    qExpansion 1 (rrU0 a b ha hb) = PowerSeries.map (Int.castRingHom ℂ) (formalU a b ha.ne' hb.ne') := by
  obtain ⟨hGa_p, hGa_h, hGa_b, hGa_q⟩ :=
    qExpansion_comp_scalePoint rrG0_props.1 rrG0_props.2.1 rrG0_props.2.2.1 ha
  obtain ⟨hGb_p, hGb_h, hGb_b, hGb_q⟩ :=
    qExpansion_comp_scalePoint rrG0_props.1 rrG0_props.2.1 rrG0_props.2.2.1 hb
  obtain ⟨hHa_p, hHa_h, hHa_b, hHa_q⟩ :=
    qExpansion_comp_scalePoint rrH0_props.1 rrH0_props.2.1 rrH0_props.2.2.1 ha
  obtain ⟨hHb_p, hHb_h, hHb_b, hHb_q⟩ :=
    qExpansion_comp_scalePoint rrH0_props.1 rrH0_props.2.1 rrH0_props.2.2.1 hb
  obtain ⟨hq_p, hq_h, hq_b, hq_q⟩ := qParam_pow_props ((a + b) / 5)
  have hfun : rrU0 a b ha hb =
      (fun τ : ℍ ↦ rrG0 (scalePoint ha τ)) * (fun τ : ℍ ↦ rrG0 (scalePoint hb τ)) +
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ ((a + b) / 5)) *
        ((fun τ : ℍ ↦ rrH0 (scalePoint ha τ)) * (fun τ : ℍ ↦ rrH0 (scalePoint hb τ))) :=
    funext (rrU0_eq ha hb h5)
  rw [hfun]
  have hp1 := periodic_mul hGa_p hGb_p
  have hh1 := hGa_h.mul hGb_h
  have hb1 := hGa_b.mul hGb_b
  have hp2 := periodic_mul hq_p (periodic_mul hHa_p hHb_p)
  have hh2 := hq_h.mul (hHa_h.mul hHb_h)
  have hb2 := hq_b.mul (hHa_b.mul hHb_b)
  refine ⟨periodic_add hp1 hp2, hh1.add hh2, hb1.add hb2, ?_⟩
  rw [qExpansion_add_of_props hp1 hh1 hb1 hp2 hh2 hb2,
    UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_zero one_pos hGa_p hGa_h hGa_b)
      (analyticAt_cuspFunction_zero one_pos hGb_p hGb_h hGb_b),
    UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_zero one_pos hq_p hq_h hq_b)
      (analyticAt_cuspFunction_zero one_pos (periodic_mul hHa_p hHb_p) (hHa_h.mul hHb_h)
        (hHa_b.mul hHb_b)),
    UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_zero one_pos hHa_p hHa_h hHa_b)
      (analyticAt_cuspFunction_zero one_pos hHb_p hHb_h hHb_b),
    hGa_q, hGb_q, hHa_q, hHb_q, hq_q, rrG0_props.2.2.2, rrH0_props.2.2.2]
  simp [formalU, map_add, map_mul, map_pow]

private lemma rrV0_props {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (h5 : 5 ∣ (a - b)) :
    Periodic (rrV0 a b ha hb ∘ ofComplex) 1 ∧ MDiff (rrV0 a b ha hb) ∧
    IsBoundedAtImInfty (rrV0 a b ha hb) ∧
    qExpansion 1 (rrV0 a b ha hb) = PowerSeries.map (Int.castRingHom ℂ) (formalV a b ha.ne' hb.ne') := by
  obtain ⟨hGa_p, hGa_h, hGa_b, hGa_q⟩ :=
    qExpansion_comp_scalePoint rrG0_props.1 rrG0_props.2.1 rrG0_props.2.2.1 ha
  obtain ⟨hGb_p, hGb_h, hGb_b, hGb_q⟩ :=
    qExpansion_comp_scalePoint rrG0_props.1 rrG0_props.2.1 rrG0_props.2.2.1 hb
  obtain ⟨hHa_p, hHa_h, hHa_b, hHa_q⟩ :=
    qExpansion_comp_scalePoint rrH0_props.1 rrH0_props.2.1 rrH0_props.2.2.1 ha
  obtain ⟨hHb_p, hHb_h, hHb_b, hHb_q⟩ :=
    qExpansion_comp_scalePoint rrH0_props.1 rrH0_props.2.1 rrH0_props.2.2.1 hb
  obtain ⟨hq_p, hq_h, hq_b, hq_q⟩ := qParam_pow_props ((a - b) / 5)
  have hfun : rrV0 a b ha hb =
      (fun τ : ℍ ↦ rrG0 (scalePoint ha τ)) * (fun τ : ℍ ↦ rrH0 (scalePoint hb τ)) -
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ ((a - b) / 5)) *
        ((fun τ : ℍ ↦ rrG0 (scalePoint hb τ)) * (fun τ : ℍ ↦ rrH0 (scalePoint ha τ))) :=
    funext (rrV0_eq ha hb hba h5)
  rw [hfun]
  have hp1 := periodic_mul hGa_p hHb_p
  have hh1 := hGa_h.mul hHb_h
  have hb1 := hGa_b.mul hHb_b
  have hp2 := periodic_mul hq_p (periodic_mul hGb_p hHa_p)
  have hh2 := hq_h.mul (hGb_h.mul hHa_h)
  have hb2 := hq_b.mul (hGb_b.mul hHa_b)
  refine ⟨periodic_sub hp1 hp2, hh1.sub hh2, hb1.sub hb2, ?_⟩
  rw [qExpansion_sub_of_props hp1 hh1 hb1 hp2 hh2 hb2,
    UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_zero one_pos hGa_p hGa_h hGa_b)
      (analyticAt_cuspFunction_zero one_pos hHb_p hHb_h hHb_b),
    UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_zero one_pos hq_p hq_h hq_b)
      (analyticAt_cuspFunction_zero one_pos (periodic_mul hGb_p hHa_p) (hGb_h.mul hHa_h)
        (hGb_b.mul hHa_b)),
    UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_zero one_pos hGb_p hGb_h hGb_b)
      (analyticAt_cuspFunction_zero one_pos hHa_p hHa_h hHa_b),
    hGa_q, hGb_q, hHa_q, hHb_q, hq_q, rrG0_props.2.2.2, rrH0_props.2.2.2]
  simp [formalV, map_sub, map_mul, map_pow]

/-- Analytic Euler-product body of `etaQuotient N r` (without the leading `qParam 24` factor). -/
private noncomputable def etaBody (N : ℕ) (r : ℕ → ℤ) (τ : ℍ) : ℂ :=
  ∏ δ ∈ N.divisors, eulerFunction (Function.Periodic.qParam 1 τ ^ δ) ^ (r δ)

private lemma etaBody_props {N : ℕ} [NeZero N] (r : ℕ → ℤ) :
    Periodic (etaBody N r ∘ ofComplex) 1 ∧ MDiff (etaBody N r) ∧
    IsBoundedAtImInfty (etaBody N r) ∧
    qExpansion 1 (etaBody N r) = etaFormalProd ℂ N r := by
  let eFn (δ : ℕ) : ℍ → ℂ := fun τ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ δ)
  have he_props : ∀ δ ∈ N.divisors,
      Periodic (eFn δ ∘ ofComplex) 1 ∧ MDiff (eFn δ) ∧ Tendsto (eFn δ) atImInfty (𝓝 1) ∧
        (∀ τ : ℍ, eFn δ τ ≠ 0) ∧ qExpansion 1 (eFn δ) = eulerProdPow ℂ δ := by
    intro δ hδ
    have hδpos : 0 < δ := Nat.pos_of_mem_divisors hδ
    have h1 := qExpansion_comp_scalePoint eulerFn1_props.1 eulerFn1_props.2.1
      (eulerFn1_props.2.2.1.isBigO_one ℝ) hδpos
    have hfeq : eFn δ = fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 (scalePoint hδpos τ)) := by
      ext τ
      dsimp only [eFn]
      congr 1
      simp only [Function.Periodic.qParam, coe_scalePoint, Complex.ofReal_one, div_one,
        ← Complex.exp_nat_mul]
      congr 1; ring
    refine ⟨hfeq ▸ h1.1, hfeq ▸ h1.2.1, ?_, ?_, qExpansion_eulerFunction_pow hδpos.ne'⟩
    · have hqpow : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ δ) atImInfty (𝓝 0) := by
        simpa [zero_pow hδpos.ne'] using (UpperHalfPlane.qParam_tendsto_atImInfty one_pos).pow δ
      exact tendsto_eulerFunction_zero'.comp hqpow
    · intro τ
      rw [hfeq]
      exact eulerFn1_props.2.2.2.1 (scalePoint hδpos τ)
  have hfac : ∀ (δ : ℕ) (hδ : δ ∈ N.divisors),
      let g : ℍ → ℂ := fun τ ↦ eFn δ τ ^ (r δ)
      Periodic (g ∘ ofComplex) 1 ∧ MDiff g ∧ Tendsto g atImInfty (𝓝 1) ∧
        qExpansion 1 g = ((eulerProdUnit ℂ (Nat.pos_of_mem_divisors hδ).ne' ^ r δ : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := by
    intro δ hδ
    obtain ⟨hp, hh, ht, hne, hq⟩ := he_props δ hδ
    have hδne : δ ≠ 0 := (Nat.pos_of_mem_divisors hδ).ne'
    have hpg : Periodic ((fun τ ↦ eFn δ τ ^ (r δ)) ∘ ofComplex) 1 := fun z ↦ by
      simp only [Function.comp_apply]
      exact congrArg (· ^ r δ) (hp z)
    have hhg : MDiff (fun τ ↦ eFn δ τ ^ (r δ)) := by
      cases hr : r δ with
      | ofNat n =>
        rw [show (fun τ ↦ eFn δ τ ^ Int.ofNat n) = eFn δ ^ n from funext fun τ ↦ by simp]
        exact hh.pow n
      | negSucc n =>
        rw [UpperHalfPlane.mdifferentiable_iff] at hh ⊢
        have hne' : ∀ z ∈ upperHalfPlaneSet, (eFn δ ∘ ofComplex) z ≠ 0 := fun z hz ↦ by
          simpa [Function.comp_apply, ofComplex_apply_of_im_pos hz] using hne ⟨z, hz⟩
        exact ((hh.pow (n + 1)).inv fun z hz ↦ pow_ne_zero _ (hne' z hz)).congr fun z _ ↦ by
          simp [Function.comp_apply, zpow_negSucc]
    have htg : Tendsto (fun τ ↦ eFn δ τ ^ (r δ)) atImInfty (𝓝 1) := by
      cases hr : r δ with
      | ofNat n => simpa [zpow_natCast] using ht.pow n
      | negSucc n =>
        have ht' := ht.pow (n + 1)
        rw [one_pow] at ht'
        simpa [zpow_negSucc] using ht'.inv₀ one_ne_zero
    refine ⟨hpg, hhg, htg, ?_⟩
    cases hr : r δ with
    | ofNat n =>
      rw [show (fun τ ↦ eFn δ τ ^ Int.ofNat n) = eFn δ ^ n from funext fun τ ↦ by simp]
      simpa [zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit, hq] using
        qExpansion_pow_of_props hp hh (ht.isBigO_one ℝ) n
    | negSucc n =>
      have hmul_fn : (fun τ ↦ eFn δ τ ^ (Int.negSucc n)) * (eFn δ ^ (n + 1)) = 1 := by
        ext τ
        simp only [Pi.mul_apply, Pi.pow_apply, Pi.one_apply, zpow_negSucc]
        exact inv_mul_cancel₀ (pow_ne_zero _ (hne τ))
      have han_g : AnalyticAt ℂ (cuspFunction 1 (fun τ ↦ eFn δ τ ^ (Int.negSucc n))) 0 :=
        analyticAt_cuspFunction_zero one_pos (hr ▸ hpg) (hr ▸ hhg) (hr ▸ htg.isBigO_one ℝ)
      have han_p : AnalyticAt ℂ (cuspFunction 1 (eFn δ ^ (n + 1))) 0 :=
        analyticAt_cuspFunction_zero one_pos (periodic_pow hp _) (hh.pow _)
          (isBoundedAtImInfty_pow' (ht.isBigO_one ℝ) _)
      have hq1 : qExpansion 1 (1 : ℍ → ℂ) = 1 := by
        simpa using qExpansion_pow_of_props hp hh (ht.isBigO_one ℝ) 0
      have hprod : qExpansion 1 (fun τ ↦ eFn δ τ ^ (Int.negSucc n)) * (eulerProdPow ℂ δ) ^ (n + 1) =
          1 := by
        rw [← hq, ← qExpansion_pow_of_props hp hh (ht.isBigO_one ℝ) (n + 1),
          ← UpperHalfPlane.qExpansion_mul han_g han_p, hmul_fn, hq1]
      have hu : (((eulerProdUnit ℂ hδne ^ Int.negSucc n : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)) *
          (eulerProdPow ℂ δ) ^ (n + 1) = 1 := by
        rw [zpow_negSucc, ← coe_eulerProdUnit (R := ℂ) hδne,
          ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact ((isUnit_eulerProdPow ℂ hδne).pow (n + 1)).mul_right_cancel (hprod.trans hu.symm)
  -- Assemble finite product over `N.divisors`
  have hprod_aux : ∀ (s : Finset ℕ), s ⊆ N.divisors →
      let F : ℍ → ℂ := fun τ ↦ ∏ δ ∈ s, eFn δ τ ^ (r δ)
      Periodic (F ∘ ofComplex) 1 ∧ MDiff F ∧ IsBoundedAtImInfty F ∧
        qExpansion 1 F = ∏ δ ∈ s, if h : δ = 0 then 1 else ((eulerProdUnit ℂ h ^ r δ : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun _ ↦ rfl, mdifferentiable_const, Filter.const_boundedAtFilter atImInfty (1 : ℂ), ?_⟩
      change qExpansion 1 (1 : ℍ → ℂ) = 1
      simpa using qExpansion_pow_of_props (f := fun _ ↦ (1 : ℂ)) (fun _ ↦ rfl) mdifferentiable_const
        (Filter.const_boundedAtFilter atImInfty (1 : ℂ)) 0
    | insert a s ha ih =>
      intro hsub
      have ha_mem : a ∈ N.divisors := hsub (Finset.mem_insert_self a s)
      have ha_ne : a ≠ 0 := (Nat.pos_of_mem_divisors ha_mem).ne'
      obtain ⟨hpa, hha, hta, hqa⟩ := hfac a ha_mem
      obtain ⟨hps, hhs, hbs, hqs⟩ := ih fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
      have hba : IsBoundedAtImInfty (fun τ ↦ eFn a τ ^ (r a)) := hta.isBigO_one ℝ
      have hfun : (fun τ ↦ ∏ δ ∈ insert a s, eFn δ τ ^ (r δ)) =
          (fun τ ↦ eFn a τ ^ (r a)) * (fun τ ↦ ∏ δ ∈ s, eFn δ τ ^ (r δ)) := by
        ext τ; simp [Finset.prod_insert ha]
      rw [hfun]
      refine ⟨periodic_mul hpa hps, hha.mul hhs, hba.mul hbs, ?_⟩
      rw [UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_zero one_pos hpa hha hba)
        (analyticAt_cuspFunction_zero one_pos hps hhs hbs), hqa, hqs,
        Finset.prod_insert ha, dite_eq_right ha_ne]
  exact hprod_aux N.divisors Finset.Subset.rfl

private lemma etaQuotient_eq_qParam60_mul_etaBody {N : ℕ} [NeZero N] (m : ℕ → ℤ) (τ : ℍ) :
    etaQuotient N (fun δ ↦ 2 * m δ) τ =
      Function.Periodic.qParam 60 (τ : ℂ) ^ (5 * ∑ δ ∈ N.divisors, (δ : ℤ) * m δ) *
        etaBody N (fun δ ↦ 2 * m δ) τ := by
  rw [etaQuotient, etaBody]
  have hsplit : ∀ δ ∈ N.divisors,
      ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (2 * m δ) =
        Function.Periodic.qParam 60 (τ : ℂ) ^ (5 * ((δ : ℤ) * m δ)) *
          eulerFunction (Function.Periodic.qParam 1 τ ^ δ) ^ (2 * m δ) := by
    intro δ hδ
    have hδpos : 0 < δ := Nat.pos_of_mem_divisors hδ
    have hqδ : Function.Periodic.qParam 1 ((δ : ℂ) * (τ : ℂ)) =
        Function.Periodic.qParam 1 (τ : ℂ) ^ δ := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      congr 1; ring
    have heta : ModularForm.eta ((δ : ℂ) * (τ : ℂ)) =
        Function.Periodic.qParam 24 ((δ : ℂ) * (τ : ℂ)) *
          eulerFunction (Function.Periodic.qParam 1 τ ^ δ) := by
      have h0 := eta_eq_qParam24_mul_euler (scalePoint hδpos τ)
      rw [coe_scalePoint, hqδ] at h0
      exact h0
    rw [heta, mul_zpow]
    congr 1
    simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
  congr 1
  have hne : Function.Periodic.qParam 60 (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  rw [Finset.mul_sum]
  induction N.divisors using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hne, ih]

theorem qExpansion_rrU_eta {N a b : ℕ} [NeZero N] (ha : 0 < a) (hb : 0 < b)
    (h5 : 5 ∣ (a + b)) (p : ℕ) (m : ℕ → ℤ) {v : ℕ}
    (hv : 5 * (∑ δ ∈ N.divisors, (δ : ℤ) * m δ) - (p : ℤ) * ((a + b : ℕ) : ℤ) = 60 * (v : ℤ)) :
    let F : ℍ → ℂ := (fun τ ↦ rrU a b ha hb τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)
    Periodic (F ∘ ofComplex) 1 ∧ MDiff F ∧ IsBoundedAtImInfty F ∧
    qExpansion 1 F = PowerSeries.map (Int.castRingHom ℂ)
      ((X : ℤ⟦X⟧) ^ v * formalU a b ha.ne' hb.ne' ^ p * etaFormalProd ℤ N (fun δ ↦ 2 * m δ)) := by
  have hF_eq : (fun τ : ℍ ↦ rrU a b ha hb τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ) =
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) * ((rrU0 a b ha hb ^ p) * etaBody N (fun δ ↦ 2 * m δ)) := by
    ext τ
    simp only [Pi.mul_apply, Pi.pow_apply, etaQuotient_eq_qParam60_mul_etaBody, rrU0, mul_pow]
    have hq_eq : Function.Periodic.qParam 60 (τ : ℂ) ^ (5 * ∑ δ ∈ N.divisors, (δ : ℤ) * m δ) =
        Function.Periodic.qParam 1 (τ : ℂ) ^ v *
          (Function.Periodic.qParam 60 (τ : ℂ) ^ (a + b)) ^ p := by
      simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, Complex.ofReal_one, div_one,
        ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1
      have hvC : 5 * ((∑ δ ∈ N.divisors, (δ : ℤ) * m δ : ℤ) : ℂ) -
          (p : ℂ) * ((a : ℂ) + (b : ℂ)) = 60 * (v : ℂ) := by exact_mod_cast hv
      push_cast at hvC ⊢
      linear_combination (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 60) * hvC
    rw [hq_eq]; ring
  rw [hF_eq]
  obtain ⟨hU_p, hU_h, hU_b, hU_q⟩ := rrU0_props ha hb h5
  obtain ⟨hE_p, hE_h, hE_b, hE_q⟩ := etaBody_props (N := N) (fun δ ↦ 2 * m δ)
  obtain ⟨hQ_p, hQ_h, hQ_b, hQ_q⟩ := qParam_pow_props v
  have hp1 := periodic_mul (periodic_pow hU_p p) hE_p
  have hh1 := (hU_h.pow p).mul hE_h
  have hb1 := (isBoundedAtImInfty_pow' hU_b p).mul hE_b
  refine ⟨periodic_mul hQ_p hp1, hQ_h.mul hh1, hQ_b.mul hb1, ?_⟩
  rw [UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_zero one_pos hQ_p hQ_h hQ_b)
      (analyticAt_cuspFunction_zero one_pos hp1 hh1 hb1),
    UpperHalfPlane.qExpansion_mul
      (analyticAt_cuspFunction_zero one_pos (periodic_pow hU_p p) (hU_h.pow p)
        (isBoundedAtImInfty_pow' hU_b p))
      (analyticAt_cuspFunction_zero one_pos hE_p hE_h hE_b),
    qExpansion_pow_of_props hU_p hU_h hU_b p, hQ_q, hU_q, hE_q]
  simp [map_mul, map_pow, map_etaFormalProd, mul_assoc]

theorem qExpansion_rrV_eta {N a b : ℕ} [NeZero N] (ha : 0 < a) (hb : 0 < b)
    (hba : b ≤ a) (h5 : 5 ∣ (a - b)) (p : ℕ) (m : ℕ → ℤ) {v : ℕ}
    (hv : 5 * (∑ δ ∈ N.divisors, (δ : ℤ) * m δ) + (p : ℤ) * (11 * (b : ℤ) - (a : ℤ)) = 60 * (v : ℤ)) :
    let F : ℍ → ℂ := (fun τ ↦ rrV a b ha hb τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)
    Periodic (F ∘ ofComplex) 1 ∧ MDiff F ∧ IsBoundedAtImInfty F ∧
    qExpansion 1 F = PowerSeries.map (Int.castRingHom ℂ)
      ((X : ℤ⟦X⟧) ^ v * formalV a b ha.ne' hb.ne' ^ p * etaFormalProd ℤ N (fun δ ↦ 2 * m δ)) := by
  have hF_eq : (fun τ : ℍ ↦ rrV a b ha hb τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ) =
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) * ((rrV0 a b ha hb ^ p) * etaBody N (fun δ ↦ 2 * m δ)) := by
    ext τ
    simp only [Pi.mul_apply, Pi.pow_apply, etaQuotient_eq_qParam60_mul_etaBody, rrV0, mul_pow]
    have hq_eq : Function.Periodic.qParam 60 (τ : ℂ) ^ (5 * ∑ δ ∈ N.divisors, (δ : ℤ) * m δ) =
        Function.Periodic.qParam 1 (τ : ℂ) ^ v *
          (Function.Periodic.qParam 60 (τ : ℂ) ^ ((a : ℤ) - 11 * (b : ℤ))) ^ p := by
      simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, Complex.ofReal_one, div_one,
        ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1
      have hvC : 5 * ((∑ δ ∈ N.divisors, (δ : ℤ) * m δ : ℤ) : ℂ) +
          (p : ℂ) * (11 * (b : ℂ) - (a : ℂ)) = 60 * (v : ℂ) := by exact_mod_cast hv
      push_cast at hvC ⊢
      linear_combination (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 60) * hvC
    rw [hq_eq]; ring
  rw [hF_eq]
  obtain ⟨hV_p, hV_h, hV_b, hV_q⟩ := rrV0_props ha hb hba h5
  obtain ⟨hE_p, hE_h, hE_b, hE_q⟩ := etaBody_props (N := N) (fun δ ↦ 2 * m δ)
  obtain ⟨hQ_p, hQ_h, hQ_b, hQ_q⟩ := qParam_pow_props v
  have hp1 := periodic_mul (periodic_pow hV_p p) hE_p
  have hh1 := (hV_h.pow p).mul hE_h
  have hb1 := (isBoundedAtImInfty_pow' hV_b p).mul hE_b
  refine ⟨periodic_mul hQ_p hp1, hQ_h.mul hh1, hQ_b.mul hb1, ?_⟩
  rw [UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_zero one_pos hQ_p hQ_h hQ_b)
      (analyticAt_cuspFunction_zero one_pos hp1 hh1 hb1),
    UpperHalfPlane.qExpansion_mul
      (analyticAt_cuspFunction_zero one_pos (periodic_pow hV_p p) (hV_h.pow p)
        (isBoundedAtImInfty_pow' hV_b p))
      (analyticAt_cuspFunction_zero one_pos hE_p hE_h hE_b),
    qExpansion_pow_of_props hV_p hV_h hV_b p, hQ_q, hV_q, hE_q]
  simp [map_mul, map_pow, map_etaFormalProd, mul_assoc]

end QExpansionBridge

end LostNotebook.FortyIdentities.SturmP236
