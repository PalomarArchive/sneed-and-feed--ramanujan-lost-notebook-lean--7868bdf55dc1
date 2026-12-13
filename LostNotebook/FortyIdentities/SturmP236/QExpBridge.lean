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

private lemma qQuad_injective {Q : ℤ → ℕ} {c : ℤ} (hc : c = 1 ∨ c = 3)
    (hQ : ∀ m : ℤ, 2 * (Q m : ℤ) = m * (5 * m + c)) : Function.Injective Q := fun m n h ↦ by
  have hm := hQ m; have hn := hQ n
  have h1 : (m - n) * (5 * (m + n) + c) = 0 := by linarith [show m * (5 * m + c) = n * (5 * n + c) by omega]
  rcases mul_eq_zero.mp h1 with _ | _ <;> rcases hc with rfl | rfl <;> omega

private lemma natAbs_le_qQuad {Q : ℤ → ℕ} {c : ℤ} (hc : 1 ≤ c ∧ c ≤ 3)
    (hQ : ∀ m : ℤ, 2 * (Q m : ℤ) = m * (5 * m + c)) (m : ℤ) : m.natAbs ≤ Q m := by
  have hm := hQ m; zify
  rcases le_or_gt 0 m with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]; nlinarith

private lemma sAlt_cast_eq (n : ℤ) : ((sAlt n : ℤ) : ℂ) = (-1 : ℂ) ^ n := by
  rw [sAlt, Int.negOnePow_def]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, _root_.zpow_mul, _root_.zpow_mul,
      show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num]; simp
  · rw [_root_.zpow_add, zpow_add₀ (by norm_num), _root_.zpow_mul, _root_.zpow_mul,
      show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num]; simp

private lemma periodic_ofComplex_of_pos {f : ℍ → ℂ}
    (h : ∀ (z : ℂ) (hz : 0 < z.im), f ⟨z + 1, by simpa using hz⟩ = f ⟨z, hz⟩) :
    Periodic (f ∘ ofComplex) 1 := fun z ↦ by
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
    exact h z hz
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]

private lemma qParam1_add_one (z : ℂ) :
    Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
  simp [Function.Periodic.qParam, mul_add, Complex.exp_add]

private lemma summable_pow_natAbs_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ ↦ ‖q‖ ^ n.natAbs) := by
  have hn := (hasSum_geometric_of_lt_one (norm_nonneg _) hq).summable
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hn, by simpa [Int.natAbs_neg] using hn⟩

private lemma qExpansion_of_hasSum {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) {P : ℂ⟦X⟧}
    (hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ P.coeff m • Function.Periodic.qParam 1 τ ^ m) (f τ)) :
    qExpansion 1 f = P := by
  have han := analyticAt_cuspFunction_zero one_pos hper hhol hbdd
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 f)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 f).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) (h2.eq_formalMultilinearSeries h1)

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
  have hper : Periodic (f ∘ ofComplex) 1 :=
    periodic_ofComplex_of_pos fun z hz ↦ by simp only [hf, qParam1_add_one]
  have hbdd : IsBoundedAtImInfty f := by
    refine Asymptotics.IsBigO.of_bound 3 ?_
    filter_upwards [Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with τ hτ
    rw [Pi.one_apply, norm_one, mul_one, hf τ]
    have hq_norm : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ ≤ 1 / 2 := by
      rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp,
        show 2 * ↑Real.pi * Complex.I * (τ : ℂ) = ↑(2 * Real.pi) * (Complex.I * (τ : ℂ)) by push_cast; ring,
        Complex.re_ofReal_mul, show (Complex.I * (τ : ℂ)).re = -τ.im by simp, mul_neg,
        Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      nlinarith [Real.add_one_le_exp (2 * Real.pi * τ.im), Real.two_le_pi]
    have hsum_half : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rwa [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h
    have hsum_int : Summable (fun m : ℤ ↦ (1 / 2 : ℝ) ^ m.natAbs) :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨by simpa using hsum_half.summable, by simpa [Int.natAbs_neg] using hsum_half.summable⟩
    have htsum_half : (∑' m : ℤ, (1 / 2 : ℝ) ^ m.natAbs) = 3 := by
      have habs : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n ↦ by omega
      have h1 := tsum_of_nat_of_neg_add_one (f := fun m : ℤ ↦ (1 / 2 : ℝ) ^ m.natAbs)
        (by simpa using hsum_half.summable)
        (((summable_nat_add_iff 1).mpr hsum_half.summable).congr fun n ↦ by rw [habs])
      have h2 : (∑' m : ℕ, (1 / 2 : ℝ) ^ (-((m : ℤ) + 1)).natAbs) = 1 := by
        simp_rw [habs, pow_succ']; rw [tsum_mul_left, hsum_half.tsum_eq]; norm_num
      rw [h1, h2, show (∑' m : ℕ, (1 / 2 : ℝ) ^ (m : ℤ).natAbs) = 2 by simpa using hsum_half.tsum_eq]
      norm_num
    have hle : ∀ m : ℤ, ‖((sAlt m : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ Q m‖ ≤ (1 / 2 : ℝ) ^ m.natAbs :=
      fun m ↦ (hterm_le _ (by linarith) m).trans (pow_le_pow_left₀ (norm_nonneg _) hq_norm _)
    have hsum_f := hsum_int.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    exact (norm_tsum_le_tsum_norm hsum_f).trans ((Summable.tsum_le_tsum hle hsum_f hsum_int).trans htsum_half.le)
  refine ⟨hper, hbdd, qExpansion_of_hasSum hper hhol hbdd fun τ ↦ ?_⟩
  have hq_lt1 : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 := by
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  have hsum_m : Summable (fun m : ℤ ↦ ((sAlt m : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ Q m) :=
    Summable.of_norm ((summable_pow_natAbs_of_norm_lt_one hq_lt1).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (hterm_le _ hq_lt1))
  rw [hf τ]
  refine (Function.Injective.hasSum_iff hQ_inj ?_).mp ?_
  · intro d hd
    rw [PowerSeries.coeff_map, coeff_theta1D_eq_finsum hQ_bound,
      finsum_eq_zero_of_forall_eq_zero fun m ↦ ite_eq_right fun h ↦ hd ⟨m, h⟩, map_zero, zero_smul]
  · convert hsum_m.hasSum using 1
    ext m
    simp only [Function.comp_apply, PowerSeries.coeff_map, coeff_theta1D_eq_finsum hQ_bound, smul_eq_mul]
    rw [finsum_eq_single _ m (fun n hn ↦ ite_eq_right fun h ↦ hn (hQ_inj h))]; simp

/-- Normalized Rogers–Ramanujan analytic function `rrG0 τ = q^{1/60} rrG τ = G(q)`. -/
noncomputable def rrG0 (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 60 (τ : ℂ) * rrG τ

/-- Normalized Rogers–Ramanujan analytic function `rrH0 τ = q^{-11/60} rrH τ = H(q)`. -/
noncomputable def rrH0 (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 60 (τ : ℂ) ^ (-11 : ℤ) * rrH τ

private lemma tendsto_eulerFunction_zero' : Tendsto eulerFunction (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := by
  have h1 : Tendsto (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    simpa [tprod_one] using (ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.continuousAt
      (Metric.ball_mem_nhds 0 one_pos)).tendsto
  refine h1.congr' ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 by simp)] with q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  exact (eulerFunction_eq_tprod hq).symm

private lemma eta_eq_qParam24_mul_euler (τ : ℍ) :
    ModularForm.eta (τ : ℂ) =
      Function.Periodic.qParam 24 (τ : ℂ) * eulerFunction (Function.Periodic.qParam 1 τ) := by
  rw [ModularForm.eta, eulerFunction_eq_tprod (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ)]

private lemma eulerFn1_props :
    let e1 : ℍ → ℂ := fun τ ↦ eulerFunction (Function.Periodic.qParam 1 τ)
    Periodic (e1 ∘ ofComplex) 1 ∧ MDiff e1 ∧ Tendsto e1 atImInfty (𝓝 1) ∧
      (∀ τ : ℍ, e1 τ ≠ 0) ∧ qExpansion 1 e1 = eulerProd ℂ := by
  let e1 : ℍ → ℂ := fun τ ↦ eulerFunction (Function.Periodic.qParam 1 τ)
  refine ⟨periodic_ofComplex_of_pos fun z _ ↦ by simp only [qParam1_add_one],
    ?_, tendsto_eulerFunction_zero'.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos),
    fun τ ↦ right_ne_zero_of_mul (eta_eq_qParam24_mul_euler τ ▸ ModularForm.eta_ne_zero τ.im_pos), ?_⟩
  · rw [UpperHalfPlane.mdifferentiable_iff]
    refine (ModularForm.differentiableOn_tprod_one_sub_pow.comp
      (show DifferentiableOn ℂ (Function.Periodic.qParam 1) upperHalfPlaneSet by fun_prop)
      fun z hz ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩).congr
      fun z hz ↦ by
        simp [Function.comp_apply, ofComplex_apply_of_im_pos hz,
          eulerFunction_eq_tprod (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩)]
  · rw [show (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ)) =
        fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ 1) by ext; simp,
      qExpansion_eulerFunction_pow one_ne_zero, eulerProdPow_one]

private lemma jacobiTheta_rr_eq_tsum (c : ℤ) (Q : ℤ → ℕ)
    (hQ : ∀ n : ℤ, 2 * (Q n : ℤ) = n * (5 * n + c)) (τ : ℍ) :
    jacobiTheta₂ ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) =
      ∑' n : ℤ, ((sAlt n : ℤ) : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ Q n := by
  rw [jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, sAlt_cast_eq, Function.Periodic.qParam, Complex.ofReal_one, div_one,
    ← Complex.exp_nat_mul,
    show (-1 : ℂ) ^ n = Complex.exp ((n : ℂ) * ↑Real.pi * Complex.I) by
      rw [show (n : ℂ) * ↑Real.pi * Complex.I = (n : ℂ) * (↑Real.pi * Complex.I) by ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I],
    ← Complex.exp_add]
  congr 1
  have hQC : (2 : ℂ) * (Q n : ℂ) = (n : ℂ) * (5 * (n : ℂ) + (c : ℂ)) := by exact_mod_cast hQ n
  linear_combination -↑Real.pi * Complex.I * (τ : ℂ) * hQC

private lemma rr0_mul_euler (c a : ℤ) (hca : (a : ℂ) / 30 + (c : ℂ) ^ 2 / 20 - 1 / 12 = 0) (τ : ℍ) :
    (Function.Periodic.qParam 60 (τ : ℂ) ^ a * (rrTheta c τ / ModularForm.eta (τ : ℂ))) *
      eulerFunction (Function.Periodic.qParam 1 τ) =
      jacobiTheta₂ ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) := by
  have hene := eulerFn1_props.2.2.2.1 τ
  have hq24 : Function.Periodic.qParam 24 (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hpre : Function.Periodic.qParam 60 (τ : ℂ) ^ a *
      Complex.exp ((c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) /
      Function.Periodic.qParam 24 (τ : ℂ) = 1 := by
    simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, ← Complex.exp_int_mul,
      ← Complex.exp_add, ← Complex.exp_sub]
    rw [show (a : ℂ) * (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 60) +
        (c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20 -
        2 * ↑Real.pi * Complex.I * (τ : ℂ) / 24 = 0 by
      linear_combination (↑Real.pi * Complex.I * (τ : ℂ)) * hca, Complex.exp_zero]
  rw [rrTheta, eta_eq_qParam24_mul_euler τ]
  calc _ = (Function.Periodic.qParam 60 (τ : ℂ) ^ a *
            Complex.exp ((c : ℂ) ^ 2 * ↑Real.pi * Complex.I * (τ : ℂ) / 20) /
            Function.Periodic.qParam 24 (τ : ℂ)) *
          jacobiTheta₂ ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ)) := by field_simp [hq24, hene]
    _ = _ := by rw [hpre, one_mul]

private lemma mdiff_jacobiTheta_rr (c : ℤ) :
    MDiff (fun τ : ℍ ↦ jacobiTheta₂ ((c : ℂ) * (τ : ℂ) / 2 + 1 / 2) (5 * (τ : ℂ))) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (DifferentiableOn.congr (f := fun z : ℂ ↦ jacobiTheta₂ ((c : ℂ) * z / 2 + 1 / 2) (5 * z))
    (fun z hz ↦ ?_) fun z hz ↦ by simp [Function.comp_apply, ofComplex_apply_of_im_pos hz])
  have hz' : 0 < z.im := hz
  have h5z : 0 < (5 * z).im := by simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; linarith
  have hpair : DifferentiableAt ℂ (fun w : ℂ ↦ ((c : ℂ) * w / 2 + 1 / 2, 5 * w)) z := by fun_prop
  exact ((hasFDerivAt_jacobiTheta₂ _ h5z).differentiableAt.comp z hpair).differentiableWithinAt

private lemma rrG0_or_H0_props {f th : ℍ → ℂ} {P : ℤ⟦X⟧}
    (hmul : ∀ τ : ℍ, f τ * eulerFunction (Function.Periodic.qParam 1 τ) = th τ)
    (hper_th : Periodic (th ∘ ofComplex) 1) (hhol_th : MDiff th) (hbdd_th : IsBoundedAtImInfty th)
    (hq_th : qExpansion 1 th = PowerSeries.map (Int.castRingHom ℂ) (P * eulerProd ℤ)) :
    Periodic (f ∘ ofComplex) 1 ∧ MDiff f ∧ IsBoundedAtImInfty f ∧
      qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) P := by
  obtain ⟨hper_e, hhol_e, htend_e, hne_e, hq_e⟩ := eulerFn1_props
  have hf_div : ∀ τ : ℍ, f τ = th τ / eulerFunction (Function.Periodic.qParam 1 τ) := fun τ ↦ by
    rw [← hmul τ, mul_div_cancel_right₀ _ (hne_e τ)]
  have hper_f : Periodic (f ∘ ofComplex) 1 := periodic_ofComplex_of_pos fun z hz ↦ by
    have h1 := hper_th z; have h2 := hper_e z
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz,
      ofComplex_apply_of_im_pos (by simpa using hz : 0 < (z + 1).im)] at h1 h2
    rw [hf_div, hf_div, h1, h2]
  have hhol_f : MDiff f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine ((UpperHalfPlane.mdifferentiable_iff.mp hhol_th).div
      (UpperHalfPlane.mdifferentiable_iff.mp hhol_e) fun z hz ↦ by
        simpa [Function.comp_apply, ofComplex_apply_of_im_pos hz] using hne_e ⟨z, hz⟩).congr
      fun z hz ↦ by simp [Function.comp_apply, ofComplex_apply_of_im_pos hz, hf_div]
  have hbdd_f : IsBoundedAtImInfty f :=
    (hbdd_th.mul ((htend_e.inv₀ one_ne_zero).isBigO_one ℝ)).congr'
      (.of_forall fun τ ↦ by simp [hf_div, div_eq_mul_inv]) (.of_forall fun _ ↦ by simp)
  have hmul_q : qExpansion 1 f * eulerProd ℂ = PowerSeries.map (Int.castRingHom ℂ) P * eulerProd ℂ := by
    conv_lhs =>
      rw [← hq_e, ← UpperHalfPlane.qExpansion_mul
          (analyticAt_cuspFunction_zero one_pos hper_f hhol_f hbdd_f)
          (analyticAt_cuspFunction_zero one_pos hper_e hhol_e (htend_e.isBigO_one ℝ)),
        show f * (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ)) = th from funext hmul,
        hq_th, map_mul, map_eulerProd]
  exact ⟨hper_f, hhol_f, hbdd_f, (isUnit_eulerProd ℂ).mul_right_cancel hmul_q⟩

theorem rrG0_props :
    Periodic (rrG0 ∘ ofComplex) 1 ∧ MDiff rrG0 ∧ IsBoundedAtImInfty rrG0 ∧
      qExpansion 1 rrG0 = PowerSeries.map (Int.castRingHom ℂ) (rogersG ℤ) := by
  have hth := qExpansion_theta_of_injective (qQuad_injective (Or.inl rfl) two_mul_qA)
    (natAbs_le_qQuad (by decide) two_mul_qA) (mdiff_jacobiTheta_rr 1) (jacobiTheta_rr_eq_tsum 1 qA two_mul_qA)
  exact rrG0_or_H0_props (fun τ ↦ by simpa [rrG0, rrG] using rr0_mul_euler 1 1 (by norm_num) τ)
    hth.1 (mdiff_jacobiTheta_rr 1) hth.2.1 (by rw [hth.2.2, rogersG_mul_eulerProd_eq_theta1D])

theorem rrH0_props :
    Periodic (rrH0 ∘ ofComplex) 1 ∧ MDiff rrH0 ∧ IsBoundedAtImInfty rrH0 ∧
      qExpansion 1 rrH0 = PowerSeries.map (Int.castRingHom ℂ) (rogersH ℤ) := by
  have hth := qExpansion_theta_of_injective (qQuad_injective (Or.inr rfl) two_mul_qB)
    (natAbs_le_qQuad (by decide) two_mul_qB) (mdiff_jacobiTheta_rr 3) (jacobiTheta_rr_eq_tsum 3 qB two_mul_qB)
  exact rrG0_or_H0_props (fun τ ↦ by simpa [rrH0, rrH] using rr0_mul_euler 3 (-11) (by norm_num) τ)
    hth.1 (mdiff_jacobiTheta_rr 3) hth.2.1 (by rw [hth.2.2, rogersH_mul_eulerProd_eq_theta1D])

private lemma periodic_comp_scalePoint {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    {d : ℕ} (hd : 0 < d) : Periodic ((fun τ : ℍ ↦ f (scalePoint hd τ)) ∘ ofComplex) 1 := by
  have hnat : ∀ (n : ℕ) (z : ℂ), (f ∘ ofComplex) (z + (n : ℂ)) = (f ∘ ofComplex) z := fun n ↦ by
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [Nat.cast_succ, ← add_assoc, hper, ih]
  refine periodic_ofComplex_of_pos fun z hz ↦ ?_
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdz : 0 < ((d : ℂ) * z).im := by simp [hdp, hz]
  have hdz1 : 0 < ((d : ℂ) * (z + 1)).im := by simp [hdp, hz]
  have h1 : f (scalePoint hd ⟨z + 1, by simpa using hz⟩) = (f ∘ ofComplex) ((d : ℂ) * z + (d : ℂ)) := by
    simp only [Function.comp_apply, show (d : ℂ) * z + (d : ℂ) = (d : ℂ) * (z + 1) by ring,
      ofComplex_apply_of_im_pos hdz1]; rfl
  have h2 : f (scalePoint hd ⟨z, hz⟩) = (f ∘ ofComplex) ((d : ℂ) * z) := by
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hdz]; rfl
  rw [h1, h2, hnat d]

private lemma isBoundedAtImInfty_comp_scalePoint {f : ℍ → ℂ} (hbdd : IsBoundedAtImInfty f)
    {d : ℕ} (hd : 0 < d) : IsBoundedAtImInfty (fun τ : ℍ ↦ f (scalePoint hd τ)) :=
  hbdd.comp_tendsto <| by
    rw [atImInfty, Filter.tendsto_comap_iff]
    exact ((Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hd) tendsto_id).comp
      (Filter.tendsto_comap (f := UpperHalfPlane.im))).congr fun τ ↦ by
        change (d : ℝ) * τ.im = ((d : ℂ) * (τ : ℂ)).im; simp

theorem qExpansion_comp_scalePoint {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) {d : ℕ} (hd : 0 < d) :
    Periodic ((fun τ ↦ f (scalePoint hd τ)) ∘ ofComplex) 1 ∧
    MDiff (fun τ ↦ f (scalePoint hd τ)) ∧
    IsBoundedAtImInfty (fun τ ↦ f (scalePoint hd τ)) ∧
    qExpansion 1 (fun τ ↦ f (scalePoint hd τ)) = (qExpansion 1 f).expand d hd.ne' := by
  have hper' := periodic_comp_scalePoint hper hd
  have hhol' := mdiff_comp_scalePoint hhol hd
  have hbdd' := isBoundedAtImInfty_comp_scalePoint hbdd hd
  refine ⟨hper', hhol', hbdd', qExpansion_of_hasSum hper' hhol' hbdd' fun τ ↦ ?_⟩
  have hqd : Function.Periodic.qParam 1 (scalePoint hd τ) = Function.Periodic.qParam 1 τ ^ d := by
    simp only [Function.Periodic.qParam, coe_scalePoint, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1; ring
  have h0' : HasSum (fun n : ℕ ↦ (qExpansion 1 f).coeff n • Function.Periodic.qParam 1 τ ^ (d * n))
      (f (scalePoint hd τ)) := by
    convert UpperHalfPlane.hasSum_qExpansion one_pos hper hhol hbdd (scalePoint hd τ) using 1
    ext n; rw [hqd, ← pow_mul]
  refine (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ d * n)
    (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h) ?_).mp ?_
  · intro m hm
    rw [PowerSeries.coeff_expand_of_not_dvd d hd.ne' _ (fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩), zero_smul]
  · convert h0' using 1; ext n; rw [Function.comp_apply, PowerSeries.coeff_expand_mul]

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
      qExpansion 1 f = (X : ℂ⟦X⟧) ^ v :=
  ⟨periodic_ofComplex_of_pos fun z _ ↦ by simp only [qParam1_add_one],
    by rw [UpperHalfPlane.mdifferentiable_iff]
       exact (show DifferentiableOn ℂ (fun z : ℂ ↦ Function.Periodic.qParam 1 z ^ v) upperHalfPlaneSet
         by fun_prop).congr fun z hz ↦ by simp [Function.comp_apply, ofComplex_apply_of_im_pos hz],
    ((UpperHalfPlane.qParam_tendsto_atImInfty one_pos).pow v).isBigO_one ℝ, qExpansion_qParam_pow v⟩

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

private lemma qExp_mul_props {f g : ℍ → ℂ} {P Q : ℂ⟦X⟧}
    (hf : Periodic (f ∘ ofComplex) 1 ∧ MDiff f ∧ IsBoundedAtImInfty f ∧ qExpansion 1 f = P)
    (hg : Periodic (g ∘ ofComplex) 1 ∧ MDiff g ∧ IsBoundedAtImInfty g ∧ qExpansion 1 g = Q) :
    Periodic ((f * g) ∘ ofComplex) 1 ∧ MDiff (f * g) ∧ IsBoundedAtImInfty (f * g) ∧
      qExpansion 1 (f * g) = P * Q :=
  ⟨periodic_mul hf.1 hg.1, hf.2.1.mul hg.2.1, hf.2.2.1.mul hg.2.2.1, by
    rw [UpperHalfPlane.qExpansion_mul
      (analyticAt_cuspFunction_zero one_pos hf.1 hf.2.1 hf.2.2.1)
      (analyticAt_cuspFunction_zero one_pos hg.1 hg.2.1 hg.2.2.1), hf.2.2.2, hg.2.2.2]⟩

private lemma rrU0_props {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h5 : 5 ∣ (a + b)) :
    Periodic (rrU0 a b ha hb ∘ ofComplex) 1 ∧ MDiff (rrU0 a b ha hb) ∧
    IsBoundedAtImInfty (rrU0 a b ha hb) ∧
    qExpansion 1 (rrU0 a b ha hb) = PowerSeries.map (Int.castRingHom ℂ) (formalU a b ha.ne' hb.ne') := by
  have h1 := qExp_mul_props
    (qExpansion_comp_scalePoint rrG0_props.1 rrG0_props.2.1 rrG0_props.2.2.1 ha)
    (qExpansion_comp_scalePoint rrG0_props.1 rrG0_props.2.1 rrG0_props.2.2.1 hb)
  have h2 := qExp_mul_props (qParam_pow_props ((a + b) / 5))
    (qExp_mul_props
      (qExpansion_comp_scalePoint rrH0_props.1 rrH0_props.2.1 rrH0_props.2.2.1 ha)
      (qExpansion_comp_scalePoint rrH0_props.1 rrH0_props.2.1 rrH0_props.2.2.1 hb))
  rw [show rrU0 a b ha hb = (fun τ : ℍ ↦ rrG0 (scalePoint ha τ)) * (fun τ : ℍ ↦ rrG0 (scalePoint hb τ)) +
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ ((a + b) / 5)) *
        ((fun τ : ℍ ↦ rrH0 (scalePoint ha τ)) * (fun τ : ℍ ↦ rrH0 (scalePoint hb τ))) from
      funext (rrU0_eq ha hb h5)]
  refine ⟨periodic_add h1.1 h2.1, h1.2.1.add h2.2.1, h1.2.2.1.add h2.2.2.1, ?_⟩
  rw [qExpansion_add_of_props h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1, h1.2.2.2, h2.2.2.2,
    rrG0_props.2.2.2, rrH0_props.2.2.2]
  simp [formalU, map_add, map_mul, map_pow]

private lemma rrV0_props {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (h5 : 5 ∣ (a - b)) :
    Periodic (rrV0 a b ha hb ∘ ofComplex) 1 ∧ MDiff (rrV0 a b ha hb) ∧
    IsBoundedAtImInfty (rrV0 a b ha hb) ∧
    qExpansion 1 (rrV0 a b ha hb) = PowerSeries.map (Int.castRingHom ℂ) (formalV a b ha.ne' hb.ne') := by
  have h1 := qExp_mul_props
    (qExpansion_comp_scalePoint rrG0_props.1 rrG0_props.2.1 rrG0_props.2.2.1 ha)
    (qExpansion_comp_scalePoint rrH0_props.1 rrH0_props.2.1 rrH0_props.2.2.1 hb)
  have h2 := qExp_mul_props (qParam_pow_props ((a - b) / 5))
    (qExp_mul_props
      (qExpansion_comp_scalePoint rrG0_props.1 rrG0_props.2.1 rrG0_props.2.2.1 hb)
      (qExpansion_comp_scalePoint rrH0_props.1 rrH0_props.2.1 rrH0_props.2.2.1 ha))
  rw [show rrV0 a b ha hb = (fun τ : ℍ ↦ rrG0 (scalePoint ha τ)) * (fun τ : ℍ ↦ rrH0 (scalePoint hb τ)) -
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ ((a - b) / 5)) *
        ((fun τ : ℍ ↦ rrG0 (scalePoint hb τ)) * (fun τ : ℍ ↦ rrH0 (scalePoint ha τ))) from
      funext (rrV0_eq ha hb hba h5)]
  refine ⟨periodic_sub h1.1 h2.1, h1.2.1.sub h2.2.1, h1.2.2.1.sub h2.2.2.1, ?_⟩
  rw [qExpansion_sub_of_props h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1, h1.2.2.2, h2.2.2.2,
    rrG0_props.2.2.2, rrH0_props.2.2.2]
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

private lemma qExpansion_rr_eta_aux {N : ℕ} [NeZero N] {f f0 : ℍ → ℂ} {P : ℤ⟦X⟧}
    (p : ℕ) (m : ℕ → ℤ) {v : ℕ}
    (hF_eq : (fun τ : ℍ ↦ f τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ) =
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) * ((f0 ^ p) * etaBody N (fun δ ↦ 2 * m δ)))
    (hf0 : Periodic (f0 ∘ ofComplex) 1 ∧ MDiff f0 ∧ IsBoundedAtImInfty f0 ∧
      qExpansion 1 f0 = PowerSeries.map (Int.castRingHom ℂ) P) :
    let F : ℍ → ℂ := (fun τ ↦ f τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)
    Periodic (F ∘ ofComplex) 1 ∧ MDiff F ∧ IsBoundedAtImInfty F ∧
    qExpansion 1 F = PowerSeries.map (Int.castRingHom ℂ)
      ((X : ℤ⟦X⟧) ^ v * P ^ p * etaFormalProd ℤ N (fun δ ↦ 2 * m δ)) := by
  dsimp only; rw [hF_eq]
  obtain ⟨hU_p, hU_h, hU_b, hU_q⟩ := hf0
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

theorem qExpansion_rrU_eta {N a b : ℕ} [NeZero N] (ha : 0 < a) (hb : 0 < b)
    (h5 : 5 ∣ (a + b)) (p : ℕ) (m : ℕ → ℤ) {v : ℕ}
    (hv : 5 * (∑ δ ∈ N.divisors, (δ : ℤ) * m δ) - (p : ℤ) * ((a + b : ℕ) : ℤ) = 60 * (v : ℤ)) :
    let F : ℍ → ℂ := (fun τ ↦ rrU a b ha hb τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)
    Periodic (F ∘ ofComplex) 1 ∧ MDiff F ∧ IsBoundedAtImInfty F ∧
    qExpansion 1 F = PowerSeries.map (Int.castRingHom ℂ)
      ((X : ℤ⟦X⟧) ^ v * formalU a b ha.ne' hb.ne' ^ p * etaFormalProd ℤ N (fun δ ↦ 2 * m δ)) :=
  qExpansion_rr_eta_aux p m (by
    ext τ
    simp only [Pi.mul_apply, Pi.pow_apply, etaQuotient_eq_qParam60_mul_etaBody, rrU0, mul_pow]
    have hq_eq : Function.Periodic.qParam 60 (τ : ℂ) ^ (5 * ∑ δ ∈ N.divisors, (δ : ℤ) * m δ) =
        Function.Periodic.qParam 1 (τ : ℂ) ^ v * (Function.Periodic.qParam 60 (τ : ℂ) ^ (a + b)) ^ p := by
      simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, Complex.ofReal_one, div_one,
        ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1
      have hvC : 5 * ((∑ δ ∈ N.divisors, (δ : ℤ) * m δ : ℤ) : ℂ) -
          (p : ℂ) * ((a : ℂ) + (b : ℂ)) = 60 * (v : ℂ) := by exact_mod_cast hv
      push_cast at hvC ⊢; linear_combination (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 60) * hvC
    rw [hq_eq]; ring) (rrU0_props ha hb h5)

theorem qExpansion_rrV_eta {N a b : ℕ} [NeZero N] (ha : 0 < a) (hb : 0 < b)
    (hba : b ≤ a) (h5 : 5 ∣ (a - b)) (p : ℕ) (m : ℕ → ℤ) {v : ℕ}
    (hv : 5 * (∑ δ ∈ N.divisors, (δ : ℤ) * m δ) + (p : ℤ) * (11 * (b : ℤ) - (a : ℤ)) = 60 * (v : ℤ)) :
    let F : ℍ → ℂ := (fun τ ↦ rrV a b ha hb τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)
    Periodic (F ∘ ofComplex) 1 ∧ MDiff F ∧ IsBoundedAtImInfty F ∧
    qExpansion 1 F = PowerSeries.map (Int.castRingHom ℂ)
      ((X : ℤ⟦X⟧) ^ v * formalV a b ha.ne' hb.ne' ^ p * etaFormalProd ℤ N (fun δ ↦ 2 * m δ)) :=
  qExpansion_rr_eta_aux p m (by
    ext τ
    simp only [Pi.mul_apply, Pi.pow_apply, etaQuotient_eq_qParam60_mul_etaBody, rrV0, mul_pow]
    have hq_eq : Function.Periodic.qParam 60 (τ : ℂ) ^ (5 * ∑ δ ∈ N.divisors, (δ : ℤ) * m δ) =
        Function.Periodic.qParam 1 (τ : ℂ) ^ v * (Function.Periodic.qParam 60 (τ : ℂ) ^ ((a : ℤ) - 11 * (b : ℤ))) ^ p := by
      simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, Complex.ofReal_one, div_one,
        ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1
      have hvC : 5 * ((∑ δ ∈ N.divisors, (δ : ℤ) * m δ : ℤ) : ℂ) +
          (p : ℂ) * (11 * (b : ℂ) - (a : ℂ)) = 60 * (v : ℂ) := by exact_mod_cast hv
      push_cast at hvC ⊢; linear_combination (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 60) * hvC
    rw [hq_eq]; ring) (rrV0_props ha hb hba h5)

end QExpansionBridge

end LostNotebook.FortyIdentities.SturmP236
