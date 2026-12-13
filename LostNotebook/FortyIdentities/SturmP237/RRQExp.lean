/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP237.RRTheta

/-!
# `q`-Expansion Bridges, Half-Shift `η` Identity, and 5th-Power Cusp Bounds

Builds on `RRTheta.lean` to prove:
1. Analytic-to-formal `q`-expansion bridges for `rrTheta1Hol`, `rrTheta2Hol`, `rrG_hol`, `rrH_hol`,
   scaled `f (scaleH r τ)`, and half-shifted `f (shiftHalfH τ)`.
2. The half-shift Dedekind `η` identity `etaSq_add_half`:
   `η(τ + 1/2)^2 = exp(πi / 12) · η(2 τ)^6 / (η(τ)^2 η(4 τ)^2)`.
3. Uniform cusp boundedness `rrMono5_scale_slash_bdd` and `rrMono5_half_slash_bdd` for all
   weight-1 monomials `rrG^a rrH^(5 - a) η^2` (`a ≤ 5`).
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm PowerSeries
open UpperHalfPlane hiding I
open LostNotebook LostNotebook.Core.ModularSturm
open scoped CongruenceSubgroup MatrixGroups Manifold Pointwise Real Topology NNReal

namespace LostNotebook.FortyIdentities.SturmP237

/-! ### Section 1: Analytic-to-Formal `q`-Expansion Bridges -/

section FormalBridges

private lemma sAlt_cast_eq_exp (n : ℤ) :
    (sAlt n : ℂ) = Complex.exp (↑Real.pi * Complex.I * (n : ℂ)) := by
  rw [sAlt]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, Int.negOnePow_two_mul,
      show ↑Real.pi * Complex.I * ((2 * k : ℤ) : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]; simp
  · rw [Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_one, one_mul,
      show ↑Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) =
        ↑Real.pi * Complex.I + (k : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_mul_I]; simp

private lemma summable_theta1D_coeff_mul_pow {q : ℤ → ℕ} {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ ↦
      (PowerSeries.map (Int.castRingHom ℂ) (theta1D q sAlt)).coeff m • z ^ m) := by
  have hs1 : Summable (fun m : ℕ ↦ (m : ℝ) * ‖z‖ ^ m) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa [Real.norm_of_nonneg (norm_nonneg z)] using hz)
  have hmaj : Summable (fun m : ℕ ↦ (2 * (m : ℝ) + 3) * ‖z‖ ^ m) := by
    convert (hs1.mul_left 2).add ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left 3)
      using 1; ext m; ring
  refine Summable.of_norm_bounded hmaj fun m ↦ ?_
  rw [smul_eq_mul, norm_mul, norm_pow, PowerSeries.coeff_map, eq_intCast]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) m)
  rw [theta1D, PowerSeries.coeff_mk, Int.cast_sum]
  calc ‖∑ n ∈ Finset.Icc (-(m + 1 : ℤ)) (m + 1 : ℤ), ((if q n = m then sAlt n else 0 : ℤ) : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc (-(m + 1 : ℤ)) (m + 1 : ℤ), ‖((if q n = m then sAlt n else 0 : ℤ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc (-(m + 1 : ℤ)) (m + 1 : ℤ), (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
        split_ifs
        · rw [sAlt_cast_eq_exp, Complex.norm_exp,
            show ↑Real.pi * Complex.I * (n : ℂ) = ((Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
        · simp
    _ = 2 * (m : ℝ) + 3 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc,
          show ((m + 1 : ℤ) + 1 - -(m + 1 : ℤ)).toNat = 2 * m + 3 by omega]
        push_cast; ring

private lemma hasSum_theta1D_of_hasSum_int {q : ℤ → ℕ} (hq : ∀ n : ℤ, n.natAbs ≤ q n + 1)
    {z S : ℂ} (hz : ‖z‖ < 1) (hsumZ : HasSum (fun n : ℤ ↦ (sAlt n : ℂ) * z ^ q n) S) :
    HasSum (fun m : ℕ ↦
      (PowerSeries.map (Int.castRingHom ℂ) (theta1D q sAlt)).coeff m • z ^ m) S := by
  let f : (Σ m : ℕ, {n : ℤ // q n = m}) → ℂ := fun p ↦ (sAlt p.2.1 : ℂ) * z ^ p.1
  let e : (Σ m : ℕ, {n : ℤ // q n = m}) ≃ ℤ :=
    { toFun := fun p ↦ p.2.1, invFun := fun n ↦ ⟨q n, ⟨n, rfl⟩⟩,
      left_inv := fun ⟨_, ⟨_, hn⟩⟩ ↦ by subst hn; rfl, right_inv := fun _ ↦ rfl }
  have htot : HasSum f S :=
    (e.hasSum_iff.mpr hsumZ).congr_fun fun ⟨_, ⟨_, hn⟩⟩ ↦ by simp [f, e, hn]
  have hfib : ∀ m : ℕ, HasSum (fun x : {n : ℤ // q n = m} ↦ f ⟨m, x⟩)
      ((PowerSeries.map (Int.castRingHom ℂ) (theta1D q sAlt)).coeff m • z ^ m) := fun m ↦ by
    have : Finite {n : ℤ // q n = m} :=
      Finite.Set.subset (t := {n : ℤ | q n = m}) (Finset.Icc (-(m + 1 : ℤ)) (m + 1 : ℤ) : Set ℤ)
        fun n hn ↦ by have := hq n; simp only [Set.mem_ofPred_eq] at hn; simp only [Finset.coe_Icc, Set.mem_Icc]; omega
    have hval : (∑' x : {n : ℤ // q n = m}, f ⟨m, x⟩) =
        (PowerSeries.map (Int.castRingHom ℂ) (theta1D q sAlt)).coeff m • z ^ m := by
      simp only [f, PowerSeries.coeff_map, eq_intCast, smul_eq_mul, coeff_theta1D_eq_finsum hq]
      rw [tsum_mul_right, tsum_eq_finsum (Set.toFinite _),
        finsum_subtype_eq_finsum_cond (p := fun n : ℤ ↦ q n = m) (f := fun n : ℤ ↦ (sAlt n : ℂ))]
      congr 1
      have hsubZ := theta1D_support_subset hq sAlt m
      have hsubC : (Function.support fun n : ℤ ↦ if q n = m then (sAlt n : ℂ) else 0) ⊆
          ↑(Finset.Icc (-(m + 1 : ℤ)) (m + 1 : ℤ)) := fun n hn ↦ hsubZ fun h0 ↦
        hn (by dsimp only at h0 ⊢; split_ifs at h0 ⊢ <;> simp_all)
      have hcond : (∑ᶠ (i : ℤ) (_ : q i = m), (sAlt i : ℂ)) =
          ∑ᶠ i : ℤ, if q i = m then (sAlt i : ℂ) else 0 :=
        finsum_congr fun i ↦ by by_cases h : q i = m <;> simp [h]
      rw [hcond, finsum_eq_sum_of_support_subset _ hsubC, finsum_eq_sum_of_support_subset _ hsubZ,
        Int.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    exact hval ▸ (Summable.of_finite (f := fun x : {n : ℤ // q n = m} ↦ f ⟨m, x⟩)).hasSum
  have htsum : (∑' m : ℕ,
      (PowerSeries.map (Int.castRingHom ℂ) (theta1D q sAlt)).coeff m • z ^ m) = S := by
    rw [← htot.tsum_eq, htot.summable.tsum_sigma]
    exact tsum_congr fun m ↦ (hfib m).tsum_eq.symm
  exact htsum ▸ (summable_theta1D_coeff_mul_pow hz).hasSum

private lemma hasSum_rrThetaHol (c : ℕ) (q : ℤ → ℕ) (hq : ∀ n : ℤ, n.natAbs ≤ q n + 1)
    (h2q : ∀ n : ℤ, 2 * (q n : ℤ) = n * (5 * n + c)) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (PowerSeries.map (Int.castRingHom ℂ) (theta1D q sAlt)).coeff m •
        Function.Periodic.qParam 1 τ ^ m)
      (jacobiTheta₂ (1 / 2 + (c : ℂ) * (τ : ℂ) / 2) (5 * (τ : ℂ))) := by
  have h5τ : 0 < (5 * (τ : ℂ)).im := by
    simpa [mul_im] using mul_pos (by norm_num : (0 : ℝ) < 5) τ.im_pos
  have hterm : ∀ n : ℤ, jacobiTheta₂_term n (1 / 2 + (c : ℂ) * (τ : ℂ) / 2) (5 * (τ : ℂ)) =
      (sAlt n : ℂ) * Function.Periodic.qParam 1 τ ^ q n := fun n ↦ by
    rw [jacobiTheta₂_term, Function.Periodic.qParam, Complex.ofReal_one, div_one,
      ← Complex.exp_nat_mul, sAlt_cast_eq_exp, ← Complex.exp_add]
    have h2 : (2 : ℂ) * (q n : ℂ) = (n : ℂ) * (5 * (n : ℂ) + (c : ℂ)) := by exact_mod_cast h2q n
    congr 1; linear_combination (↑Real.pi * Complex.I * (τ : ℂ)) * h2.symm
  exact hasSum_theta1D_of_hasSum_int hq (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ)
    (by simpa only [hterm] using hasSum_jacobiTheta₂_term (1 / 2 + (c : ℂ) * (τ : ℂ) / 2) h5τ)

private lemma isBoundedAtImInfty_jacobi_linear {c : ℝ} (hc0 : 0 ≤ c) (hc5 : c ≤ 5) :
    IsBoundedAtImInfty (fun τ : ℍ ↦ jacobiTheta₂ (1 / 2 + (c : ℂ) * (τ : ℂ) / 2) (5 * (τ : ℂ))) := by
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff]
  have hsum : Summable (fun n : ℤ ↦ Real.exp (-Real.pi * (5 * (n : ℝ) ^ 2 - c * |(n : ℝ)|))) :=
    (summable_pow_mul_jacobiTheta₂_term_bound (c / 2) (by norm_num : (0 : ℝ) < 5) 0).congr fun n ↦ by
      simp only [pow_zero, one_mul, Int.cast_abs]; congr 1; ring
  refine ⟨∑' n : ℤ, Real.exp (-Real.pi * (5 * (n : ℝ) ^ 2 - c * |(n : ℝ)|)),
    Filter.eventually_iff_exists_mem.mpr
      ⟨{τ : ℍ | 1 ≤ τ.im}, Filter.preimage_mem_comap (Filter.Ici_mem_atTop (1 : ℝ)), fun τ hτ ↦ ?_⟩⟩
  simp only [Pi.one_apply, norm_one, mul_one, jacobiTheta₂]
  have h5τ : 0 < (5 * (τ : ℂ)).im := by
    simpa [mul_im] using mul_pos (by norm_num : (0 : ℝ) < 5) τ.im_pos
  refine (norm_tsum_le_tsum_norm (hasSum_jacobiTheta₂_term _ h5τ).summable.norm).trans
    ((hasSum_jacobiTheta₂_term _ h5τ).summable.norm.tsum_mono hsum fun n ↦ ?_)
  dsimp only
  rw [norm_jacobiTheta₂_term]
  apply Real.exp_le_exp.mpr
  have him1 : (1 / 2 + (c : ℂ) * (τ : ℂ) / 2).im = c * τ.im / 2 := by simp [div_eq_mul_inv]
  have him2 : (5 * (τ : ℂ)).im = 5 * τ.im := by simp
  rw [him1, him2]
  have hnn : 0 ≤ 5 * (n : ℝ) ^ 2 - c * |(n : ℝ)| := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      nlinarith [sq_abs (n : ℝ)]
  have h1 := le_mul_of_one_le_right hnn hτ
  have h2 : (5 * (n : ℝ) ^ 2 - c * |(n : ℝ)|) * τ.im ≤ 5 * (n : ℝ) ^ 2 * τ.im + c * (n : ℝ) * τ.im := by
    nlinarith [mul_nonneg hc0 τ.im_pos.le, neg_abs_le (n : ℝ)]
  nlinarith [Real.pi_pos]

theorem periodic_of_T {f : ℍ → ℂ} (hT : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ) :
    Periodic (f ∘ ofComplex) 1 := fun z ↦ by
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
    rw [show (⟨z + 1, hz1⟩ : ℍ) = ModularGroup.T • (⟨z, hz⟩ : ℍ) by
      apply UpperHalfPlane.ext; rw [modular_T_smul]; simp [add_comm], hT]
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]

private lemma qExpansion_of_hasSum {f : ℍ → ℂ} {P : ℂ⟦X⟧}
    (han : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ P.coeff m • Function.Periodic.qParam 1 τ ^ m) (f τ)) :
    qExpansion 1 f = P := by
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 f)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 f).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) (h2.eq_formalMultilinearSeries h1)

private lemma isBoundedAtImInfty_rrTheta1Hol : IsBoundedAtImInfty rrTheta1Hol :=
  (show rrTheta1Hol = fun τ : ℍ ↦ jacobiTheta₂ (1 / 2 + ((1 : ℝ) : ℂ) * (τ : ℂ) / 2) (5 * (τ : ℂ))
    by ext τ; simp [rrTheta1Hol]) ▸ isBoundedAtImInfty_jacobi_linear (c := 1) (by norm_num) (by norm_num)

private lemma isBoundedAtImInfty_rrTheta2Hol : IsBoundedAtImInfty rrTheta2Hol :=
  (show rrTheta2Hol = fun τ : ℍ ↦ jacobiTheta₂ (1 / 2 + ((3 : ℝ) : ℂ) * (τ : ℂ) / 2) (5 * (τ : ℂ))
    by ext τ; simp [rrTheta2Hol]) ▸ isBoundedAtImInfty_jacobi_linear (c := 3) (by norm_num) (by norm_num)

theorem analyticAt_rrTheta1Hol : AnalyticAt ℂ (cuspFunction 1 rrTheta1Hol) 0 :=
  analyticAt_cuspFunction_zero one_pos (periodic_of_T rrTheta1Hol_add_one) rrTheta1Hol_mdiff
    isBoundedAtImInfty_rrTheta1Hol

theorem analyticAt_rrTheta2Hol : AnalyticAt ℂ (cuspFunction 1 rrTheta2Hol) 0 :=
  analyticAt_cuspFunction_zero one_pos (periodic_of_T rrTheta2Hol_add_one) rrTheta2Hol_mdiff
    isBoundedAtImInfty_rrTheta2Hol

theorem qExpansion_rrTheta1Hol : qExpansion 1 rrTheta1Hol = rogersG ℂ * eulerProd ℂ := by
  rw [qExpansion_of_hasSum (P := PowerSeries.map (Int.castRingHom ℂ) (theta1D qA sAlt))
    analyticAt_rrTheta1Hol fun τ ↦ by
      simpa [rrTheta1Hol] using hasSum_rrThetaHol 1 qA bound_qA two_mul_qA τ]
  simpa [map_mul, map_rogersG, map_eulerProd] using
    (congrArg (PowerSeries.map (Int.castRingHom ℂ)) rogersG_mul_eulerProd_eq_theta1D).symm

theorem qExpansion_rrTheta2Hol : qExpansion 1 rrTheta2Hol = rogersH ℂ * eulerProd ℂ := by
  rw [qExpansion_of_hasSum (P := PowerSeries.map (Int.castRingHom ℂ) (theta1D qB sAlt))
    analyticAt_rrTheta2Hol fun τ ↦ by
      simpa [rrTheta2Hol] using hasSum_rrThetaHol 3 qB bound_qB two_mul_qB τ]
  simpa [map_mul, map_rogersH, map_eulerProd] using
    (congrArg (PowerSeries.map (Int.castRingHom ℂ)) rogersH_mul_eulerProd_eq_theta1D).symm

theorem tendsto_eulerFunction_qParam :
    Tendsto (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ)) atImInfty (𝓝 1) := by
  have h0 : Tendsto (fun q : ℂ ↦ eulerFunction q) (𝓝 0) (𝓝 1) :=
    (show Tendsto (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) by
      simpa [tprod_one] using (ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.continuousAt
        (Metric.ball_mem_nhds 0 one_pos)).tendsto).congr' <|
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun q hq ↦
        (eulerFunction_eq_tprod (by simpa [Metric.mem_ball, dist_zero_right] using hq)).symm
  exact h0.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)

theorem isBoundedAtImInfty_rrG_hol : IsBoundedAtImInfty rrG_hol :=
  (show rrG_hol = rrTheta1Hol * (fun τ : ℍ ↦ (eulerFunction (Function.Periodic.qParam 1 τ))⁻¹)
    by ext τ; simp [rrG_hol, div_eq_mul_inv]) ▸
    isBoundedAtImInfty_rrTheta1Hol.mul ((tendsto_eulerFunction_qParam.inv₀ one_ne_zero).isBigO_one ℝ)

theorem isBoundedAtImInfty_rrH_hol : IsBoundedAtImInfty rrH_hol :=
  (show rrH_hol = rrTheta2Hol * (fun τ : ℍ ↦ (eulerFunction (Function.Periodic.qParam 1 τ))⁻¹)
    by ext τ; simp [rrH_hol, div_eq_mul_inv]) ▸
    isBoundedAtImInfty_rrTheta2Hol.mul ((tendsto_eulerFunction_qParam.inv₀ one_ne_zero).isBigO_one ℝ)

theorem analyticAt_rrG_hol : AnalyticAt ℂ (cuspFunction 1 rrG_hol) 0 :=
  analyticAt_cuspFunction_zero one_pos (periodic_of_T rrG_hol_T) rrG_hol_mdiff
    isBoundedAtImInfty_rrG_hol

theorem analyticAt_rrH_hol : AnalyticAt ℂ (cuspFunction 1 rrH_hol) 0 :=
  analyticAt_cuspFunction_zero one_pos (periodic_of_T rrH_hol_T) rrH_hol_mdiff
    isBoundedAtImInfty_rrH_hol

private lemma eulerFn_per :
    Periodic ((fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ)) ∘ ofComplex) 1 :=
  periodic_of_T fun τ ↦ by
    rw [modular_T_smul]
    simp [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add]

private lemma eulerFn_mdiff :
    MDiff (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hd : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∏' n : ℕ, (1 - Function.Periodic.qParam 1 z ^ (n + 1))) upperHalfPlaneSet :=
    ModularForm.differentiableOn_tprod_one_sub_pow.comp (by fun_prop) fun z hz ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩
  refine hd.congr fun z hz ↦ ?_
  simp [Function.comp_apply, ofComplex_apply_of_im_pos hz,
    eulerFunction_eq_tprod (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩)]

private lemma analyticAt_eulerFn :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ))) 0 :=
  analyticAt_cuspFunction_zero one_pos eulerFn_per eulerFn_mdiff
    (tendsto_eulerFunction_qParam.isBigO_one ℝ)

private lemma qExpansion_div_eulerFn {f g : ℍ → ℂ} {P : ℂ⟦X⟧}
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hfg : ∀ τ, f τ = g τ / eulerFunction (Function.Periodic.qParam 1 τ))
    (hg : qExpansion 1 g = P * eulerProd ℂ) : qExpansion 1 f = P := by
  have hmul : f * (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ)) = g := by
    ext τ; simp only [Pi.mul_apply, hfg, div_mul_cancel₀ _ (eulerFunction_qParam_ne_zero τ)]
  have he : qExpansion 1 (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ)) = eulerProd ℂ := by
    simpa [pow_one, eulerProdPow_one] using qExpansion_eulerFunction_pow (δ := 1) one_ne_zero
  refine (isUnit_eulerProd ℂ).mul_right_cancel ?_
  conv_lhs => rw [← he]
  rw [← UpperHalfPlane.qExpansion_mul hf analyticAt_eulerFn, hmul, hg]

theorem qExpansion_rrG_hol : qExpansion 1 rrG_hol = rogersG ℂ :=
  qExpansion_div_eulerFn analyticAt_rrG_hol (fun _ ↦ rfl) qExpansion_rrTheta1Hol

theorem qExpansion_rrH_hol : qExpansion 1 rrH_hol = rogersH ℂ :=
  qExpansion_div_eulerFn analyticAt_rrH_hol (fun _ ↦ rfl) qExpansion_rrTheta2Hol

private lemma qParam_scaleH (r : ℕ) [NeZero r] (τ : ℍ) :
    Function.Periodic.qParam 1 (scaleH r τ) = Function.Periodic.qParam 1 τ ^ r := by
  simp only [coe_scaleH, Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1; ring

private lemma qParam_shiftHalfH (τ : ℍ) :
    Function.Periodic.qParam 1 (shiftHalfH τ) = -Function.Periodic.qParam 1 τ := by
  simp only [coe_shiftHalfH, Function.Periodic.qParam, Complex.ofReal_one, div_one]
  rw [show 2 * ↑Real.pi * Complex.I * ((τ : ℂ) + 1 / 2) =
      2 * ↑Real.pi * Complex.I * (τ : ℂ) + ↑Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- Scaling `f(r · τ)` preserves periodicity, holomorphy, and cusp boundedness, and scales the
`q`-expansion by `PowerSeries.expand r`. -/
theorem analyticAt_and_qExpansion_scale {f : ℍ → ℂ} (r : ℕ) [NeZero r]
    (hper : Periodic (f ∘ ofComplex) 1) (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) :
    Periodic ((fun τ : ℍ ↦ f (scaleH r τ)) ∘ ofComplex) 1 ∧
    MDiff (fun τ : ℍ ↦ f (scaleH r τ)) ∧
    IsBoundedAtImInfty (fun τ : ℍ ↦ f (scaleH r τ)) ∧
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ f (scaleH r τ))) 0 ∧
    qExpansion 1 (fun τ : ℍ ↦ f (scaleH r τ)) = (qExpansion 1 f).expand r (NeZero.ne r) := by
  have hr : r ≠ 0 := NeZero.ne r
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hper_r : Periodic ((fun τ : ℍ ↦ f (scaleH r τ)) ∘ ofComplex) 1 := by
    refine periodic_of_T fun τ ↦ ?_
    have heq : scaleH r (ModularGroup.T • τ) = (ModularGroup.T ^ r) • scaleH r τ := by
      apply UpperHalfPlane.ext
      rw [coe_scaleH, modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one,
        show (ModularGroup.T ^ r) = (ModularGroup.T ^ (r : ℤ)) from (zpow_natCast _ _).symm,
        modular_T_zpow_smul, UpperHalfPlane.coe_vadd, coe_scaleH]; push_cast; ring
    have hTn : ∀ n : ℕ, ∀ z : ℍ, f ((ModularGroup.T ^ n) • z) = f z := fun n ↦ by
      induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z; rw [pow_succ', mul_smul]
        let w : ℍ := (ModularGroup.T ^ n) • z
        have hz := hper (w : ℂ)
        have him1 : 0 < ((w : ℂ) + 1).im := by simpa using w.im_pos
        simp only [Function.comp_apply, ofComplex_apply_of_im_pos w.im_pos,
          ofComplex_apply_of_im_pos him1] at hz
        rw [show (⟨(w : ℂ) + 1, him1⟩ : ℍ) = ModularGroup.T • w by
          apply UpperHalfPlane.ext; rw [modular_T_smul]; simp [add_comm]] at hz
        exact hz.trans (ih z)
    rw [heq, hTn]
  have hhol_r : MDiff (fun τ : ℍ ↦ f (scaleH r τ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff] at hhol ⊢
    refine (hhol.comp ((differentiable_const _ |>.mul differentiable_id).differentiableOn)
      fun z hz ↦ by change 0 < z.im at hz; change 0 < ((r : ℂ) * z).im
                    simpa [mul_im] using mul_pos hr_pos hz).congr fun z hz ↦ ?_
    change 0 < z.im at hz
    have hz' : 0 < ((r : ℂ) * z).im := by simpa [mul_im] using mul_pos hr_pos hz
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz', scaleH]
  have htend_r : Tendsto (scaleH r) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff,
      show UpperHalfPlane.im ∘ scaleH r = fun τ : ℍ ↦ (r : ℝ) * τ.im by ext τ; simp [scaleH]]
    exact Filter.Tendsto.const_mul_atTop hr_pos Filter.tendsto_comap
  have hbdd_r : IsBoundedAtImInfty (fun τ : ℍ ↦ f (scaleH r τ)) := hbdd.comp_tendsto htend_r
  have han_r : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ f (scaleH r τ))) 0 :=
    analyticAt_cuspFunction_zero one_pos hper_r hhol_r hbdd_r
  refine ⟨hper_r, hhol_r, hbdd_r, han_r, qExpansion_of_hasSum han_r fun τ ↦ ?_⟩
  have h0' : HasSum (fun n : ℕ ↦ (qExpansion 1 f).coeff n •
      Function.Periodic.qParam 1 τ ^ (r * n)) (f (scaleH r τ)) := by
    convert UpperHalfPlane.hasSum_qExpansion one_pos hper hhol hbdd (scaleH r τ) using 1
    ext n; rw [qParam_scaleH, ← pow_mul]
  refine (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ r * n)
    (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr) h) fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd r hr _ (fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩), zero_smul]
  · convert h0' using 1; ext n; rw [Function.comp_apply, PowerSeries.coeff_expand_mul]

/-- Half-shift `f(τ + 1/2)` preserves periodicity, holomorphy, and cusp boundedness, and applies
`negSubst ℂ` to the `q`-expansion. -/
theorem analyticAt_and_qExpansion_shiftHalf {f : ℍ → ℂ}
    (hper : Periodic (f ∘ ofComplex) 1) (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) :
    Periodic ((fun τ : ℍ ↦ f (shiftHalfH τ)) ∘ ofComplex) 1 ∧
    MDiff (fun τ : ℍ ↦ f (shiftHalfH τ)) ∧
    IsBoundedAtImInfty (fun τ : ℍ ↦ f (shiftHalfH τ)) ∧
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ f (shiftHalfH τ))) 0 ∧
    qExpansion 1 (fun τ : ℍ ↦ f (shiftHalfH τ)) = negSubst ℂ (qExpansion 1 f) := by
  have hper_h : Periodic ((fun τ : ℍ ↦ f (shiftHalfH τ)) ∘ ofComplex) 1 :=
    periodic_of_T fun τ ↦ by
      have hz := hper ((shiftHalfH τ : ℍ) : ℂ)
      have him1 : 0 < (((shiftHalfH τ : ℍ) : ℂ) + 1).im := by simpa [shiftHalfH] using τ.im_pos
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos (shiftHalfH τ).im_pos,
        ofComplex_apply_of_im_pos him1] at hz
      rwa [show (⟨((shiftHalfH τ : ℍ) : ℂ) + 1, him1⟩ : ℍ) = shiftHalfH (ModularGroup.T • τ) by
        apply UpperHalfPlane.ext; rw [modular_T_smul]; simp [shiftHalfH]; ring] at hz
  have hhol_h : MDiff (fun τ : ℍ ↦ f (shiftHalfH τ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff] at hhol ⊢
    refine (hhol.comp ((differentiable_id.add (differentiable_const _)).differentiableOn)
      fun z hz ↦ by change 0 < z.im at hz; change 0 < (z + 1 / 2).im; simpa using hz).congr fun z hz ↦ ?_
    change 0 < z.im at hz
    have hz' : 0 < (z + 1 / 2).im := by simpa using hz
    simp only [Function.comp_apply, Pi.add_apply, id_eq, ofComplex_apply_of_im_pos hz,
      ofComplex_apply_of_im_pos hz', shiftHalfH]
  have htend_h : Tendsto shiftHalfH atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff,
      show UpperHalfPlane.im ∘ shiftHalfH = UpperHalfPlane.im by ext τ; simp [shiftHalfH]]
    exact Filter.tendsto_comap
  have hbdd_h : IsBoundedAtImInfty (fun τ : ℍ ↦ f (shiftHalfH τ)) := hbdd.comp_tendsto htend_h
  have han_h : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ f (shiftHalfH τ))) 0 :=
    analyticAt_cuspFunction_zero one_pos hper_h hhol_h hbdd_h
  refine ⟨hper_h, hhol_h, hbdd_h, han_h, qExpansion_of_hasSum han_h fun τ ↦ ?_⟩
  convert UpperHalfPlane.hasSum_qExpansion one_pos hper hhol hbdd (shiftHalfH τ) using 1
  ext m; rw [qParam_shiftHalfH, coeff_negSubst, neg_eq_neg_one_mul, mul_pow, smul_eq_mul, smul_eq_mul]
  ring

private lemma isBoundedAtImInfty_const_mul {c : ℂ} {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (fun τ ↦ c * f τ) :=
  (Filter.const_boundedAtFilter atImInfty c).mul hf

private lemma isBoundedAtImInfty_pow_fn {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (n : ℕ) :
    IsBoundedAtImInfty (fun τ ↦ f τ ^ n) := by
  induction n with
  | zero => exact Filter.const_boundedAtFilter atImInfty (1 : ℂ)
  | succ k ih =>
    exact (show (fun τ : ℍ ↦ f τ ^ (k + 1)) = (fun τ ↦ f τ ^ k) * f by
      ext τ; exact pow_succ _ _) ▸ ih.mul hf

/-- **Half-Shift Dedekind `η` Identity**:
`η(τ + 1/2)^2 = exp(πi / 12) · η(2 τ)^6 / (η(τ)^2 η(4 τ)^2)` for all `τ ∈ ℍ`. -/
theorem etaSq_add_half (τ : ℍ) :
    ModularForm.eta ((τ : ℂ) + 1 / 2) ^ 2 =
      Complex.exp (Real.pi * Complex.I / 12) * ModularForm.eta (2 * (τ : ℂ)) ^ 6 /
        (ModularForm.eta (τ : ℂ) ^ 2 * ModularForm.eta (4 * (τ : ℂ)) ^ 2) := by
  let e1 : ℍ → ℂ := fun z ↦ eulerFunction (Function.Periodic.qParam 1 z)
  let em : ℍ → ℂ := fun z ↦ e1 (shiftHalfH z)
  let e2 : ℍ → ℂ := fun z ↦ e1 (scaleH 2 z)
  let e4 : ℍ → ℂ := fun z ↦ e1 (scaleH 4 z)
  have he1_bdd : IsBoundedAtImInfty e1 := tendsto_eulerFunction_qParam.isBigO_one ℝ
  have hq1 : qExpansion 1 e1 = eulerProd ℂ := by
    simpa [pow_one, eulerProdPow_one] using qExpansion_eulerFunction_pow (δ := 1) one_ne_zero
  obtain ⟨hperm, hholm, hbddm, hanm, hqm⟩ :=
    analyticAt_and_qExpansion_shiftHalf eulerFn_per eulerFn_mdiff he1_bdd
  obtain ⟨hper2, hhol2, hbdd2, han2, hq2⟩ :=
    analyticAt_and_qExpansion_scale 2 eulerFn_per eulerFn_mdiff he1_bdd
  obtain ⟨hper4, hhol4, hbdd4, han4, hq4⟩ :=
    analyticAt_and_qExpansion_scale 4 eulerFn_per eulerFn_mdiff he1_bdd
  rw [hq1] at hqm hq2 hq4
  have pmul : ∀ {f g : ℍ → ℂ}, Periodic (f ∘ ofComplex) 1 → Periodic (g ∘ ofComplex) 1 →
      Periodic ((f * g) ∘ ofComplex) 1 := fun hf hg z ↦ by
    simpa [Function.comp_apply, Pi.mul_apply] using congrArg₂ (· * ·) (hf z) (hg z)
  have han_m1 := analyticAt_cuspFunction_zero one_pos (pmul eulerFn_per hperm)
    (eulerFn_mdiff.mul hholm) (he1_bdd.mul hbddm)
  have hper_lhs := pmul (pmul eulerFn_per hperm) hper4
  have hhol_lhs := (eulerFn_mdiff.mul hholm).mul hhol4
  have hbdd_lhs := (he1_bdd.mul hbddm).mul hbdd4
  have han_lhs := analyticAt_cuspFunction_zero one_pos hper_lhs hhol_lhs hbdd_lhs
  have han_e2sq := analyticAt_cuspFunction_zero one_pos (pmul hper2 hper2)
    (hhol2.mul hhol2) (hbdd2.mul hbdd2)
  have hper_rhs := pmul hper2 (pmul hper2 hper2)
  have hhol_rhs := hhol2.mul (hhol2.mul hhol2)
  have hbdd_rhs := hbdd2.mul (hbdd2.mul hbdd2)
  have han_rhs := analyticAt_cuspFunction_zero one_pos hper_rhs hhol_rhs hbdd_rhs
  have hdiff_q : qExpansion 1 (e1 * em * e4 - e2 * (e2 * e2)) = 0 := by
    rw [UpperHalfPlane.qExpansion_sub han_lhs han_rhs, UpperHalfPlane.qExpansion_mul han_m1 han4,
      UpperHalfPlane.qExpansion_mul analyticAt_eulerFn hanm,
      UpperHalfPlane.qExpansion_mul han2 han_e2sq, UpperHalfPlane.qExpansion_mul han2 han2,
      hq1, hqm, hq2, hq4, ← eulerProdPow_eq_expand ℂ (by decide : (2 : ℕ) ≠ 0),
      ← eulerProdPow_eq_expand ℂ (by decide : (4 : ℕ) ≠ 0)]
    linear_combination eulerProd_mul_negSubst_eulerProd ℂ
  have hdiff_zero : (e1 * em * e4 - e2 * (e2 * e2)) τ = 0 := by
    have hsum := UpperHalfPlane.hasSum_qExpansion one_pos
      (fun z ↦ by simpa [Function.comp_apply, Pi.sub_apply] using congrArg₂ (· - ·) (hper_lhs z) (hper_rhs z))
      (hhol_lhs.sub hhol_rhs) (hbdd_lhs.sub hbdd_rhs) τ
    rw [hdiff_q] at hsum; simp only [map_zero, zero_smul] at hsum
    exact hsum.unique hasSum_zero
  have heul_id : eulerFunction (Function.Periodic.qParam 1 τ) *
      eulerFunction (-Function.Periodic.qParam 1 τ) *
      eulerFunction (Function.Periodic.qParam 1 τ ^ 4) =
      eulerFunction (Function.Periodic.qParam 1 τ ^ 2) ^ 3 := by
    have h := sub_eq_zero.mp hdiff_zero
    simp only [Pi.mul_apply, e1, em, e2, e4, qParam_shiftHalfH, qParam_scaleH] at h
    linear_combination h
  have hηh : ModularForm.eta ((τ : ℂ) + 1 / 2) =
      Function.Periodic.qParam 24 ((τ : ℂ) + 1 / 2) * eulerFunction (-Function.Periodic.qParam 1 τ) := by
    have h := eta_eq_qParam24_mul_eulerFunction (shiftHalfH τ)
    rwa [qParam_shiftHalfH, coe_shiftHalfH] at h
  have hη2 : ModularForm.eta (2 * (τ : ℂ)) =
      Function.Periodic.qParam 24 (2 * (τ : ℂ)) * eulerFunction (Function.Periodic.qParam 1 τ ^ 2) := by
    have h := eta_eq_qParam24_mul_eulerFunction (scaleH 2 τ)
    rw [qParam_scaleH, coe_scaleH] at h; simpa using h
  have hη4 : ModularForm.eta (4 * (τ : ℂ)) =
      Function.Periodic.qParam 24 (4 * (τ : ℂ)) * eulerFunction (Function.Periodic.qParam 1 τ ^ 4) := by
    have h := eta_eq_qParam24_mul_eulerFunction (scaleH 4 τ)
    rw [qParam_scaleH, coe_scaleH] at h; simpa using h
  have hden_ne : ModularForm.eta (τ : ℂ) ^ 2 * ModularForm.eta (4 * (τ : ℂ)) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (ModularForm.eta_ne_zero τ.im_pos))
      (pow_ne_zero 2 (ModularForm.eta_ne_zero
        (by simpa [mul_im] using mul_pos (by norm_num : (0 : ℝ) < 4) τ.im_pos)))
  rw [eq_div_iff hden_ne, hηh, hη2, hη4, eta_eq_qParam24_mul_eulerFunction τ]
  have hpre : Function.Periodic.qParam 24 ((τ : ℂ) + 1 / 2) ^ 2 *
      (Function.Periodic.qParam 24 (τ : ℂ) ^ 2 * Function.Periodic.qParam 24 (4 * (τ : ℂ)) ^ 2) =
      Complex.exp (↑Real.pi * Complex.I / 12) * Function.Periodic.qParam 24 (2 * (τ : ℂ)) ^ 6 := by
    simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  linear_combination
    (eulerFunction (Function.Periodic.qParam 1 τ) * eulerFunction (-Function.Periodic.qParam 1 τ) *
      eulerFunction (Function.Periodic.qParam 1 τ ^ 4)) ^ 2 * hpre +
    (Complex.exp (↑Real.pi * Complex.I / 12) * Function.Periodic.qParam 24 (2 * (τ : ℂ)) ^ 6) *
      congrArg (· ^ 2) heul_id

end FormalBridges

/-! ### Section 2: Uniform Cusp Boundedness of Weight-1 Monomials `g^a h^(5-a) η^2` -/

section CuspBounds

/-- For every `a ≤ 5`, `g(τ)^a · h(τ)^(5 - a) · η(τ)^2` is bounded as `Im τ → ∞`. -/
theorem rrMono5_bdd {a : ℕ} (ha : a ≤ 5) :
    IsBoundedAtImInfty (fun τ : ℍ ↦ rrG τ ^ a * rrH τ ^ (5 - a) * etaSq τ) := by
  have hexp_bdd : IsBoundedAtImInfty (fun τ : ℍ ↦
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * (((5 - a : ℕ) : ℂ) / 5))) := by
    rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff]
    refine ⟨1, .of_forall fun τ ↦ ?_⟩
    simp only [Pi.one_apply, norm_one, one_mul, Complex.norm_exp]
    rw [show (2 * ↑Real.pi * Complex.I * (τ : ℂ) * (((5 - a : ℕ) : ℂ) / 5)).re =
        -(2 * Real.pi * τ.im * (((5 - a : ℕ) : ℝ) / 5)) by
      rw [show 2 * ↑Real.pi * Complex.I * (τ : ℂ) * (((5 - a : ℕ) : ℂ) / 5) =
          (((2 * Real.pi * (((5 - a : ℕ) : ℝ) / 5)) : ℝ) : ℂ) * ((τ : ℂ) * Complex.I) by
          push_cast; ring, Complex.re_ofReal_mul, Complex.mul_I_re]
      change 2 * Real.pi * (((5 - a : ℕ) : ℝ) / 5) * -τ.im = _; ring,
      Real.exp_le_one_iff]
    have : 0 ≤ ((5 - a : ℕ) : ℝ) := Nat.cast_nonneg _
    have : 0 < τ.im := τ.im_pos
    have : 0 ≤ 2 * Real.pi * τ.im * (((5 - a : ℕ) : ℝ) / 5) := by positivity
    linarith
  have hprod_bdd := hexp_bdd.mul
    (((isBoundedAtImInfty_pow_fn isBoundedAtImInfty_rrG_hol a).mul
      (isBoundedAtImInfty_pow_fn isBoundedAtImInfty_rrH_hol (5 - a))).mul
      ((tendsto_eulerFunction_qParam.pow 2).isBigO_one ℝ))
  refine hprod_bdd.congr' (.of_forall fun τ ↦ ?_) .rfl
  dsimp only [Pi.mul_apply]
  rw [rrG_eq_exp_mul_hol, rrH_eq_exp_mul_hol, etaSq, eta_eq_qParam24_mul_eulerFunction,
    mul_pow, mul_pow, mul_pow]
  have hpre : Complex.exp (-(2 * ↑Real.pi * Complex.I * (τ : ℂ) / 60)) ^ a *
      Complex.exp (22 * ↑Real.pi * Complex.I * (τ : ℂ) / 60) ^ (5 - a) *
      Function.Periodic.qParam 24 (τ : ℂ) ^ 2 =
      Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * (((5 - a : ℕ) : ℂ) / 5)) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; rw [Nat.cast_sub ha]; push_cast; ring
  linear_combination
    (rrG_hol τ ^ a * rrH_hol τ ^ (5 - a) * eulerFunction (Function.Periodic.qParam 1 τ) ^ 2) * hpre.symm

/-- Every `SL(2, ℤ)` slash of `g^a h^(5 - a) η^2` is bounded at `i∞`. -/
theorem rrMono5_SL2Z_slash_bdd {a : ℕ} (ha : a ≤ 5) (σ : SL(2, ℤ)) :
    IsBoundedAtImInfty ((fun τ : ℍ ↦ rrG τ ^ a * rrH τ ^ (5 - a) * etaSq τ) ∣[(1 : ℤ)] σ) := by
  have hfun : ((fun τ : ℍ ↦ rrG τ ^ a * rrH τ ^ (5 - a) * etaSq τ) ∣[(1 : ℤ)] σ) =
      fun τ : ℍ ↦ etaSqChar σ ^ (-24 : ℤ) *
        ((rho5 σ 0 0 * rrG τ + rho5 σ 0 1 * rrH τ) ^ a *
         (rho5 σ 1 0 * rrG τ + rho5 σ 1 1 * rrH τ) ^ (5 - a) * etaSq τ) := by
    ext τ
    rw [SL_slash_apply]
    have hη : etaSq (σ • τ) * denom (mapGL ℝ σ) τ ^ (-1 : ℤ) = etaSqChar σ * etaSq τ := by
      have h := congrFun (etaSq_slash_SL2Z σ) τ
      rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul] at h; exact h
    have hg : rrG (σ • τ) = etaSqChar σ ^ (-5 : ℤ) * (rho5 σ 0 0 * rrG τ + rho5 σ 0 1 * rrH τ) := by
      simpa [rrVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (rrVec_slash_SL2Z σ τ) 0
    have hh : rrH (σ • τ) = etaSqChar σ ^ (-5 : ℤ) * (rho5 σ 1 0 * rrG τ + rho5 σ 1 1 * rrH τ) := by
      simpa [rrVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (rrVec_slash_SL2Z σ τ) 1
    have hpow : (etaSqChar σ ^ (-5 : ℤ)) ^ a * (etaSqChar σ ^ (-5 : ℤ)) ^ (5 - a) * etaSqChar σ =
        etaSqChar σ ^ (-24 : ℤ) := by
      rw [← zpow_natCast, ← _root_.zpow_mul, ← zpow_natCast, ← _root_.zpow_mul,
        ← zpow_add₀ (etaSqChar_ne_zero σ), ← zpow_add_one₀ (etaSqChar_ne_zero σ)]
      congr 1; omega
    rw [hg, hh, mul_pow, mul_pow]
    calc (etaSqChar σ ^ (-5 : ℤ)) ^ a * (rho5 σ 0 0 * rrG τ + rho5 σ 0 1 * rrH τ) ^ a *
          ((etaSqChar σ ^ (-5 : ℤ)) ^ (5 - a) * (rho5 σ 1 0 * rrG τ + rho5 σ 1 1 * rrH τ) ^ (5 - a)) *
          etaSq (σ • τ) * denom (mapGL ℝ σ) τ ^ (-1 : ℤ)
        = ((etaSqChar σ ^ (-5 : ℤ)) ^ a * (etaSqChar σ ^ (-5 : ℤ)) ^ (5 - a)) *
          ((rho5 σ 0 0 * rrG τ + rho5 σ 0 1 * rrH τ) ^ a *
            (rho5 σ 1 0 * rrG τ + rho5 σ 1 1 * rrH τ) ^ (5 - a)) *
          (etaSq (σ • τ) * denom (mapGL ℝ σ) τ ^ (-1 : ℤ)) := by ring
      _ = _ := by rw [hη, ← hpow]; ring
  have hsum_bdd : ∀ (s : Finset ℕ) (F : ℕ → ℍ → ℂ),
      (∀ i ∈ s, IsBoundedAtImInfty (F i)) → IsBoundedAtImInfty (fun τ ↦ ∑ i ∈ s, F i τ) := by
    intro s F hF
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Filter.const_boundedAtFilter atImInfty (0 : ℂ)
    | insert x s hx ih =>
      have h1 : (fun τ ↦ ∑ i ∈ insert x s, F i τ) = fun τ ↦ F x τ + ∑ i ∈ s, F i τ := by
        ext τ; rw [Finset.sum_insert hx]
      rw [h1]
      exact (hF x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  rw [hfun]
  refine isBoundedAtImInfty_const_mul ?_
  have hbin : (fun τ : ℍ ↦ (rho5 σ 0 0 * rrG τ + rho5 σ 0 1 * rrH τ) ^ a *
      (rho5 σ 1 0 * rrG τ + rho5 σ 1 1 * rrH τ) ^ (5 - a) * etaSq τ) =
      fun τ ↦ ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (5 - a + 1),
        ((rho5 σ 0 0 ^ i * rho5 σ 0 1 ^ (a - i) * (a.choose i : ℂ)) *
          (rho5 σ 1 0 ^ j * rho5 σ 1 1 ^ (5 - a - j) * ((5 - a).choose j : ℂ))) *
        (rrG τ ^ (i + j) * rrH τ ^ (5 - (i + j)) * etaSq τ) := by
    ext τ; rw [add_pow, add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_add,
      show 5 - (i + j) = (a - i) + (5 - a - j) by omega, pow_add]; ring
  rw [hbin]
  refine hsum_bdd _ _ fun i hi ↦ hsum_bdd _ _ fun j hj ↦ ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact isBoundedAtImInfty_const_mul (rrMono5_bdd (a := i + j) (by omega))

/-- For any upper-triangular `U ∈ GL (Fin 2) ℝ` with `0 < U 0 0` and `0 < U 1 1` and `U 1 0 = 0`,
`U • τ` tends to `atImInfty`. -/
private lemma tendsto_upperTriangular_smul {U : GL (Fin 2) ℝ}
    (h10 : U 1 0 = 0) (h00 : 0 < U 0 0) (h11 : 0 < U 1 1) :
    Tendsto (fun τ : ℍ ↦ U • τ) atImInfty atImInfty := by
  rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
  have him : UpperHalfPlane.im ∘ (fun τ : ℍ ↦ U • τ) = fun τ : ℍ ↦ (U 0 0 / U 1 1) * τ.im := by
    ext τ
    have hdetU : 0 < (U.det : ℝ) := by
      change 0 < U.1.det; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero]; exact mul_pos h00 h11
    simp only [Function.comp_apply, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hdetU]
    change (U.1.det * τ.im) / Complex.normSq ((U 1 0 : ℂ) * (τ : ℂ) + (U 1 1 : ℂ)) = _
    rw [Matrix.det_fin_two, h10]
    simp only [Complex.ofReal_zero, zero_mul, zero_add, mul_zero, sub_zero, Complex.normSq_ofReal]
    field_simp [h11.ne']
  rw [him]
  exact Filter.Tendsto.const_mul_atTop (div_pos h00 h11) Filter.tendsto_comap

private lemma rrMono5_decomp_bdd {a : ℕ} (ha : a ≤ 5) (γ σ : SL(2, ℤ))
    (M U : GL (Fin 2) ℝ) (c : ℂ) (g : ℍ → ℂ)
    (hg : g = c • ((fun τ : ℍ ↦ rrG τ ^ a * rrH τ ^ (5 - a) * etaSq τ) ∣[(1 : ℤ)] M))
    (hU10 : U 1 0 = 0) (hU00 : 0 < U 0 0) (hU11 : 0 < U 1 1)
    (hdecomp : M * mapGL ℝ γ = mapGL ℝ σ * U) :
    IsBoundedAtImInfty (g ∣[(1 : ℤ)] γ) := by
  let f : ℍ → ℂ := fun τ ↦ rrG τ ^ a * rrH τ ^ (5 - a) * etaSq τ
  have hdetU : 0 < U.1.det := by
    rw [Matrix.det_fin_two, hU10, mul_zero, sub_zero]; exact mul_pos hU00 hU11
  have hslash : (g ∣[(1 : ℤ)] γ) = c • ((f ∣[(1 : ℤ)] σ) ∣[(1 : ℤ)] U) := by
    rw [hg, SL_smul_slash, ModularForm.SL_slash, ← SlashAction.slash_mul]
    have hd' : M * (Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) =
        (Matrix.SpecialLinearGroup.toGL
          ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) σ)) * U := hdecomp
    rw [hd', SlashAction.slash_mul, ModularForm.SL_slash]
  have hU_eq : c • ((f ∣[(1 : ℤ)] σ) ∣[(1 : ℤ)] U) =
      fun τ : ℍ ↦ (c * (U 1 1 : ℂ)⁻¹) * (f ∣[(1 : ℤ)] σ) (U • τ) := by
    ext τ
    rw [Pi.smul_apply, smul_eq_mul, ModularForm.slash_def]
    dsimp only
    rw [show UpperHalfPlane.σ U = ContinuousAlgEquiv.refl ℝ ℂ by simp [UpperHalfPlane.σ, hdetU],
      ContinuousAlgEquiv.refl_apply, show denom U τ = (U 1 1 : ℂ) by simp [UpperHalfPlane.denom, hU10],
      _root_.zpow_neg_one, sub_self, zpow_zero, mul_one]; ring
  rw [hslash, hU_eq]
  exact isBoundedAtImInfty_const_mul
    ((rrMono5_SL2Z_slash_bdd ha σ).comp_tendsto (tendsto_upperTriangular_smul hU10 hU00 hU11))

/-- **Scaled Cusp Boundedness**: for any `r ≥ 1`, `a ≤ 5`, and `γ ∈ SL(2, ℤ)`,
`(fun τ ↦ g(r τ)^a h(r τ)^(5 - a) η(r τ)^2) ∣[1] γ` is bounded at `i∞`. -/
theorem rrMono5_scale_slash_bdd (r : ℕ) [NeZero r] {a : ℕ} (ha : a ≤ 5) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty
      ((fun τ : ℍ ↦ rrG (scaleH r τ) ^ a * rrH (scaleH r τ) ^ (5 - a) * etaSq (scaleH r τ))
        ∣[(1 : ℤ)] γ) := by
  obtain ⟨σ, U, hU10, hU00, hU11, hdecomp⟩ := exists_SL2_upperTriangular_decomp r γ
  have h00_pos : 0 < U 0 0 := by
    rw [hU00]; exact Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne r)))
  have h11_pos : 0 < U 1 1 := by
    rw [hU11]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ by
      have := Nat.mul_div_cancel' (Nat.gcd_dvd_left r (γ 1 0).natAbs)
      rw [h0, mul_zero] at this; exact NeZero.ne r this.symm)
  have hdet_pos : 0 < (scaleMatGL r).1.det := by
    simp [scaleMatGL, Matrix.det_fin_two, Nat.pos_of_ne_zero (NeZero.ne r)]
  refine rrMono5_decomp_bdd ha γ σ (scaleMatGL r) U 1 _ ?_ hU10 h00_pos h11_pos hdecomp
  ext τ
  rw [one_smul, ModularForm.slash_def]
  dsimp only
  have hsc : scaleMatGL r • τ = scaleH r τ := by
    apply UpperHalfPlane.ext; rw [UpperHalfPlane.coe_smul_of_det_pos hdet_pos]
    simp [scaleMatGL, UpperHalfPlane.num, UpperHalfPlane.denom, scaleH]
  rw [show UpperHalfPlane.σ (scaleMatGL r) = ContinuousAlgEquiv.refl ℝ ℂ by
      simp [UpperHalfPlane.σ, hdet_pos],
    ContinuousAlgEquiv.refl_apply, hsc,
    show denom (scaleMatGL r) τ = 1 by simp [scaleMatGL, UpperHalfPlane.denom]]
  simp

/-- Matrix decomposition for half-shift: `[[2, 1], [0, 2]] * γ = σ * U` with `σ ∈ SL(2, ℤ)` and
upper-triangular `U` (`U 1 0 = 0`, `U 0 0 > 0`, `U 1 1 > 0`). -/
private lemma exists_SL2_upperTriangular_decomp_half (γ : SL(2, ℤ)) :
    let M0 : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ℝ), 1; 0, 2]
      (by rw [Matrix.det_fin_two]; norm_num)
    ∃ (σ : SL(2, ℤ)) (U : GL (Fin 2) ℝ),
      U 1 0 = 0 ∧ 0 < U 0 0 ∧ 0 < U 1 1 ∧ M0 * mapGL ℝ γ = mapGL ℝ σ * U := by
  intro M0
  let p0 : ℤ := 2 * γ 0 0 + γ 1 0
  let q0 : ℤ := 2 * γ 1 0
  let g : ℕ := Int.gcd p0 q0
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
    have hgp := Int.gcd_eq_zero_iff.mp h0
    have hdet := γ.2; rw [Matrix.det_fin_two] at hdet
    rw [show γ 1 0 = 0 by omega, show γ 0 0 = 0 by omega] at hdet; norm_num at hdet
  let p : ℤ := p0 / g
  let q : ℤ := q0 / g
  have hp_eq : (g : ℤ) * p = p0 := Int.mul_ediv_cancel' (Int.gcd_dvd_left p0 q0)
  have hq_eq : (g : ℤ) * q = q0 := Int.mul_ediv_cancel' (Int.gcd_dvd_right p0 q0)
  have hcop : IsCoprime p q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h1 : Int.gcd ((g : ℤ) * p) ((g : ℤ) * q) = g * Int.gcd p q := by
      simp [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_left]
    rw [hp_eq, hq_eq] at h1
    exact (Nat.eq_of_mul_eq_mul_left hg_pos (by simpa [g] using h1)).symm
  obtain ⟨v, u', hbez⟩ := hcop
  let σ : SL(2, ℤ) := ⟨!![p, -u'; q, v], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hbez⟩
  let r0 : ℤ := 2 * γ 0 1 + γ 1 1
  let s0 : ℤ := 2 * γ 1 1
  let u01 : ℤ := v * r0 + u' * s0
  let u11 : ℤ := -q * r0 + p * s0
  have hu11_mul : (g : ℤ) * u11 = 4 := by
    have hdet := γ.2; rw [Matrix.det_fin_two] at hdet
    have h1 : (g : ℤ) * u11 = p0 * s0 - q0 * r0 := by
      change (g : ℤ) * (-q * r0 + p * s0) = p0 * s0 - q0 * r0
      linear_combination s0 * hp_eq - r0 * hq_eq
    dsimp only [p0, q0, r0, s0] at h1; linear_combination h1 + 4 * hdet
  have hu11_pos : (0 : ℝ) < (u11 : ℝ) := by
    have : (0 : ℤ) < u11 := by have : (0 : ℤ) < g := Int.natCast_pos.mpr hg_pos; nlinarith
    exact_mod_cast this
  have hgR_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  let U : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(g : ℝ), (u01 : ℝ); 0, (u11 : ℝ)]
      (by rw [Matrix.det_fin_two]; simp [(mul_pos hgR_pos hu11_pos).ne'])
  refine ⟨σ, U, by simp [U], by simp [U, hgR_pos], by simp [U, hu11_pos], ?_⟩
  rw [Units.ext_iff, Units.val_mul, Units.val_mul]; ext i j
  change (((!![(2 : ℝ), 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) * (γ.1.map (Int.castRingHom ℝ))) i j) =
    (((σ.1.map (Int.castRingHom ℝ)) *
      (!![(g : ℝ), (u01 : ℝ); 0, (u11 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)) i j)
  have hpR : (g : ℝ) * (p : ℝ) = 2 * (γ 0 0 : ℝ) + (γ 1 0 : ℝ) := by exact_mod_cast hp_eq
  have hqR : (g : ℝ) * (q : ℝ) = 2 * (γ 1 0 : ℝ) := by exact_mod_cast hq_eq
  have hbezR : (v : ℝ) * (p : ℝ) + (u' : ℝ) * (q : ℝ) = 1 := by exact_mod_cast hbez
  fin_cases i <;> fin_cases j <;> simp [σ, Matrix.mul_apply, Fin.sum_univ_two, u01, u11, r0, s0]
  · linear_combination -hpR
  · linear_combination -(2 * (γ 0 1 : ℝ) + (γ 1 1 : ℝ)) * hbezR
  · linear_combination -hqR
  · linear_combination -(2 * (γ 1 1 : ℝ)) * hbezR

/-- **Half-Shift Cusp Boundedness**: for any `a ≤ 5` and `γ ∈ SL(2, ℤ)`,
`(fun τ ↦ g(τ + 1/2)^a h(τ + 1/2)^(5 - a) η(τ + 1/2)^2) ∣[1] γ` is bounded at `i∞`. -/
theorem rrMono5_half_slash_bdd {a : ℕ} (ha : a ≤ 5) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty
      ((fun τ : ℍ ↦ rrG (shiftHalfH τ) ^ a * rrH (shiftHalfH τ) ^ (5 - a) * etaSq (shiftHalfH τ))
        ∣[(1 : ℤ)] γ) := by
  let M0 : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ℝ), 1; 0, 2]
    (by rw [Matrix.det_fin_two]; norm_num)
  obtain ⟨σ, U, hU10, hU00, hU11, hdecomp⟩ := exists_SL2_upperTriangular_decomp_half γ
  have hdetM0 : 0 < M0.1.det := by simp [M0, Matrix.det_fin_two]
  refine rrMono5_decomp_bdd ha γ σ M0 U 2 _ ?_ hU10 hU00 hU11 hdecomp
  ext τ
  rw [Pi.smul_apply, smul_eq_mul, ModularForm.slash_def]
  dsimp only
  have hsc : M0 • τ = shiftHalfH τ := by
    apply UpperHalfPlane.ext; rw [UpperHalfPlane.coe_smul_of_det_pos hdetM0]
    simp [M0, UpperHalfPlane.num, UpperHalfPlane.denom, shiftHalfH]; ring
  rw [show UpperHalfPlane.σ M0 = ContinuousAlgEquiv.refl ℝ ℂ by simp [UpperHalfPlane.σ, hdetM0],
    ContinuousAlgEquiv.refl_apply, hsc, show denom M0 τ = 2 by simp [M0, UpperHalfPlane.denom]]
  simp; field_simp

end CuspBounds

end LostNotebook.FortyIdentities.SturmP237
