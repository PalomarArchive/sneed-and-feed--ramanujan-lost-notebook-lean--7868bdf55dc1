/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm
public import LostNotebook.Wave3.SturmModular.ZTrunc
public import LostNotebook.Wave3.SturmModular.CotangentEngine
public import LostNotebook.Wave3.UchimuraLambert.LambertP47
public import LostNotebook.Wave3.SchlafliCore
public import LostNotebook.ContinuedFractions.RogersRamanujanCF.Core

/-!
# Wave 3B Modular-Sturm Lambert Identities (`LN_p048_qs_01`, `LN_p048_qs_02`, `LN_p053_qs_leg2`)

Proves the level-5 orthogonal Lambert pair (`LN_p048_qs_01`, `LN_p048_qs_02`) and the level-7
cube-root Legendre–Lambert identity (`LN_p053_qs_leg2`), and exports shared level-7 modular-basis
and truncated-series helpers reused by `SturmLambertLeg1`.
-/

@[expose] public section

open PowerSeries Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm EisensteinSeries
open UpperHalfPlane hiding I
open scoped CongruenceSubgroup MatrixGroups Manifold Real Topology
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.UchimuraLambert
open LostNotebook.Wave3.SchlafliCore LostNotebook.Wave3.SturmModular

namespace LostNotebook.Wave3.SturmLambert

/-! ### Shared Power-Series, Cyclotomic, Divisor & Modular Helpers -/

private lemma coeff_ofNat_mul {R : Type*} [CommRing R] (c : ℕ) [c.AtLeastTwo] (f : R⟦X⟧) (n : ℕ) :
    (OfNat.ofNat c * f).coeff n = OfNat.ofNat c * f.coeff n := by
  rw [← map_ofNat PowerSeries.C c, PowerSeries.coeff_C_mul]

private lemma map_lambertProg_int (R : Type*) [CommRing R] (a b : ℕ) (hb : 0 < b) :
    PowerSeries.map (Int.castRingHom R) (lambertProg (R := ℤ) a b a b) =
      lambertProg (R := R) a b a b := by
  unfold lambertProg; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (1 - (X : ℤ⟦X⟧) ^ (a * n + b)).constantCoeff = 1 := by
    simp [zero_pow (by omega : a * n + b ≠ 0)]
  rw [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc,
    map_sub, map_one, map_pow, PowerSeries.map_X]

private lemma constantCoeff_lambertProg_zero (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (lambertProg (R := ℤ) a b a b).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, lambertProg,
    coeff_psSum_eq_sum (N := 1)
      (fun n d hd ↦ by
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_right]
        have := Nat.le_mul_of_pos_left n ha; omega) (by decide)]
  simp [PowerSeries.coeff_X_pow_mul', show ¬ b ≤ 0 by omega]

private lemma map_expand_int_complex (d : ℕ) (hd : d ≠ 0) (f : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom ℂ) (f.expand d hd) =
      (PowerSeries.map (Int.castRingHom ℂ) f).expand d hd := by
  ext n; by_cases h : d ∣ n
  · obtain ⟨q, rfl⟩ := h; simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd d hd _ h]

private lemma coeff_geomZ (m : ℕ) (hm : 0 < m) {N : ℕ} (hN : 0 < N) :
    ((X : ℤ⟦X⟧) ^ m * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ m) 1).coeff N =
      if m ∣ N then 1 else 0 := by
  have hc := congrArg (PowerSeries.coeff N)
    (show PowerSeries.map (Int.castRingHom ℂ) ((X : ℤ⟦X⟧) ^ m *
        PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ m) 1) = geomC 1 m by
      have hcc : (1 - (X : ℤ⟦X⟧) ^ m).constantCoeff = 1 := by simp [zero_pow hm.ne']
      rw [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc,
        map_sub, map_one, map_pow, PowerSeries.map_X]; simp [geomC])
  rw [PowerSeries.coeff_map, coeff_geomC 1 hm, one_pow] at hc
  exact Int.cast_injective (α := ℂ) (by simpa [hN.ne'] using hc)

private lemma exp_two_pi_I_div_pow (p : ℕ) (hp : p ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ p = 1 := by
  rw [← Complex.exp_nat_mul]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [show (p : ℂ) * (2 * ↑Real.pi * Complex.I / (p : ℂ)) = 2 * ↑Real.pi * Complex.I by field_simp [hpC]]
  exact Complex.exp_two_pi_mul_I

private lemma exp_two_pi_I_div_ne_one (p : ℕ) (hp : 2 < p) :
    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ≠ 1 := by
  intro h; have him := congrArg Complex.im h
  rw [show (2 * ↑Real.pi * Complex.I / (p : ℂ)) = ↑(2 * Real.pi / (p : ℝ)) * Complex.I by
    push_cast; ring, Complex.exp_mul_I] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, mul_one, zero_add, add_zero] at him
  have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlt : 2 * Real.pi / (p : ℝ) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt).ne' him

private lemma sum_divisors_dvd_mul (p N : ℕ) (hp : 0 < p) (hN : 0 < N) :
    ∑ k ∈ N.divisors, (if p ∣ k then (k : ℂ) else 0) =
      if p ∣ N then (p : ℂ) * ((ArithmeticFunction.sigma 1 (N / p) : ℕ) : ℂ) else 0 := by
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd, ← Finset.sum_filter, ArithmeticFunction.sigma_apply]
    simp only [pow_one, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_bij (fun k _ ↦ k / p)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Nat.mem_divisors] at hk
        refine Nat.mem_divisors.mpr ⟨?_, (Nat.div_pos (Nat.le_of_dvd hN hd) hp).ne'⟩
        obtain ⟨m, hm⟩ := hk.1.1; obtain ⟨t, ht⟩ := hk.2
        refine ⟨m, ?_⟩; rw [ht, mul_assoc] at hm
        rw [ht, Nat.mul_div_cancel_left _ hp, hm, Nat.mul_div_cancel_left _ hp])
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        simp only [Finset.mem_filter] at hk₁ hk₂
        rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, h])
      (fun q hq ↦ by
        obtain ⟨hqd, _⟩ := Nat.mem_divisors.mp hq
        exact ⟨p * q, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨by have := Nat.mul_dvd_mul_left p hqd; rwa [Nat.mul_div_cancel' hd] at this, hN.ne'⟩,
          dvd_mul_right p q⟩, Nat.mul_div_cancel_left q hp⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_filter] at hk
        exact_mod_cast (Nat.mul_div_cancel' hk.2).symm)
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun hpk ↦
      hd (Nat.dvd_trans hpk (Nat.dvd_of_mem_divisors hk))

private lemma coeff_ellE_expand (p : ℕ) (hp : p ≠ 0) {N : ℕ} (hN : 0 < N) :
    (ellE.expand p hp).coeff N =
      if p ∣ N then ((ArithmeticFunction.sigma 1 (N / p) : ℕ) : ℂ) else 0 := by
  by_cases hd : p ∣ N
  · obtain ⟨q, hq⟩ := hd
    have hq0 : q ≠ 0 := fun h ↦ by subst h; simp at hq; omega
    rw [ite_eq_left ⟨q, hq⟩, hq, PowerSeries.coeff_expand_mul,
      Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hp), coeff_ellE_eq_sigma, ite_eq_right hq0]
  · rw [ite_eq_right hd, PowerSeries.coeff_expand_of_not_dvd p hp _ hd]

lemma qExp_sum_gamma0 {N : ℕ} {k : ℤ} {ι : Type*} (s : Finset ι)
    (f : ι → ModularForm (CongruenceSubgroup.Gamma0 N) k) :
    qExpansion 1 ((∑ i ∈ s, f i : ModularForm (CongruenceSubgroup.Gamma0 N) k) : ℍ → ℂ) =
      ∑ i ∈ s, qExpansion 1 (f i : ℍ → ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simp [UpperHalfPlane.qExpansion_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simpa [FunLike.coe_add] using
      ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma0 N) (f a) (∑ i ∈ s, f i)

/-! ### Section 1: Book p. 48 Orthogonal Level-5 Lambert Pair (`LN_p048_qs_01`, `LN_p048_qs_02`) -/

section Level5LambertP48

private def leg5 (n : ℕ) : ℤ := match n % 5 with | 1 | 4 => 1 | 2 | 3 => -1 | _ => 0

private noncomputable def leg5Weight2 (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else -5 * ∑ d ∈ n.divisors, (leg5 d : R) * (d : R)

private lemma qDeriv_qPochhammerInf_mod5 {r : ℕ} (hr : 0 < r) (hr5 : r < 5) :
    qDeriv (qPochhammerInf ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5)) =
      -(qPochhammerInf ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) *
        PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ d ∈ n.divisors, if d % 5 = r then (d : ℤ) else 0) := by
  set P := qPochhammerInf ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5)
  have hfin : ∀ M : ℕ, qDeriv (qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M) =
      -(qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M *
        ∑ j ∈ Finset.range M, ((5 * j + r : ℕ) : ℤ) • ((X : ℤ⟦X⟧) ^ (5 * j + r) *
          PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (5 * j + r)) 1)) := by
    intro M; induction M with
    | zero => simp [qPochhammer]
    | succ M ih =>
      set f := qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M; set k := 5 * M + r
      have hfac : qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) (M + 1) = f * (1 - (X : ℤ⟦X⟧) ^ k) := by
        rw [qPochhammer_succ, ← pow_mul, ← pow_add]; congr 2; ring
      have hinv : (1 - (X : ℤ⟦X⟧) ^ k) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ k) 1 = 1 :=
        mul_invOfUnit_of_eq_one (by simp [zero_pow (by omega : k ≠ 0)])
      have hqsub : qDeriv (1 - (X : ℤ⟦X⟧) ^ k) = -(((k : ℕ) : ℤ) • (X : ℤ⟦X⟧) ^ k) := by
        ext n; simp only [qDeriv, map_sub, map_neg, map_zsmul, PowerSeries.coeff_mk,
          PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        split_ifs <;> simp_all
      rw [hfac, qDeriv_mul, ih, hqsub, Finset.sum_range_succ]
      simp only [zsmul_eq_mul, Int.cast_natCast]
      linear_combination (f * ((k : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ k)) * hinv
  ext d
  have hd_eq : ∀ j M, j < M → (qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M).coeff j = P.coeff j :=
    fun j M hM ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf (by simp) hM
  set M := d + 1
  rw [show (qDeriv P).coeff d = (qDeriv (qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M)).coeff d by
    simp [qDeriv, hd_eq d M (by omega)], hfin M, map_neg, map_neg]
  congr 1
  refine coeff_mul_eq_of_forall_coeff_eq (fun j hj ↦ hd_eq j M (by omega)) fun j hj ↦ ?_
  rw [map_sum, PowerSeries.coeff_mk]
  cases j with
  | zero =>
    rw [ite_eq_left rfl]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_zsmul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]
  | succ j =>
    set N := j + 1; have hN : 0 < N := Nat.succ_pos j
    rw [ite_eq_right hN.ne', ← Finset.sum_filter]
    have hfilt : ∑ i ∈ Finset.range M, (((5 * i + r : ℕ) : ℤ) •
        ((X : ℤ⟦X⟧) ^ (5 * i + r) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (5 * i + r)) 1)).coeff N =
        ∑ i ∈ (Finset.range M).filter (fun i ↦ (5 * i + r) ∣ N), ((5 * i + r : ℕ) : ℤ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul, coeff_geomZ (5 * i + r) (by omega) hN, zsmul_eq_mul, Int.cast_id]
      split_ifs <;> ring
    rw [hfilt]
    exact Finset.sum_bij (fun i _ ↦ 5 * i + r)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hi.2, hN.ne'⟩, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Nat.mem_divisors] at hk
        refine ⟨k / 5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · have := Nat.le_of_dvd hN hk.1.1; omega
        · rw [show 5 * (k / 5) + r = k by omega]; exact hk.1.1
        · omega)
      (fun _ _ ↦ rfl)

private theorem leg5Weight2_mul_eulerProdPow_five :
    leg5Weight2 ℤ * eulerProdPow ℤ 5 = (eulerProd ℤ) ^ 5 := by
  set G := rogersG ℤ; set H := rogersH ℤ; set R := rogersCF ℤ
  set A1 := qPochhammerInf (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 5)
  set A2 := qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 5)
  set A3 := qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) ((X : ℤ⟦X⟧) ^ 5)
  set A4 := qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) ((X : ℤ⟦X⟧) ^ 5)
  have h1 : G * (A1 * A4) = 1 := rogersG_mul_denom ℤ
  have h2 : H * (A2 * A3) = 1 := rogersH_mul_denom ℤ
  have hRG : R * (A2 * A3) = A1 * A4 := (isUnit_rogersG ℤ).mul_left_cancel (by
    linear_combination (A2 * A3) * rogersCF_eq_rogersH_div_rogersG ℤ + h2 - h1)
  let S (r : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n ↦
    if n = 0 then 0 else ∑ d ∈ n.divisors, if d % 5 = r then (d : ℤ) else 0
  have hS1 : qDeriv A1 = -(A1 * S 1) := by simpa [A1, S] using qDeriv_qPochhammerInf_mod5 (r := 1) (by decide) (by decide)
  have hS2 : qDeriv A2 = -(A2 * S 2) := qDeriv_qPochhammerInf_mod5 (by decide) (by decide)
  have hS3 : qDeriv A3 = -(A3 * S 3) := qDeriv_qPochhammerInf_mod5 (by decide) (by decide)
  have hS4 : qDeriv A4 = -(A4 * S 4) := qDeriv_qPochhammerInf_mod5 (by decide) (by decide)
  have hqR' : qDeriv R = R * (S 2 + S 3 - S 1 - S 4) := by
    have hd := congrArg qDeriv hRG
    rw [qDeriv_mul, qDeriv_mul, qDeriv_mul, hS1, hS2, hS3, hS4] at hd
    exact ((isUnit_qPochhammerInf (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 5) (by simp)).mul
      (isUnit_qPochhammerInf (a := (X : ℤ⟦X⟧) ^ 3) (q := (X : ℤ⟦X⟧) ^ 5) (by simp))).mul_right_cancel
      (by linear_combination hd + (S 1 + S 4) * hRG)
  have hqXR5 : qDeriv (X * R ^ 5) = X * R ^ 5 * leg5Weight2 ℤ := by
    have hpow : qDeriv (R ^ 5) = (5 : ℤ) • (R ^ 4 * qDeriv R) := by
      have h1 : ∀ k : ℕ, qDeriv (R ^ (k + 1)) = ((k + 1 : ℕ) : ℤ) • (R ^ k * qDeriv R) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, qDeriv_mul, ih, pow_succ]; simp only [zsmul_eq_mul]; push_cast; ring
      exact h1 4
    have h15 : 1 + (5 : ℤ) • (S 2 + S 3 - S 1 - S 4) = leg5Weight2 ℤ := by
      ext n; cases n with
      | zero => simp [S, leg5Weight2]
      | succ n =>
        rw [map_add, map_zsmul, map_sub, map_sub, map_add]
        simp only [S, leg5Weight2, PowerSeries.coeff_mk,
          PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add, zsmul_eq_mul, Int.cast_id]
        have hsum : ∑ d ∈ (n + 1).divisors, leg5 d * (d : ℤ) =
            (∑ d ∈ (n + 1).divisors, if d % 5 = 1 then (d : ℤ) else 0) +
            (∑ d ∈ (n + 1).divisors, if d % 5 = 4 then (d : ℤ) else 0) -
            (∑ d ∈ (n + 1).divisors, if d % 5 = 2 then (d : ℤ) else 0) -
            (∑ d ∈ (n + 1).divisors, if d % 5 = 3 then (d : ℤ) else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          unfold leg5; have : d % 5 < 5 := Nat.mod_lt d (by decide)
          interval_cases (d % 5) <;> norm_num
        rw [hsum]; ring
    rw [qDeriv_mul, qDeriv_X, hpow, hqR', ← h15]; simp only [zsmul_eq_mul]; ring
  have hmain := qDeriv_X_mul_rogersCF_pow_five (R := ℤ)
  rw [hqXR5] at hmain
  have hR5U : IsUnit (R ^ 5) := (isUnit_of_constantCoeff_eq_one (by simp [R])).pow 5
  exact mul_X_cancel (hR5U.mul_left_cancel (by dsimp only [R] at hmain ⊢; linear_combination hmain))

/-- The two core Book p. 48 identities over `ℤ⟦X⟧` via `ellS_cyclic_sq` at `ζ₅`. -/
private theorem lambert_p048_pair_int :
    let L1 : ℤ⟦X⟧ := lambertProg 5 1 5 1 - lambertProg 5 4 5 4
    let L2 : ℤ⟦X⟧ := lambertProg 5 2 5 2 - lambertProg 5 3 5 3
    (rogersG ℤ) ^ 3 * (eulerProdPow ℤ 5) ^ 2 = (rogersH ℤ) ^ 2 * (1 + 3 * L1 + L2) ∧
    X * (rogersH ℤ) ^ 3 * (eulerProdPow ℤ 5) ^ 2 = (rogersG ℤ) ^ 2 * (L1 - 3 * L2) := by
  intro L1 L2
  set U : ℤ⟦X⟧ := 1 + 3 * L1 + L2; set V : ℤ⟦X⟧ := L1 - 3 * L2
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hz5 : z ^ 5 = 1 := by simpa [z] using exp_two_pi_I_div_pow 5 (by decide)
  have hz_ne1 : z ≠ 1 := by simpa [z] using exp_two_pi_I_div_ne_one 5 (by decide)
  have hcyclo : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 :=
    (mul_eq_zero.mp (show (z - 1) * _ = 0 by linear_combination hz5)).resolve_left (sub_ne_zero.mpr hz_ne1)
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_pow (by decide)] at hz5; exact zero_ne_one hz5
  have hz2_ne1 : z ^ 2 ≠ 1 := fun h ↦ hz_ne1 (by linear_combination hz5 - z * (z ^ 2 + 1) * h)
  have hz4_ne1 : z ^ 4 ≠ 1 := fun h ↦ hz_ne1 (by linear_combination hz5 - z * h)
  have hinv1 : z⁻¹ = z ^ 4 := by field_simp [hz0]; exact hz5.symm
  have hinv2 : (z ^ 2)⁻¹ = z ^ 3 := by field_simp [hz0]; exact hz5.symm
  have hinv4 : (z ^ 4)⁻¹ = z := by field_simp [hz0]; exact hz5.symm
  have hz_pow_mod (k : ℕ) : z ^ k = z ^ (k % 5) := by
    conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, hz5, one_pow, one_mul]
  set a : ℂ := z - z ^ 4; set b : ℂ := z ^ 2 - z ^ 3; set s5 : ℂ := z + z ^ 4 - z ^ 2 - z ^ 3
  have hs5_sq : s5 ^ 2 = 5 := by dsimp only [s5]; linear_combination (z ^ 3 - 2 * z ^ 2 - z + 4) * hz5 - hcyclo
  have hs5_ne : s5 ≠ 0 := fun h ↦ by rw [h, zero_pow (by decide)] at hs5_sq; norm_num at hs5_sq
  have ht1 : (1 + z) / (2 * (1 - z)) = (3 * a + b) / 10 := by
    field_simp [sub_ne_zero.mpr hz_ne1.symm]; dsimp only [a, b]; linear_combination -6 * hz5 + 4 * hcyclo
  have ht2 : (1 + z ^ 2) / (2 * (1 - z ^ 2)) = (-a + 3 * b) / 10 := by
    field_simp [sub_ne_zero.mpr hz2_ne1.symm]; dsimp only [a, b]; linear_combination (2 * z - 6) * hz5 + 4 * hcyclo
  have ht4 : (1 + z ^ 4) / (2 * (1 - z ^ 4)) = -(3 * a + b) / 10 := by
    field_simp [sub_ne_zero.mpr hz4_ne1.symm]; dsimp only [a, b]
    linear_combination (6 * z ^ 3 + 2 * z ^ 2 - 2 * z - 6) * hz5 + 4 * hcyclo
  have hmL (r : ℕ) (hr : 0 < r) : PowerSeries.map (Int.castRingHom ℂ) (lambertProg (R := ℤ) 5 r 5 r) =
      lambertProg 5 r 5 r := map_lambertProg_int ℂ 5 r hr
  have hcL (r : ℕ) (hr : 0 < r) (hr5 : r < 5) (d : ℕ) : (lambertProg (R := ℂ) 5 r 5 r).coeff d =
      if d = 0 then 0 else ∑ k ∈ d.divisors, if k % 5 = r then (1 : ℂ) else 0 := coeff_lambertProg_diag hr hr5
  set c1 : ℂ := (a + 7 * b) / 10; set c2 : ℂ := (-7 * a + b) / 10
  have hS1_eq : ellS z + ellS (z ^ 2) + ellS (z ^ 2) =
      PowerSeries.C c1 * PowerSeries.map (Int.castRingHom ℂ) U -
      PowerSeries.C c2 * PowerSeries.map (Int.castRingHom ℂ) V := by
    ext d; cases d with
    | zero =>
      simp only [U, V, L1, L2, map_add, map_sub, map_mul, map_one, map_ofNat, hmL 1 (by decide),
        hmL 2 (by decide), hmL 3 (by decide), hmL 4 (by decide), coeff_ofNat_mul 3,
        PowerSeries.coeff_C_mul, coeff_ellS_zero, PowerSeries.coeff_one, ↓reduceIte,
        hcL 1 (by decide) (by decide), hcL 2 (by decide) (by decide),
        hcL 3 (by decide) (by decide), hcL 4 (by decide) (by decide), ht1, ht2]
      dsimp only [c1]; ring
    | succ d =>
      set N := d + 1; have hN : 0 < N := Nat.succ_pos d
      simp only [U, V, L1, L2, map_add, map_sub, map_mul, map_one, map_ofNat, hmL 1 (by decide),
        hmL 2 (by decide), hmL 3 (by decide), hmL 4 (by decide), coeff_ofNat_mul 3,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_one, ite_eq_right hN.ne', coeff_ellS_pos _ hN,
        hcL 1 (by decide) (by decide), hcL 2 (by decide) (by decide),
        hcL 3 (by decide) (by decide), hcL 4 (by decide) (by decide), hinv1, hinv2,
        mul_add, mul_sub, mul_zero, zero_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, hz_pow_mod k, hz_pow_mod (4 * k),
        hz_pow_mod (2 * k), hz_pow_mod (3 * k), Nat.mul_mod 4 k 5, Nat.mul_mod 2 k 5, Nat.mul_mod 3 k 5]
      dsimp only [c1, c2, a, b]; have : k % 5 < 5 := Nat.mod_lt k (by decide)
      interval_cases (k % 5) <;> norm_num <;> ring
  have hS2_eq : ellS (z ^ 2) + ellS (z ^ 4) + ellS (z ^ 4) =
      PowerSeries.C c2 * PowerSeries.map (Int.castRingHom ℂ) U +
      PowerSeries.C c1 * PowerSeries.map (Int.castRingHom ℂ) V := by
    ext d; cases d with
    | zero =>
      simp only [U, V, L1, L2, map_add, map_sub, map_mul, map_one, map_ofNat, hmL 1 (by decide),
        hmL 2 (by decide), hmL 3 (by decide), hmL 4 (by decide), coeff_ofNat_mul 3,
        PowerSeries.coeff_C_mul, coeff_ellS_zero, PowerSeries.coeff_one, ↓reduceIte,
        hcL 1 (by decide) (by decide), hcL 2 (by decide) (by decide),
        hcL 3 (by decide) (by decide), hcL 4 (by decide) (by decide), ht2, ht4]
      dsimp only [c2]; ring
    | succ d =>
      set N := d + 1; have hN : 0 < N := Nat.succ_pos d
      simp only [U, V, L1, L2, map_add, map_sub, map_mul, map_one, map_ofNat, hmL 1 (by decide),
        hmL 2 (by decide), hmL 3 (by decide), hmL 4 (by decide), coeff_ofNat_mul 3,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_one, ite_eq_right hN.ne', coeff_ellS_pos _ hN,
        hcL 1 (by decide) (by decide), hcL 2 (by decide) (by decide),
        hcL 3 (by decide) (by decide), hcL 4 (by decide) (by decide), hinv2, hinv4,
        mul_add, mul_sub, mul_zero, zero_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, hz_pow_mod k, hz_pow_mod (4 * k),
        hz_pow_mod (2 * k), hz_pow_mod (3 * k), Nat.mul_mod 4 k 5, Nat.mul_mod 2 k 5, Nat.mul_mod 3 k 5]
      dsimp only [c1, c2, a, b]; have : k % 5 < 5 := Nat.mod_lt k (by decide)
      interval_cases (k % 5) <;> norm_num <;> ring
  have hcyc1 := ellS_cyclic_sq (u := z) (v := z ^ 2) (w := z ^ 2) (by linear_combination hz5)
    hz_ne1 hz2_ne1 hz2_ne1
  have hcyc2 := ellS_cyclic_sq (u := z ^ 2) (v := z ^ 4) (w := z ^ 4)
    (by linear_combination (z ^ 5 + 1) * hz5) hz2_ne1 hz4_ne1 hz4_ne1
  have hD4 : ellD (z ^ 4) = ellD z := by
    rw [← hinv1]; ext d; cases d with
    | zero =>
      rw [coeff_ellD_zero, coeff_ellD_zero]
      field_simp [hz0, sub_ne_zero.mpr hz_ne1.symm,
        sub_ne_zero.mpr fun h ↦ hz_ne1 (inv_eq_one.mp h.symm)]; ring
    | succ d =>
      rw [coeff_ellD_pos _ (Nat.succ_pos d), coeff_ellD_pos _ (Nat.succ_pos d), inv_inv]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hD4] at hcyc2
  have hc_sum : c1 ^ 2 + c2 ^ 2 = -(5 / 2 : ℂ) := by
    dsimp only [c1, c2, a, b]; linear_combination (z ^ 3 / 2 + z / 2 - 2) * hz5 + (1 / 2) * hcyclo
  have hc_diff : c1 ^ 2 - c2 ^ 2 = s5 / 5 := by
    dsimp only [c1, c2, a, b, s5]; linear_combination (-(12 / 25) * z ^ 3 + (7 / 25) * z ^ 2 + (1 / 5) * z) * hz5
  have hc_prod : c1 * c2 = 11 * s5 / 20 := by
    dsimp only [c1, c2, a, b, s5]; linear_combination (-(7 / 100) * z ^ 3 - (12 / 25) * z ^ 2 + (11 / 20) * z) * hz5
  have hd0_1 : z / (1 - z) ^ 2 = (z ^ 3 + z ^ 2 - 2) / 5 := by
    field_simp [sub_ne_zero.mpr hz_ne1.symm]; linear_combination -hz5 + hcyclo
  have hd0_2 : z ^ 2 / (1 - z ^ 2) ^ 2 = (-z ^ 3 - z ^ 2 - 3) / 5 := by
    field_simp [sub_ne_zero.mpr hz2_ne1.symm]; linear_combination (z ^ 2 + z - 2) * hz5 + hcyclo
  have hId1 : 4 * (U ^ 2 + V ^ 2) = 5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ := by
    apply powerSeries_eq_of_map_intCast_complex
    set UC := PowerSeries.map (Int.castRingHom ℂ) U; set VC := PowerSeries.map (Int.castRingHom ℂ) V
    have hLHS : (ellS z + ellS (z ^ 2) + ellS (z ^ 2)) ^ 2 +
        (ellS (z ^ 2) + ellS (z ^ 4) + ellS (z ^ 4)) ^ 2 =
        PowerSeries.C (-(5 / 2 : ℂ)) * (UC ^ 2 + VC ^ 2) := by
      rw [hS1_eq, hS2_eq]
      have : PowerSeries.C c1 ^ 2 + PowerSeries.C c2 ^ 2 = PowerSeries.C (-(5 / 2 : ℂ)) := by
        rw [sq, sq, ← map_mul, ← map_mul, ← map_add, ← sq, ← sq, hc_sum]
      linear_combination (UC ^ 2 + VC ^ 2) * this
    have hRHS : (PowerSeries.C (1 / 4 : ℂ) + ellD z + ellD (z ^ 2) + ellD (z ^ 2) - (6 : ℂ) • ellE) +
        (PowerSeries.C (1 / 4 : ℂ) + ellD (z ^ 2) + ellD z + ellD z - (6 : ℂ) • ellE) =
        PowerSeries.C (-(5 / 8 : ℂ)) * (5 * (eisensteinP ℂ).expand 5 (by decide) - eisensteinP ℂ) := by
      ext d; cases d with
      | zero =>
        have hP0 : (eisensteinP ℂ).coeff 0 = 1 := by
          rw [eisensteinP_eq_one_sub_24_ellE, map_sub, map_smul, coeff_ellE_eq_sigma]; simp
        have hP50 : ((eisensteinP ℂ).expand 5 (by decide)).coeff 0 = 1 := by
          simpa using (PowerSeries.coeff_expand_mul 5 (by decide) (eisensteinP ℂ) 0).trans hP0
        simp only [map_add, map_sub, map_smul, coeff_ofNat_mul 5, PowerSeries.coeff_C, ↓reduceIte,
          PowerSeries.coeff_C_mul, coeff_ellD_zero, coeff_ellE_eq_sigma, smul_eq_mul, hP0, hP50,
          hd0_1, hd0_2]; ring
      | succ d =>
        set N := d + 1; have hN : 0 < N := Nat.succ_pos d
        simp only [map_add, map_sub, map_smul, coeff_ofNat_mul 5, PowerSeries.coeff_C,
          ite_eq_right hN.ne', PowerSeries.coeff_C_mul, coeff_ellD_pos _ hN, coeff_ellE_eq_sigma,
          smul_eq_mul, hinv1, hinv2, eisensteinP_eq_one_sub_24_ellE, map_one, PowerSeries.coeff_one,
          coeff_ellE_expand 5 (by decide) hN]
        have hsig_split : ∑ k ∈ N.divisors, (k : ℂ) * (3 * (z ^ k + (z ^ 4) ^ k) + 3 * ((z ^ 2) ^ k + (z ^ 3) ^ k)) =
            15 * (if 5 ∣ N then 5 * ((ArithmeticFunction.sigma 1 (N / 5) : ℕ) : ℂ) else 0) -
              3 * ((ArithmeticFunction.sigma 1 N : ℕ) : ℂ) := by
          have hterm : ∀ k ∈ N.divisors,
              (k : ℂ) * (3 * (z ^ k + (z ^ 4) ^ k) + 3 * ((z ^ 2) ^ k + (z ^ 3) ^ k)) =
                15 * (if 5 ∣ k then (k : ℂ) else 0) - 3 * (k : ℂ) := fun k _ ↦ by
            rw [← pow_mul, ← pow_mul, ← pow_mul, hz_pow_mod k, hz_pow_mod (4 * k),
              hz_pow_mod (2 * k), hz_pow_mod (3 * k), Nat.mul_mod 4 k 5, Nat.mul_mod 2 k 5,
              Nat.mul_mod 3 k 5]
            simp only [Nat.dvd_iff_mod_eq_zero]
            have : k % 5 < 5 := Nat.mod_lt k (by decide)
            interval_cases (k % 5) <;> norm_num <;> first | (ring; done) | linear_combination 3 * (k : ℂ) * hcyclo
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            sum_divisors_dvd_mul 5 N (by decide) hN]
          simp [ArithmeticFunction.sigma_apply]
        have hsum_comb :
            (0 + ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k) +
              ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k) +
              ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k) -
              6 * ((ArithmeticFunction.sigma 1 N : ℕ) : ℂ)) +
            (0 + ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k) +
              ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k) +
              ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k) -
              6 * ((ArithmeticFunction.sigma 1 N : ℕ) : ℂ)) =
            (∑ k ∈ N.divisors, (k : ℂ) * (3 * (z ^ k + (z ^ 4) ^ k) + 3 * ((z ^ 2) ^ k + (z ^ 3) ^ k))) -
              12 * ((ArithmeticFunction.sigma 1 N : ℕ) : ℂ) := by
          have : ∑ k ∈ N.divisors, (k : ℂ) * (3 * (z ^ k + (z ^ 4) ^ k) + 3 * ((z ^ 2) ^ k + (z ^ 3) ^ k)) =
              3 * ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k) +
              3 * ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          linear_combination -this
        rw [hsum_comb, hsig_split]
        by_cases h5 : 5 ∣ N <;> simp [h5] <;> ring
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_expand_int_complex, map_eisensteinP_hom]
    have h8 : PowerSeries.C (-(5 / 2 : ℂ)) = PowerSeries.C (-(5 / 8 : ℂ)) * 4 := by
      rw [← map_ofNat PowerSeries.C 4, ← map_mul]; norm_num
    have hU : IsUnit (PowerSeries.C (-(5 / 8 : ℂ))) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]; norm_num
    exact hU.mul_left_cancel (by
      have heq : PowerSeries.C (-(5 / 2 : ℂ)) * (UC ^ 2 + VC ^ 2) =
          PowerSeries.C (-(5 / 8 : ℂ)) * (5 * (eisensteinP ℂ).expand 5 (by decide) - eisensteinP ℂ) := by
        rw [← hLHS, ← hRHS, hcyc1, hcyc2]
      linear_combination heq - (UC ^ 2 + VC ^ 2) * h8)
  have hId2 : U ^ 2 - 11 * U * V - V ^ 2 = leg5Weight2 ℤ := by
    apply powerSeries_eq_of_map_intCast_complex
    set UC := PowerSeries.map (Int.castRingHom ℂ) U; set VC := PowerSeries.map (Int.castRingHom ℂ) V
    have hLHS : (ellS z + ellS (z ^ 2) + ellS (z ^ 2)) ^ 2 -
        (ellS (z ^ 2) + ellS (z ^ 4) + ellS (z ^ 4)) ^ 2 =
        PowerSeries.C (s5 / 5) * (UC ^ 2 - 11 * UC * VC - VC ^ 2) := by
      rw [hS1_eq, hS2_eq]
      have h1 : PowerSeries.C c1 ^ 2 - PowerSeries.C c2 ^ 2 = PowerSeries.C (s5 / 5) := by
        rw [sq, sq, ← map_mul, ← map_mul, ← map_sub, ← sq, ← sq, hc_diff]
      have h2 : (4 : ℂ⟦X⟧) * PowerSeries.C c1 * PowerSeries.C c2 = 11 * PowerSeries.C (s5 / 5) := by
        rw [← map_ofNat PowerSeries.C 4, ← map_ofNat PowerSeries.C 11,
          ← map_mul, ← map_mul, ← map_mul, mul_assoc, hc_prod]; congr 1; ring
      linear_combination (UC ^ 2 - VC ^ 2) * h1 - UC * VC * h2
    have hRHS : (PowerSeries.C (1 / 4 : ℂ) + ellD z + ellD (z ^ 2) + ellD (z ^ 2) - (6 : ℂ) • ellE) -
        (PowerSeries.C (1 / 4 : ℂ) + ellD (z ^ 2) + ellD z + ellD z - (6 : ℂ) • ellE) =
        PowerSeries.C (s5 / 5) * PowerSeries.map (Int.castRingHom ℂ) (leg5Weight2 ℤ) := by
      ext d; cases d with
      | zero =>
        simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, leg5Weight2,
          PowerSeries.coeff_mk, ↓reduceIte, map_one, mul_one, coeff_ellD_zero, hd0_1, hd0_2]
        dsimp only [s5]; linear_combination -(1 / 5) * hcyclo
      | succ d =>
        set N := d + 1; have hN : 0 < N := Nat.succ_pos d
        simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, leg5Weight2,
          PowerSeries.coeff_mk, ite_eq_right hN.ne', coeff_ellD_pos _ hN, hinv1, hinv2,
          eq_intCast, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_sum, Int.cast_natCast,
          Int.cast_id]
        have hLHS_r :
            (((PowerSeries.C (1 / 4 : ℂ)).coeff N +
              ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k) +
              ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k) +
              ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k)) - ((6 : ℂ) • ellE).coeff N) -
            (((PowerSeries.C (1 / 4 : ℂ)).coeff N +
              ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k) +
              ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k) +
              ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k)) - ((6 : ℂ) • ellE).coeff N) =
            ∑ k ∈ N.divisors, (k : ℂ) * (((z ^ 2) ^ k + (z ^ 3) ^ k) - (z ^ k + (z ^ 4) ^ k)) := by
          simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; ring
        rw [hLHS_r, show s5 / 5 * (-(5 : ℂ) * ∑ k ∈ N.divisors, ((leg5 k : ℤ) : ℂ) * (k : ℂ)) =
            ∑ k ∈ N.divisors, -s5 * ((leg5 k : ℤ) : ℂ) * (k : ℂ) by
              rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← pow_mul, ← pow_mul, ← pow_mul, hz_pow_mod k, hz_pow_mod (4 * k),
          hz_pow_mod (2 * k), hz_pow_mod (3 * k), Nat.mul_mod 4 k 5, Nat.mul_mod 2 k 5, Nat.mul_mod 3 k 5]
        unfold leg5; dsimp only [s5]; have : k % 5 < 5 := Nat.mod_lt k (by decide)
        interval_cases (k % 5) <;> norm_num <;> ring
    have hU : IsUnit (PowerSeries.C (s5 / 5)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]
      exact isUnit_iff_ne_zero.mpr (div_ne_zero hs5_ne (by norm_num))
    simpa only [UC, VC, map_sub, map_mul, map_pow, map_ofNat] using hU.mul_left_cancel (by
      rw [← hLHS, ← hRHS, hcyc1, hcyc2])
  -- Uniqueness against `U_η = G^3/H^2 * f₅^2`, `V_η = q * H^3/G^2 * f₅^2`
  set G := rogersG ℤ; set H := rogersH ℤ; set f1 := eulerProd ℤ; set f5 := eulerProdPow ℤ 5
  set Uh : ℤ⟦X⟧ := G ^ 3 * f5 ^ 2 * (PowerSeries.invOfUnit H 1) ^ 2
  set Vh : ℤ⟦X⟧ := X * H ^ 3 * f5 ^ 2 * (PowerSeries.invOfUnit G 1) ^ 2
  have hGinv : G * PowerSeries.invOfUnit G 1 = 1 := mul_invOfUnit_of_eq_one (by simp [G])
  have hHinv : H * PowerSeries.invOfUnit H 1 = 1 := mul_invOfUnit_of_eq_one (by simp [H])
  have hGHf : G * H * f1 = f5 := rogersG_mul_rogersH_mul_eulerProd ℤ
  have hUh_eq : H ^ 2 * Uh = G ^ 3 * f5 ^ 2 := by
    dsimp only [Uh]; linear_combination (G ^ 3 * f5 ^ 2 * (H * PowerSeries.invOfUnit H 1 + 1)) * hHinv
  have hVh_eq : G ^ 2 * Vh = X * H ^ 3 * f5 ^ 2 := by
    dsimp only [Vh]; linear_combination (X * H ^ 3 * f5 ^ 2 * (G * PowerSeries.invOfUnit G 1 + 1)) * hGinv
  have hId1_h : 4 * (Uh ^ 2 + Vh ^ 2) = 5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ := by
    have hR : rogersCF ℤ * G = H := rogersCF_eq_rogersH_div_rogersG ℤ
    have hR5 : (rogersCF ℤ) ^ 5 * G ^ 5 = H ^ 5 := by rw [← mul_pow, hR]
    have hR10 : (rogersCF ℤ) ^ 10 * G ^ 10 = H ^ 10 := by rw [← mul_pow, hR]
    have h1 : 4 * ((G ^ 10 + X ^ 2 * H ^ 10) * f5 ^ 5) =
        H ^ 5 * G ^ 5 * f1 * (5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ) := by
      have hG10 := congrArg (· * G ^ 10) (LN_p364_eq6_cleared (R := ℤ))
      linear_combination hG10 - 4 * X ^ 2 * f5 ^ 5 * hR10 +
        G ^ 5 * f1 * (5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ) * hR5
    refine ((((isUnit_rogersG ℤ).pow 4).mul ((isUnit_rogersH ℤ).pow 4)).mul
      (isUnit_eulerProdPow ℤ (k := 5) (by decide))).mul_left_cancel ?_
    linear_combination h1 + 4 * G ^ 4 * f5 * (H ^ 2 * Uh + G ^ 3 * f5 ^ 2) * hUh_eq +
      4 * H ^ 4 * f5 * (G ^ 2 * Vh + X * H ^ 3 * f5 ^ 2) * hVh_eq +
      G ^ 4 * H ^ 4 * (5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ) * hGHf
  have hId2_h : Uh ^ 2 - 11 * Uh * Vh - Vh ^ 2 = leg5Weight2 ℤ := by
    refine ((((isUnit_rogersG ℤ).pow 5).mul ((isUnit_rogersH ℤ).pow 5)).mul
      (isUnit_eulerProdPow ℤ (k := 5) (by decide))).mul_left_cancel ?_
    have hf15 : G ^ 5 * H ^ 5 * f1 ^ 5 = f5 ^ 5 := by
      have := congrArg (· ^ 5) hGHf; linear_combination this
    linear_combination f5 ^ 5 * LN_p055_mod_rr_icos ℤ - G ^ 5 * H ^ 5 * leg5Weight2_mul_eulerProdPow_five - hf15 +
      G ^ 5 * H * f5 * (H ^ 2 * Uh + G ^ 3 * f5 ^ 2) * hUh_eq -
      11 * G ^ 3 * H ^ 3 * f5 * (G ^ 2 * Vh) * hUh_eq -
      11 * G ^ 3 * H ^ 3 * f5 * (G ^ 3 * f5 ^ 2) * hVh_eq -
      G * H ^ 5 * f5 * (G ^ 2 * Vh + X * H ^ 3 * f5 ^ 2) * hVh_eq
  have hA : U ^ 2 + V ^ 2 = Uh ^ 2 + Vh ^ 2 :=
    mul_intCast_cancel (by decide : (4 : ℤ) ≠ 0) (by
      rw [show ((4 : ℤ) : ℤ⟦X⟧) = 4 from Int.cast_ofNat 4, hId1, hId1_h])
  have hB : U ^ 2 - 11 * U * V - V ^ 2 = Uh ^ 2 - 11 * Uh * Vh - Vh ^ 2 := hId2.trans hId2_h.symm
  have hU0 : U.constantCoeff = 1 := by
    simp [U, L1, L2, constantCoeff_lambertProg_zero 5 1 (by decide) (by decide),
      constantCoeff_lambertProg_zero 5 2 (by decide) (by decide),
      constantCoeff_lambertProg_zero 5 3 (by decide) (by decide),
      constantCoeff_lambertProg_zero 5 4 (by decide) (by decide)]
  have hV0 : V.constantCoeff = 0 := by
    simp [V, L1, L2, constantCoeff_lambertProg_zero 5 1 (by decide) (by decide),
      constantCoeff_lambertProg_zero 5 2 (by decide) (by decide),
      constantCoeff_lambertProg_zero 5 3 (by decide) (by decide),
      constantCoeff_lambertProg_zero 5 4 (by decide) (by decide)]
  have hUh0 : Uh.constantCoeff = 1 := by
    have := congrArg PowerSeries.constantCoeff hUh_eq
    simp [G, H, f5, constantCoeff_eulerProdPow ℤ (k := 5) (by decide)] at this; exact this
  have hVh0 : Vh.constantCoeff = 0 := by
    have := congrArg PowerSeries.constantCoeff hVh_eq; simp [G] at this; exact this
  have hUV : U * V = Uh * Vh := by
    have hquad : (U * V - Uh * Vh) * (125 * (U * V + Uh * Vh) + 22 * (U ^ 2 - 11 * U * V - V ^ 2)) = 0 := by
      have h1 : (U ^ 2 + V ^ 2) ^ 2 = (U ^ 2 - 11 * U * V - V ^ 2) ^ 2 +
          22 * (U ^ 2 - 11 * U * V - V ^ 2) * (U * V) + 125 * (U * V) ^ 2 := by ring
      have h2 : (Uh ^ 2 + Vh ^ 2) ^ 2 = (Uh ^ 2 - 11 * Uh * Vh - Vh ^ 2) ^ 2 +
          22 * (Uh ^ 2 - 11 * Uh * Vh - Vh ^ 2) * (Uh * Vh) + 125 * (Uh * Vh) ^ 2 := by ring
      rw [hB]; rw [hA, hB] at h1; linear_combination h2 - h1
    have hnz : (125 * (U * V + Uh * Vh) + 22 * (U ^ 2 - 11 * U * V - V ^ 2)).constantCoeff ≠ 0 := by
      simp [hU0, hV0, hUh0, hVh0, map_ofNat]
    exact sub_eq_zero.mp (mul_left_cancel_of_constantCoeff_ne_zero hnz (by rw [mul_comm, hquad, mul_zero]))
  have hU_eq : U = Uh := eq_of_pow_eq_of_constantCoeff_eq_one (by decide : 2 ≠ 0) hU0 hUh0
    (mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) (by
      rw [show ((2 : ℤ) : ℤ⟦X⟧) = 2 from Int.cast_ofNat 2]; linear_combination hA + hB + 11 * hUV))
  have hV_eq : V = Vh := mul_left_cancel_of_constantCoeff_ne_zero (by rw [hU0]; decide) (by rw [hUV, hU_eq])
  exact ⟨by rw [hU_eq, hUh_eq], by rw [hV_eq, hVh_eq]⟩

/-- Catalog ID: LN_p048_qs_01
Book p. 48, level-5 Lambert identity (cleared-denominator form over any `CommRing R`):
`G(q)³ * f(-q⁵)² = H(q)² * (1 + 3 (L_{5,1} - L_{5,4}) + (L_{5,2} - L_{5,3}))`. -/
theorem LN_p048_qs_01_cleared (R : Type*) [CommRing R] :
    (rogersG R) ^ 3 * (eulerProdPow R 5) ^ 2 =
      (rogersH R) ^ 2 * (1 + 3 * (lambertProg 5 1 5 1 - lambertProg 5 4 5 4) +
        (lambertProg 5 2 5 2 - lambertProg 5 3 5 3)) := by
  simpa only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_rogersG, map_rogersH,
    map_eulerProdPow, map_lambertProg_int R 5 1 (by decide), map_lambertProg_int R 5 2 (by decide),
    map_lambertProg_int R 5 3 (by decide), map_lambertProg_int R 5 4 (by decide)] using
    congrArg (PowerSeries.map (Int.castRingHom R)) lambert_p048_pair_int.1

/-- Catalog ID: LN_p048_qs_01
Book p. 48, level-5 Lambert identity over any field `K`:
`G(q)³ / H(q)² * f(-q⁵)² = 1 + 3 (L_{5,1} - L_{5,4}) + (L_{5,2} - L_{5,3})`. -/
theorem LN_p048_qs_01 {K : Type*} [Field K] :
    (rogersG K) ^ 3 * ((rogersH K) ^ 2)⁻¹ * (eulerProdPow K 5) ^ 2 =
      1 + 3 * (lambertProg 5 1 5 1 - lambertProg 5 4 5 4) +
        (lambertProg 5 2 5 2 - lambertProg 5 3 5 3) := by
  have hi : (rogersH K) ^ 2 * ((rogersH K) ^ 2)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  linear_combination ((rogersH K) ^ 2)⁻¹ * LN_p048_qs_01_cleared K +
    (1 + 3 * (lambertProg 5 1 5 1 - lambertProg 5 4 5 4) + (lambertProg 5 2 5 2 - lambertProg 5 3 5 3)) * hi

/-- Catalog ID: LN_p048_qs_02
Book p. 48, companion level-5 Lambert identity (cleared-denominator form over any `CommRing R`):
`q * H(q)³ * f(-q⁵)² = G(q)² * ((L_{5,1} - L_{5,4}) - 3 (L_{5,2} - L_{5,3}))`. -/
theorem LN_p048_qs_02_cleared (R : Type*) [CommRing R] :
    X * (rogersH R) ^ 3 * (eulerProdPow R 5) ^ 2 =
      (rogersG R) ^ 2 * ((lambertProg 5 1 5 1 - lambertProg 5 4 5 4) -
        3 * (lambertProg 5 2 5 2 - lambertProg 5 3 5 3)) := by
  simpa only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    map_rogersG, map_rogersH, map_eulerProdPow, map_lambertProg_int R 5 1 (by decide),
    map_lambertProg_int R 5 2 (by decide), map_lambertProg_int R 5 3 (by decide),
    map_lambertProg_int R 5 4 (by decide)] using
    congrArg (PowerSeries.map (Int.castRingHom R)) lambert_p048_pair_int.2

/-- Catalog ID: LN_p048_qs_02
Book p. 48, companion level-5 Lambert identity over any field `K`:
`q * H(q)³ / G(q)² * f(-q⁵)² = (L_{5,1} - L_{5,4}) - 3 (L_{5,2} - L_{5,3})`. -/
theorem LN_p048_qs_02 {K : Type*} [Field K] :
    X * (rogersH K) ^ 3 * ((rogersG K) ^ 2)⁻¹ * (eulerProdPow K 5) ^ 2 =
      (lambertProg 5 1 5 1 - lambertProg 5 4 5 4) -
        3 * (lambertProg 5 2 5 2 - lambertProg 5 3 5 3) := by
  have hi : (rogersG K) ^ 2 * ((rogersG K) ^ 2)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  linear_combination ((rogersG K) ^ 2)⁻¹ * LN_p048_qs_02_cleared K +
    ((lambertProg 5 1 5 1 - lambertProg 5 4 5 4) - 3 * (lambertProg 5 2 5 2 - lambertProg 5 3 5 3)) * hi

end Level5LambertP48

/-! ### Section 2: Book p. 53 Level-7 Cube-Root Legendre–Lambert Identity (`LN_p053_qs_leg2`) -/

section Level7LegendreLambert

/-- The Legendre symbol `(n / 7) ∈ {-1, 0, 1}`. -/
def leg7 (n : ℕ) : ℤ := match n % 7 with | 1 | 2 | 4 => 1 | 3 | 5 | 6 => -1 | _ => 0

/-- The level-7 Legendre–Lambert series `∑_{n ≥ 1} (n / 7) n^e q^n / (1 - q^n)`. -/
noncomputable def leg7Lambert (R : Type*) [CommRing R] (e : ℕ) : R⟦X⟧ :=
  psSum fun n ↦ PowerSeries.C ((leg7 (n + 1) * ((n + 1 : ℕ) : ℤ) ^ e : ℤ) : R) *
    ((X : R⟦X⟧) ^ (n + 1) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1)

theorem map_leg7Lambert {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (e : ℕ) :
    PowerSeries.map φ (leg7Lambert R e) = leg7Lambert S e := by
  unfold leg7Lambert; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (1 - (X : R⟦X⟧) ^ (n + 1)).constantCoeff = 1 := by simp [zero_pow (Nat.succ_ne_zero n)]
  rw [map_mul, PowerSeries.map_C, map_intCast, map_mul, map_pow, PowerSeries.map_X,
    map_invOfUnit_of_eq_one _ hcc, map_sub, map_one, map_pow, PowerSeries.map_X]

theorem coeff_leg7Lambert (R : Type*) [CommRing R] (e d : ℕ) :
    (leg7Lambert R e).coeff d =
      if d = 0 then 0 else ∑ k ∈ d.divisors, (leg7 k : R) * (k : R) ^ e := by
  suffices hZ : (leg7Lambert ℤ e).coeff d =
      if d = 0 then 0 else ∑ k ∈ d.divisors, leg7 k * (k : ℤ) ^ e by
    have hm := congrArg (PowerSeries.coeff d) (map_leg7Lambert (Int.castRingHom R) e)
    rw [PowerSeries.coeff_map, hZ] at hm; rw [← hm]; split_ifs <;> simp
  unfold leg7Lambert
  cases d with
  | zero =>
    rw [ite_eq_left rfl, coeff_psSum_eq_sum (N := 1)
      (fun n k hk ↦ by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero])
      (by decide)]; simp
  | succ d =>
    set N := d + 1; have hN : 0 < N := Nat.succ_pos d
    rw [ite_eq_right hN.ne', coeff_psSum_eq_sum (N := N + 1)
      (fun n k hk ↦ by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero])
      (by omega), Finset.sum_range_succ, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega), mul_zero, add_zero, map_sum]
    have hfilt : ∑ n ∈ Finset.range N, (PowerSeries.C ((leg7 (n + 1) * ((n + 1 : ℕ) : ℤ) ^ e : ℤ) : ℤ) *
        ((X : ℤ⟦X⟧) ^ (n + 1) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (n + 1)) 1)).coeff N =
        ∑ n ∈ (Finset.range N).filter (fun n ↦ (n + 1) ∣ N), leg7 (n + 1) * ((n + 1 : ℕ) : ℤ) ^ e := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [PowerSeries.coeff_C_mul, coeff_geomZ (n + 1) (Nat.succ_pos n) hN]; split_ifs <;> ring
    simp only [Int.cast_id]; rw [hfilt]
    exact Finset.sum_bij (fun n _ ↦ n + 1)
      (fun n hn ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hn; exact Nat.mem_divisors.mpr ⟨hn.2, hN.ne'⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ by
        obtain ⟨hkd, _⟩ := Nat.mem_divisors.mp hk; have hkpos := Nat.pos_of_dvd_of_pos hkd hN
        exact ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hN hkd; omega),
          by rwa [Nat.sub_add_cancel hkpos]⟩, Nat.sub_add_cancel hkpos⟩)
      (fun _ _ ↦ rfl)

/-- Truncated integer series matching `leg7Lambert ℤ e` through degree `B`. -/
def ztLeg7Lambert (e B : ℕ) : ZTrunc :=
  ztOfFn B fun n ↦ if n = 0 then 0 else ∑ k ∈ n.divisors, leg7 k * (k : ℤ) ^ e

lemma matchesUpTo_leg7Lambert (e B : ℕ) :
    MatchesUpTo B (leg7Lambert ℤ e) (ztLeg7Lambert e B) := fun k hk ↦ by
  rw [ztLeg7Lambert, ztCoeff_ztOfFn B _ hk, coeff_leg7Lambert]; simp

/-- Shared 5-element even-exponent `η`-quotient basis of `M_6(Γ₀(7))`. -/
def leg7BasisM (j δ : ℕ) : ℤ :=
  if δ = 1 then 7 - 2 * (j : ℤ) else if δ = 7 then 2 * (j : ℤ) - 1 else 0

noncomputable def leg7BasisMF (j : Fin 5) : ModularForm (CongruenceSubgroup.Gamma0 7) 6 :=
  etaQuotientMF (N := 7) (leg7BasisM j.1) (by fin_cases j <;> decide) ⟨3, rfl⟩
    (by fin_cases j <;> decide) (by fin_cases j <;> decide) (by fin_cases j <;> decide)

lemma qExpansion_leg7BasisMF_cleared (j : Fin 5) :
    (eulerProd ℂ ^ 2 * eulerProdPow ℂ 7 ^ 2) * qExpansion 1 (leg7BasisMF j : ℍ → ℂ) =
      X ^ j.1 * eulerProd ℂ ^ (16 - 4 * j.1) * eulerProdPow ℂ 7 ^ (4 * j.1) := by
  have hq : qExpansion 1 (leg7BasisMF j : ℍ → ℂ) =
      (X : ℂ⟦X⟧) ^ j.1 * etaFormalProd ℂ 7 (fun δ ↦ 2 * leg7BasisM j.1 δ) := by
    rw [show (leg7BasisMF j : ℍ → ℂ) = etaQuotient 7 (fun δ ↦ 2 * leg7BasisM j.1 δ) from rfl]
    exact qExpansion_etaQuotient_eq_eulerProd (N := 7) (r := fun δ ↦ 2 * leg7BasisM j.1 δ)
      (v := j.1) (by fin_cases j <;> decide)
  rw [hq]
  set u1 := eulerProdUnit ℂ (by decide : 1 ≠ 0); set u7 := eulerProdUnit ℂ (by decide : 7 ≠ 0)
  have hu1 : (u1 : ℂ⟦X⟧) = eulerProd ℂ := by rw [coe_eulerProdUnit]; exact eulerProdPow_one ℂ
  have hu7 : (u7 : ℂ⟦X⟧) = eulerProdPow ℂ 7 := coe_eulerProdUnit ℂ (by decide : 7 ≠ 0)
  have hdiv : (7 : ℕ).divisors = {1, 7} := by decide
  rw [etaFormalProd, hdiv, Finset.prod_pair (by decide : (1 : ℕ) ≠ 7)]
  simp only [dite_eq_right (by decide : 1 ≠ 0), dite_eq_right (by decide : 7 ≠ 0)]
  have hm (u : (ℂ⟦X⟧)ˣ) (a : ℤ) (b : ℕ) (ha : 0 ≤ a + (b : ℤ)) :
      ((u ^ a : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * (u : ℂ⟦X⟧) ^ b = (u : ℂ⟦X⟧) ^ (a + (b : ℤ)).toNat := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← _root_.zpow_add]
    have hnat : a + (b : ℤ) = ((a + (b : ℤ)).toNat : ℤ) := by omega
    conv_lhs => rw [hnat]
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  have he1 : (2 * leg7BasisM j.1 1 + ((2 : ℕ) : ℤ)).toNat = 16 - 4 * j.1 := by fin_cases j <;> decide
  have he7 : (2 * leg7BasisM j.1 7 + ((2 : ℕ) : ℤ)).toNat = 4 * j.1 := by fin_cases j <;> decide
  have hm1 := hm u1 (2 * leg7BasisM j.1 1) 2 (by fin_cases j <;> decide)
  have hm7 := hm u7 (2 * leg7BasisM j.1 7) 2 (by fin_cases j <;> decide)
  rw [hu1, he1] at hm1; rw [hu7, he7] at hm7
  calc _ = (X : ℂ⟦X⟧) ^ j.1 * ((((u1 ^ (2 * leg7BasisM j.1 1) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProd ℂ ^ 2) *
          (((u7 ^ (2 * leg7BasisM j.1 7) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 7 ^ 2)) := by ring
    _ = _ := by rw [hm1, hm7]; ring

/-- **Key Weight-2 Level-7 Square Identity**:
`6 * (1 + 2 ∑_{n≥1} (n/7) qⁿ/(1-qⁿ))² = 7 P(q⁷) - P(q)`, proved from `ellS_cyclic_sq` at `(ζ₇, ζ₇², ζ₇⁴)`. -/
private theorem six_mul_leg7_theta_sq :
    6 * (1 + 2 * leg7Lambert ℤ 0) ^ 2 = 7 * (eisensteinP ℤ).expand 7 (by decide) - eisensteinP ℤ := by
  apply powerSeries_eq_of_map_intCast_complex
  set T : ℂ⟦X⟧ := 1 + 2 * leg7Lambert ℂ 0
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hz7 : z ^ 7 = 1 := by simpa [z] using exp_two_pi_I_div_pow 7 (by decide)
  have hz_ne1 : z ≠ 1 := by simpa [z] using exp_two_pi_I_div_ne_one 7 (by decide)
  have hcyclo7 : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 = 0 :=
    (mul_eq_zero.mp (show (z - 1) * _ = 0 by linear_combination hz7)).resolve_left (sub_ne_zero.mpr hz_ne1)
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_pow (by decide)] at hz7; exact zero_ne_one hz7
  have hz2_ne1 : z ^ 2 ≠ 1 := fun h ↦ hz_ne1 (by linear_combination hz7 - z * (z ^ 4 + z ^ 2 + 1) * h)
  have hz4_ne1 : z ^ 4 ≠ 1 := fun h ↦ hz_ne1 (by linear_combination (z ^ 4 + 1) * h - z * hz7)
  have hinv1 : z⁻¹ = z ^ 6 := by field_simp [hz0]; exact hz7.symm
  have hinv2 : (z ^ 2)⁻¹ = z ^ 5 := by field_simp [hz0]; exact hz7.symm
  have hinv4 : (z ^ 4)⁻¹ = z ^ 3 := by field_simp [hz0]; exact hz7.symm
  have hz_pow_mod (k : ℕ) : z ^ k = z ^ (k % 7) := by
    conv_lhs => rw [← Nat.div_add_mod k 7, pow_add, pow_mul, hz7, one_pow, one_mul]
  set g : ℂ := z + z ^ 2 + z ^ 4 - z ^ 3 - z ^ 5 - z ^ 6
  have hg_sq : g ^ 2 = -7 := by
    dsimp only [g]; linear_combination (z ^ 5 + 2 * z ^ 4 - z ^ 3 + z - 6) * hz7 + hcyclo7
  have hS_sum : ellS z + ellS (z ^ 2) + ellS (z ^ 4) = PowerSeries.C (g / 2) * T := by
    ext d; cases d with
    | zero =>
      simp only [T, map_add, coeff_ofNat_mul 2, coeff_ellS_zero, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_one, ↓reduceIte, coeff_leg7Lambert, mul_zero, add_zero, mul_one]
      field_simp [sub_ne_zero.mpr hz_ne1.symm, sub_ne_zero.mpr hz2_ne1.symm, sub_ne_zero.mpr hz4_ne1.symm]
      dsimp only [g]; linear_combination (-z ^ 6 + 3 * z ^ 4 - 2 * z ^ 3 + z ^ 2 + 2 * z - 3) * hz7
    | succ d =>
      set N := d + 1; have hN : 0 < N := Nat.succ_pos d
      simp only [T, map_add, coeff_ofNat_mul 2, coeff_ellS_pos _ hN, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_one, ite_eq_right hN.ne', coeff_leg7Lambert, zero_add, hinv1, hinv2, hinv4,
        pow_zero, mul_one]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        hz_pow_mod k, hz_pow_mod (6 * k), hz_pow_mod (2 * k), hz_pow_mod (5 * k),
        hz_pow_mod (4 * k), hz_pow_mod (3 * k),
        Nat.mul_mod 6 k 7, Nat.mul_mod 2 k 7, Nat.mul_mod 5 k 7, Nat.mul_mod 4 k 7, Nat.mul_mod 3 k 7]
      unfold leg7; dsimp only [g]; have : k % 7 < 7 := Nat.mod_lt k (by decide)
      interval_cases (k % 7) <;> norm_num <;> ring
  have hcyc := ellS_cyclic_sq (u := z) (v := z ^ 2) (w := z ^ 4) (by linear_combination hz7)
    hz_ne1 hz2_ne1 hz4_ne1
  have hLHS : (ellS z + ellS (z ^ 2) + ellS (z ^ 4)) ^ 2 = PowerSeries.C (-(7 / 4 : ℂ)) * T ^ 2 := by
    rw [hS_sum, mul_pow, sq, ← map_mul, ← sq]; congr 2; linear_combination (1 / 4 : ℂ) * hg_sq
  have hRHS : PowerSeries.C (1 / 4 : ℂ) + ellD z + ellD (z ^ 2) + ellD (z ^ 4) - (6 : ℂ) • ellE =
      PowerSeries.C (-(7 / 24 : ℂ)) * (7 * (eisensteinP ℂ).expand 7 (by decide) - eisensteinP ℂ) := by
    ext d; cases d with
    | zero =>
      have hP0 : (eisensteinP ℂ).coeff 0 = 1 := by
        rw [eisensteinP_eq_one_sub_24_ellE, map_sub, map_smul, coeff_ellE_eq_sigma]; simp
      have hP70 : ((eisensteinP ℂ).expand 7 (by decide)).coeff 0 = 1 := by
        simpa using (PowerSeries.coeff_expand_mul 7 (by decide) (eisensteinP ℂ) 0).trans hP0
      have hD0 : z / (1 - z) ^ 2 + z ^ 2 / (1 - z ^ 2) ^ 2 + z ^ 4 / (1 - z ^ 4) ^ 2 = -2 := by
        field_simp [sub_ne_zero.mpr hz_ne1.symm, sub_ne_zero.mpr hz2_ne1.symm, sub_ne_zero.mpr hz4_ne1.symm]
        linear_combination (2 * z ^ 7 - 3 * z ^ 6 - z ^ 5 + 4 * z ^ 4 - 4 * z ^ 3 + z ^ 2 + 3 * z - 2) * hz7
      simp only [map_add, map_sub, map_smul, coeff_ofNat_mul 7, PowerSeries.coeff_C, ↓reduceIte,
        PowerSeries.coeff_C_mul, coeff_ellD_zero, coeff_ellE_eq_sigma, smul_eq_mul, hP0, hP70]
      linear_combination hD0
    | succ d =>
      set N := d + 1; have hN : 0 < N := Nat.succ_pos d
      simp only [map_add, map_sub, map_smul, coeff_ofNat_mul 7, PowerSeries.coeff_C,
        ite_eq_right hN.ne', PowerSeries.coeff_C_mul, coeff_ellD_pos _ hN, coeff_ellE_eq_sigma,
        smul_eq_mul, hinv1, hinv2, hinv4, eisensteinP_eq_one_sub_24_ellE, map_one, PowerSeries.coeff_one,
        coeff_ellE_expand 7 (by decide) hN]
      have hsig_split : ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ k + (z ^ 6) ^ k) + ((z ^ 2) ^ k + (z ^ 5) ^ k) +
            ((z ^ 4) ^ k + (z ^ 3) ^ k)) =
          7 * (if 7 ∣ N then 7 * ((ArithmeticFunction.sigma 1 (N / 7) : ℕ) : ℂ) else 0) -
            ((ArithmeticFunction.sigma 1 N : ℕ) : ℂ) := by
        have hterm : ∀ k ∈ N.divisors,
            (k : ℂ) * ((z ^ k + (z ^ 6) ^ k) + ((z ^ 2) ^ k + (z ^ 5) ^ k) +
              ((z ^ 4) ^ k + (z ^ 3) ^ k)) =
              7 * (if 7 ∣ k then (k : ℂ) else 0) - (k : ℂ) := fun k _ ↦ by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
            hz_pow_mod k, hz_pow_mod (6 * k), hz_pow_mod (2 * k), hz_pow_mod (5 * k),
            hz_pow_mod (4 * k), hz_pow_mod (3 * k),
            Nat.mul_mod 6 k 7, Nat.mul_mod 2 k 7, Nat.mul_mod 5 k 7, Nat.mul_mod 4 k 7, Nat.mul_mod 3 k 7]
          simp only [Nat.dvd_iff_mod_eq_zero]
          have : k % 7 < 7 := Nat.mod_lt k (by decide)
          interval_cases (k % 7) <;> norm_num <;> first | (ring; done) | linear_combination (k : ℂ) * hcyclo7
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_divisors_dvd_mul 7 N (by decide) hN]
        simp [ArithmeticFunction.sigma_apply]
      have hcomb :
          (0 + ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 6) ^ k) +
            ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 5) ^ k) +
            ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 4) ^ k + (z ^ 3) ^ k)) =
          ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ k + (z ^ 6) ^ k) + ((z ^ 2) ^ k + (z ^ 5) ^ k) +
            ((z ^ 4) ^ k + (z ^ 3) ^ k)) := by
        rw [zero_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomb, hsig_split]; by_cases h7 : 7 ∣ N <;> simp [h7] <;> ring
  have hTmap : PowerSeries.map (Int.castRingHom ℂ) (1 + 2 * leg7Lambert ℤ 0) = T := by
    simp only [T, map_add, map_mul, map_one, map_ofNat, map_leg7Lambert]
  simp only [map_sub, map_mul, map_pow, map_ofNat, hTmap, map_expand_int_complex, map_eisensteinP_hom]
  have h6 : PowerSeries.C (-(7 / 4 : ℂ)) = PowerSeries.C (-(7 / 24 : ℂ)) * 6 := by
    rw [← map_ofNat PowerSeries.C 6, ← map_mul]; norm_num
  have hU : IsUnit (PowerSeries.C (-(7 / 24 : ℂ))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]; norm_num
  exact hU.mul_left_cancel (by
    have heq : PowerSeries.C (-(7 / 4 : ℂ)) * T ^ 2 =
        PowerSeries.C (-(7 / 24 : ℂ)) * (7 * (eisensteinP ℂ).expand 7 (by decide) - eisensteinP ℂ) := by
      rw [← hLHS, ← hRHS, hcyc]
    linear_combination heq - T ^ 2 * h6)

private theorem leg7_cube_identity_int :
    (eulerProd ℤ) ^ 8 + 13 * X * (eulerProd ℤ) ^ 4 * (eulerProdPow ℤ 7) ^ 4 +
        49 * X ^ 2 * (eulerProdPow ℤ 7) ^ 8 =
      eulerProd ℤ * eulerProdPow ℤ 7 * (1 + 2 * leg7Lambert ℤ 0) ^ 3 := by
  set f1 := eulerProd ℤ; set f7 := eulerProdPow ℤ 7; set T := 1 + 2 * leg7Lambert ℤ 0
  set L : ℤ⟦X⟧ := f1 ^ 8 + 13 * X * f1 ^ 4 * f7 ^ 4 + 49 * X ^ 2 * f7 ^ 8
  set R : ℤ⟦X⟧ := f1 * f7 * T ^ 3
  have hL0 : L.constantCoeff = 1 := by
    simp [L, f1, f7, constantCoeff_eulerProdPow ℤ (k := 7) (by decide)]
  have hR0 : R.constantCoeff = 1 := by
    have h0 : (leg7Lambert ℤ 0).constantCoeff = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_leg7Lambert]; rfl
    simp [R, T, f1, f7, h0, constantCoeff_eulerProdPow ℤ (k := 7) (by decide)]
  apply eq_of_pow_eq_of_constantCoeff_eq_one (by decide : 2 ≠ 0) hL0 hR0
  let c : Fin 5 → ℂ := ![1, 26, 267, 1274, 2401]
  let E_w2 : ModularForm (CongruenceSubgroup.Gamma0 7) 2 := (-(1 / 6 : ℂ)) • eisenstein2SubScale 7
  let E_cube : ModularForm (CongruenceSubgroup.Gamma0 7) 6 :=
    ModularForm.mcast (by decide : (2 : ℤ) + (2 + 2) = 6) (E_w2.mul (E_w2.mul E_w2))
  let F_diff : ModularForm (CongruenceSubgroup.Gamma0 7) 6 := (∑ j : Fin 5, c j • leg7BasisMF j) - E_cube
  have hqE : qExpansion 1 (E_cube : ℍ → ℂ) = (PowerSeries.map (Int.castRingHom ℂ) T) ^ 6 := by
    have hq_mul : qExpansion 1 (E_cube : ℍ → ℂ) = (qExpansion 1 (E_w2 : ℍ → ℂ)) ^ 3 := by
      simp only [E_cube, ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_gamma0 7)]; ring
    have hq_w2 : qExpansion 1 (E_w2 : ℍ → ℂ) = (PowerSeries.map (Int.castRingHom ℂ) T) ^ 2 := by
      rw [show qExpansion 1 (E_w2 : ℍ → ℂ) = (-(1 / 6 : ℂ)) • qExpansion 1 (eisenstein2SubScale 7 : ℍ → ℂ) by
        simpa [E_w2, FunLike.coe_smul] using
          ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 7) (-(1 / 6 : ℂ)) (eisenstein2SubScale 7),
        qExpansion_eisenstein2SubScale 7]
      have h6 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) six_mul_leg7_theta_sq
      simp only [map_mul, map_sub, map_pow, map_ofNat, map_expand_int_complex, map_eisensteinP_hom] at h6
      have hU : IsUnit (PowerSeries.C (6 : ℂ)) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]; norm_num
      refine hU.mul_left_cancel ?_
      rw [← PowerSeries.smul_eq_C_mul, smul_smul, show (6 : ℂ) * -(1 / 6 : ℂ) = -1 by norm_num,
        neg_one_smul, neg_sub, PowerSeries.smul_eq_C_mul, Nat.cast_ofNat, map_ofNat PowerSeries.C 7]
      simpa [T, map_ofNat PowerSeries.C 6] using h6.symm
    rw [hq_mul, hq_w2, ← pow_mul]
  have hqDiff_mul : ((eulerProd ℂ) ^ 2 * (eulerProdPow ℂ 7) ^ 2) * qExpansion 1 (F_diff : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) (L ^ 2 - R ^ 2) := by
    have hqSub : qExpansion 1 (F_diff : ℍ → ℂ) =
        (∑ j : Fin 5, c j • qExpansion 1 (leg7BasisMF j : ℍ → ℂ)) - qExpansion 1 (E_cube : ℍ → ℂ) := by
      have hsub : qExpansion 1 (F_diff : ℍ → ℂ) =
          qExpansion 1 ((∑ j : Fin 5, c j • leg7BasisMF j : ModularForm _ 6) : ℍ → ℂ) -
            qExpansion 1 (E_cube : ℍ → ℂ) := by
        simpa [F_diff, FunLike.coe_sub] using
          ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_gamma0 7)
            (∑ j : Fin 5, c j • leg7BasisMF j) E_cube
      rw [hsub, qExp_sum_gamma0]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa [FunLike.coe_smul] using
        ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 7) (c j) (leg7BasisMF j)
    rw [hqSub, mul_sub, Finset.mul_sum, hqE]
    simp_rw [mul_smul_comm, qExpansion_leg7BasisMF_cleared]
    simp only [Fin.sum_univ_five, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      L, R, f1, f7, map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eulerProd, map_eulerProdPow, Algebra.smul_def, map_one]
    norm_num; ring
  have hord_int : ∀ i ≤ 4, (L ^ 2 - R ^ 2).coeff i = 0 := by
    let zf1 := ztEulerProdPow 4 1; let zf7 := ztEulerProdPow 4 7
    let zT := ztAdd 4 (ztConst 4 1) (ztSmul 4 2 (ztLeg7Lambert 0 4))
    let zL := ztAdd 4 (ztAdd 4 (ztPow 4 zf1 8)
      (ztSmul 4 13 (ztShift 4 1 (ztMul 4 (ztPow 4 zf1 4) (ztPow 4 zf7 4)))))
      (ztSmul 4 49 (ztShift 4 2 (ztPow 4 zf7 8)))
    let zDiff := ztSub 4 (ztPow 4 zL 2) (ztPow 4 (ztMul 4 (ztMul 4 zf1 zf7) (ztPow 4 zT 3)) 2)
    have hm1 : MatchesUpTo 4 f1 zf1 := matchesUpTo_eulerProd 4
    have hm7 : MatchesUpTo 4 f7 zf7 := matchesUpTo_eulerProdPow 4 (by decide : 7 ≠ 0)
    have hmT : MatchesUpTo 4 T zT := matchesUpTo_add matchesUpTo_one
      (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul 2 (matchesUpTo_leg7Lambert 0 4))
    have hmL : MatchesUpTo 4 L zL := matchesUpTo_add
      (matchesUpTo_add (matchesUpTo_pow hm1 8)
        (by simpa only [Int.cast_ofNat, pow_one, mul_assoc] using (matchesUpTo_intCast_mul 13
          (matchesUpTo_X_pow_mul (k := 1) (matchesUpTo_mul (matchesUpTo_pow hm1 4) (matchesUpTo_pow hm7 4))))))
      (by simpa only [Int.cast_ofNat, mul_assoc] using (matchesUpTo_intCast_mul 49
        (matchesUpTo_X_pow_mul (k := 2) (matchesUpTo_pow hm7 8))))
    have hmatch : MatchesUpTo 4 (L ^ 2 - R ^ 2) zDiff :=
      matchesUpTo_sub (matchesUpTo_pow hmL 2)
        (matchesUpTo_pow (matchesUpTo_mul (matchesUpTo_mul hm1 hm7) (matchesUpTo_pow hmT 3)) 2)
    exact coeff_eq_zero_of_matchesUpTo hmatch (by decide)
  have hF0 : F_diff = 0 := eq_zero_of_gamma0_sturm (N := 7) (k := 6) (by
    rw [show (6 * dedekindPsi 7) / 12 = 4 by rw [dedekindPsi_seven]]
    exact coeff_eq_zero_of_unit_mul_le (u := (eulerProd ℂ) ^ 2 * (eulerProdPow ℂ 7) ^ 2)
      (by simp [constantCoeff_eulerProdPow ℂ (k := 7) (by decide)])
      fun i hi ↦ by rw [hqDiff_mul, PowerSeries.coeff_map, hord_int i hi, map_zero])
  rw [hF0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, mul_zero] at hqDiff_mul
  exact sub_eq_zero.mp (powerSeries_eq_of_map_intCast_complex (by simpa using hqDiff_mul.symm))

/-- Catalog ID: LN_p053_qs_leg2
Book p. 53, level-7 cube-root Eisenstein–Lambert identity (cleared-denominator cube form over any `CommRing R`):
`f(-q)⁸ + 13 q f(-q)⁴ f(-q⁷)⁴ + 49 q² f(-q⁷)⁸ = f(-q) f(-q⁷) (1 + 2 ∑_{n≥1} (n/7) qⁿ/(1-qⁿ))³`. -/
theorem LN_p053_qs_leg2_cleared (R : Type*) [CommRing R] :
    (eulerProd R) ^ 8 + 13 * X * (eulerProd R) ^ 4 * (eulerProdPow R 7) ^ 4 +
        49 * X ^ 2 * (eulerProdPow R 7) ^ 8 =
      eulerProd R * eulerProdPow R 7 * (1 + 2 * leg7Lambert R 0) ^ 3 := by
  simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    map_eulerProd, map_eulerProdPow, map_leg7Lambert] using
    congrArg (PowerSeries.map (Int.castRingHom R)) leg7_cube_identity_int

/-- Catalog ID: LN_p053_qs_leg2
Book p. 53, level-7 cube-root Eisenstein–Lambert identity over any field `K`:
`f(-q)⁷/f(-q⁷) + 13 q f(-q)³ f(-q⁷)³ + 49 q² f(-q⁷)⁷/f(-q) = (1 + 2 ∑_{n≥1} (n/7) qⁿ/(1-qⁿ))³`. -/
theorem LN_p053_qs_leg2 {K : Type*} [Field K] :
    (eulerProd K) ^ 7 * (eulerProdPow K 7)⁻¹ +
        13 * X * (eulerProd K) ^ 3 * (eulerProdPow K 7) ^ 3 +
        49 * X ^ 2 * (eulerProdPow K 7) ^ 7 * (eulerProd K)⁻¹ =
      (1 + 2 * leg7Lambert K 0) ^ 3 := by
  have hi1 : eulerProd K * (eulerProd K)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hi7 : eulerProdPow K 7 * (eulerProdPow K 7)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [constantCoeff_eulerProdPow K (k := 7) (by decide)])
  have h17 : (eulerProd K * eulerProdPow K 7).constantCoeff ≠ 0 := by
    simp [constantCoeff_eulerProdPow K (k := 7) (by decide)]
  refine (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h17)).mul_left_cancel ?_
  linear_combination LN_p053_qs_leg2_cleared K + (eulerProd K) ^ 8 * hi7 +
    49 * X ^ 2 * (eulerProdPow K 7) ^ 8 * hi1

end Level7LegendreLambert

end LostNotebook.Wave3.SturmLambert
