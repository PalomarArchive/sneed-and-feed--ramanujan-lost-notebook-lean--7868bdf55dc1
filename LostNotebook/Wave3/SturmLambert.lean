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
# Wave 3B Modular-Sturm Lambert Identities (`LN_p048_qs_01`, `LN_p048_qs_02`, `LN_p053_qs_leg1`, `LN_p053_qs_leg2`)

Closes the final 4 deferred Lambert series entries from `catalog/pages/lost_notebook_qseries_lambert.json`
(bringing the catalog to 29/29 = 100%):

* `LN_p048_qs_01` (Book p. 48):
  `G(q)³ / H(q)² * f(-q⁵)² = 1 + 3 (L_{5,1} - L_{5,4}) + (L_{5,2} - L_{5,3})`.
* `LN_p048_qs_02` (Book p. 48):
  `q * H(q)³ / G(q)² * f(-q⁵)² = (L_{5,1} - L_{5,4}) - 3 (L_{5,2} - L_{5,3})`.
* `LN_p053_qs_leg2` (Book p. 53):
  `f(-q)⁷/f(-q⁷) + 13 q f(-q)³ f(-q⁷)³ + 49 q² f(-q⁷)⁷/f(-q) = (1 + 2 ∑_{n≥1} (n/7) qⁿ/(1-qⁿ))³`.
* `LN_p053_qs_leg1` (Book p. 53):
  `8 f(-q)⁷/f(-q⁷) + 49 q f(-q)³ f(-q⁷)³ = 8 - 7 ∑_{n≥1} (n/7) n² qⁿ/(1-qⁿ)`.
-/

@[expose] public section

open PowerSeries Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm EisensteinSeries
open UpperHalfPlane hiding I
open scoped CongruenceSubgroup MatrixGroups Manifold Real Topology
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.UchimuraLambert
open LostNotebook.Wave3.SchlafliCore LostNotebook.Wave3.SturmModular

namespace LostNotebook.Wave3.SturmLambert

/-! ### Shared Power-Series Algebraic Helpers -/

private lemma map_lambertProg_int (R : Type*) [CommRing R] {a b : ℕ} (hb : 0 < b) :
    PowerSeries.map (Int.castRingHom R) (lambertProg (R := ℤ) a b a b) =
      lambertProg (R := R) a b a b := by
  unfold lambertProg; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (1 - (X : ℤ⟦X⟧) ^ (a * n + b)).constantCoeff = 1 := by
    simp [zero_pow (by omega : a * n + b ≠ 0)]
  rw [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc,
    map_sub, map_one, map_pow, PowerSeries.map_X]

private lemma constantCoeff_lambertProg_zero {a b : ℕ} (hb : 0 < b) :
    (lambertProg (R := ℤ) a b a b).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, lambertProg,
    coeff_psSum_eq_sum (N := 1)
      (fun n d hd ↦ by rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]) (by decide)]
  simp [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ a * 0 + b ≤ 0)]

private lemma map_expand_int_complex (d : ℕ) (hd : d ≠ 0) (f : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom ℂ) (f.expand d hd) =
      (PowerSeries.map (Int.castRingHom ℂ) f).expand d hd := by
  ext n; by_cases h : d ∣ n
  · obtain ⟨q, rfl⟩ := h; simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd d hd _ h]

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
  have hfin : ∀ M : ℕ, qDeriv (qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M) *
      qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M =
      qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M *
        (-(qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M *
          ∑ j ∈ Finset.range M, ((5 * j + r : ℕ) : ℤ) • ((X : ℤ⟦X⟧) ^ (5 * j + r) *
            PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (5 * j + r)) 1))) := by
    intro M; induction M with
    | zero => simp [qPochhammer]
    | succ M ih =>
      set f := qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M
      set k := 5 * M + r; have hk : 0 < k := by omega
      have hfac : qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) (M + 1) = f * (1 - (X : ℤ⟦X⟧) ^ k) := by
        rw [qPochhammer_succ, ← pow_mul, ← pow_add]; congr 2; ring
      have hcc : (1 - (X : ℤ⟦X⟧) ^ k).constantCoeff = 1 := by
        simp [zero_pow (by omega : k ≠ 0)]
      have hinv : (1 - (X : ℤ⟦X⟧) ^ k) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ k) 1 = 1 :=
        mul_invOfUnit_of_eq_one hcc
      have hfU : IsUnit f := isUnit_of_constantCoeff_eq_one (by
        simp [f, qPochhammer, zero_pow hr.ne'])
      have hih : qDeriv f = -(f * ∑ j ∈ Finset.range M, ((5 * j + r : ℕ) : ℤ) •
          ((X : ℤ⟦X⟧) ^ (5 * j + r) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (5 * j + r)) 1)) :=
        hfU.mul_right_cancel (by linear_combination ih)
      have hqsub : qDeriv (1 - (X : ℤ⟦X⟧) ^ k) = -(((k : ℕ) : ℤ) • (X : ℤ⟦X⟧) ^ k) := by
        ext n; simp only [qDeriv, map_sub, map_neg, map_zsmul, PowerSeries.coeff_mk,
          PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        split_ifs with h1 h2 <;> simp_all
      rw [hfac, qDeriv_mul, hih, hqsub, Finset.sum_range_succ]
      simp only [zsmul_eq_mul]
      linear_combination -(f * f * (1 - (X : ℤ⟦X⟧) ^ k) * ((k : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ k)) * hinv
  ext d
  have hd_eq : ∀ M, d < M → (qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M).coeff d = P.coeff d :=
    fun M hM ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf
      (by simp) hM
  set M := d + 1
  have hfU : IsUnit (qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M) :=
    isUnit_of_constantCoeff_eq_one (by simp [qPochhammer, zero_pow hr.ne'])
  have hM := hfU.mul_right_cancel (by linear_combination hfin M)
  have hLHS : (qDeriv P).coeff d = (qDeriv (qPochhammer ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) M)).coeff d := by
    simp [qDeriv, hd_eq M (by omega)]
  rw [hLHS, hM, map_neg, map_neg]; congr 1
  refine coeff_mul_eq_of_forall_coeff_eq (fun j hj ↦ hd_eq M (by omega)) fun j hj ↦ ?_
  rw [map_sum, PowerSeries.coeff_mk]
  cases j with
  | zero =>
    rw [ite_eq_left rfl]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_zsmul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]
  | succ j =>
    set N := j + 1; have hN : 0 < N := Nat.succ_pos j
    rw [ite_eq_right hN.ne']
    have hgeom : ∀ i : ℕ, ((X : ℤ⟦X⟧) ^ (5 * i + r) *
        PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (5 * i + r)) 1).coeff N =
        if (5 * i + r) ∣ N then 1 else 0 := fun i ↦ by
      have hc := congrArg (PowerSeries.coeff N)
        (show PowerSeries.map (Int.castRingHom ℂ) ((X : ℤ⟦X⟧) ^ (5 * i + r) *
            PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (5 * i + r)) 1) = geomC 1 (5 * i + r) by
          have hcc : (1 - (X : ℤ⟦X⟧) ^ (5 * i + r)).constantCoeff = 1 := by
            simp [zero_pow (by omega : 5 * i + r ≠ 0)]
          rw [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc,
            map_sub, map_one, map_pow, PowerSeries.map_X]; simp [geomC])
      rw [PowerSeries.coeff_map, coeff_geomC 1 (by omega), one_pow] at hc
      exact Int.cast_injective (α := ℂ) (by simpa [hN.ne'] using hc)
    have hfilt : ∑ i ∈ Finset.range M, (((5 * i + r : ℕ) : ℤ) •
        ((X : ℤ⟦X⟧) ^ (5 * i + r) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (5 * i + r)) 1)).coeff N =
        ∑ i ∈ (Finset.range M).filter (fun i ↦ (5 * i + r) ∣ N), ((5 * i + r : ℕ) : ℤ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul, hgeom i, zsmul_eq_mul, Int.cast_id]; split_ifs <;> ring
    rw [hfilt, ← Finset.sum_filter]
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
  have hRG : R * (A2 * A3) = A1 * A4 := by
    have h1 : G * (A1 * A4) = 1 := rogersG_mul_denom ℤ
    have h2 : H * (A2 * A3) = 1 := rogersH_mul_denom ℤ
    have h3 : R * G = H := rogersCF_eq_rogersH_div_rogersG ℤ
    exact (isUnit_rogersG ℤ).mul_left_cancel (by
      calc G * (R * (A2 * A3)) = (R * G) * (A2 * A3) := by ring
        _ = H * (A2 * A3) := by rw [h3]
        _ = 1 := h2
        _ = G * (A1 * A4) := h1.symm)
  have hlog : ∀ r : ℕ, 0 < r → r < 5 →
      ∃ S : ℤ⟦X⟧, (∀ n, S.coeff n = if n = 0 then 0 else ∑ d ∈ n.divisors, if d % 5 = r then (d : ℤ) else 0) ∧
        qDeriv (qPochhammerInf ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5)) =
          -(qPochhammerInf ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ 5) * S) :=
    fun r hr hr5 ↦ ⟨_, fun _ ↦ PowerSeries.coeff_mk _ _, qDeriv_qPochhammerInf_mod5 hr hr5⟩
  obtain ⟨S1, hS1c, hS1⟩ := hlog 1 (by decide) (by decide)
  obtain ⟨S2, hS2c, hS2⟩ := hlog 2 (by decide) (by decide)
  obtain ⟨S3, hS3c, hS3⟩ := hlog 3 (by decide) (by decide)
  obtain ⟨S4, hS4c, hS4⟩ := hlog 4 (by decide) (by decide)
  have hS1' : qDeriv A1 = -(A1 * S1) := by simpa [A1] using hS1
  have hqR : qDeriv R * (A2 * A3) = R * (A2 * A3) * (S2 + S3 - S1 - S4) := by
    have hd := congrArg qDeriv hRG
    rw [qDeriv_mul, qDeriv_mul, qDeriv_mul, hS1', hS2, hS3, hS4] at hd
    linear_combination hd + (S1 + S4) * hRG
  have hqR' : qDeriv R = R * (S2 + S3 - S1 - S4) :=
    ((isUnit_of_constantCoeff_eq_one (by simp [A2])).mul
      (isUnit_of_constantCoeff_eq_one (by simp [A3]))).mul_right_cancel hqR
  have hqXR5 : qDeriv (X * R ^ 5) = X * R ^ 5 * leg5Weight2 ℤ := by
    have hpow : qDeriv (R ^ 5) = (5 : ℤ) • (R ^ 4 * qDeriv R) := by
      have h1 : ∀ k : ℕ, qDeriv (R ^ (k + 1)) = ((k + 1 : ℕ) : ℤ) • (R ^ k * qDeriv R) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, qDeriv_mul, ih, pow_succ]; push_cast; simp only [zsmul_eq_mul]; ring
      exact h1 4
    have h15 : 1 + (5 : ℤ) • (S2 + S3 - S1 - S4) = leg5Weight2 ℤ := by
      ext n; rw [map_add, map_zsmul, map_sub, map_sub, map_add, hS1c, hS2c, hS3c, hS4c,
        leg5Weight2, PowerSeries.coeff_mk]
      cases n with
      | zero => simp
      | succ n =>
        rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
          ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (Nat.succ_ne_zero n),
          ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (Nat.succ_ne_zero n),
          ite_eq_right (Nat.succ_ne_zero n), zsmul_eq_mul, Int.cast_id]
        have hsum : ∑ d ∈ (n + 1).divisors, (leg5 d : ℤ) * (d : ℤ) =
            (∑ d ∈ (n + 1).divisors, if d % 5 = 1 then (d : ℤ) else 0) +
            (∑ d ∈ (n + 1).divisors, if d % 5 = 4 then (d : ℤ) else 0) -
            (∑ d ∈ (n + 1).divisors, if d % 5 = 2 then (d : ℤ) else 0) -
            (∑ d ∈ (n + 1).divisors, if d % 5 = 3 then (d : ℤ) else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          unfold leg5; have : d % 5 < 5 := Nat.mod_lt d (by decide)
          interval_cases (d % 5) <;> norm_num
        rw [hsum]; ring
    rw [qDeriv_mul, qDeriv_X, hpow, hqR', ← h15]
    simp only [zsmul_eq_mul]; ring
  have hmain := qDeriv_X_mul_rogersCF_pow_five (R := ℤ)
  rw [hqXR5] at hmain
  have hR5U : IsUnit (R ^ 5) :=
    (isUnit_of_constantCoeff_eq_one (by
      have := congrArg PowerSeries.constantCoeff (rogersCF_eq_rogersH_div_rogersG ℤ)
      simp at this; exact this)).pow 5
  exact mul_X_cancel (hR5U.mul_left_cancel (by linear_combination hmain))

/-- The two core Book p. 48 identities over `ℤ⟦X⟧` via `ellS_cyclic_sq` at `ζ₅`. -/
private theorem lambert_p048_pair_int :
    let L1 : ℤ⟦X⟧ := lambertProg 5 1 5 1 - lambertProg 5 4 5 4
    let L2 : ℤ⟦X⟧ := lambertProg 5 2 5 2 - lambertProg 5 3 5 3
    (rogersG ℤ) ^ 3 * (eulerProdPow ℤ 5) ^ 2 = (rogersH ℤ) ^ 2 * (1 + 3 * L1 + L2) ∧
    X * (rogersH ℤ) ^ 3 * (eulerProdPow ℤ 5) ^ 2 = (rogersG ℤ) ^ 2 * (L1 - 3 * L2) := by
  intro L1 L2
  set U : ℤ⟦X⟧ := 1 + 3 * L1 + L2
  set V : ℤ⟦X⟧ := L1 - 3 * L2
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hz5 : z ^ 5 = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I / 5) ^ 5 = 1
    rw [← Complex.exp_nat_mul]; push_cast
    rw [show (5 : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  have hz_ne1 : z ≠ 1 := by
    intro h; have him := congrArg Complex.im h
    simp only [z, show 2 * ↑Real.pi * Complex.I / 5 = ↑(2 * Real.pi / 5) * Complex.I by push_cast; ring,
      Complex.exp_mul_I_im, Complex.one_im] at him
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne' him
  have hcyclo : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
    have h : (z - 1) * (1 + z + z ^ 2 + z ^ 3 + z ^ 4) = 0 := by linear_combination hz5
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hz_ne1)
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_pow (by decide)] at hz5; exact zero_ne_one hz5
  have hz2_ne1 : z ^ 2 ≠ 1 := fun h ↦ hz_ne1 (by
    have h4 : z ^ 4 = 1 := by linear_combination (z ^ 2 + 1) * h
    linear_combination hz5 - z * h4)
  have hz4_ne1 : z ^ 4 ≠ 1 := fun h ↦ hz_ne1 (by linear_combination hz5 - z * h)
  have hinv1 : z⁻¹ = z ^ 4 := by field_simp [hz0]; exact hz5.symm
  have hinv2 : (z ^ 2)⁻¹ = z ^ 3 := by field_simp [hz0]; exact hz5.symm
  have hinv4 : (z ^ 4)⁻¹ = z := by field_simp [hz0]; exact hz5.symm
  have hz_pow_mod : ∀ k : ℕ, z ^ k = z ^ (k % 5) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, hz5, one_pow, one_mul]
  set a : ℂ := z - z ^ 4; set b : ℂ := z ^ 2 - z ^ 3; set s5 : ℂ := z + z ^ 4 - z ^ 2 - z ^ 3
  have hs5_sq : s5 ^ 2 = 5 := by
    dsimp only [s5]; linear_combination (z ^ 3 + 2 * z ^ 2 - 2 * z - 4) * hz5 - (2 * z ^ 2 + 2 * z + 4) * hcyclo
  have hs5_ne : s5 ≠ 0 := fun h ↦ by rw [h, zero_pow (by decide)] at hs5_sq; norm_num at hs5_sq
  have ht1 : (1 + z) / (2 * (1 - z)) = (3 * a + b) / 10 := by
    have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
    field_simp [hne]; dsimp only [a, b]; linear_combination -3 * hz5 + 2 * hcyclo
  have ht2 : (1 + z ^ 2) / (2 * (1 - z ^ 2)) = (-a + 3 * b) / 10 := by
    have hne : (1 : ℂ) - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz2_ne1.symm
    field_simp [hne]; dsimp only [a, b]; linear_combination (-z + 3) * hz5 + (z - 2) * hcyclo
  have ht4 : (1 + z ^ 4) / (2 * (1 - z ^ 4)) = -(3 * a + b) / 10 := by
    have hne : (1 : ℂ) - z ^ 4 ≠ 0 := sub_ne_zero.mpr hz4_ne1.symm
    field_simp [hne]; dsimp only [a, b]
    linear_combination (-3 * z ^ 3 + 2 * z ^ 2 + z + 3) * hz5 + (-2 * z ^ 3 - 2 * z ^ 2 - 3 * z - 2) * hcyclo
  set c1 : ℂ := (a + 7 * b) / 10; set c2 : ℂ := (-7 * a + b) / 10
  have hS1_eq : ellS z + ellS (z ^ 2) + ellS (z ^ 2) =
      PowerSeries.C c1 * PowerSeries.map (Int.castRingHom ℂ) U -
      PowerSeries.C c2 * PowerSeries.map (Int.castRingHom ℂ) V := by
    ext d; cases d with
    | zero =>
      simp only [U, V, L1, L2, map_add, map_sub, map_mul, map_one, map_ofNat,
        map_lambertProg_int ℂ (by decide), PowerSeries.coeff_C_mul, coeff_ellS_zero,
        PowerSeries.coeff_one, ite_eq_left rfl, coeff_lambertProg_diag (by decide) (by decide),
        ht1, ht2]
      dsimp only [c1]; ring
    | succ d =>
      set N := d + 1; have hN : 0 < N := Nat.succ_pos d
      simp only [U, V, L1, L2, map_add, map_sub, map_mul, map_one, map_ofNat,
        map_lambertProg_int ℂ (by decide), PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
        ite_eq_right hN.ne', coeff_ellS_pos _ hN, coeff_lambertProg_diag (by decide) (by decide),
        hinv1, hinv2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, hz_pow_mod k, hz_pow_mod (4 * k),
        hz_pow_mod (2 * k), hz_pow_mod (3 * k), Nat.mul_mod 4 k 5, Nat.mul_mod 2 k 5, Nat.mul_mod 3 k 5]
      dsimp only [c1, c2, a, b]; have hlt : k % 5 < 5 := Nat.mod_lt k (by decide)
      interval_cases (k % 5) <;> norm_num <;> ring
  have hS2_eq : ellS (z ^ 2) + ellS (z ^ 4) + ellS (z ^ 4) =
      PowerSeries.C c2 * PowerSeries.map (Int.castRingHom ℂ) U +
      PowerSeries.C c1 * PowerSeries.map (Int.castRingHom ℂ) V := by
    ext d; cases d with
    | zero =>
      simp only [U, V, L1, L2, map_add, map_sub, map_mul, map_one, map_ofNat,
        map_lambertProg_int ℂ (by decide), PowerSeries.coeff_C_mul, coeff_ellS_zero,
        PowerSeries.coeff_one, ite_eq_left rfl, coeff_lambertProg_diag (by decide) (by decide),
        ht2, ht4]
      dsimp only [c2]; ring
    | succ d =>
      set N := d + 1; have hN : 0 < N := Nat.succ_pos d
      simp only [U, V, L1, L2, map_add, map_sub, map_mul, map_one, map_ofNat,
        map_lambertProg_int ℂ (by decide), PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
        ite_eq_right hN.ne', coeff_ellS_pos _ hN, coeff_lambertProg_diag (by decide) (by decide),
        hinv2, hinv4]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, hz_pow_mod k, hz_pow_mod (4 * k),
        hz_pow_mod (2 * k), hz_pow_mod (3 * k), Nat.mul_mod 4 k 5, Nat.mul_mod 2 k 5, Nat.mul_mod 3 k 5]
      dsimp only [c1, c2, a, b]; have hlt : k % 5 < 5 := Nat.mod_lt k (by decide)
      interval_cases (k % 5) <;> norm_num <;> ring
  have hcyc1 := ellS_cyclic_sq (u := z) (v := z ^ 2) (w := z ^ 2) (by linear_combination hz5)
    hz_ne1 hz2_ne1 hz2_ne1
  have hcyc2 := ellS_cyclic_sq (u := z ^ 2) (v := z ^ 4) (w := z ^ 4)
    (by linear_combination (z ^ 5 + 1) * hz5) hz2_ne1 hz4_ne1 hz4_ne1
  have hD4 : ellD (z ^ 4) = ellD z := by
    rw [← hinv1]; ext d; cases d with
    | zero =>
      rw [coeff_ellD_zero, coeff_ellD_zero]
      have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
      have hne' : (1 : ℂ) - z⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ hz_ne1 (inv_eq_one.mp h.symm)
      field_simp [hz0, hne, hne']; ring
    | succ d =>
      rw [coeff_ellD_pos _ (Nat.succ_pos d), coeff_ellD_pos _ (Nat.succ_pos d), inv_inv]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hD4] at hcyc2
  have hc_sum : c1 ^ 2 + c2 ^ 2 = -(5 / 2 : ℂ) := by
    dsimp only [c1, c2, a, b]
    linear_combination (-(1 / 2) * z ^ 3 - (1 / 2) * z ^ 2 - z - 1 / 2) * hz5 +
      ((1 / 2) * z ^ 3 + (1 / 2) * z ^ 2 + (1 / 2) * z + 1 / 2) * hcyclo
  have hc_diff : c1 ^ 2 - c2 ^ 2 = s5 / 5 := by
    dsimp only [c1, c2, a, b, s5]
    linear_combination (-(1 / 5) * z ^ 3 + (1 / 5) * z ^ 2 - (2 / 5) * z + 1 / 5) * hz5 +
      (-(1 / 5) * z ^ 3 - (1 / 5) * z ^ 2 + (1 / 5) * z + 1 / 5) * hcyclo
  have hc_prod : c1 * c2 = 11 * s5 / 20 := by
    dsimp only [c1, c2, a, b, s5]
    linear_combination (-(11 / 20) * z ^ 3 + (11 / 20) * z ^ 2 - (11 / 10) * z + 11 / 20) * hz5 +
      (-(11 / 20) * z ^ 3 - (11 / 20) * z ^ 2 + (11 / 20) * z + 11 / 20) * hcyclo
  have hd0_1 : z / (1 - z) ^ 2 = (z ^ 3 + z ^ 2 - 2) / 5 := by
    have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
    field_simp [hne]; linear_combination (z - 2) * hz5 + (z + 2) * hcyclo
  have hd0_2 : z ^ 2 / (1 - z ^ 2) ^ 2 = (-z ^ 3 - z ^ 2 - 3) / 5 := by
    have hne : (1 : ℂ) - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz2_ne1.symm
    field_simp [hne]; linear_combination (-z ^ 2 - z + 2) * hz5 + (-2 * z ^ 2 - 2 * z + 3) * hcyclo
  -- Identity 1: 4 * (U^2 + V^2) = 5 P(q^5) - P(q)
  have hId1 : 4 * (U ^ 2 + V ^ 2) = 5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ := by
    apply powerSeries_eq_of_map_intCast_complex
    set UC := PowerSeries.map (Int.castRingHom ℂ) U
    set VC := PowerSeries.map (Int.castRingHom ℂ) V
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
          simpa using (PowerSeries.coeff_expand_mul (eisensteinP ℂ) (p := 5) (by decide) 0).trans hP0
        simp only [map_add, map_sub, map_smul, map_mul, map_ofNat, PowerSeries.coeff_C, ite_eq_left rfl,
          PowerSeries.coeff_C_mul, coeff_ellD_zero, coeff_ellE_eq_sigma, smul_eq_mul, hP0, hP50,
          hd0_1, hd0_2]
        ring
      | succ d =>
        set N := d + 1; have hN : 0 < N := Nat.succ_pos d
        simp only [map_add, map_sub, map_smul, map_ofNat, PowerSeries.coeff_C, ite_eq_right hN.ne',
          PowerSeries.coeff_C_mul, coeff_ellD_pos _ hN, coeff_ellE_eq_sigma, smul_eq_mul, hinv1, hinv2,
          eisensteinP_eq_one_sub_24_ellE, PowerSeries.expand_sub, PowerSeries.expand_one,
          PowerSeries.expand_smul, PowerSeries.coeff_one]
        have hsig_split : ∑ k ∈ N.divisors, (k : ℂ) * (3 * (z ^ k + (z ^ 4) ^ k) + 3 * ((z ^ 2) ^ k + (z ^ 3) ^ k)) =
            15 * (if 5 ∣ N then ((ArithmeticFunction.sigma 1 (N / 5) : ℕ) : ℂ) * 5 else 0) -
              3 * ((ArithmeticFunction.sigma 1 N : ℕ) : ℂ) := by
          have hterm : ∀ k ∈ N.divisors,
              (k : ℂ) * (3 * (z ^ k + (z ^ 4) ^ k) + 3 * ((z ^ 2) ^ k + (z ^ 3) ^ k)) =
                (if 5 ∣ k then 15 * (k : ℂ) else 0) - 3 * (k : ℂ) := fun k _ ↦ by
            rw [← pow_mul, ← pow_mul, ← pow_mul, hz_pow_mod k, hz_pow_mod (4 * k),
              hz_pow_mod (2 * k), hz_pow_mod (3 * k), Nat.mul_mod 4 k 5, Nat.mul_mod 2 k 5,
              Nat.mul_mod 3 k 5, Nat.dvd_iff_mod_eq_zero]
            have hlt : k % 5 < 5 := Nat.mod_lt k (by decide)
            interval_cases (k % 5) <;> norm_num <;> linear_combination 3 * (k : ℂ) * hcyclo
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ArithmeticFunction.sigma_apply]
          simp only [pow_one, Nat.cast_sum]; congr 1
          by_cases h5 : 5 ∣ N
          · rw [ite_eq_left h5, ← Finset.sum_filter, ← Finset.mul_sum, ArithmeticFunction.sigma_apply]
            simp only [pow_one, Nat.cast_sum, Finset.sum_mul]; congr 1
            exact Finset.sum_bij (fun k _ ↦ k / 5)
              (fun k hk ↦ by
                simp only [Finset.mem_filter, Nat.mem_divisors] at hk
                exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div_of_dvd hk.2 hk.1.1,
                  (Nat.div_pos (Nat.le_of_dvd hN h5) (by decide)).ne'⟩)
              (fun k₁ hk₁ k₂ hk₂ h ↦ by
                simp only [Finset.mem_filter] at hk₁ hk₂
                rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, h])
              (fun q hq ↦ by
                obtain ⟨hqd, _⟩ := Nat.mem_divisors.mp hq
                exact ⟨5 * q, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
                  ⟨by have := Nat.mul_dvd_mul_left 5 hqd; rwa [Nat.mul_div_cancel' h5] at this, hN.ne'⟩,
                  dvd_mul_right 5 q⟩, Nat.mul_div_cancel_left q (by decide)⟩)
              (fun k hk ↦ by
                simp only [Finset.mem_filter] at hk
                exact_mod_cast (Nat.mul_div_cancel' hk.2).symm.trans (mul_comm 5 (k / 5)))
          · rw [ite_eq_right h5]
            exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun h5k ↦ h5 (h5k.trans (Nat.dvd_of_mem_divisors hk))
        have hsum_comb :
            ((∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k)) +
              (∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k)) +
              (∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k))) +
            ((∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k)) +
              (∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k)) +
              (∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k))) =
            ∑ k ∈ N.divisors, (k : ℂ) * (3 * (z ^ k + (z ^ 4) ^ k) + 3 * ((z ^ 2) ^ k + (z ^ 3) ^ k)) := by
          simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hexpE : (ellE.expand 5 (by decide)).coeff N =
            if 5 ∣ N then ((ArithmeticFunction.sigma 1 (N / 5) : ℕ) : ℂ) else 0 := by
          by_cases h5 : 5 ∣ N
          · obtain ⟨q, rfl⟩ := h5
            rw [ite_eq_left (dvd_mul_right 5 q), PowerSeries.coeff_expand_mul,
              Nat.mul_div_cancel_left q (by decide), coeff_ellE_eq_sigma,
              ite_eq_right (by rintro rfl; simp at hN)]
          · rw [ite_eq_right h5, PowerSeries.coeff_expand_of_not_dvd 5 (by decide) _ h5]
        rw [hexpE]
        have hLHS_r : (0 + ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k) +
              ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k) +
              ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k) -
              6 * ((ArithmeticFunction.sigma 1 N : ℕ) : ℂ)) +
            (0 + ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 3) ^ k) +
              ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k) +
              ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 4) ^ k) -
              6 * ((ArithmeticFunction.sigma 1 N : ℕ) : ℂ)) =
            (∑ k ∈ N.divisors, (k : ℂ) * (3 * (z ^ k + (z ^ 4) ^ k) + 3 * ((z ^ 2) ^ k + (z ^ 3) ^ k))) -
              12 * ((ArithmeticFunction.sigma 1 N : ℕ) : ℂ) := by linear_combination hsum_comb
        rw [hLHS_r, hsig_split]
        by_cases h5 : 5 ∣ N <;> simp [h5] <;> ring
    have heq : PowerSeries.C (-(5 / 2 : ℂ)) * (UC ^ 2 + VC ^ 2) =
        PowerSeries.C (-(5 / 8 : ℂ)) * (5 * (eisensteinP ℂ).expand 5 (by decide) - eisensteinP ℂ) := by
      rw [← hLHS, ← hRHS, hcyc1, hcyc2]
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_expand_int_complex,
      map_eisensteinP_hom]
    have h8 : PowerSeries.C (-(5 / 2 : ℂ)) = PowerSeries.C (-(5 / 8 : ℂ)) * 4 := by
      rw [← map_ofNat PowerSeries.C 4, ← map_mul]; norm_num
    have hU : IsUnit (PowerSeries.C (-(5 / 8 : ℂ))) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]; norm_num
    exact hU.mul_left_cancel (by rw [← mul_assoc, mul_comm _ (4 : ℂ⟦X⟧), mul_assoc, ← h8]; exact heq)
  -- Identity 2: U^2 - 11 U V - V^2 = leg5Weight2
  have hId2 : U ^ 2 - 11 * U * V - V ^ 2 = leg5Weight2 ℤ := by
    apply powerSeries_eq_of_map_intCast_complex
    set UC := PowerSeries.map (Int.castRingHom ℂ) U
    set VC := PowerSeries.map (Int.castRingHom ℂ) V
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
          PowerSeries.coeff_mk, ite_eq_left rfl, Int.cast_one, mul_one, coeff_ellD_zero, hd0_1, hd0_2]
        dsimp only [s5]; linear_combination -(1 / 5) * hcyclo
      | succ d =>
        set N := d + 1; have hN : 0 < N := Nat.succ_pos d
        simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, leg5Weight2,
          PowerSeries.coeff_mk, ite_eq_right hN.ne', coeff_ellD_pos _ hN, hinv1, hinv2,
          Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_sum, Int.cast_natCast]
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
            ∑ k ∈ N.divisors, -s5 * ((leg5 k : ℤ) : ℂ) * (k : ℂ) by rw [← Finset.mul_sum]; ring]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← pow_mul, ← pow_mul, ← pow_mul, hz_pow_mod k, hz_pow_mod (4 * k),
          hz_pow_mod (2 * k), hz_pow_mod (3 * k), Nat.mul_mod 4 k 5, Nat.mul_mod 2 k 5, Nat.mul_mod 3 k 5]
        unfold leg5; dsimp only [s5]; have hlt : k % 5 < 5 := Nat.mod_lt k (by decide)
        interval_cases (k % 5) <;> norm_num <;> ring
    have heq : PowerSeries.C (s5 / 5) * (UC ^ 2 - 11 * UC * VC - VC ^ 2) =
        PowerSeries.C (s5 / 5) * PowerSeries.map (Int.castRingHom ℂ) (leg5Weight2 ℤ) := by
      rw [← hLHS, ← hRHS, hcyc1, hcyc2]
    have hU : IsUnit (PowerSeries.C (s5 / 5)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]
      exact isUnit_iff_ne_zero.mpr (div_ne_zero hs5_ne (by norm_num))
    simpa [UC, VC] using hU.mul_left_cancel heq
  -- Step 2: Uniqueness against U_η = G^3/H^2 * f₅^2, V_η = q * H^3/G^2 * f₅^2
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
    have h364 := LN_p364_eq6_cleared (R := ℤ)
    have hR : rogersCF ℤ * G = H := rogersCF_eq_rogersH_div_rogersG ℤ
    have hR5 : (rogersCF ℤ) ^ 5 * G ^ 5 = H ^ 5 := by rw [← mul_pow, hR]
    have hR10 : (rogersCF ℤ) ^ 10 * G ^ 10 = H ^ 10 := by rw [← mul_pow, hR]
    have h1 : 4 * ((G ^ 10 + X ^ 2 * H ^ 10) * f5 ^ 5) =
        H ^ 5 * G ^ 5 * f1 * (5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ) := by
      have hG10 := congrArg (· * G ^ 10) h364
      linear_combination hG10 + 4 * X ^ 2 * f5 ^ 5 * hR10 -
        G ^ 5 * f1 * (5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ) * hR5
    have hU : IsUnit (G ^ 4 * H ^ 4 * f5) :=
      (((isUnit_rogersG ℤ).pow 4).mul ((isUnit_rogersH ℤ).pow 4)).mul
        (isUnit_eulerProdPow ℤ (k := 5) (by decide))
    apply hU.mul_left_cancel
    linear_combination h1 + 4 * G ^ 4 * f5 * (H ^ 2 * Uh + G ^ 3 * f5 ^ 2) * hUh_eq +
      4 * H ^ 4 * f5 * (G ^ 2 * Vh + X * H ^ 3 * f5 ^ 2) * hVh_eq -
      G ^ 4 * H ^ 4 * (5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ) * hGHf
  have hId2_h : Uh ^ 2 - 11 * Uh * Vh - Vh ^ 2 = leg5Weight2 ℤ := by
    have hicos := LN_p055_mod_rr_icos ℤ
    have hleg := leg5Weight2_mul_eulerProdPow_five
    have hU : IsUnit (G ^ 5 * H ^ 5 * f5) :=
      (((isUnit_rogersG ℤ).pow 5).mul ((isUnit_rogersH ℤ).pow 5)).mul
        (isUnit_eulerProdPow ℤ (k := 5) (by decide))
    apply hU.mul_left_cancel
    have hf15 : G ^ 5 * H ^ 5 * f1 ^ 5 = f5 ^ 5 := by
      have := congrArg (· ^ 5) hGHf; linear_combination this
    linear_combination -f5 ^ 5 * hicos + G ^ 5 * H ^ 5 * hleg + hf15 +
      G ^ 5 * H * f5 * (H ^ 2 * Uh + G ^ 3 * f5 ^ 2) * hUh_eq -
      11 * G ^ 3 * H ^ 3 * f5 * (G ^ 2 * Vh) * hUh_eq -
      11 * G ^ 3 * H ^ 3 * f5 * (G ^ 3 * f5 ^ 2) * hVh_eq -
      G * H ^ 5 * f5 * (G ^ 2 * Vh + X * H ^ 3 * f5 ^ 2) * hVh_eq
  have hA : U ^ 2 + V ^ 2 = Uh ^ 2 + Vh ^ 2 :=
    mul_intCast_cancel (by decide : (4 : ℤ) ≠ 0) (by rw [hId1, hId1_h])
  have hB : U ^ 2 - 11 * U * V - V ^ 2 = Uh ^ 2 - 11 * Uh * Vh - Vh ^ 2 := hId2.trans hId2_h.symm
  have hU0 : U.constantCoeff = 1 := by
    simp [U, L1, L2, constantCoeff_lambertProg_zero (by decide)]
  have hV0 : V.constantCoeff = 0 := by
    simp [V, L1, L2, constantCoeff_lambertProg_zero (by decide)]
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
      rw [hA, hB] at h1; linear_combination h1 - h2
    have hnz : (125 * (U * V + Uh * Vh) + 22 * (U ^ 2 - 11 * U * V - V ^ 2)).constantCoeff ≠ 0 := by
      simp [hU0, hV0, hUh0, hVh0]
    exact sub_eq_zero.mp (mul_left_cancel_of_constantCoeff_ne_zero hnz (by rw [mul_comm, hquad, mul_zero]))
  have hU_eq : U = Uh := eq_of_pow_eq_of_constantCoeff_eq_one (by decide : 2 ≠ 0) hU0 hUh0
    (mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) (by linear_combination hA + hB + 11 * hUV))
  have hV_eq : V = Vh := mul_left_cancel_of_constantCoeff_ne_zero (by rw [hU0]; decide) (by rw [hUV, hU_eq])
  exact ⟨by rw [hU_eq, hUh_eq], by rw [hV_eq, hVh_eq]⟩

/-- Catalog ID: LN_p048_qs_01
Book p. 48, level-5 Lambert identity (cleared-denominator form over any `CommRing R`):
`G(q)³ * f(-q⁵)² = H(q)² * (1 + 3 (L_{5,1} - L_{5,4}) + (L_{5,2} - L_{5,3}))`. -/
theorem LN_p048_qs_01_cleared (R : Type*) [CommRing R] :
    (rogersG R) ^ 3 * (eulerProdPow R 5) ^ 2 =
      (rogersH R) ^ 2 * (1 + 3 * (lambertProg 5 1 5 1 - lambertProg 5 4 5 4) +
        (lambertProg 5 2 5 2 - lambertProg 5 3 5 3)) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) lambert_p048_pair_int.1
  simpa only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_rogersG, map_rogersH,
    map_eulerProdPow, map_lambertProg_int R (by decide)] using h

/-- Catalog ID: LN_p048_qs_01
Book p. 48, level-5 Lambert identity over any field `K`:
`G(q)³ / H(q)² * f(-q⁵)² = 1 + 3 (L_{5,1} - L_{5,4}) + (L_{5,2} - L_{5,3})`. -/
theorem LN_p048_qs_01 {K : Type*} [Field K] :
    (rogersG K) ^ 3 * ((rogersH K) ^ 2)⁻¹ * (eulerProdPow K 5) ^ 2 =
      1 + 3 * (lambertProg 5 1 5 1 - lambertProg 5 4 5 4) +
        (lambertProg 5 2 5 2 - lambertProg 5 3 5 3) := by
  have h := LN_p048_qs_01_cleared K
  have hH : ((rogersH K) ^ 2).constantCoeff ≠ 0 := by simp
  calc (rogersG K) ^ 3 * ((rogersH K) ^ 2)⁻¹ * (eulerProdPow K 5) ^ 2
      = ((rogersG K) ^ 3 * (eulerProdPow K 5) ^ 2) * ((rogersH K) ^ 2)⁻¹ := by ring
    _ = ((rogersH K) ^ 2 * (1 + 3 * (lambertProg 5 1 5 1 - lambertProg 5 4 5 4) +
          (lambertProg 5 2 5 2 - lambertProg 5 3 5 3))) * ((rogersH K) ^ 2)⁻¹ := by rw [h]
    _ = (1 + 3 * (lambertProg 5 1 5 1 - lambertProg 5 4 5 4) +
          (lambertProg 5 2 5 2 - lambertProg 5 3 5 3)) * ((rogersH K) ^ 2 * ((rogersH K) ^ 2)⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ hH, mul_one]

/-- Catalog ID: LN_p048_qs_02
Book p. 48, companion level-5 Lambert identity (cleared-denominator form over any `CommRing R`):
`q * H(q)³ * f(-q⁵)² = G(q)² * ((L_{5,1} - L_{5,4}) - 3 (L_{5,2} - L_{5,3}))`. -/
theorem LN_p048_qs_02_cleared (R : Type*) [CommRing R] :
    X * (rogersH R) ^ 3 * (eulerProdPow R 5) ^ 2 =
      (rogersG R) ^ 2 * ((lambertProg 5 1 5 1 - lambertProg 5 4 5 4) -
        3 * (lambertProg 5 2 5 2 - lambertProg 5 3 5 3)) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) lambert_p048_pair_int.2
  simpa only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    map_rogersG, map_rogersH, map_eulerProdPow, map_lambertProg_int R (by decide)] using h

/-- Catalog ID: LN_p048_qs_02
Book p. 48, companion level-5 Lambert identity over any field `K`:
`q * H(q)³ / G(q)² * f(-q⁵)² = (L_{5,1} - L_{5,4}) - 3 (L_{5,2} - L_{5,3})`. -/
theorem LN_p048_qs_02 {K : Type*} [Field K] :
    X * (rogersH K) ^ 3 * ((rogersG K) ^ 2)⁻¹ * (eulerProdPow K 5) ^ 2 =
      (lambertProg 5 1 5 1 - lambertProg 5 4 5 4) -
        3 * (lambertProg 5 2 5 2 - lambertProg 5 3 5 3) := by
  have h := LN_p048_qs_02_cleared K
  have hG : ((rogersG K) ^ 2).constantCoeff ≠ 0 := by simp
  calc X * (rogersH K) ^ 3 * ((rogersG K) ^ 2)⁻¹ * (eulerProdPow K 5) ^ 2
      = (X * (rogersH K) ^ 3 * (eulerProdPow K 5) ^ 2) * ((rogersG K) ^ 2)⁻¹ := by ring
    _ = ((rogersG K) ^ 2 * ((lambertProg 5 1 5 1 - lambertProg 5 4 5 4) -
          3 * (lambertProg 5 2 5 2 - lambertProg 5 3 5 3))) * ((rogersG K) ^ 2)⁻¹ := by rw [h]
    _ = ((lambertProg 5 1 5 1 - lambertProg 5 4 5 4) -
          3 * (lambertProg 5 2 5 2 - lambertProg 5 3 5 3)) * ((rogersG K) ^ 2 * ((rogersG K) ^ 2)⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ hG, mul_one]

end Level5LambertP48

/-! ### Section 2: Book p. 53 Level-7 Cube-Root Legendre–Lambert Identity (`LN_p053_qs_leg2`) -/

section Level7LegendreLambert

/-- The Legendre symbol `(n / 7) ∈ {-1, 0, 1}`. -/
def leg7 (n : ℕ) : ℤ := match n % 7 with | 1 | 2 | 4 => 1 | 3 | 5 | 6 => -1 | _ => 0

/-- The level-7 Legendre–Lambert series `∑_{n ≥ 1} (n / 7) n^e q^n / (1 - q^n)`. -/
noncomputable def leg7Lambert (R : Type*) [CommRing R] (e : ℕ) : R⟦X⟧ :=
  psSum fun n ↦ (((leg7 (n + 1) * ((n + 1 : ℕ) : ℤ) ^ e : ℤ) : R) •
    ((X : R⟦X⟧) ^ (n + 1) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1))

theorem map_leg7Lambert {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (e : ℕ) :
    PowerSeries.map φ (leg7Lambert R e) = leg7Lambert S e := by
  unfold leg7Lambert; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (1 - (X : R⟦X⟧) ^ (n + 1)).constantCoeff = 1 := by
    simp [zero_pow (Nat.succ_ne_zero n)]
  rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
    map_mul, PowerSeries.map_C, map_intCast, map_mul, map_pow, PowerSeries.map_X,
    map_invOfUnit_of_eq_one _ hcc, map_sub, map_one, map_pow, PowerSeries.map_X]

theorem coeff_leg7Lambert (R : Type*) [CommRing R] (e d : ℕ) :
    (leg7Lambert R e).coeff d =
      if d = 0 then 0 else ∑ k ∈ d.divisors, (leg7 k : R) * (k : R) ^ e := by
  suffices hZ : (leg7Lambert ℤ e).coeff d =
      if d = 0 then 0 else ∑ k ∈ d.divisors, leg7 k * (k : ℤ) ^ e by
    have hm := congrArg (PowerSeries.coeff d) (map_leg7Lambert (Int.castRingHom R) e)
    rw [PowerSeries.coeff_map, hZ] at hm
    rw [← hm]; split_ifs <;> simp
  unfold leg7Lambert
  cases d with
  | zero =>
    rw [ite_eq_left rfl, coeff_psSum_eq_sum (N := 1)
      (fun n k hk ↦ by rw [map_zsmul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), smul_zero])
      (by decide)]
    simp [PowerSeries.coeff_X_pow_mul']
  | succ d =>
    set N := d + 1; have hN : 0 < N := Nat.succ_pos d
    rw [ite_eq_right hN.ne', coeff_psSum_eq_sum (N := N + 1)
      (fun n k hk ↦ by rw [map_zsmul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), smul_zero])
      (by omega)]
    rw [Finset.sum_range_succ, map_zsmul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), smul_zero, add_zero]
    have hgeom : ∀ n : ℕ, ((X : ℤ⟦X⟧) ^ (n + 1) *
        PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (n + 1)) 1).coeff N =
        if (n + 1) ∣ N then 1 else 0 := fun n ↦ by
      have hc := congrArg (PowerSeries.coeff N)
        (show PowerSeries.map (Int.castRingHom ℂ) ((X : ℤ⟦X⟧) ^ (n + 1) *
            PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (n + 1)) 1) = geomC 1 (n + 1) by
          have hcc : (1 - (X : ℤ⟦X⟧) ^ (n + 1)).constantCoeff = 1 := by
            simp [zero_pow (Nat.succ_ne_zero n)]
          rw [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc,
            map_sub, map_one, map_pow, PowerSeries.map_X]; simp [geomC])
      rw [PowerSeries.coeff_map, coeff_geomC 1 (Nat.succ_pos n), one_pow] at hc
      exact Int.cast_injective (α := ℂ) (by simpa [hN.ne'] using hc)
    have hfilt : ∑ n ∈ Finset.range N, ((leg7 (n + 1) * ((n + 1 : ℕ) : ℤ) ^ e : ℤ) •
        ((X : ℤ⟦X⟧) ^ (n + 1) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (n + 1)) 1)).coeff N =
        ∑ n ∈ (Finset.range N).filter (fun n ↦ (n + 1) ∣ N), leg7 (n + 1) * ((n + 1 : ℕ) : ℤ) ^ e := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_zsmul, hgeom n, zsmul_eq_mul, Int.cast_id]; split_ifs <;> ring
    rw [hfilt]
    exact Finset.sum_bij (fun n _ ↦ n + 1)
      (fun n hn ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        exact Nat.mem_divisors.mpr ⟨hn.2, hN.ne'⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ by
        obtain ⟨hkd, _⟩ := Nat.mem_divisors.mp hk
        have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkd hN
        exact ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hN hkd; omega),
          by rwa [Nat.sub_add_cancel hkpos]⟩, Nat.sub_add_cancel hkpos⟩)
      (fun _ _ ↦ rfl)

/-- **Key Weight-2 Level-7 Square Identity**:
`6 * (1 + 2 ∑_{n≥1} (n/7) qⁿ/(1-qⁿ))² = 7 P(q⁷) - P(q)`, proved cleanly from `ellS_cyclic_sq`
at `(ζ₇, ζ₇², ζ₇⁴)`! -/
private theorem six_mul_leg7_theta_sq :
    6 * (1 + 2 * leg7Lambert ℤ 0) ^ 2 = 7 * (eisensteinP ℤ).expand 7 (by decide) - eisensteinP ℤ := by
  apply powerSeries_eq_of_map_intCast_complex
  set T : ℂ⟦X⟧ := 1 + 2 * leg7Lambert ℂ 0
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hz7 : z ^ 7 = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I / 7) ^ 7 = 1
    rw [← Complex.exp_nat_mul]; push_cast
    rw [show (7 : ℂ) * (2 * ↑Real.pi * Complex.I / 7) = 2 * ↑Real.pi * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  have hz_ne1 : z ≠ 1 := by
    intro h; have him := congrArg Complex.im h
    simp only [z, show 2 * ↑Real.pi * Complex.I / 7 = ↑(2 * Real.pi / 7) * Complex.I by push_cast; ring,
      Complex.exp_mul_I_im, Complex.one_im] at him
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne' him
  have hcyclo7 : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 = 0 := by
    have h : (z - 1) * (1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6) = 0 := by linear_combination hz7
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hz_ne1)
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_pow (by decide)] at hz7; exact zero_ne_one hz7
  have hz2_ne1 : z ^ 2 ≠ 1 := fun h ↦ hz_ne1 (by
    have h6 : z ^ 6 = 1 := by linear_combination (z ^ 4 + z ^ 2 + 1) * h
    linear_combination hz7 - z * h6)
  have hz4_ne1 : z ^ 4 ≠ 1 := fun h ↦ hz_ne1 (by
    have h8 : z ^ 8 = 1 := by linear_combination (z ^ 4 + 1) * h
    linear_combination h8 - z * hz7)
  have hinv1 : z⁻¹ = z ^ 6 := by field_simp [hz0]; exact hz7.symm
  have hinv2 : (z ^ 2)⁻¹ = z ^ 5 := by field_simp [hz0]; exact hz7.symm
  have hinv4 : (z ^ 4)⁻¹ = z ^ 3 := by field_simp [hz0]; exact hz7.symm
  have hz_pow_mod : ∀ k : ℕ, z ^ k = z ^ (k % 7) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 7, pow_add, pow_mul, hz7, one_pow, one_mul]
  set g : ℂ := z + z ^ 2 + z ^ 4 - z ^ 3 - z ^ 5 - z ^ 6
  have hg_sq : g ^ 2 = -7 := by
    dsimp only [g]
    linear_combination (z ^ 5 + 2 * z ^ 4 - z ^ 3 + z - 6) * hz7 + 1 * hcyclo7
  have hS_sum : ellS z + ellS (z ^ 2) + ellS (z ^ 4) = PowerSeries.C (g / 2) * T := by
    ext d; cases d with
    | zero =>
      simp only [T, map_add, map_mul, map_ofNat, coeff_ellS_zero, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_one, ite_eq_left rfl, coeff_leg7Lambert, mul_zero, add_zero, mul_one]
      have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
      have h2 : (1 : ℂ) - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz2_ne1.symm
      have h4 : (1 : ℂ) - z ^ 4 ≠ 0 := sub_ne_zero.mpr hz4_ne1.symm
      field_simp [h1, h2, h4]; dsimp only [g]
      linear_combination (-z ^ 6 + 3 * z ^ 4 - 2 * z ^ 3 + z ^ 2 + 2 * z - 3) * hz7
    | succ d =>
      set N := d + 1; have hN : 0 < N := Nat.succ_pos d
      simp only [T, map_add, map_mul, map_ofNat, coeff_ellS_pos _ hN, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_one, ite_eq_right hN.ne', coeff_leg7Lambert, zero_add, hinv1, hinv2, hinv4,
        pow_zero, mul_one]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        hz_pow_mod k, hz_pow_mod (6 * k), hz_pow_mod (2 * k), hz_pow_mod (5 * k),
        hz_pow_mod (4 * k), hz_pow_mod (3 * k),
        Nat.mul_mod 6 k 7, Nat.mul_mod 2 k 7, Nat.mul_mod 5 k 7, Nat.mul_mod 4 k 7, Nat.mul_mod 3 k 7]
      unfold leg7; dsimp only [g]
      have hlt : k % 7 < 7 := Nat.mod_lt k (by decide)
      interval_cases (k % 7) <;> norm_num <;> ring
  have hcyc := ellS_cyclic_sq (u := z) (v := z ^ 2) (w := z ^ 4) (by linear_combination hz7)
    hz_ne1 hz2_ne1 hz4_ne1
  have hLHS : (ellS z + ellS (z ^ 2) + ellS (z ^ 4)) ^ 2 = PowerSeries.C (-(7 / 4 : ℂ)) * T ^ 2 := by
    rw [hS_sum, mul_pow, sq, ← map_mul, ← sq]
    congr 2; linear_combination (1 / 4 : ℂ) * hg_sq
  have hRHS : PowerSeries.C (1 / 4 : ℂ) + ellD z + ellD (z ^ 2) + ellD (z ^ 4) - (6 : ℂ) • ellE =
      PowerSeries.C (-(7 / 24 : ℂ)) * (7 * (eisensteinP ℂ).expand 7 (by decide) - eisensteinP ℂ) := by
    ext d; cases d with
    | zero =>
      have hP0 : (eisensteinP ℂ).coeff 0 = 1 := by
        rw [eisensteinP_eq_one_sub_24_ellE, map_sub, map_smul, coeff_ellE_eq_sigma]; simp
      have hP70 : ((eisensteinP ℂ).expand 7 (by decide)).coeff 0 = 1 := by
        simpa using (PowerSeries.coeff_expand_mul (eisensteinP ℂ) (p := 7) (by decide) 0).trans hP0
      have hD0 : z / (1 - z) ^ 2 + z ^ 2 / (1 - z ^ 2) ^ 2 + z ^ 4 / (1 - z ^ 4) ^ 2 = -2 := by
        have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
        have h2 : (1 : ℂ) - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz2_ne1.symm
        have h4 : (1 : ℂ) - z ^ 4 ≠ 0 := sub_ne_zero.mpr hz4_ne1.symm
        field_simp [h1, h2, h4]
        linear_combination (2 * z ^ 7 - 3 * z ^ 6 - z ^ 5 + 4 * z ^ 4 - 4 * z ^ 3 + z ^ 2 + 3 * z - 2) * hz7
      simp only [map_add, map_sub, map_smul, map_mul, map_ofNat, PowerSeries.coeff_C, ite_eq_left rfl,
        PowerSeries.coeff_C_mul, coeff_ellD_zero, coeff_ellE_eq_sigma, smul_eq_mul, hP0, hP70]
      linear_combination hD0
    | succ d =>
      set N := d + 1; have hN : 0 < N := Nat.succ_pos d
      simp only [map_add, map_sub, map_smul, map_ofNat, PowerSeries.coeff_C, ite_eq_right hN.ne',
        PowerSeries.coeff_C_mul, coeff_ellD_pos _ hN, coeff_ellE_eq_sigma, smul_eq_mul,
        hinv1, hinv2, hinv4, eisensteinP_eq_one_sub_24_ellE, PowerSeries.expand_sub,
        PowerSeries.expand_one, PowerSeries.expand_smul, PowerSeries.coeff_one]
      have hsig_split : ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ k + (z ^ 6) ^ k) + ((z ^ 2) ^ k + (z ^ 5) ^ k) +
            ((z ^ 4) ^ k + (z ^ 3) ^ k)) =
          7 * (if 7 ∣ N then ((ArithmeticFunction.sigma 1 (N / 7) : ℕ) : ℂ) * 7 else 0) -
            ((ArithmeticFunction.sigma 1 N : ℕ) : ℂ) := by
        have hterm : ∀ k ∈ N.divisors,
            (k : ℂ) * ((z ^ k + (z ^ 6) ^ k) + ((z ^ 2) ^ k + (z ^ 5) ^ k) +
              ((z ^ 4) ^ k + (z ^ 3) ^ k)) =
              (if 7 ∣ k then 7 * (k : ℂ) else 0) - (k : ℂ) := fun k _ ↦ by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
            hz_pow_mod k, hz_pow_mod (6 * k), hz_pow_mod (2 * k), hz_pow_mod (5 * k),
            hz_pow_mod (4 * k), hz_pow_mod (3 * k),
            Nat.mul_mod 6 k 7, Nat.mul_mod 2 k 7, Nat.mul_mod 5 k 7, Nat.mul_mod 4 k 7,
            Nat.mul_mod 3 k 7, Nat.dvd_iff_mod_eq_zero]
          have hlt : k % 7 < 7 := Nat.mod_lt k (by decide)
          interval_cases (k % 7) <;> norm_num <;> linear_combination (k : ℂ) * hcyclo7
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ArithmeticFunction.sigma_apply]
        simp only [pow_one, Nat.cast_sum]; congr 1
        by_cases h7 : 7 ∣ N
        · rw [ite_eq_left h7, ← Finset.sum_filter, ← Finset.mul_sum, ArithmeticFunction.sigma_apply]
          simp only [pow_one, Nat.cast_sum, Finset.sum_mul]; congr 1
          exact Finset.sum_bij (fun k _ ↦ k / 7)
            (fun k hk ↦ by
              simp only [Finset.mem_filter, Nat.mem_divisors] at hk
              exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div_of_dvd hk.2 hk.1.1,
                (Nat.div_pos (Nat.le_of_dvd hN h7) (by decide)).ne'⟩)
            (fun k₁ hk₁ k₂ hk₂ h ↦ by
              simp only [Finset.mem_filter] at hk₁ hk₂
              rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, h])
            (fun q hq ↦ by
              obtain ⟨hqd, _⟩ := Nat.mem_divisors.mp hq
              exact ⟨7 * q, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
                ⟨by have := Nat.mul_dvd_mul_left 7 hqd; rwa [Nat.mul_div_cancel' h7] at this, hN.ne'⟩,
                dvd_mul_right 7 q⟩, Nat.mul_div_cancel_left q (by decide)⟩)
            (fun k hk ↦ by
              simp only [Finset.mem_filter] at hk
              exact_mod_cast (Nat.mul_div_cancel' hk.2).symm.trans (mul_comm 7 (k / 7)))
        · rw [ite_eq_right h7]
          exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun h7k ↦ h7 (h7k.trans (Nat.dvd_of_mem_divisors hk))
      have hcomb :
          (0 + ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 6) ^ k) +
            ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 2) ^ k + (z ^ 5) ^ k) +
            ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ 4) ^ k + (z ^ 3) ^ k)) =
          ∑ k ∈ N.divisors, (k : ℂ) * ((z ^ k + (z ^ 6) ^ k) + ((z ^ 2) ^ k + (z ^ 5) ^ k) +
            ((z ^ 4) ^ k + (z ^ 3) ^ k)) := by
        rw [zero_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hexpE : (ellE.expand 7 (by decide)).coeff N =
          if 7 ∣ N then ((ArithmeticFunction.sigma 1 (N / 7) : ℕ) : ℂ) else 0 := by
        by_cases h7 : 7 ∣ N
        · obtain ⟨q, rfl⟩ := h7
          rw [ite_eq_left (dvd_mul_right 7 q), PowerSeries.coeff_expand_mul,
            Nat.mul_div_cancel_left q (by decide), coeff_ellE_eq_sigma,
            ite_eq_right (by rintro rfl; simp at hN)]
        · rw [ite_eq_right h7, PowerSeries.coeff_expand_of_not_dvd 7 (by decide) _ h7]
      rw [hcomb, hsig_split, hexpE]
      by_cases h7 : 7 ∣ N <;> simp [h7] <;> ring
  have heq : PowerSeries.C (-(7 / 4 : ℂ)) * T ^ 2 =
      PowerSeries.C (-(7 / 24 : ℂ)) * (7 * (eisensteinP ℂ).expand 7 (by decide) - eisensteinP ℂ) := by
    rw [← hLHS, ← hRHS, hcyc]
  have hTmap : PowerSeries.map (Int.castRingHom ℂ) (1 + 2 * leg7Lambert ℤ 0) = T := by
    simp only [T, map_add, map_mul, map_one, map_ofNat, map_leg7Lambert]
  simp only [map_sub, map_mul, map_pow, map_ofNat, hTmap, map_expand_int_complex,
    map_eisensteinP_hom]
  have h6 : PowerSeries.C (-(7 / 4 : ℂ)) = PowerSeries.C (-(7 / 24 : ℂ)) * 6 := by
    rw [← map_ofNat PowerSeries.C 6, ← map_mul]; norm_num
  have hU : IsUnit (PowerSeries.C (-(7 / 24 : ℂ))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]; norm_num
  exact hU.mul_left_cancel (by rw [← mul_assoc, mul_comm _ (6 : ℂ⟦X⟧), mul_assoc, ← h6]; exact heq)

private lemma etaFormalProd_seven (a b : ℤ) :
    etaFormalProd ℂ 7 (fun δ ↦ if δ = 1 then a else if δ = 7 then b else 0) =
      ((eulerProdUnit ℂ (by decide : 1 ≠ 0) ^ a : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
      ((eulerProdUnit ℂ (by decide : 7 ≠ 0) ^ b : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := by
  have hdiv : (7 : ℕ).divisors = {1, 7} := by decide
  rw [etaFormalProd, hdiv, Finset.prod_pair (by decide : (1 : ℕ) ≠ 7)]
  simp

/-- Helper: `ModularForm` power `f^3` of weight `6` from a weight-`2` modular form. -/
private noncomputable def mfCubeWeight2 {N : ℕ} (f : ModularForm (CongruenceSubgroup.Gamma0 N) 2) :
    ModularForm (CongruenceSubgroup.Gamma0 N) 6 :=
  ModularForm.mcast (by decide : (2 : ℤ) + (2 + 2) = 6) (f.mul (f.mul f))

private lemma qExpansion_mfCubeWeight2 {N : ℕ} (f : ModularForm (CongruenceSubgroup.Gamma0 N) 2) :
    qExpansion 1 (mfCubeWeight2 f : ℍ → ℂ) = (qExpansion 1 f) ^ 3 := by
  have hper : Periodic ((f : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_gamma0 N)
  have hbdd : IsBoundedAtImInfty (f : ℍ → ℂ) := ModularFormClass.bdd_at_infty f
  have han1 : AnalyticAt ℂ (cuspFunction 1 (f : ℍ → ℂ)) 0 :=
    analyticAt_cuspFunction_zero one_pos hper f.holo' hbdd
  have han2 : AnalyticAt ℂ (cuspFunction 1 ((f.mul f : ModularForm _ 4) : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (f.mul f) one_pos (one_mem_strictPeriods_gamma0 N)
  have hcoe : (mfCubeWeight2 f : ℍ → ℂ) = (f : ℍ → ℂ) * ((f.mul f : ModularForm _ 4) : ℍ → ℂ) := rfl
  have hcoe2 : ((f.mul f : ModularForm _ 4) : ℍ → ℂ) = (f : ℍ → ℂ) * (f : ℍ → ℂ) := rfl
  rw [hcoe, UpperHalfPlane.qExpansion_mul han1 han2, hcoe2, UpperHalfPlane.qExpansion_mul han1 han1]
  ring

private def ztLeg7Lambert (e B : ℕ) : ZTrunc :=
  ztOfFn B fun n ↦ if n = 0 then 0 else ∑ k ∈ n.divisors, leg7 k * (k : ℤ) ^ e

private lemma matchesUpTo_leg7Lambert (e B : ℕ) :
    MatchesUpTo B (leg7Lambert ℤ e) (ztLeg7Lambert e B) := fun k hk ↦ by
  rw [ztLeg7Lambert, ztCoeff_ztOfFn hk, coeff_leg7Lambert]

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
    have hT0 : T.constantCoeff = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [T, coeff_leg7Lambert]
    simp [R, f1, f7, hT0, constantCoeff_eulerProdPow ℤ (k := 7) (by decide)]
  apply eq_of_pow_eq_of_constantCoeff_eq_one (by decide : 2 ≠ 0) hL0 hR0
  -- Prove L^2 = R^2 by lifting (L^2 - R^2) / (f1^2 * f7^2) to ModularForm (Gamma0 7) 6 (Sturm bound = 4)
  let mkEta (a b : ℤ) (hk : ∑ δ ∈ (7 : ℕ).divisors, (if δ = 1 then a else if δ = 7 then b else 0) = 6)
      (h1 : (12 : ℤ) ∣ ∑ δ ∈ (7 : ℕ).divisors, (δ : ℤ) * (if δ = 1 then a else if δ = 7 then b else 0))
      (h2 : (12 : ℤ) ∣ ∑ δ ∈ (7 : ℕ).divisors, ((7 / δ : ℕ) : ℤ) * (if δ = 1 then a else if δ = 7 then b else 0))
      (hc : ∀ c ∈ (7 : ℕ).divisors, 0 ≤ etaCuspVal24N 7 (fun δ ↦ 2 * (if δ = 1 then a else if δ = 7 then b else 0)) c) :
      ModularForm (CongruenceSubgroup.Gamma0 7) 6 :=
    etaQuotientMF (N := 7) (fun δ ↦ if δ = 1 then a else if δ = 7 then b else 0) hk ⟨3, rfl⟩ h1 h2 hc
  let M0 := mkEta 7 (-1) (by decide) (by decide) (by decide) (by decide)
  let M1 := mkEta 5 1 (by decide) (by decide) (by decide) (by decide)
  let M2 := mkEta 3 3 (by decide) (by decide) (by decide) (by decide)
  let M3 := mkEta 1 5 (by decide) (by decide) (by decide) (by decide)
  let M4 := mkEta (-1) 7 (by decide) (by decide) (by decide) (by decide)
  let F_eta : ModularForm (CongruenceSubgroup.Gamma0 7) 6 :=
    M0 + (26 : ℂ) • M1 + (267 : ℂ) • M2 + (1274 : ℂ) • M3 + (2401 : ℂ) • M4
  let E_cube : ModularForm (CongruenceSubgroup.Gamma0 7) 6 :=
    mfCubeWeight2 ((-(1 / 6 : ℂ)) • eisenstein2SubScale 7)
  let F_diff : ModularForm (CongruenceSubgroup.Gamma0 7) 6 := F_eta - E_cube
  set u1 := eulerProdUnit ℂ (by decide : 1 ≠ 0)
  set u7 := eulerProdUnit ℂ (by decide : 7 ≠ 0)
  have hu1 : (u1 : ℂ⟦X⟧) = eulerProd ℂ := by
    rw [coe_eulerProdUnit]; exact eulerProdPow_one ℂ
  have hu7 : (u7 : ℂ⟦X⟧) = eulerProdPow ℂ 7 := coe_eulerProdUnit ℂ (by decide : 7 ≠ 0)
  have hqM : ∀ (a b : ℤ) (v : ℕ)
      (hk : ∑ δ ∈ (7 : ℕ).divisors, (if δ = 1 then a else if δ = 7 then b else 0) = 6)
      (h1 : (12 : ℤ) ∣ ∑ δ ∈ (7 : ℕ).divisors, (δ : ℤ) * (if δ = 1 then a else if δ = 7 then b else 0))
      (h2 : (12 : ℤ) ∣ ∑ δ ∈ (7 : ℕ).divisors, ((7 / δ : ℕ) : ℤ) * (if δ = 1 then a else if δ = 7 then b else 0))
      (hc : ∀ c ∈ (7 : ℕ).divisors, 0 ≤ etaCuspVal24N 7 (fun δ ↦ 2 * (if δ = 1 then a else if δ = 7 then b else 0)) c)
      (hv : ∑ δ ∈ (7 : ℕ).divisors, (δ : ℤ) * (2 * (if δ = 1 then a else if δ = 7 then b else 0)) = 24 * (v : ℤ)),
      qExpansion 1 (mkEta a b hk h1 h2 hc : ℍ → ℂ) =
        (X : ℂ⟦X⟧) ^ v * ((u1 ^ (2 * a) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * ((u7 ^ (2 * b) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := by
    intro a b v hk h1 h2 hc hv
    change qExpansion 1 (etaQuotient 7 (fun δ ↦ 2 * (if δ = 1 then a else if δ = 7 then b else 0))) = _
    rw [qExpansion_etaQuotient_eq_eulerProd hv]
    have hfun : (fun δ : ℕ ↦ 2 * (if δ = 1 then a else if δ = 7 then b else 0)) =
        fun δ ↦ if δ = 1 then 2 * a else if δ = 7 then 2 * b else 0 := by
      funext δ; split_ifs <;> ring
    rw [hfun, etaFormalProd_seven (2 * a) (2 * b), mul_assoc]
  have hqE : qExpansion 1 (E_cube : ℍ → ℂ) = (PowerSeries.map (Int.castRingHom ℂ) T) ^ 6 := by
    rw [qExpansion_mfCubeWeight2]
    have hsm : qExpansion 1 ((-(1 / 6 : ℂ) • eisenstein2SubScale 7 : ModularForm _ 2) : ℍ → ℂ) =
        (-(1 / 6 : ℂ)) • qExpansion 1 (eisenstein2SubScale 7 : ℍ → ℂ) := by
      have han := ModularFormClass.analyticAt_cuspFunction_zero (eisenstein2SubScale 7) one_pos
        (one_mem_strictPeriods_gamma0 7)
      simpa using UpperHalfPlane.qExpansion_smul (c := -(1 / 6 : ℂ)) han
    rw [hsm, qExpansion_eisenstein2SubScale 7]
    have hT2 : (-(1 / 6 : ℂ)) • (eisensteinP ℂ - (7 : ℂ) • (eisensteinP ℂ).expand 7 (by decide)) =
        (PowerSeries.map (Int.castRingHom ℂ) T) ^ 2 := by
      have h6 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) six_mul_leg7_theta_sq
      simp only [map_mul, map_sub, map_pow, map_ofNat, map_expand_int_complex,
        map_eisensteinP_hom] at h6
      have h6C : PowerSeries.C (6 : ℂ) * (PowerSeries.map (Int.castRingHom ℂ) T) ^ 2 =
          7 * (eisensteinP ℂ).expand 7 (by decide) - eisensteinP ℂ := by
        simpa [T, map_ofNat PowerSeries.C 6] using h6
      have hU : IsUnit (PowerSeries.C (6 : ℂ)) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]; norm_num
      apply hU.mul_left_cancel
      rw [h6C, ← PowerSeries.smul_eq_C_mul, smul_smul, show (6 : ℂ) * -(1 / 6 : ℂ) = -1 by norm_num]
      rw [neg_one_smul, neg_sub, PowerSeries.smul_eq_C_mul, map_ofNat PowerSeries.C 7]
    rw [hT2, ← pow_mul]
  have hqDiff_mul : qExpansion 1 (F_diff : ℍ → ℂ) * ((eulerProd ℂ) ^ 2 * (eulerProdPow ℂ 7) ^ 2) =
      PowerSeries.map (Int.castRingHom ℂ) (L ^ 2 - R ^ 2) := by
    have hanM0 := ModularFormClass.analyticAt_cuspFunction_zero M0 one_pos (one_mem_strictPeriods_gamma0 7)
    have hanM1 := ModularFormClass.analyticAt_cuspFunction_zero M1 one_pos (one_mem_strictPeriods_gamma0 7)
    have hanM2 := ModularFormClass.analyticAt_cuspFunction_zero M2 one_pos (one_mem_strictPeriods_gamma0 7)
    have hanM3 := ModularFormClass.analyticAt_cuspFunction_zero M3 one_pos (one_mem_strictPeriods_gamma0 7)
    have hanM4 := ModularFormClass.analyticAt_cuspFunction_zero M4 one_pos (one_mem_strictPeriods_gamma0 7)
    have hanF := ModularFormClass.analyticAt_cuspFunction_zero F_eta one_pos (one_mem_strictPeriods_gamma0 7)
    have hanE := ModularFormClass.analyticAt_cuspFunction_zero E_cube one_pos (one_mem_strictPeriods_gamma0 7)
    have hqF : qExpansion 1 (F_eta : ℍ → ℂ) =
        qExpansion 1 (M0 : ℍ → ℂ) + (26 : ℂ) • qExpansion 1 (M1 : ℍ → ℂ) +
        (267 : ℂ) • qExpansion 1 (M2 : ℍ → ℂ) + (1274 : ℂ) • qExpansion 1 (M3 : ℍ → ℂ) +
        (2401 : ℂ) • qExpansion 1 (M4 : ℍ → ℂ) := by
      have h1 : AnalyticAt ℂ (cuspFunction 1 ((26 : ℂ) • M1 : ℍ → ℂ)) 0 :=
        ModularFormClass.analyticAt_cuspFunction_zero ((26 : ℂ) • M1) one_pos (one_mem_strictPeriods_gamma0 7)
      have h2 : AnalyticAt ℂ (cuspFunction 1 ((267 : ℂ) • M2 : ℍ → ℂ)) 0 :=
        ModularFormClass.analyticAt_cuspFunction_zero ((267 : ℂ) • M2) one_pos (one_mem_strictPeriods_gamma0 7)
      have h3 : AnalyticAt ℂ (cuspFunction 1 ((1274 : ℂ) • M3 : ℍ → ℂ)) 0 :=
        ModularFormClass.analyticAt_cuspFunction_zero ((1274 : ℂ) • M3) one_pos (one_mem_strictPeriods_gamma0 7)
      have h4 : AnalyticAt ℂ (cuspFunction 1 ((2401 : ℂ) • M4 : ℍ → ℂ)) 0 :=
        ModularFormClass.analyticAt_cuspFunction_zero ((2401 : ℂ) • M4) one_pos (one_mem_strictPeriods_gamma0 7)
      have h01 : AnalyticAt ℂ (cuspFunction 1 (M0 + (26 : ℂ) • M1 : ℍ → ℂ)) 0 :=
        ModularFormClass.analyticAt_cuspFunction_zero (M0 + (26 : ℂ) • M1) one_pos (one_mem_strictPeriods_gamma0 7)
      have h012 : AnalyticAt ℂ (cuspFunction 1 (M0 + (26 : ℂ) • M1 + (267 : ℂ) • M2 : ℍ → ℂ)) 0 :=
        ModularFormClass.analyticAt_cuspFunction_zero (M0 + (26 : ℂ) • M1 + (267 : ℂ) • M2) one_pos (one_mem_strictPeriods_gamma0 7)
      have h0123 : AnalyticAt ℂ (cuspFunction 1 (M0 + (26 : ℂ) • M1 + (267 : ℂ) • M2 + (1274 : ℂ) • M3 : ℍ → ℂ)) 0 :=
        ModularFormClass.analyticAt_cuspFunction_zero (M0 + (26 : ℂ) • M1 + (267 : ℂ) • M2 + (1274 : ℂ) • M3) one_pos (one_mem_strictPeriods_gamma0 7)
      change qExpansion 1 (((M0 + (26 : ℂ) • M1 + (267 : ℂ) • M2 + (1274 : ℂ) • M3 : ℍ → ℂ) +
        ((2401 : ℂ) • M4 : ℍ → ℂ))) = _
      rw [UpperHalfPlane.qExpansion_add h0123 h4,
        UpperHalfPlane.qExpansion_add h012 h3,
        UpperHalfPlane.qExpansion_add h01 h2,
        UpperHalfPlane.qExpansion_add hanM0 h1,
        UpperHalfPlane.qExpansion_smul hanM1, UpperHalfPlane.qExpansion_smul hanM2,
        UpperHalfPlane.qExpansion_smul hanM3, UpperHalfPlane.qExpansion_smul hanM4]
    have hqSub : qExpansion 1 (F_diff : ℍ → ℂ) = qExpansion 1 (F_eta : ℍ → ℂ) - qExpansion 1 (E_cube : ℍ → ℂ) :=
      UpperHalfPlane.qExpansion_sub hanF hanE
    have hq0 := hqM 7 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hq1 := hqM 5 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hq2 := hqM 3 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hq3 := hqM 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hq4 := hqM (-1) 7 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu1_neg : ((u1 ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * (eulerProd ℂ) ^ 2 = 1 := by
      rw [← hu1, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← _root_.zpow_add]
      simp
    have hu7_neg : ((u7 ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * (eulerProdPow ℂ 7) ^ 2 = 1 := by
      rw [← hu7, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← _root_.zpow_add]
      simp
    have hup : ∀ (u : (ℂ⟦X⟧)ˣ) (n : ℕ), ((u ^ (n : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = (u : ℂ⟦X⟧) ^ n := fun u n ↦ by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rw [hqSub, hqF, hq0, hq1, hq2, hq3, hq4, hqE]
    norm_num only
    rw [hup u1 14, hup u1 10, hup u7 2, hup u1 6, hup u7 6, hup u1 2, hup u7 10, hup u7 14, hu1, hu7]
    simp only [L, R, f1, f7, map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eulerProd, map_eulerProdPow, PowerSeries.smul_eq_C_mul,
      map_ofNat PowerSeries.C 26, map_ofNat PowerSeries.C 267, map_ofNat PowerSeries.C 1274,
      map_ofNat PowerSeries.C 2401]
    linear_combination (eulerProd ℂ) ^ 16 * hu7_neg +
      2401 * (X : ℂ⟦X⟧) ^ 4 * (eulerProdPow ℂ 7) ^ 16 * hu1_neg
  -- Verify coefficients 0..4 of L^2 - R^2 vanish via ZTrunc + decide!
  have hord_int : ∀ i ≤ 4, (L ^ 2 - R ^ 2).coeff i = 0 := by
    let zf1 := ztEulerProdPow 1 4
    let zf7 := ztEulerProdPow 7 4
    let zT := ztAdd (ztConst 4 1) (ztSmul 2 (ztLeg7Lambert 0 4))
    let zL := ztAdd (ztAdd (ztPow 4 zf1 8)
      (ztSmul 13 (ztShift 4 1 (ztMul 4 (ztPow 4 zf1 4) (ztPow 4 zf7 4)))))
      (ztSmul 49 (ztShift 4 2 (ztPow 4 zf7 8)))
    let zR := ztMul 4 (ztMul 4 zf1 zf7) (ztPow 4 zT 3)
    let zDiff := ztSub (ztPow 4 zL 2) (ztPow 4 zR 2)
    have hmatch : MatchesUpTo 4 (L ^ 2 - R ^ 2) zDiff := by
      have hm1 : MatchesUpTo 4 f1 zf1 := by
        simpa [f1, eulerProdPow_one] using matchesUpTo_eulerProdPow (by decide : 1 ≠ 0) 4
      have hm7 : MatchesUpTo 4 f7 zf7 := matchesUpTo_eulerProdPow (by decide : 7 ≠ 0) 4
      have hmT : MatchesUpTo 4 T zT :=
        (matchesUpTo_const 4 1).add (matchesUpTo_smul 2 (matchesUpTo_leg7Lambert 0 4))
      have hmL : MatchesUpTo 4 L zL := by
        have h1 : MatchesUpTo 4 (f1 ^ 8) (ztPow 4 zf1 8) := hm1.pow 8
        have h2 : MatchesUpTo 4 (13 * X * f1 ^ 4 * f7 ^ 4)
            (ztSmul 13 (ztShift 4 1 (ztMul 4 (ztPow 4 zf1 4) (ztPow 4 zf7 4)))) := by
          have := ((hm1.pow 4).mul (hm7.pow 4)).shift 1 |> matchesUpTo_smul 13
          simpa [zsmul_eq_mul, mul_assoc] using this
        have h3 : MatchesUpTo 4 (49 * X ^ 2 * f7 ^ 8)
            (ztSmul 49 (ztShift 4 2 (ztPow 4 zf7 8))) := by
          have := (hm7.pow 8).shift 2 |> matchesUpTo_smul 49
          simpa [zsmul_eq_mul, mul_assoc] using this
        exact (h1.add h2).add h3
      have hmR : MatchesUpTo 4 R zR := (hm1.mul hm7).mul (hmT.pow 3)
      exact (hmL.pow 2).sub (hmR.pow 2)
    have hzero : ∀ i : Fin 5, ztCoeff zDiff i.1 = 0 := by decide
    intro i hi
    exact coeff_eq_zero_of_matchesUpTo hmatch hi (hzero ⟨i, by omega⟩)
  -- Sturm bound for F_diff ∈ ModularForm (Gamma0 7) 6 is ⌊6 * dedekindPsi 7 / 12⌋ = 4
  have hF0 : F_diff = 0 := by
    apply eq_zero_of_gamma0_sturm (N := 7) (k := 6)
    have hbound : (6 * dedekindPsi 7) / 12 = 4 := by rw [dedekindPsi_seven]
    rw [hbound]
    intro i hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hmul := congrArg (PowerSeries.coeff i) hqDiff_mul
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_map, hord_int i hi, map_zero] at hmul
      have hterm : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
          (qExpansion 1 (F_diff : ℍ → ℂ)).coeff p.1 * ((eulerProd ℂ) ^ 2 * (eulerProdPow ℂ 7) ^ 2).coeff p.2 =
          (qExpansion 1 (F_diff : ℍ → ℂ)).coeff i * ((eulerProd ℂ) ^ 2 * (eulerProdPow ℂ 7) ^ 2).coeff 0 := by
        rw [Finset.sum_eq_single (i, 0)]
        · intro p hp hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          have hp1 : p.1 < i := by
            rcases Nat.eq_zero_or_pos p.2 with h2 | h2
            · exfalso; exact hne (Prod.ext (by omega) h2)
            · omega
          rw [ih p.1 hp1 (by omega), zero_mul]
        · intro hnot; exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero i))
      rw [hterm, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hmul
      have hcc : (((eulerProd ℂ) ^ 2 * (eulerProdPow ℂ 7) ^ 2).constantCoeff) = 1 := by
        simp [constantCoeff_eulerProdPow ℂ (k := 7) (by decide)]
      rw [hcc, mul_one] at hmul
      exact hmul
  have hq0 : qExpansion 1 (F_diff : ℍ → ℂ) = 0 := by
    rw [hF0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
  rw [hq0, zero_mul] at hqDiff_mul
  exact sub_eq_zero.mp (powerSeries_eq_of_map_intCast_complex (by simpa using hqDiff_mul.symm))

/-- Catalog ID: LN_p053_qs_leg2
Book p. 53, level-7 cube-root Eisenstein–Lambert identity (cleared-denominator cube form over any `CommRing R`):
`f(-q)⁸ + 13 q f(-q)⁴ f(-q⁷)⁴ + 49 q² f(-q⁷)⁸ = f(-q) f(-q⁷) (1 + 2 ∑_{n≥1} (n/7) qⁿ/(1-qⁿ))³`. -/
theorem LN_p053_qs_leg2_cleared (R : Type*) [CommRing R] :
    (eulerProd R) ^ 8 + 13 * X * (eulerProd R) ^ 4 * (eulerProdPow R 7) ^ 4 +
        49 * X ^ 2 * (eulerProdPow R 7) ^ 8 =
      eulerProd R * eulerProdPow R 7 * (1 + 2 * leg7Lambert R 0) ^ 3 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) leg7_cube_identity_int
  simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    map_eulerProd, map_eulerProdPow, map_leg7Lambert] using h

/-- Catalog ID: LN_p053_qs_leg2
Book p. 53, level-7 cube-root Eisenstein–Lambert identity over any field `K`:
`f(-q)⁷/f(-q⁷) + 13 q f(-q)³ f(-q⁷)³ + 49 q² f(-q⁷)⁷/f(-q) = (1 + 2 ∑_{n≥1} (n/7) qⁿ/(1-qⁿ))³`. -/
theorem LN_p053_qs_leg2 {K : Type*} [Field K] :
    (eulerProd K) ^ 7 * (eulerProdPow K 7)⁻¹ +
        13 * X * (eulerProd K) ^ 3 * (eulerProdPow K 7) ^ 3 +
        49 * X ^ 2 * (eulerProdPow K 7) ^ 7 * (eulerProd K)⁻¹ =
      (1 + 2 * leg7Lambert K 0) ^ 3 := by
  have h := LN_p053_qs_leg2_cleared K
  have h1 : (eulerProd K).constantCoeff ≠ 0 := by simp
  have h7 : (eulerProdPow K 7).constantCoeff ≠ 0 := by
    simp [constantCoeff_eulerProdPow K (k := 7) (by decide)]
  have h17 : (eulerProd K * eulerProdPow K 7).constantCoeff ≠ 0 := by
    simp [constantCoeff_eulerProdPow K (k := 7) (by decide)]
  have hmul : (eulerProd K * eulerProdPow K 7) *
      ((eulerProd K) ^ 7 * (eulerProdPow K 7)⁻¹ +
        13 * X * (eulerProd K) ^ 3 * (eulerProdPow K 7) ^ 3 +
        49 * X ^ 2 * (eulerProdPow K 7) ^ 7 * (eulerProd K)⁻¹) =
      (eulerProd K * eulerProdPow K 7) * (1 + 2 * leg7Lambert K 0) ^ 3 := by
    rw [← h]
    have hi1 : eulerProd K * (eulerProd K)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ h1
    have hi7 : eulerProdPow K 7 * (eulerProdPow K 7)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ h7
    linear_combination (eulerProd K) ^ 8 * hi7 + 49 * X ^ 2 * (eulerProdPow K 7) ^ 8 * hi1
  calc _ = ((eulerProd K * eulerProdPow K 7) *
          ((eulerProd K) ^ 7 * (eulerProdPow K 7)⁻¹ +
            13 * X * (eulerProd K) ^ 3 * (eulerProdPow K 7) ^ 3 +
            49 * X ^ 2 * (eulerProdPow K 7) ^ 7 * (eulerProd K)⁻¹)) *
          (eulerProd K * eulerProdPow K 7)⁻¹ := by
        rw [mul_comm (eulerProd K * eulerProdPow K 7), mul_assoc,
          PowerSeries.mul_inv_cancel _ h17, mul_one]
    _ = ((eulerProd K * eulerProdPow K 7) * (1 + 2 * leg7Lambert K 0) ^ 3) *
          (eulerProd K * eulerProdPow K 7)⁻¹ := by rw [hmul]
    _ = (1 + 2 * leg7Lambert K 0) ^ 3 *
          ((eulerProd K * eulerProdPow K 7) * (eulerProd K * eulerProdPow K 7)⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ h17, mul_one]

end Level7LegendreLambert

end LostNotebook.Wave3.SturmLambert
