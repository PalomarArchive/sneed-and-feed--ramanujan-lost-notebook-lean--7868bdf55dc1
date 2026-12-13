/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra

/-!
# Homogeneous `q`-Binomial Theorem and Andrews `A₃` / `A₁` Heine-Type Transformations

Division-free homogeneous forms of the `q`-binomial theorem (`qBinom_hom`) and Andrews'
Heine-type transformations `A₃` (`andrews_heine_A3_hom`, Lovejoy 2009 Eq. (1.9)) and `A₁`
(`andrews_heine_A1_hom`, Lovejoy 2009 Eq. (1.10)), using `qPochhammerHom`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

section HomogeneousHeine

variable {R : Type*} [CommRing R]

lemma constantCoeff_qPochhammerHom_pow {t u q : R⟦X⟧}
    (ht : t.constantCoeff = 0) (hu : u.constantCoeff = 0) (n : ℕ) :
    ∀ d < n, (qPochhammerHom t u q n).coeff d = 0 := by
  induction n with
  | zero => intro d hd; omega
  | succ n ih =>
    intro d hd
    rw [qPochhammerHom_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hsum : kl.1 + kl.2 = d := HasAntidiagonal.mem_antidiagonal.mp hkl
    by_cases h1 : kl.1 < n
    · rw [ih kl.1 h1, zero_mul]
    · have h2 : kl.2 = 0 := by omega
      rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_mul, ht, hu, zero_mul,
        sub_self, mul_zero]

lemma coeff_qPochhammerHom_term_eq_zero_of_lt {t u q : R⟦X⟧}
    (ht : t.constantCoeff = 0) (hu : u.constantCoeff = 0) {n d : ℕ} (hd : d < n) :
    (qPochhammerHom t u q n * PowerSeries.invOfUnit (qPochhammer q q n) 1).coeff d = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun kl hkl ↦ ?_
  have hsum : kl.1 + kl.2 = d := HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [constantCoeff_qPochhammerHom_pow ht hu n kl.1 (by omega), zero_mul]

/-- Homogeneous `q`-binomial series `∑_{n ≥ 0} (∏_{k < n} (t - u q^k)) / (q; q)_n`. -/
noncomputable def qBinomHomSeries (t u q : R⟦X⟧) : R⟦X⟧ :=
  psSum fun n ↦ qPochhammerHom t u q n * PowerSeries.invOfUnit (qPochhammer q q n) 1

private lemma qBinomHomSeries_sub_shift_u {t u q : R⟦X⟧}
    (ht : t.constantCoeff = 0) (hu : u.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    qBinomHomSeries t u q = (1 - u) * qBinomHomSeries t (u * q) q := by
  have huq : (u * q).constantCoeff = 0 := by simp [hu]
  have hdiff : qBinomHomSeries t u q - qBinomHomSeries t (u * q) q =
      -u * qBinomHomSeries t (u * q) q := by
    unfold qBinomHomSeries
    rw [← psSum_sub]
    have hord : ∀ n d, d < n →
        (qPochhammerHom t u q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 -
          qPochhammerHom t (u * q) q n * PowerSeries.invOfUnit (qPochhammer q q n) 1).coeff d = 0 := by
      intro n d hd
      rw [map_sub, coeff_qPochhammerHom_term_eq_zero_of_lt ht hu hd,
        coeff_qPochhammerHom_term_eq_zero_of_lt ht huq hd, sub_self]
    rw [psSum_succ hord]
    simp only [qPochhammerHom_zero, qPochhammer_zero, invOfUnit_one_eq_one, mul_one, sub_self,
      zero_add]
    rw [← psSum_mul_left (-u) (fun n d hd ↦ coeff_qPochhammerHom_term_eq_zero_of_lt ht huq hd)]
    refine psSum_congr fun m ↦ ?_
    have h1 : qPochhammerHom t u q (m + 1) - qPochhammerHom t (u * q) q (m + 1) =
        -u * (1 - q ^ (m + 1)) * qPochhammerHom t (u * q) q m := by
      rw [qPochhammerHom_succ', qPochhammerHom_succ]
      have hp : u * q * q ^ m = u * q ^ (m + 1) := by rw [pow_succ', mul_assoc]
      rw [hp]; ring
    have hcc1 : (qPochhammer q q m).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq m
    have hcc2 : (1 - q ^ (m + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero m), hq]
    have hpoch : qPochhammer q q (m + 1) = qPochhammer q q m * (1 - q ^ (m + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    rw [← sub_mul, h1, hpoch, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hcan := mul_invOfUnit_of_eq_one hcc2
    calc -u * (1 - q ^ (m + 1)) * qPochhammerHom t (u * q) q m *
          (PowerSeries.invOfUnit (qPochhammer q q m) 1 * PowerSeries.invOfUnit (1 - q ^ (m + 1)) 1)
        = -u * ((1 - q ^ (m + 1)) * PowerSeries.invOfUnit (1 - q ^ (m + 1)) 1) *
            (qPochhammerHom t (u * q) q m * PowerSeries.invOfUnit (qPochhammer q q m) 1) := by ring
      _ = _ := by rw [hcan, mul_one]
  linear_combination hdiff

private lemma qBinomHomSeries_sub_shift_both {t u q : R⟦X⟧}
    (ht : t.constantCoeff = 0) (hu : u.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    qBinomHomSeries t u q - qBinomHomSeries (t * q) (u * q) q =
      (t - u) * qBinomHomSeries t (u * q) q := by
  have htq : (t * q).constantCoeff = 0 := by simp [ht]
  have huq : (u * q).constantCoeff = 0 := by simp [hu]
  unfold qBinomHomSeries
  rw [← psSum_sub]
  have hord : ∀ n d, d < n →
      (qPochhammerHom t u q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 -
        qPochhammerHom (t * q) (u * q) q n * PowerSeries.invOfUnit (qPochhammer q q n) 1).coeff d = 0 := by
    intro n d hd
    rw [map_sub, coeff_qPochhammerHom_term_eq_zero_of_lt ht hu hd,
      coeff_qPochhammerHom_term_eq_zero_of_lt htq huq hd, sub_self]
  rw [psSum_succ hord]
  simp only [qPochhammerHom_zero, qPochhammer_zero, invOfUnit_one_eq_one, mul_one, sub_self,
    zero_add]
  rw [← psSum_mul_left (t - u) (fun n d hd ↦ coeff_qPochhammerHom_term_eq_zero_of_lt ht huq hd)]
  refine psSum_congr fun m ↦ ?_
  have hscale : qPochhammerHom (t * q) (u * q) q (m + 1) =
      q ^ (m + 1) * qPochhammerHom t u q (m + 1) := by
    simpa [mul_comm] using qPochhammerHom_scale q t u q (m + 1)
  have hcc1 : (qPochhammer q q m).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq m
  have hcc2 : (1 - q ^ (m + 1)).constantCoeff = 1 := by
    simp [map_pow, zero_pow (Nat.succ_ne_zero m), hq]
  have hpoch : qPochhammer q q (m + 1) = qPochhammer q q m * (1 - q ^ (m + 1)) := by
    rw [qPochhammer_succ, ← pow_succ']
  rw [← sub_mul, hscale, hpoch, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
  have hcan := mul_invOfUnit_of_eq_one hcc2
  calc (qPochhammerHom t u q (m + 1) - q ^ (m + 1) * qPochhammerHom t u q (m + 1)) *
        (PowerSeries.invOfUnit (qPochhammer q q m) 1 * PowerSeries.invOfUnit (1 - q ^ (m + 1)) 1)
      = ((1 - q ^ (m + 1)) * PowerSeries.invOfUnit (1 - q ^ (m + 1)) 1) *
          (qPochhammerHom t u q (m + 1) * PowerSeries.invOfUnit (qPochhammer q q m) 1) := by ring
    _ = (t - u) * (qPochhammerHom t (u * q) q m * PowerSeries.invOfUnit (qPochhammer q q m) 1) := by
          rw [hcan, one_mul, qPochhammerHom_succ']; ring

/-- **Homogeneous `q`-Binomial Theorem** (division-free over any `CommRing R`):
`(t; q)_∞ · ∑_{n ≥ 0} (∏_{k < n} (t - u q^k)) / (q; q)_n = (u; q)_∞`. -/
theorem qBinom_hom {t u q : R⟦X⟧}
    (ht : t.constantCoeff = 0) (hu : u.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    qPochhammerInf t q * qBinomHomSeries t u q = qPochhammerInf u q := by
  have hstep : ∀ (t' u' : R⟦X⟧), t'.constantCoeff = 0 → u'.constantCoeff = 0 →
      (1 - t') * qBinomHomSeries t' u' q = (1 - u') * qBinomHomSeries (t' * q) (u' * q) q := by
    intro t' u' ht' hu'
    have h1 := qBinomHomSeries_sub_shift_u ht' hu' hq
    have h2 := qBinomHomSeries_sub_shift_both ht' hu' hq
    have h3 : qBinomHomSeries (t' * q) (u' * q) q = (1 - t') * qBinomHomSeries t' (u' * q) q := by
      linear_combination h1 - h2
    calc (1 - t') * qBinomHomSeries t' u' q
        = (1 - t') * ((1 - u') * qBinomHomSeries t' (u' * q) q) := by rw [h1]
      _ = (1 - u') * ((1 - t') * qBinomHomSeries t' (u' * q) q) := by ring
      _ = (1 - u') * qBinomHomSeries (t' * q) (u' * q) q := by rw [← h3]
  have hiter : ∀ N : ℕ,
      qPochhammer t q N * qBinomHomSeries t u q =
        qPochhammer u q N * qBinomHomSeries (t * q ^ N) (u * q ^ N) q := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [qPochhammer_succ, qPochhammer_succ, mul_assoc, mul_comm (1 - t * q ^ N), ← mul_assoc, ih]
      have htN : (t * q ^ N).constantCoeff = 0 := by simp [ht]
      have huN : (u * q ^ N).constantCoeff = 0 := by simp [hu]
      have hs := hstep (t * q ^ N) (u * q ^ N) htN huN
      have htp : t * q ^ N * q = t * q ^ (N + 1) := by rw [pow_succ, mul_assoc]
      have hup : u * q ^ N * q = u * q ^ (N + 1) := by rw [pow_succ, mul_assoc]
      rw [htp, hup] at hs
      calc qPochhammer u q N * qBinomHomSeries (t * q ^ N) (u * q ^ N) q * (1 - t * q ^ N)
          = qPochhammer u q N * ((1 - t * q ^ N) * qBinomHomSeries (t * q ^ N) (u * q ^ N) q) := by ring
        _ = qPochhammer u q N * ((1 - u * q ^ N) * qBinomHomSeries (t * q ^ (N + 1)) (u * q ^ (N + 1)) q) := by
              rw [hs]
        _ = _ := by ring
  ext d
  set N := d + 1
  have h1 : (qPochhammerInf t q * qBinomHomSeries t u q).coeff d =
      (qPochhammer t q N * qBinomHomSeries t u q).coeff d :=
    coeff_mul_eq_of_forall_coeff_eq
      (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
      (fun _ _ ↦ rfl)
  have h2 : ∀ s ≤ d, (qBinomHomSeries (t * q ^ N) (u * q ^ N) q).coeff s = (1 : R⟦X⟧).coeff s := by
    intro s hs
    unfold qBinomHomSeries
    rw [coeff_psSum, map_sum, Finset.sum_eq_single 0]
    · simp [invOfUnit_one_eq_one]
    · intro k _ hk0
      have hre : qPochhammerHom (t * q ^ N) (u * q ^ N) q k *
            PowerSeries.invOfUnit (qPochhammer q q k) 1 =
          (qPochhammerHom t u q k * PowerSeries.invOfUnit (qPochhammer q q k) 1) * (q ^ N) ^ k := by
        rw [show qPochhammerHom (t * q ^ N) (u * q ^ N) q k =
              (q ^ N) ^ k * qPochhammerHom t u q k by
            simpa [mul_comm] using qPochhammerHom_scale (q ^ N) t u q k]
        ring
      rw [hre, ← pow_mul]
      exact coeff_mul_pow_eq_zero_of_lt hq (by
        have : N ≤ N * k := Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero hk0)
        omega)
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) hnot
  rw [h1, hiter N, coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) h2, mul_one,
    coeff_qPochhammer_eq_coeff_qPochhammerInf hq (Nat.lt_succ_self d)]

/-- **Homogeneous Andrews `A₃` Transformation** (Lovejoy 2009, Eq. (1.9), division-free):
`(c; q)_∞ (t; q²)_∞ · ∑_{n ≥ 0} (∏_{k < n} (t - u q^{2k})) (b; q)_{2n} / ((q²; q²)_n (c; q)_{2n})`
`= (b; q)_∞ (u; q²)_∞ · ∑_{m ≥ 0} (∏_{k < m} (b - c q^k)) (t; q²)_m / ((q; q)_m (u; q²)_m)`. -/
theorem andrews_heine_A3_hom {b c q t u : R⟦X⟧}
    (hb : b.constantCoeff = 0) (hc : c.constantCoeff = 0)
    (hq : q.constantCoeff = 0) (ht : t.constantCoeff = 0) (hu : u.constantCoeff = 0) :
    qPochhammerInf c q * qPochhammerInf t (q ^ 2) *
        psSum (fun n ↦ qPochhammerHom t u (q ^ 2) n * qPochhammer b q (2 * n) *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer c q (2 * n)) 1) =
      qPochhammerInf b q * qPochhammerInf u (q ^ 2) *
        psSum (fun m ↦ qPochhammerHom b c q m * qPochhammer t (q ^ 2) m *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer u (q ^ 2) m) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  let F : ℕ → ℕ → R⟦X⟧ := fun n m ↦
    qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
      qPochhammerHom b c q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 *
      q ^ (2 * n * m)
  have hF_ord : ∀ n m d, d < n + m → (F n m).coeff d = 0 := by
    intro n m d hd
    dsimp only [F]
    have hre : qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
          qPochhammerHom b c q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ (2 * n * m) =
        (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
          PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ (2 * n * m)) *
          (qPochhammerHom t u (q ^ 2) n * qPochhammerHom b c q m) := by ring
    rw [hre]
    refine coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hsum : kl.1 + kl.2 = j := HasAntidiagonal.mem_antidiagonal.mp hkl
    by_cases h1 : kl.1 < n
    · rw [constantCoeff_qPochhammerHom_pow ht hu n kl.1 h1, zero_mul]
    · rw [constantCoeff_qPochhammerHom_pow hb hc m kl.2 (by omega), mul_zero]
  have hord_LHS : ∀ n d, d < n →
      (qPochhammerHom t u (q ^ 2) n * qPochhammer b q (2 * n) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer c q (2 * n)) 1).coeff d = 0 := by
    intro n d hd
    rw [mul_assoc, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hsum : kl.1 + kl.2 = d := HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [constantCoeff_qPochhammerHom_pow ht hu n kl.1 (by omega), zero_mul]
  have hord_RHS : ∀ m d, d < m →
      (qPochhammerHom b c q m * qPochhammer t (q ^ 2) m *
        PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer u (q ^ 2) m) 1).coeff d = 0 := by
    intro m d hd
    rw [mul_assoc, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hsum : kl.1 + kl.2 = d := HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [constantCoeff_qPochhammerHom_pow hb hc m kl.1 (by omega), zero_mul]
  have hLHS : qPochhammerInf c q *
      psSum (fun n ↦ qPochhammerHom t u (q ^ 2) n * qPochhammer b q (2 * n) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer c q (2 * n)) 1) =
      qPochhammerInf b q * psSum (fun n ↦ psSum (fun m ↦ F n m)) := by
    rw [← psSum_mul_left (qPochhammerInf c q) hord_LHS, ← psSum_mul_left (qPochhammerInf b q)]
    · refine psSum_congr fun n ↦ ?_
      have hbn : (b * q ^ (2 * n)).constantCoeff = 0 := by simp [hb]
      have hcn : (c * q ^ (2 * n)).constantCoeff = 0 := by simp [hc]
      have hqb := qBinom_hom hbn hcn hq
      have hshift_b := qPochhammerInf_eq_qPochhammer_mul_shift (a := b) hq (2 * n)
      have hshift_c := qPochhammerInf_eq_qPochhammer_mul_shift (a := c) hq (2 * n)
      have hinner : psSum (fun m ↦ F n m) =
          qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
            qBinomHomSeries (b * q ^ (2 * n)) (c * q ^ (2 * n)) q := by
        rw [qBinomHomSeries, ← psSum_mul_left _ (fun m d hd ↦ coeff_qPochhammerHom_term_eq_zero_of_lt hbn hcn hd)]
        refine psSum_congr fun m ↦ ?_
        dsimp only [F]
        have hsc : qPochhammerHom (b * q ^ (2 * n)) (c * q ^ (2 * n)) q m =
            q ^ (2 * n * m) * qPochhammerHom b c q m := by
          have hexp : (q ^ (2 * n)) ^ m = q ^ (2 * n * m) := (pow_mul q (2 * n) m).symm
          rw [← hexp]
          simpa [mul_comm] using qPochhammerHom_scale (q ^ (2 * n)) b c q m
        rw [hsc]; ring
      rw [hinner]
      have hcc_bn : (qPochhammerInf (b * q ^ (2 * n)) q).constantCoeff = 1 :=
        constantCoeff_qPochhammerInf_eq_one hbn
      have hinv_bn : qBinomHomSeries (b * q ^ (2 * n)) (c * q ^ (2 * n)) q =
          qPochhammerInf (c * q ^ (2 * n)) q *
            PowerSeries.invOfUnit (qPochhammerInf (b * q ^ (2 * n)) q) 1 := by
        apply (isUnit_of_constantCoeff_eq_one hcc_bn).mul_left_cancel
        rw [hqb, mul_left_comm, mul_invOfUnit_of_eq_one hcc_bn, mul_one]
      rw [hinv_bn, ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq2 n)
        (constantCoeff_qPochhammer_eq_one hc (2 * n))]
      have hc1 := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hc (2 * n))
      have hc2 := mul_invOfUnit_of_eq_one hcc_bn
      calc qPochhammerInf c q *
            (qPochhammerHom t u (q ^ 2) n * qPochhammer b q (2 * n) *
              (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
                PowerSeries.invOfUnit (qPochhammer c q (2 * n)) 1))
          = (qPochhammer c q (2 * n) * PowerSeries.invOfUnit (qPochhammer c q (2 * n)) 1) *
              qPochhammerInf (c * q ^ (2 * n)) q * qPochhammer b q (2 * n) *
              (qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1) := by
              rw [hshift_c]; ring
        _ = qPochhammer b q (2 * n) *
              (qPochhammerInf (b * q ^ (2 * n)) q *
                PowerSeries.invOfUnit (qPochhammerInf (b * q ^ (2 * n)) q) 1) *
              qPochhammerInf (c * q ^ (2 * n)) q *
              (qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1) := by
              rw [hc1, one_mul, hc2, mul_one]; ring
        _ = (qPochhammer b q (2 * n) * qPochhammerInf (b * q ^ (2 * n)) q) *
              (qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
                (qPochhammerInf (c * q ^ (2 * n)) q *
                  PowerSeries.invOfUnit (qPochhammerInf (b * q ^ (2 * n)) q) 1)) := by ring
        _ = _ := by rw [← hshift_b]
    · intro n d hd
      rw [coeff_psSum, map_sum]
      exact Finset.sum_eq_zero fun m _ ↦ hF_ord n m d (by omega)
  have hRHS : qPochhammerInf t (q ^ 2) * psSum (fun m ↦ psSum (fun n ↦ F n m)) =
      qPochhammerInf u (q ^ 2) *
        psSum (fun m ↦ qPochhammerHom b c q m * qPochhammer t (q ^ 2) m *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer u (q ^ 2) m) 1) := by
    rw [← psSum_mul_left (qPochhammerInf u (q ^ 2)) hord_RHS,
      ← psSum_mul_left (qPochhammerInf t (q ^ 2))]
    · refine psSum_congr fun m ↦ ?_
      have htm : (t * (q ^ 2) ^ m).constantCoeff = 0 := by simp [ht]
      have hum : (u * (q ^ 2) ^ m).constantCoeff = 0 := by simp [hu]
      have hqb := qBinom_hom htm hum hq2
      have hshift_t := qPochhammerInf_eq_qPochhammer_mul_shift (a := t) hq2 m
      have hshift_u := qPochhammerInf_eq_qPochhammer_mul_shift (a := u) hq2 m
      have hinner : psSum (fun n ↦ F n m) =
          qPochhammerHom b c q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 *
            qBinomHomSeries (t * (q ^ 2) ^ m) (u * (q ^ 2) ^ m) (q ^ 2) := by
        rw [qBinomHomSeries, ← psSum_mul_left _ (fun n d hd ↦ coeff_qPochhammerHom_term_eq_zero_of_lt htm hum hd)]
        refine psSum_congr fun n ↦ ?_
        dsimp only [F]
        have hsc : qPochhammerHom (t * (q ^ 2) ^ m) (u * (q ^ 2) ^ m) (q ^ 2) n =
            q ^ (2 * n * m) * qPochhammerHom t u (q ^ 2) n := by
          have hexp : ((q ^ 2) ^ m) ^ n = q ^ (2 * n * m) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
          rw [← hexp]
          simpa [mul_comm] using qPochhammerHom_scale ((q ^ 2) ^ m) t u (q ^ 2) n
        rw [hsc]; ring
      rw [hinner]
      have hcc_tm : (qPochhammerInf (t * (q ^ 2) ^ m) (q ^ 2)).constantCoeff = 1 :=
        constantCoeff_qPochhammerInf_eq_one htm
      have hinv_tm : qBinomHomSeries (t * (q ^ 2) ^ m) (u * (q ^ 2) ^ m) (q ^ 2) =
          qPochhammerInf (u * (q ^ 2) ^ m) (q ^ 2) *
            PowerSeries.invOfUnit (qPochhammerInf (t * (q ^ 2) ^ m) (q ^ 2)) 1 := by
        apply (isUnit_of_constantCoeff_eq_one hcc_tm).mul_left_cancel
        rw [hqb, mul_left_comm, mul_invOfUnit_of_eq_one hcc_tm, mul_one]
      rw [hinv_tm, ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq m)
        (constantCoeff_qPochhammer_eq_one hu m)]
      have hc1 := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q ^ 2) hu m)
      have hc2 := mul_invOfUnit_of_eq_one hcc_tm
      calc qPochhammerInf t (q ^ 2) *
            (qPochhammerHom b c q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 *
              (qPochhammerInf (u * (q ^ 2) ^ m) (q ^ 2) *
                PowerSeries.invOfUnit (qPochhammerInf (t * (q ^ 2) ^ m) (q ^ 2)) 1))
          = qPochhammer t (q ^ 2) m *
              (qPochhammerInf (t * (q ^ 2) ^ m) (q ^ 2) *
                PowerSeries.invOfUnit (qPochhammerInf (t * (q ^ 2) ^ m) (q ^ 2)) 1) *
              qPochhammerInf (u * (q ^ 2) ^ m) (q ^ 2) *
              (qPochhammerHom b c q m * PowerSeries.invOfUnit (qPochhammer q q m) 1) := by
              rw [hshift_t]; ring
        _ = qPochhammer t (q ^ 2) m *
              (qPochhammer u (q ^ 2) m * PowerSeries.invOfUnit (qPochhammer u (q ^ 2) m) 1) *
              qPochhammerInf (u * (q ^ 2) ^ m) (q ^ 2) *
              (qPochhammerHom b c q m * PowerSeries.invOfUnit (qPochhammer q q m) 1) := by
              rw [hc2, mul_one, hc1, mul_one]
        _ = (qPochhammer u (q ^ 2) m * qPochhammerInf (u * (q ^ 2) ^ m) (q ^ 2)) *
              (qPochhammerHom b c q m * qPochhammer t (q ^ 2) m *
                (PowerSeries.invOfUnit (qPochhammer q q m) 1 *
                  PowerSeries.invOfUnit (qPochhammer u (q ^ 2) m) 1)) := by ring
        _ = _ := by rw [← hshift_u]
    · intro m d hd
      rw [coeff_psSum, map_sum]
      exact Finset.sum_eq_zero fun n _ ↦ hF_ord n m d (by omega)
  calc qPochhammerInf c q * qPochhammerInf t (q ^ 2) *
        psSum (fun n ↦ qPochhammerHom t u (q ^ 2) n * qPochhammer b q (2 * n) *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer c q (2 * n)) 1)
      = qPochhammerInf t (q ^ 2) * (qPochhammerInf c q *
          psSum (fun n ↦ qPochhammerHom t u (q ^ 2) n * qPochhammer b q (2 * n) *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer c q (2 * n)) 1)) := by ring
    _ = qPochhammerInf b q * (qPochhammerInf t (q ^ 2) * psSum (fun n ↦ psSum (fun m ↦ F n m))) := by
          rw [hLHS]; ring
    _ = qPochhammerInf b q * (qPochhammerInf t (q ^ 2) * psSum (fun m ↦ psSum (fun n ↦ F n m))) := by
          rw [psSum_swap]
    _ = _ := by rw [hRHS]; ring

/-- Splitting a `psSum` into even and odd indices (`∑_{m ≥ 0} f m = ∑_{k ≥ 0} f (2k) + ∑_{k ≥ 0} f (2k+1)`). -/
lemma psSum_even_odd (f : ℕ → R⟦X⟧) (hf : ∀ m d, d < m → (f m).coeff d = 0) :
    psSum f = psSum (fun k ↦ f (2 * k)) + psSum (fun k ↦ f (2 * k + 1)) := by
  ext d
  rw [map_add, coeff_psSum_eq_sum hf (by omega : d < 2 * (d + 1)),
    coeff_psSum_eq_sum (fun k j hj ↦ hf (2 * k) j (by omega)) (Nat.lt_succ_self d),
    coeff_psSum_eq_sum (fun k j hj ↦ hf (2 * k + 1) j (by omega)) (Nat.lt_succ_self d),
    ← map_add, ← Finset.sum_add_distrib]
  congr 1
  suffices hM : ∀ M : ℕ, ∑ n ∈ Finset.range (2 * M), f n =
      ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) from hM (d + 1)
  intro M
  induction M with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- **Homogeneous Andrews `A₁` Transformation** (Lovejoy 2009, Eq. (1.10), division-free):
splits the inner sum by parity of `m`, turning `q^{n m}` into `(q²)^{n k}` and `q^n (q²)^{n k}`. -/
theorem andrews_heine_A1_hom {b c q t u : R⟦X⟧}
    (hb : b.constantCoeff = 0) (hc : c.constantCoeff = 0)
    (hq : q.constantCoeff = 0) (ht : t.constantCoeff = 0) (hu : u.constantCoeff = 0) :
    qPochhammerInf c q * qPochhammerInf t (q ^ 2) * qPochhammerInf (t * q) (q ^ 2) *
        psSum (fun n ↦ qPochhammerHom t u (q ^ 2) n * qPochhammer b q n *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer c q n) 1) =
      qPochhammerInf b q * qPochhammerInf u (q ^ 2) * qPochhammerInf (t * q) (q ^ 2) *
        psSum (fun k ↦ qPochhammerHom b c q (2 * k) * qPochhammer t (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer u (q ^ 2) k) 1) +
      qPochhammerInf b q * qPochhammerInf (u * q) (q ^ 2) * qPochhammerInf t (q ^ 2) *
        psSum (fun k ↦ qPochhammerHom b c q (2 * k + 1) * qPochhammer (t * q) (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (u * q) (q ^ 2) k) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have htq : (t * q).constantCoeff = 0 := by simp [ht]
  have huq : (u * q).constantCoeff = 0 := by simp [hu]
  let F : ℕ → ℕ → R⟦X⟧ := fun n m ↦
    qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
      qPochhammerHom b c q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 *
      q ^ (n * m)
  have hF_ord : ∀ n m d, d < n + m → (F n m).coeff d = 0 := by
    intro n m d hd
    dsimp only [F]
    have hre : qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
          qPochhammerHom b c q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ (n * m) =
        (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
          PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ (n * m)) *
          (qPochhammerHom t u (q ^ 2) n * qPochhammerHom b c q m) := by ring
    rw [hre]
    refine coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hsum : kl.1 + kl.2 = j := HasAntidiagonal.mem_antidiagonal.mp hkl
    by_cases h1 : kl.1 < n
    · rw [constantCoeff_qPochhammerHom_pow ht hu n kl.1 h1, zero_mul]
    · rw [constantCoeff_qPochhammerHom_pow hb hc m kl.2 (by omega), mul_zero]
  have hord_LHS : ∀ n d, d < n →
      (qPochhammerHom t u (q ^ 2) n * qPochhammer b q n *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer c q n) 1).coeff d = 0 := by
    intro n d hd
    rw [mul_assoc, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hsum : kl.1 + kl.2 = d := HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [constantCoeff_qPochhammerHom_pow ht hu n kl.1 (by omega), zero_mul]
  have hord_m : ∀ m d, d < m → (psSum fun n ↦ F n m).coeff d = 0 := by
    intro m d hd
    rw [coeff_psSum, map_sum]
    exact Finset.sum_eq_zero fun n _ ↦ hF_ord n m d (by omega)
  have hord_ev : ∀ k d, d < k →
      (qPochhammerHom b c q (2 * k) * qPochhammer t (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer u (q ^ 2) k) 1).coeff d = 0 := by
    intro k d hd
    rw [mul_assoc, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hsum : kl.1 + kl.2 = d := HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [constantCoeff_qPochhammerHom_pow hb hc (2 * k) kl.1 (by omega), zero_mul]
  have hord_od : ∀ k d, d < k →
      (qPochhammerHom b c q (2 * k + 1) * qPochhammer (t * q) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (u * q) (q ^ 2) k) 1).coeff d = 0 := by
    intro k d hd
    rw [mul_assoc, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hsum : kl.1 + kl.2 = d := HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [constantCoeff_qPochhammerHom_pow hb hc (2 * k + 1) kl.1 (by omega), zero_mul]
  have hLHS : qPochhammerInf c q *
      psSum (fun n ↦ qPochhammerHom t u (q ^ 2) n * qPochhammer b q n *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer c q n) 1) =
      qPochhammerInf b q * psSum (fun n ↦ psSum (fun m ↦ F n m)) := by
    rw [← psSum_mul_left (qPochhammerInf c q) hord_LHS, ← psSum_mul_left (qPochhammerInf b q)]
    · refine psSum_congr fun n ↦ ?_
      have hbn : (b * q ^ n).constantCoeff = 0 := by simp [hb]
      have hcn : (c * q ^ n).constantCoeff = 0 := by simp [hc]
      have hqb := qBinom_hom hbn hcn hq
      have hshift_b := qPochhammerInf_eq_qPochhammer_mul_shift (a := b) hq n
      have hshift_c := qPochhammerInf_eq_qPochhammer_mul_shift (a := c) hq n
      have hinner : psSum (fun m ↦ F n m) =
          qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
            qBinomHomSeries (b * q ^ n) (c * q ^ n) q := by
        rw [qBinomHomSeries, ← psSum_mul_left _ (fun m d hd ↦ coeff_qPochhammerHom_term_eq_zero_of_lt hbn hcn hd)]
        refine psSum_congr fun m ↦ ?_
        dsimp only [F]
        have hsc : qPochhammerHom (b * q ^ n) (c * q ^ n) q m =
            q ^ (n * m) * qPochhammerHom b c q m := by
          rw [pow_mul]
          simpa [mul_comm] using qPochhammerHom_scale (q ^ n) b c q m
        rw [hsc]; ring
      rw [hinner]
      have hcc_bn : (qPochhammerInf (b * q ^ n) q).constantCoeff = 1 :=
        constantCoeff_qPochhammerInf_eq_one hbn
      have hinv_bn : qBinomHomSeries (b * q ^ n) (c * q ^ n) q =
          qPochhammerInf (c * q ^ n) q * PowerSeries.invOfUnit (qPochhammerInf (b * q ^ n) q) 1 := by
        apply (isUnit_of_constantCoeff_eq_one hcc_bn).mul_left_cancel
        rw [hqb, mul_left_comm, mul_invOfUnit_of_eq_one hcc_bn, mul_one]
      rw [hinv_bn, ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq2 n)
        (constantCoeff_qPochhammer_eq_one hc n)]
      have hc1 := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hc n)
      have hc2 := mul_invOfUnit_of_eq_one hcc_bn
      calc qPochhammerInf c q *
            (qPochhammerHom t u (q ^ 2) n * qPochhammer b q n *
              (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
                PowerSeries.invOfUnit (qPochhammer c q n) 1))
          = (qPochhammer c q n * PowerSeries.invOfUnit (qPochhammer c q n) 1) *
              qPochhammerInf (c * q ^ n) q * qPochhammer b q n *
              (qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1) := by
              rw [hshift_c]; ring
        _ = qPochhammer b q n *
              (qPochhammerInf (b * q ^ n) q * PowerSeries.invOfUnit (qPochhammerInf (b * q ^ n) q) 1) *
              qPochhammerInf (c * q ^ n) q *
              (qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1) := by
              rw [hc1, one_mul, hc2, mul_one]; ring
        _ = (qPochhammer b q n * qPochhammerInf (b * q ^ n) q) *
              (qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
                (qPochhammerInf (c * q ^ n) q * PowerSeries.invOfUnit (qPochhammerInf (b * q ^ n) q) 1)) := by ring
        _ = _ := by rw [← hshift_b]
    · intro n d hd
      rw [coeff_psSum, map_sum]
      exact Finset.sum_eq_zero fun m _ ↦ hF_ord n m d (by omega)
  have hEven : qPochhammerInf t (q ^ 2) * psSum (fun k ↦ psSum (fun n ↦ F n (2 * k))) =
      qPochhammerInf u (q ^ 2) *
        psSum (fun k ↦ qPochhammerHom b c q (2 * k) * qPochhammer t (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer u (q ^ 2) k) 1) := by
    rw [← psSum_mul_left (qPochhammerInf u (q ^ 2)) hord_ev,
      ← psSum_mul_left (qPochhammerInf t (q ^ 2)) (fun k d hd ↦ hord_m (2 * k) d (by omega))]
    refine psSum_congr fun k ↦ ?_
    have htk : (t * (q ^ 2) ^ k).constantCoeff = 0 := by simp [ht]
    have huk : (u * (q ^ 2) ^ k).constantCoeff = 0 := by simp [hu]
    have hqb := qBinom_hom htk huk hq2
    have hshift_t := qPochhammerInf_eq_qPochhammer_mul_shift (a := t) hq2 k
    have hshift_u := qPochhammerInf_eq_qPochhammer_mul_shift (a := u) hq2 k
    have hinner : psSum (fun n ↦ F n (2 * k)) =
        qPochhammerHom b c q (2 * k) * PowerSeries.invOfUnit (qPochhammer q q (2 * k)) 1 *
          qBinomHomSeries (t * (q ^ 2) ^ k) (u * (q ^ 2) ^ k) (q ^ 2) := by
      rw [qBinomHomSeries, ← psSum_mul_left _ (fun n d hd ↦ coeff_qPochhammerHom_term_eq_zero_of_lt htk huk hd)]
      refine psSum_congr fun n ↦ ?_
      dsimp only [F]
      have hsc : qPochhammerHom (t * (q ^ 2) ^ k) (u * (q ^ 2) ^ k) (q ^ 2) n =
          q ^ (n * (2 * k)) * qPochhammerHom t u (q ^ 2) n := by
        have hexp : ((q ^ 2) ^ k) ^ n = q ^ (n * (2 * k)) := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
        rw [← hexp]
        simpa [mul_comm] using qPochhammerHom_scale ((q ^ 2) ^ k) t u (q ^ 2) n
      rw [hsc]; ring
    rw [hinner]
    have hcc_tk : (qPochhammerInf (t * (q ^ 2) ^ k) (q ^ 2)).constantCoeff = 1 :=
      constantCoeff_qPochhammerInf_eq_one htk
    have hinv_tk : qBinomHomSeries (t * (q ^ 2) ^ k) (u * (q ^ 2) ^ k) (q ^ 2) =
        qPochhammerInf (u * (q ^ 2) ^ k) (q ^ 2) *
          PowerSeries.invOfUnit (qPochhammerInf (t * (q ^ 2) ^ k) (q ^ 2)) 1 := by
      apply (isUnit_of_constantCoeff_eq_one hcc_tk).mul_left_cancel
      rw [hqb, mul_left_comm, mul_invOfUnit_of_eq_one hcc_tk, mul_one]
    rw [hinv_tk, ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq (2 * k))
      (constantCoeff_qPochhammer_eq_one hu k)]
    have hc1 := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q ^ 2) hu k)
    have hc2 := mul_invOfUnit_of_eq_one hcc_tk
    calc qPochhammerInf t (q ^ 2) *
          (qPochhammerHom b c q (2 * k) * PowerSeries.invOfUnit (qPochhammer q q (2 * k)) 1 *
            (qPochhammerInf (u * (q ^ 2) ^ k) (q ^ 2) *
              PowerSeries.invOfUnit (qPochhammerInf (t * (q ^ 2) ^ k) (q ^ 2)) 1))
        = qPochhammer t (q ^ 2) k *
            (qPochhammerInf (t * (q ^ 2) ^ k) (q ^ 2) *
              PowerSeries.invOfUnit (qPochhammerInf (t * (q ^ 2) ^ k) (q ^ 2)) 1) *
            qPochhammerInf (u * (q ^ 2) ^ k) (q ^ 2) *
            (qPochhammerHom b c q (2 * k) * PowerSeries.invOfUnit (qPochhammer q q (2 * k)) 1) := by
            rw [hshift_t]; ring
      _ = qPochhammer t (q ^ 2) k *
            (qPochhammer u (q ^ 2) k * PowerSeries.invOfUnit (qPochhammer u (q ^ 2) k) 1) *
            qPochhammerInf (u * (q ^ 2) ^ k) (q ^ 2) *
            (qPochhammerHom b c q (2 * k) * PowerSeries.invOfUnit (qPochhammer q q (2 * k)) 1) := by
            rw [hc2, mul_one, hc1, mul_one]
      _ = (qPochhammer u (q ^ 2) k * qPochhammerInf (u * (q ^ 2) ^ k) (q ^ 2)) *
            (qPochhammerHom b c q (2 * k) * qPochhammer t (q ^ 2) k *
              (PowerSeries.invOfUnit (qPochhammer q q (2 * k)) 1 *
                PowerSeries.invOfUnit (qPochhammer u (q ^ 2) k) 1)) := by ring
      _ = _ := by rw [← hshift_u]
  have hOdd : qPochhammerInf (t * q) (q ^ 2) * psSum (fun k ↦ psSum (fun n ↦ F n (2 * k + 1))) =
      qPochhammerInf (u * q) (q ^ 2) *
        psSum (fun k ↦ qPochhammerHom b c q (2 * k + 1) * qPochhammer (t * q) (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (u * q) (q ^ 2) k) 1) := by
    rw [← psSum_mul_left (qPochhammerInf (u * q) (q ^ 2)) hord_od,
      ← psSum_mul_left (qPochhammerInf (t * q) (q ^ 2)) (fun k d hd ↦ hord_m (2 * k + 1) d (by omega))]
    refine psSum_congr fun k ↦ ?_
    have htk : (t * q * (q ^ 2) ^ k).constantCoeff = 0 := by simp [htq]
    have huk : (u * q * (q ^ 2) ^ k).constantCoeff = 0 := by simp [huq]
    have hqb := qBinom_hom htk huk hq2
    have hshift_t := qPochhammerInf_eq_qPochhammer_mul_shift (a := t * q) hq2 k
    have hshift_u := qPochhammerInf_eq_qPochhammer_mul_shift (a := u * q) hq2 k
    have hinner : psSum (fun n ↦ F n (2 * k + 1)) =
        qPochhammerHom b c q (2 * k + 1) * PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1 *
          qBinomHomSeries (t * q * (q ^ 2) ^ k) (u * q * (q ^ 2) ^ k) (q ^ 2) := by
      rw [qBinomHomSeries, ← psSum_mul_left _ (fun n d hd ↦ coeff_qPochhammerHom_term_eq_zero_of_lt htk huk hd)]
      refine psSum_congr fun n ↦ ?_
      dsimp only [F]
      have hsc : qPochhammerHom (t * q * (q ^ 2) ^ k) (u * q * (q ^ 2) ^ k) (q ^ 2) n =
          q ^ (n * (2 * k + 1)) * qPochhammerHom t u (q ^ 2) n := by
        have hexp : (q * (q ^ 2) ^ k) ^ n = q ^ (n * (2 * k + 1)) := by
          rw [← pow_mul, ← pow_succ', ← pow_mul]; congr 1; ring
        rw [← hexp, mul_assoc t, mul_assoc u]
        simpa [mul_comm] using qPochhammerHom_scale (q * (q ^ 2) ^ k) t u (q ^ 2) n
      rw [hsc]; ring
    rw [hinner]
    have hcc_tk : (qPochhammerInf (t * q * (q ^ 2) ^ k) (q ^ 2)).constantCoeff = 1 :=
      constantCoeff_qPochhammerInf_eq_one htk
    have hinv_tk : qBinomHomSeries (t * q * (q ^ 2) ^ k) (u * q * (q ^ 2) ^ k) (q ^ 2) =
        qPochhammerInf (u * q * (q ^ 2) ^ k) (q ^ 2) *
          PowerSeries.invOfUnit (qPochhammerInf (t * q * (q ^ 2) ^ k) (q ^ 2)) 1 := by
      apply (isUnit_of_constantCoeff_eq_one hcc_tk).mul_left_cancel
      rw [hqb, mul_left_comm, mul_invOfUnit_of_eq_one hcc_tk, mul_one]
    rw [hinv_tk, ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq (2 * k + 1))
      (constantCoeff_qPochhammer_eq_one huq k)]
    have hc1 := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q ^ 2) huq k)
    have hc2 := mul_invOfUnit_of_eq_one hcc_tk
    calc qPochhammerInf (t * q) (q ^ 2) *
          (qPochhammerHom b c q (2 * k + 1) * PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1 *
            (qPochhammerInf (u * q * (q ^ 2) ^ k) (q ^ 2) *
              PowerSeries.invOfUnit (qPochhammerInf (t * q * (q ^ 2) ^ k) (q ^ 2)) 1))
        = qPochhammer (t * q) (q ^ 2) k *
            (qPochhammerInf (t * q * (q ^ 2) ^ k) (q ^ 2) *
              PowerSeries.invOfUnit (qPochhammerInf (t * q * (q ^ 2) ^ k) (q ^ 2)) 1) *
            qPochhammerInf (u * q * (q ^ 2) ^ k) (q ^ 2) *
            (qPochhammerHom b c q (2 * k + 1) * PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1) := by
            rw [hshift_t]; ring
      _ = qPochhammer (t * q) (q ^ 2) k *
            (qPochhammer (u * q) (q ^ 2) k * PowerSeries.invOfUnit (qPochhammer (u * q) (q ^ 2) k) 1) *
            qPochhammerInf (u * q * (q ^ 2) ^ k) (q ^ 2) *
            (qPochhammerHom b c q (2 * k + 1) * PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1) := by
            rw [hc2, mul_one, hc1, mul_one]
      _ = (qPochhammer (u * q) (q ^ 2) k * qPochhammerInf (u * q * (q ^ 2) ^ k) (q ^ 2)) *
            (qPochhammerHom b c q (2 * k + 1) * qPochhammer (t * q) (q ^ 2) k *
              (PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1 *
                PowerSeries.invOfUnit (qPochhammer (u * q) (q ^ 2) k) 1)) := by ring
      _ = _ := by rw [← hshift_u]
  calc qPochhammerInf c q * qPochhammerInf t (q ^ 2) * qPochhammerInf (t * q) (q ^ 2) *
        psSum (fun n ↦ qPochhammerHom t u (q ^ 2) n * qPochhammer b q n *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer c q n) 1)
      = qPochhammerInf t (q ^ 2) * qPochhammerInf (t * q) (q ^ 2) *
          (qPochhammerInf c q * psSum (fun n ↦ qPochhammerHom t u (q ^ 2) n * qPochhammer b q n *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer c q n) 1)) := by ring
    _ = qPochhammerInf b q * qPochhammerInf t (q ^ 2) * qPochhammerInf (t * q) (q ^ 2) *
          psSum (fun m ↦ psSum (fun n ↦ F n m)) := by
          rw [hLHS, psSum_swap]; ring
    _ = qPochhammerInf b q * qPochhammerInf (t * q) (q ^ 2) *
          (qPochhammerInf t (q ^ 2) * psSum (fun k ↦ psSum (fun n ↦ F n (2 * k)))) +
        qPochhammerInf b q * qPochhammerInf t (q ^ 2) *
          (qPochhammerInf (t * q) (q ^ 2) * psSum (fun k ↦ psSum (fun n ↦ F n (2 * k + 1)))) := by
          rw [psSum_even_odd _ hord_m]; ring
    _ = _ := by rw [hEven, hOdd]; ring

end HomogeneousHeine

end LostNotebook.MockTheta.SixthOrder
