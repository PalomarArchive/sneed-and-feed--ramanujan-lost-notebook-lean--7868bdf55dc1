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

private lemma coeff_qPochhammerHom_mul_eq_zero_of_lt {t u q A : R⟦X⟧}
    (ht : t.constantCoeff = 0) (hu : u.constantCoeff = 0) {n d : ℕ} (hd : d < n) :
    (qPochhammerHom t u q n * A).coeff d = 0 := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_eq_zero fun kl hkl ↦ by
    have := HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [constantCoeff_qPochhammerHom_pow ht hu n kl.1 (by omega), zero_mul]

lemma coeff_qPochhammerHom_term_eq_zero_of_lt {t u q : R⟦X⟧}
    (ht : t.constantCoeff = 0) (hu : u.constantCoeff = 0) {n d : ℕ} (hd : d < n) :
    (qPochhammerHom t u q n * PowerSeries.invOfUnit (qPochhammer q q n) 1).coeff d = 0 :=
  coeff_qPochhammerHom_mul_eq_zero_of_lt ht hu hd

/-- Homogeneous `q`-binomial series `∑_{n ≥ 0} (∏_{k < n} (t - u q^k)) / (q; q)_n`. -/
noncomputable def qBinomHomSeries (t u q : R⟦X⟧) : R⟦X⟧ :=
  psSum fun n ↦ qPochhammerHom t u q n * PowerSeries.invOfUnit (qPochhammer q q n) 1

private lemma qBinomHomSeries_sub_shift_u {t u q : R⟦X⟧}
    (ht : t.constantCoeff = 0) (hu : u.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    qBinomHomSeries t u q = (1 - u) * qBinomHomSeries t (u * q) q := by
  have huq : (u * q).constantCoeff = 0 := by simp [hu]
  suffices hdiff : qBinomHomSeries t u q - qBinomHomSeries t (u * q) q =
      -u * qBinomHomSeries t (u * q) q by linear_combination hdiff
  unfold qBinomHomSeries
  rw [← psSum_sub, psSum_succ (fun n d hd ↦ by
      rw [map_sub, coeff_qPochhammerHom_term_eq_zero_of_lt ht hu hd,
        coeff_qPochhammerHom_term_eq_zero_of_lt ht huq hd, sub_self])]
  simp only [qPochhammerHom_zero, qPochhammer_zero, invOfUnit_one_eq_one, mul_one, sub_self, zero_add]
  rw [← psSum_mul_left (-u) (fun n d hd ↦ coeff_qPochhammerHom_term_eq_zero_of_lt ht huq hd)]
  refine psSum_congr fun m ↦ ?_
  have hcc2 : (1 - q ^ (m + 1)).constantCoeff = 1 := by simp [map_pow, zero_pow (Nat.succ_ne_zero m), hq]
  have h1 : qPochhammerHom t u q (m + 1) - qPochhammerHom t (u * q) q (m + 1) =
      -u * (1 - q ^ (m + 1)) * qPochhammerHom t (u * q) q m := by
    rw [qPochhammerHom_succ', qPochhammerHom_succ, show u * q * q ^ m = u * q ^ (m + 1) by rw [pow_succ', mul_assoc]]; ring
  rw [← sub_mul, h1, qPochhammer_succ, ← pow_succ', ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq m) hcc2]
  linear_combination (-u * qPochhammerHom t (u * q) q m * PowerSeries.invOfUnit (qPochhammer q q m) 1) *
    mul_invOfUnit_of_eq_one hcc2

private lemma qBinomHomSeries_sub_shift_both {t u q : R⟦X⟧}
    (ht : t.constantCoeff = 0) (hu : u.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    qBinomHomSeries t u q - qBinomHomSeries (t * q) (u * q) q =
      (t - u) * qBinomHomSeries t (u * q) q := by
  have htq : (t * q).constantCoeff = 0 := by simp [ht]
  have huq : (u * q).constantCoeff = 0 := by simp [hu]
  unfold qBinomHomSeries
  rw [← psSum_sub, psSum_succ (fun n d hd ↦ by
      rw [map_sub, coeff_qPochhammerHom_term_eq_zero_of_lt ht hu hd,
        coeff_qPochhammerHom_term_eq_zero_of_lt htq huq hd, sub_self])]
  simp only [qPochhammerHom_zero, qPochhammer_zero, invOfUnit_one_eq_one, mul_one, sub_self, zero_add]
  rw [← psSum_mul_left (t - u) (fun n d hd ↦ coeff_qPochhammerHom_term_eq_zero_of_lt ht huq hd)]
  refine psSum_congr fun m ↦ ?_
  have hcc2 : (1 - q ^ (m + 1)).constantCoeff = 1 := by simp [map_pow, zero_pow (Nat.succ_ne_zero m), hq]
  have hscale : qPochhammerHom (t * q) (u * q) q (m + 1) = q ^ (m + 1) * qPochhammerHom t u q (m + 1) := by
    simpa [mul_comm] using qPochhammerHom_scale q t u q (m + 1)
  rw [← sub_mul, hscale, qPochhammer_succ, ← pow_succ',
    ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq m) hcc2, qPochhammerHom_succ']
  linear_combination ((t - u) * qPochhammerHom t (u * q) q m * PowerSeries.invOfUnit (qPochhammer q q m) 1) *
    mul_invOfUnit_of_eq_one hcc2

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
    linear_combination (1 - t') * h1 - (1 - u') * (h1 - h2)
  have hiter : ∀ N : ℕ,
      qPochhammer t q N * qBinomHomSeries t u q =
        qPochhammer u q N * qBinomHomSeries (t * q ^ N) (u * q ^ N) q := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [qPochhammer_succ, qPochhammer_succ]
      have hs := hstep (t * q ^ N) (u * q ^ N) (by simp [ht]) (by simp [hu])
      rw [show t * q ^ N * q = t * q ^ (N + 1) by rw [pow_succ, mul_assoc],
        show u * q ^ N * q = u * q ^ (N + 1) by rw [pow_succ, mul_assoc]] at hs
      linear_combination (1 - t * q ^ N) * ih + qPochhammer u q N * hs
  ext d; set N := d + 1
  have h1 : (qPochhammerInf t q * qBinomHomSeries t u q).coeff d =
      (qPochhammer t q N * qBinomHomSeries t u q).coeff d :=
    coeff_mul_eq_of_forall_coeff_eq
      (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm) (fun _ _ ↦ rfl)
  have h2 : ∀ s ≤ d, (qBinomHomSeries (t * q ^ N) (u * q ^ N) q).coeff s = (1 : R⟦X⟧).coeff s := by
    intro s hs; unfold qBinomHomSeries
    rw [coeff_psSum, map_sum, Finset.sum_eq_single 0]
    · simp [invOfUnit_one_eq_one]
    · intro k _ hk0
      rw [show qPochhammerHom (t * q ^ N) (u * q ^ N) q k * PowerSeries.invOfUnit (qPochhammer q q k) 1 =
          (qPochhammerHom t u q k * PowerSeries.invOfUnit (qPochhammer q q k) 1) * q ^ (N * k) by
        rw [pow_mul, show qPochhammerHom (t * q ^ N) (u * q ^ N) q k =
            (q ^ N) ^ k * qPochhammerHom t u q k by simpa [mul_comm] using qPochhammerHom_scale (q ^ N) t u q k]; ring]
      exact coeff_mul_pow_eq_zero_of_lt hq (by have := Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero hk0); omega)
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.succ_pos s))).elim
  rw [h1, hiter N, coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) h2, mul_one,
    coeff_qPochhammer_eq_coeff_qPochhammerInf hq (Nat.lt_succ_self d)]

private lemma qPochhammerInf_mul_qBinom_shift {a b q W D : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) (hq : q.constantCoeff = 0)
    (hD : D.constantCoeff = 1) (k : ℕ) :
    qPochhammerInf a q * (W * PowerSeries.invOfUnit D 1 * qBinomHomSeries (a * q ^ k) (b * q ^ k) q) =
      qPochhammerInf b q * (W * qPochhammer a q k * PowerSeries.invOfUnit (D * qPochhammer b q k) 1) := by
  have hak : (a * q ^ k).constantCoeff = 0 := by simp [ha]
  have hbk : (b * q ^ k).constantCoeff = 0 := by simp [hb]
  have hcc_b : (qPochhammer b q k).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hb k
  have hcc_ak : (qPochhammerInf (a * q ^ k) q).constantCoeff = 1 := constantCoeff_qPochhammerInf_eq_one hak
  rw [← invOfUnit_mul_invOfUnit hD hcc_b]
  apply (isUnit_of_constantCoeff_eq_one hcc_b).mul_left_cancel
  have hqb := qBinom_hom hak hbk hq
  have hsa := qPochhammerInf_eq_qPochhammer_mul_shift (a := a) hq k
  have hsb := qPochhammerInf_eq_qPochhammer_mul_shift (a := b) hq k
  have hcan := mul_invOfUnit_of_eq_one hcc_b
  calc qPochhammer b q k * (qPochhammerInf a q * (W * PowerSeries.invOfUnit D 1 * qBinomHomSeries (a * q ^ k) (b * q ^ k) q))
      = qPochhammer a q k * qPochhammer b q k * W * PowerSeries.invOfUnit D 1 *
          (qPochhammerInf (a * q ^ k) q * qBinomHomSeries (a * q ^ k) (b * q ^ k) q) := by rw [hsa]; ring
    _ = qPochhammer a q k * (qPochhammer b q k * qPochhammerInf (b * q ^ k) q) *
          (W * PowerSeries.invOfUnit D 1) := by rw [hqb]; ring
    _ = qPochhammerInf b q * (W * qPochhammer a q k * PowerSeries.invOfUnit D 1 *
          (qPochhammer b q k * PowerSeries.invOfUnit (qPochhammer b q k) 1)) := by rw [← hsb, hcan, mul_one]; ring
    _ = _ := by ring

private lemma psSum_scale_qBinomHom {a b q W s : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    psSum (fun m ↦ W * (qPochhammerHom a b q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * s ^ m)) =
      W * qBinomHomSeries (a * s) (b * s) q := by
  have has : (a * s).constantCoeff = 0 := by simp [ha]
  have hbs : (b * s).constantCoeff = 0 := by simp [hb]
  rw [qBinomHomSeries, ← psSum_mul_left W (fun m d hd ↦ coeff_qPochhammerHom_term_eq_zero_of_lt has hbs hd)]
  refine psSum_congr fun m ↦ ?_
  rw [show qPochhammerHom (a * s) (b * s) q m = s ^ m * qPochhammerHom a b q m by
    simpa [mul_comm] using qPochhammerHom_scale s a b q m]; ring

private lemma coeff_double_hom_eq_zero {t u q₁ b c q₂ A : R⟦X⟧}
    (ht : t.constantCoeff = 0) (hu : u.constantCoeff = 0)
    (hb : b.constantCoeff = 0) (hc : c.constantCoeff = 0) {n m d : ℕ} (hd : d < n + m) :
    (A * (qPochhammerHom t u q₁ n * qPochhammerHom b c q₂ m)).coeff d = 0 := by
  refine coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ ?_
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_eq_zero fun kl hkl ↦ by
    have := HasAntidiagonal.mem_antidiagonal.mp hkl
    by_cases h1 : kl.1 < n
    · rw [constantCoeff_qPochhammerHom_pow ht hu n kl.1 h1, zero_mul]
    · rw [constantCoeff_qPochhammerHom_pow hb hc m kl.2 (by omega), mul_zero]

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
      qPochhammerHom b c q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ (2 * n * m)
  have hF_ord : ∀ n m d, d < n + m → (F n m).coeff d = 0 := fun n m d hd ↦ by
    rw [show F n m = (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
        PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ (2 * n * m)) *
        (qPochhammerHom t u (q ^ 2) n * qPochhammerHom b c q m) by dsimp [F]; ring]
    exact coeff_double_hom_eq_zero ht hu hb hc hd
  have hLHS : qPochhammerInf c q *
      psSum (fun n ↦ qPochhammerHom t u (q ^ 2) n * qPochhammer b q (2 * n) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer c q (2 * n)) 1) =
      qPochhammerInf b q * psSum (fun n ↦ psSum (fun m ↦ F n m)) := by
    rw [← psSum_mul_left (qPochhammerInf c q) (fun n d hd ↦ by
        rw [mul_assoc]; exact coeff_qPochhammerHom_mul_eq_zero_of_lt ht hu hd),
      ← psSum_mul_left (qPochhammerInf b q) (fun n d hd ↦ by
        rw [coeff_psSum, map_sum]; exact Finset.sum_eq_zero fun m _ ↦ hF_ord n m d (by omega))]
    refine psSum_congr fun n ↦ ?_
    have hinner : psSum (fun m ↦ F n m) =
        qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
          qBinomHomSeries (b * q ^ (2 * n)) (c * q ^ (2 * n)) q := by
      rw [← psSum_scale_qBinomHom hb hc]
      exact psSum_congr fun m ↦ by dsimp [F]; rw [← pow_mul]; ring
    rw [hinner]
    exact (qPochhammerInf_mul_qBinom_shift hb hc hq (constantCoeff_qPochhammer_eq_one hq2 n) (2 * n)).symm
  have hRHS : qPochhammerInf t (q ^ 2) * psSum (fun m ↦ psSum (fun n ↦ F n m)) =
      qPochhammerInf u (q ^ 2) *
        psSum (fun m ↦ qPochhammerHom b c q m * qPochhammer t (q ^ 2) m *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer u (q ^ 2) m) 1) := by
    rw [← psSum_mul_left (qPochhammerInf u (q ^ 2)) (fun m d hd ↦ by
        rw [mul_assoc]; exact coeff_qPochhammerHom_mul_eq_zero_of_lt hb hc hd),
      ← psSum_mul_left (qPochhammerInf t (q ^ 2)) (fun m d hd ↦ by
        rw [coeff_psSum, map_sum]; exact Finset.sum_eq_zero fun n _ ↦ hF_ord n m d (by omega))]
    refine psSum_congr fun m ↦ ?_
    have hinner : psSum (fun n ↦ F n m) =
        qPochhammerHom b c q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 *
          qBinomHomSeries (t * (q ^ 2) ^ m) (u * (q ^ 2) ^ m) (q ^ 2) := by
      rw [← psSum_scale_qBinomHom ht hu]
      exact psSum_congr fun n ↦ by
        dsimp [F]; rw [← pow_mul, ← pow_mul, show 2 * (m * n) = 2 * n * m by ring]; ring
    rw [hinner]
    exact qPochhammerInf_mul_qBinom_shift ht hu hq2 (constantCoeff_qPochhammer_eq_one hq m) m
  have hsw := psSum_swap F
  linear_combination qPochhammerInf t (q ^ 2) * hLHS + qPochhammerInf b q * hRHS +
    qPochhammerInf b q * qPochhammerInf t (q ^ 2) * hsw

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
  intro M; induction M with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]; ring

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
      qPochhammerHom b c q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ (n * m)
  have hF_ord : ∀ n m d, d < n + m → (F n m).coeff d = 0 := fun n m d hd ↦ by
    rw [show F n m = (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
        PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ (n * m)) *
        (qPochhammerHom t u (q ^ 2) n * qPochhammerHom b c q m) by dsimp [F]; ring]
    exact coeff_double_hom_eq_zero ht hu hb hc hd
  have hord_m : ∀ m d, d < m → (psSum fun n ↦ F n m).coeff d = 0 := fun m d hd ↦ by
    rw [coeff_psSum, map_sum]; exact Finset.sum_eq_zero fun n _ ↦ hF_ord n m d (by omega)
  have hLHS : qPochhammerInf c q *
      psSum (fun n ↦ qPochhammerHom t u (q ^ 2) n * qPochhammer b q n *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer c q n) 1) =
      qPochhammerInf b q * psSum (fun n ↦ psSum (fun m ↦ F n m)) := by
    rw [← psSum_mul_left (qPochhammerInf c q) (fun n d hd ↦ by
        rw [mul_assoc]; exact coeff_qPochhammerHom_mul_eq_zero_of_lt ht hu hd),
      ← psSum_mul_left (qPochhammerInf b q) (fun n d hd ↦ by
        rw [coeff_psSum, map_sum]; exact Finset.sum_eq_zero fun m _ ↦ hF_ord n m d (by omega))]
    refine psSum_congr fun n ↦ ?_
    have hinner : psSum (fun m ↦ F n m) =
        qPochhammerHom t u (q ^ 2) n * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 *
          qBinomHomSeries (b * q ^ n) (c * q ^ n) q := by
      rw [← psSum_scale_qBinomHom hb hc]
      exact psSum_congr fun m ↦ by dsimp [F]; rw [← pow_mul]; ring
    rw [hinner]
    exact (qPochhammerInf_mul_qBinom_shift hb hc hq (constantCoeff_qPochhammer_eq_one hq2 n) n).symm
  have hEven : qPochhammerInf t (q ^ 2) * psSum (fun k ↦ psSum (fun n ↦ F n (2 * k))) =
      qPochhammerInf u (q ^ 2) *
        psSum (fun k ↦ qPochhammerHom b c q (2 * k) * qPochhammer t (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer u (q ^ 2) k) 1) := by
    rw [← psSum_mul_left (qPochhammerInf u (q ^ 2)) (fun k d hd ↦ by
        rw [mul_assoc]; exact coeff_qPochhammerHom_mul_eq_zero_of_lt hb hc (by omega)),
      ← psSum_mul_left (qPochhammerInf t (q ^ 2)) (fun k d hd ↦ hord_m (2 * k) d (by omega))]
    refine psSum_congr fun k ↦ ?_
    have hinner : psSum (fun n ↦ F n (2 * k)) =
        qPochhammerHom b c q (2 * k) * PowerSeries.invOfUnit (qPochhammer q q (2 * k)) 1 *
          qBinomHomSeries (t * (q ^ 2) ^ k) (u * (q ^ 2) ^ k) (q ^ 2) := by
      rw [← psSum_scale_qBinomHom ht hu]
      exact psSum_congr fun n ↦ by
        dsimp [F]; rw [← pow_mul, ← pow_mul, show 2 * (k * n) = n * (2 * k) by ring]; ring
    rw [hinner]
    exact qPochhammerInf_mul_qBinom_shift ht hu hq2 (constantCoeff_qPochhammer_eq_one hq (2 * k)) k
  have hOdd : qPochhammerInf (t * q) (q ^ 2) * psSum (fun k ↦ psSum (fun n ↦ F n (2 * k + 1))) =
      qPochhammerInf (u * q) (q ^ 2) *
        psSum (fun k ↦ qPochhammerHom b c q (2 * k + 1) * qPochhammer (t * q) (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (u * q) (q ^ 2) k) 1) := by
    rw [← psSum_mul_left (qPochhammerInf (u * q) (q ^ 2)) (fun k d hd ↦ by
        rw [mul_assoc]; exact coeff_qPochhammerHom_mul_eq_zero_of_lt hb hc (by omega)),
      ← psSum_mul_left (qPochhammerInf (t * q) (q ^ 2)) (fun k d hd ↦ hord_m (2 * k + 1) d (by omega))]
    refine psSum_congr fun k ↦ ?_
    have hinner : psSum (fun n ↦ F n (2 * k + 1)) =
        qPochhammerHom b c q (2 * k + 1) * PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1 *
          qBinomHomSeries (t * q * (q ^ 2) ^ k) (u * q * (q ^ 2) ^ k) (q ^ 2) := by
      rw [mul_assoc t, mul_assoc u, ← psSum_scale_qBinomHom ht hu]
      exact psSum_congr fun n ↦ by
        dsimp [F]; rw [show (q * (q ^ 2) ^ k) ^ n = q ^ (n * (2 * k + 1)) by
          rw [← pow_mul, ← pow_succ', ← pow_mul]; congr 1; ring]; ring
    rw [hinner]
    exact qPochhammerInf_mul_qBinom_shift htq huq hq2 (constantCoeff_qPochhammer_eq_one hq (2 * k + 1)) k
  have hsw := psSum_swap F
  have hsp := psSum_even_odd (fun m ↦ psSum fun n ↦ F n m) hord_m
  linear_combination qPochhammerInf t (q ^ 2) * qPochhammerInf (t * q) (q ^ 2) * hLHS +
    qPochhammerInf b q * qPochhammerInf t (q ^ 2) * qPochhammerInf (t * q) (q ^ 2) * (hsw.trans hsp) +
    qPochhammerInf b q * qPochhammerInf (t * q) (q ^ 2) * hEven +
    qPochhammerInf b q * qPochhammerInf t (q ^ 2) * hOdd

end HomogeneousHeine

end LostNotebook.MockTheta.SixthOrder
