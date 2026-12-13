/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch
public import LostNotebook.Core.BilateralTheta
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Book p. 33: Parametric Bailey/Watson and Eulerian Theta-Quotient Identities

Formal proofs of all four cataloged Rogers–Ramanujan–Slater & Bailey identities from Book p. 33
of Ramanujan's Lost Notebook (`catalog/pages/lost_notebook_qseries_lambert.json`), over any
commutative ring `R`, entirely within formal power series `R⟦X⟧`:

* `LN_p033_qs_01` (`p33_qs_01`): master parametric Bailey/Watson theta expansion
  `∑_{n ≥ 0} x^{2n²} (-a x; x²)_n (-a⁻¹ x; x²)_n / (x²; x²)_{2n} = f(a x³, a⁻¹ x³) / f(-x²)`.
* `LN_p033_qs_02` (`p33_qs_02`): `∑_{n ≥ 0} x^{n²} (-x; x²)_n / (x; x)_{2n} = f(x², x⁴) / f(-x, -x³)`.
* `LN_p033_qs_03` (`p33_qs_03`): `∑_{n ≥ 0} x^{2n²} (x; x²)_n² / (x²; x²)_{2n} = f(x, x²) / ψ(x)`.
* `LN_p033_qs_04` (`p33_qs_04`): `∑_{n ≥ 0} x^{n²} (-x; x²)_n / (x⁴; x⁴)_n = f(x, x²) / f(-x⁴)`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial

namespace LostNotebook.Wave3.SlaterP33

open LostNotebook
open LostNotebook.Core.BilateralTheta

/-! ### Section 1: Power-Series Expansion Helpers and Finite Homogeneous q-Binomial Theorem -/

section Helpers

variable {R : Type*} [CommRing R]

private lemma expand_invOfUnit_of_eq_one {k : ℕ} (hk : k ≠ 0) {u : R⟦X⟧}
    (hu : u.constantCoeff = 1) :
    (PowerSeries.invOfUnit u 1).expand k hk = PowerSeries.invOfUnit (u.expand k hk) 1 := by
  have hcc : (u.expand k hk).constantCoeff = 1 := by simp [hu]
  exact (isUnit_of_constantCoeff_eq_one hcc).mul_right_cancel <| by
    rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one hcc]

private lemma expand_qPochhammer {k : ℕ} (hk : k ≠ 0) (a q : R⟦X⟧) (n : ℕ) :
    (qPochhammer a q n).expand k hk = qPochhammer (a.expand k hk) (q.expand k hk) n := by
  simp [qPochhammer]

private lemma expand_psSum {k : ℕ} (hk : k ≠ 0) {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    (psSum f).expand k hk = psSum (fun n ↦ (f n).expand k hk) := by
  ext d
  by_cases hdiv : k ∣ d
  · obtain ⟨m, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul, coeff_psSum, coeff_psSum, map_sum, map_sum]
    exact (Finset.sum_subset (Finset.range_mono (by nlinarith [Nat.pos_of_ne_zero hk]))
      fun n _ hnot ↦ hf n m (by simpa using hnot)).trans
      (Finset.sum_congr rfl fun n _ ↦ (PowerSeries.coeff_expand_mul ..).symm)
  · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]

private lemma expand_injective {k : ℕ} (hk : k ≠ 0) :
    Function.Injective (fun f : R⟦X⟧ ↦ f.expand k hk) := fun _ _ h ↦
  PowerSeries.ext fun d ↦ by
    simpa [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (k * d)) h

private lemma eq_mul_invOfUnit_of_mul_eq {u a b : R⟦X⟧} (hu : u.constantCoeff = 1)
    (h : u * a = b) : a = b * PowerSeries.invOfUnit u 1 :=
  (isUnit_of_constantCoeff_eq_one hu).mul_left_cancel <| by
    rw [h, ← mul_assoc, mul_comm u b, mul_assoc, mul_invOfUnit_of_eq_one hu, mul_one]

private lemma two_mul_triPred (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  cases k with
  | zero => rfl
  | succ t => simpa [mul_comm] using Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd

private lemma triPred_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  have h1 := two_mul_triPred k; have h2 := two_mul_triPred (k + 1)
  cases k with | zero => rfl | succ t => simp at h1 h2 ⊢; nlinarith

private lemma add_mul_pred_self (k : ℕ) : k + k * (k - 1) = k * k := by
  cases k with | zero => rfl | succ t => simp; ring

private lemma qPoch_self_succ (Q : R⟦X⟧) (n : ℕ) :
    qPochhammer Q Q (n + 1) = qPochhammer Q Q n * (1 - Q ^ (n + 1)) := by
  rw [qPochhammer_succ, ← pow_succ']

private lemma euler_odd_distinct_expand {k : ℕ} (hk : k ≠ 0) :
    qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ (2 * k)) *
      qPochhammerInf (-((X : R⟦X⟧) ^ k)) (X ^ k) = 1 := by
  have h := congrArg (PowerSeries.expand k hk) (euler_odd_distinct R)
  rw [map_mul, map_one, expand_qPochhammerInf hk (by simp),
    expand_qPochhammerInf hk PowerSeries.constantCoeff_X] at h
  simpa [map_neg, map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm 2 k] using h

private lemma eulerProdPow_split_even_odd {k : ℕ} (hk : k ≠ 0) :
    eulerProdPow R k =
      qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ (2 * k)) * eulerProdPow R (2 * k) := by
  have hXk : ((X : R⟦X⟧) ^ k).constantCoeff = 0 := by simp [hk]
  simpa [eulerProdPow, ← pow_add, ← pow_mul, ← two_mul, mul_comm k 2] using
    qPochhammerInf_split_even_odd (a := (X : R⟦X⟧) ^ k) hXk

private lemma qPochhammerInf_trisection {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q =
      qPochhammerInf a (q ^ 3) * qPochhammerInf (a * q) (q ^ 3) *
        qPochhammerInf (a * q ^ 2) (q ^ 3) := by
  simpa [Finset.prod_range_succ] using qPochhammerInf_multisection (a := a) hq (m := 3) (by decide)

open Classical in
private lemma coeff_psSum_sq_terms (c : ℕ → R) {k : ℕ} (hk : k ≠ 0) (d : ℕ) :
    (psSum fun r ↦ if r = 0 then (1 : R⟦X⟧)
        else PowerSeries.C (c r) * (X : R⟦X⟧) ^ (k * (r * r))).coeff d =
      if d = 0 then 1 else if h : ∃ r : ℕ, k * (r * r) = d then c h.choose else 0 := by
  rw [coeff_psSum, map_sum]
  have hterm : ∀ r, (if r = 0 then (1 : R⟦X⟧)
      else PowerSeries.C (c r) * (X : R⟦X⟧) ^ (k * (r * r))).coeff d =
      if r = 0 then (if d = 0 then 1 else 0) else if d = k * (r * r) then c r else 0 := fun r ↦ by
    by_cases hr : r = 0 <;> simp [hr, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
  simp_rw [hterm]
  split_ifs with hd h
  · subst hd
    refine (Finset.sum_eq_single 0 (fun r _ hr ↦ ?_) (by simp)).trans (by simp)
    simp [hr, show 0 ≠ k * (r * r) by nlinarith [Nat.pos_of_ne_zero hk, Nat.pos_of_ne_zero hr]]
  · set r := h.choose; have hr : k * (r * r) = d := h.choose_spec
    have hr0 : r ≠ 0 := fun h0 ↦ hd (by simp [← hr, h0])
    refine (Finset.sum_eq_single r (fun j _ hj ↦ ?_) fun hnot ↦
      absurd (Finset.mem_range.mpr (by nlinarith [Nat.pos_of_ne_zero hk])) hnot).trans
      (by simp [hr0, hr])
    by_cases hj0 : j = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceIte, ite_eq_right_iff]; intro hjd
      have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) (hr.trans hjd)
      exact absurd (by nlinarith : j = r) hj
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceIte, ite_eq_right_iff]; intro hjd; exact absurd ⟨r, hjd.symm⟩ h

/-- Gaussian binomial coefficient `[N; k]_Q = (Q; Q)_N / ((Q; Q)_k (Q; Q)_{N-k})`. -/
private noncomputable def qBinom (Q : R⟦X⟧) (N k : ℕ) : R⟦X⟧ :=
  qPochhammer Q Q N * PowerSeries.invOfUnit (qPochhammer Q Q k * qPochhammer Q Q (N - k)) 1

private lemma qBinom_succ {Q : R⟦X⟧} (hQ : Q.constantCoeff = 0) {N k : ℕ} (hk : k < N) :
    qBinom Q (N + 1) (k + 1) = qBinom Q N (k + 1) + Q ^ (N - k) * qBinom Q N k := by
  let P := qPochhammer Q Q
  change P (N + 1) * PowerSeries.invOfUnit (P (k + 1) * P (N + 1 - (k + 1))) 1 =
    P N * PowerSeries.invOfUnit (P (k + 1) * P (N - (k + 1))) 1 +
    Q ^ (N - k) * (P N * PowerSeries.invOfUnit (P k * P (N - k)) 1)
  have hP : ∀ m, P (m + 1) = P m * (1 - Q ^ (m + 1)) := qPoch_self_succ Q
  have hcc : ∀ a b, (P a * P b).constantCoeff = 1 :=
    fun a b ↦ by simp [P, constantCoeff_qPochhammer_eq_one hQ]
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hu1 : P (N - k) = P (N - (k + 1)) * (1 - Q ^ (N - k)) := by
    conv_lhs => rw [hsub, hP, ← hsub]
  apply (isUnit_of_constantCoeff_eq_one (hcc (k + 1) (N - k))).mul_right_cancel
  rw [Nat.succ_sub_succ_eq_sub, mul_assoc, invOfUnit_mul_of_eq_one (hcc _ _), mul_one,
    hP, add_mul]
  have h1 : P N * PowerSeries.invOfUnit (P (k + 1) * P (N - (k + 1))) 1 *
      (P (k + 1) * P (N - k)) = P N * (1 - Q ^ (N - k)) := by
    calc _ = P N * (1 - Q ^ (N - k)) * (PowerSeries.invOfUnit (P (k + 1) * P (N - (k + 1))) 1 *
          (P (k + 1) * P (N - (k + 1)))) := by rw [hu1]; ring
      _ = _ := by rw [invOfUnit_mul_of_eq_one (hcc _ _), mul_one]
  have h2 : Q ^ (N - k) * (P N * PowerSeries.invOfUnit (P k * P (N - k)) 1) *
      (P (k + 1) * P (N - k)) = Q ^ (N - k) * P N * (1 - Q ^ (k + 1)) := by
    calc _ = Q ^ (N - k) * P N * (1 - Q ^ (k + 1)) *
          (PowerSeries.invOfUnit (P k * P (N - k)) 1 * (P k * P (N - k))) := by rw [hP]; ring
      _ = _ := by rw [invOfUnit_mul_of_eq_one (hcc _ _), mul_one]
  rw [h1, h2, ← show Q ^ (N - k) * Q ^ (k + 1) = Q ^ (N + 1) by
    rw [← pow_add, show N - k + (k + 1) = N + 1 by omega]]; ring

/-- **Finite Homogeneous q-Binomial Theorem** over `R⟦X⟧`:
`∑_{k=0}^N (Q; Q)_N / ((Q; Q)_k (Q; Q)_{N-k}) * Q^{k(k-1)/2} * y^k * z^{N-k} = ∏_{j=0}^{N-1} (z + y Q^j)`. -/
private theorem finite_qBinom_hom {Q : R⟦X⟧} (hQ : Q.constantCoeff = 0) (y z : R⟦X⟧) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        qBinom Q N k * Q ^ (k * (k - 1) / 2) * y ^ k * z ^ (N - k) =
      ∏ j ∈ Finset.range N, (z + y * Q ^ j) := by
  have hb0 : ∀ n, qBinom Q n 0 = 1 := fun n ↦ by
    simp [qBinom, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hQ n)]
  have hbn : ∀ n, qBinom Q n n = 1 := fun n ↦ by
    simp [qBinom, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hQ n)]
  induction N with
  | zero => simp [hb0]
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih, mul_comm _ (z + y * Q ^ N), add_mul]
    conv_lhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
    conv_rhs => arg 1; rw [Finset.sum_range_succ']
    conv_rhs => arg 2; rw [Finset.sum_range_succ]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, mul_one,
      zero_mul, Nat.zero_div, hb0, hbn]
    have hmid : ∀ k ∈ Finset.range N,
        qBinom Q (N + 1) (k + 1) * Q ^ ((k + 1) * k / 2) * y ^ (k + 1) * z ^ (N - k) =
        z * (qBinom Q N (k + 1) * Q ^ ((k + 1) * k / 2) * y ^ (k + 1) * z ^ (N - (k + 1))) +
        y * Q ^ N * (qBinom Q N k * Q ^ (k * (k - 1) / 2) * y ^ k * z ^ (N - k)) := fun k hk ↦ by
      have hlt : k < N := Finset.mem_range.mp hk
      rw [qBinom_succ hQ hlt, add_mul, add_mul, add_mul]
      congr 1
      · rw [show N - k = (N - (k + 1)) + 1 by omega, pow_succ']; ring
      · have hQp : Q ^ (N - k) * Q ^ ((k + 1) * k / 2) = Q ^ N * Q ^ (k * (k - 1) / 2) := by
          rw [← pow_add, ← pow_add, triPred_succ]; congr 1; omega
        rw [pow_succ' y k]
        calc _ = qBinom Q N k * (Q ^ (N - k) * Q ^ ((k + 1) * k / 2)) * (y * y ^ k) * z ^ (N - k) := by ring
          _ = _ := by rw [hQp]; ring
    rw [Finset.sum_congr rfl hmid, Finset.sum_add_distrib, pow_succ' z N, pow_succ' y N,
      triPred_succ, pow_add Q]; ring

end Helpers

/-! ### Section 2: Master Parametric Identity (`LN_p033_qs_01`) -/

section MasterP33

variable (R : Type*) [CommRing R]

/-- The parametric LHS series of Book p. 33, Entry 1 (`LN_p033_qs_01`):
`∑_{n ≥ 0} x^{2n²} (-a x; x²)_n (-a⁻¹ x; x²)_n / (x²; x²)_{2n}`. -/
noncomputable def p33Series1 (a : Rˣ) : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (2 * n * n) *
      qPochhammer (-(PowerSeries.C (a : R) * (X : R⟦X⟧))) (X ^ 2) n *
      qPochhammer (-(PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧))) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1

/-- Master Bailey pair relative to `(1, x²)` for any unit `a : Rˣ`:
`α_0 = 1`, `α_r = (a^r + a^{-r}) x^{r²}` for `r ≥ 1`, and
`β_n = (-a x; x²)_n (-a⁻¹ x; x²)_n / (x²; x²)_{2n}`. -/
private theorem masterBaileyPairP33 (a : Rˣ) :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ if r = 0 then 1 else
        (PowerSeries.C ((a : R) ^ r) + PowerSeries.C (((a⁻¹ : Rˣ) : R) ^ r)) *
          (X : R⟦X⟧) ^ (r * r))
      (fun n ↦
        qPochhammer (-(PowerSeries.C (a : R) * (X : R⟦X⟧))) (X ^ 2) n *
        qPochhammer (-(PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧))) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [invOfUnit_one_eq_one]
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  set ca : R⟦X⟧ := PowerSeries.C (a : R)
  set cb : R⟦X⟧ := PowerSeries.C ((a⁻¹ : Rˣ) : R)
  have hab : ca * cb = 1 := by simp only [ca, cb, ← map_mul, Units.mul_inv, map_one]
  set E := n * (n - 1) + n * (2 * n - 1)
  set Z : R⟦X⟧ := cb * (X : R⟦X⟧) ^ (2 * n - 1)
  let P (k : ℕ) : R⟦X⟧ := qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k
  let β : R⟦X⟧ := qPochhammer (-(ca * (X : R⟦X⟧))) (X ^ 2) n *
    qPochhammer (-(cb * (X : R⟦X⟧))) (X ^ 2) n * PowerSeries.invOfUnit (P (2 * n)) 1
  let S : R⟦X⟧ := ∑ r ∈ Finset.range (n + 1),
    (if r = 0 then (1 : R⟦X⟧) else (ca ^ r + cb ^ r) * (X : R⟦X⟧) ^ (r * r)) *
      PowerSeries.invOfUnit (P (n - r) * P (n + r)) 1
  suffices hgoal : β = S by simpa [β, S, P, ca, cb, map_pow] using hgoal
  have hfin := congrArg (PowerSeries.invOfUnit (P (2 * n)) 1 * ·)
    (finite_qBinom_hom hQ (1 : R⟦X⟧) Z (2 * n))
  have hprod : ∏ j ∈ Finset.range (2 * n), (Z + 1 * ((X : R⟦X⟧) ^ 2) ^ j) =
      cb ^ n * (X : R⟦X⟧) ^ E *
        qPochhammer (-(ca * (X : R⟦X⟧))) (X ^ 2) n * qPochhammer (-(cb * (X : R⟦X⟧))) (X ^ 2) n := by
    have hp1 : ∏ j ∈ Finset.range n, (Z + (X : R⟦X⟧) ^ (2 * j)) =
        (X : R⟦X⟧) ^ (n * (n - 1)) * qPochhammer (-(cb * (X : R⟦X⟧))) (X ^ 2) n := by
      rw [← Finset.prod_range_reflect (fun j ↦ Z + (X : R⟦X⟧) ^ (2 * j)) n,
        Finset.prod_congr rfl fun i hi ↦ (by
          have := Finset.mem_range.mp hi
          dsimp only [Z]
          rw [← pow_mul, neg_mul, sub_neg_eq_add, mul_add, mul_one,
            show 2 * n - 1 = 2 * (n - 1 - i) + (1 + 2 * i) by omega, pow_add, pow_add, pow_one]; ring :
          Z + (X : R⟦X⟧) ^ (2 * (n - 1 - i)) =
            (X : R⟦X⟧) ^ (2 * (n - 1 - i)) * (1 - -(cb * (X : R⟦X⟧)) * ((X : R⟦X⟧) ^ 2) ^ i)),
        Finset.prod_mul_distrib, ← qPochhammer, Finset.prod_pow_eq_pow_sum]
      congr 2
      rw [Finset.sum_range_reflect (fun j ↦ 2 * j) n, ← Finset.mul_sum, mul_comm 2,
        Finset.sum_range_id_mul_two]
    have hp2 : ∏ i ∈ Finset.range n, (Z + (X : R⟦X⟧) ^ (2 * (n + i))) =
        cb ^ n * (X : R⟦X⟧) ^ (n * (2 * n - 1)) * qPochhammer (-(ca * (X : R⟦X⟧))) (X ^ 2) n := by
      rw [Finset.prod_congr rfl fun i _ ↦ (by
          rw [← pow_mul, show 2 * (n + i) = (2 * n - 1) + (1 + 2 * i) by omega,
            pow_add, pow_add, pow_one, neg_mul, sub_neg_eq_add, mul_add, mul_one,
            show Z * (ca * X * (X : R⟦X⟧) ^ (2 * i)) =
              (ca * cb) * ((X : R⟦X⟧) ^ (2 * n - 1) * X * (X : R⟦X⟧) ^ (2 * i)) by dsimp only [Z]; ring,
            hab, one_mul]; ring :
          Z + (X : R⟦X⟧) ^ (2 * (n + i)) = Z * (1 - -(ca * (X : R⟦X⟧)) * ((X : R⟦X⟧) ^ 2) ^ i)),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_pow, ← pow_mul,
        mul_comm (2 * n - 1) n, ← qPochhammer]
    conv_lhs => arg 1; rw [show 2 * n = n + n by omega]
    rw [Finset.prod_range_add]; simp only [one_mul, ← pow_mul]; rw [hp1, hp2, pow_add]; ring
  let g (k : ℕ) : R⟦X⟧ :=
    PowerSeries.invOfUnit (P k * P (2 * n - k)) 1 * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * Z ^ (2 * n - k)
  have hfin' : ∑ k ∈ Finset.range (2 * n + 1), g k = cb ^ n * ((X : R⟦X⟧) ^ E * β) := by
    rw [hprod] at hfin
    refine (?_ : _ = _).symm.trans (hfin.trans (by dsimp only [β]; ring))
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g, qBinom, P]
    rw [one_pow, mul_one, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one hQ (2 * n)), one_mul]
  have h_triZ : ∀ t : ℕ, ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) :=
    fun t ↦ by cases t <;> simp
  have hg_eval : ∀ {a b r : ℕ}, a + b = 2 * n → ((a : ℤ) - n) ^ 2 = (r : ℤ) ^ 2 →
      g a = cb ^ b * (X : R⟦X⟧) ^ (E + r * r) * PowerSeries.invOfUnit (P a * P b) 1 := by
    intro a b r hab2 hsq
    have he : 2 * (a * (a - 1) / 2) + (2 * n - 1) * b = E + r * r := by
      rw [two_mul_triPred]
      have hZ : (((a * (a - 1) + (2 * n - 1) * b : ℕ) : ℤ)) = ((E + r * r : ℕ) : ℤ) := by
        dsimp only [E]; push_cast [h_triZ]
        rw [Nat.cast_sub (show 1 ≤ 2 * n by omega)]; push_cast
        have hb : (b : ℤ) = 2 * n - a := by omega
        rw [hb]; linear_combination hsq
      exact_mod_cast hZ
    dsimp only [g, Z]
    rw [show 2 * n - a = b by omega, mul_pow, ← pow_mul, ← pow_mul]
    calc _ = cb ^ b * ((X : R⟦X⟧) ^ (2 * (a * (a - 1) / 2)) * (X : R⟦X⟧) ^ ((2 * n - 1) * b)) *
          PowerSeries.invOfUnit (P a * P b) 1 := by ring
      _ = _ := by rw [← pow_add, he]
  have hsum_eq : cb ^ n * ((X : R⟦X⟧) ^ E * S) = ∑ k ∈ Finset.range (2 * n + 1), g k := by
    have hsplit_g : ∑ k ∈ Finset.range (2 * n + 1), g k =
        g n + ∑ j ∈ Finset.range n, (g (n + (j + 1)) + g (n - (j + 1))) := by
      rw [show 2 * n + 1 = n + (n + 1) by omega, Finset.sum_range_add,
        ← Finset.sum_range_reflect g n, Finset.sum_range_succ', Finset.sum_add_distrib]
      simp only [Nat.add_zero, Nat.sub_sub, add_comm 1]; ring
    dsimp only [S]
    rw [hsplit_g, Finset.sum_range_succ', ← mul_assoc, mul_add, add_comm, Finset.mul_sum]
    simp only [↓reduceIte, one_mul, Nat.sub_zero, add_zero, Nat.succ_ne_zero]
    congr 1
    · simpa using (hg_eval (a := n) (b := n) (r := 0) (by omega) (by ring)).symm
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      set r := j + 1; have hr : r ≤ n := Finset.mem_range.mp hj
      have h1 := hg_eval (a := n + r) (b := n - r) (r := r) (by omega) (by push_cast; ring)
      have h2 := hg_eval (a := n - r) (b := n + r) (r := r) (by omega)
        (by rw [Nat.cast_sub hr]; ring)
      have hcb_pos : cb ^ n * ca ^ r = cb ^ (n - r) := by
        conv_lhs => rw [show n = (n - r) + r by omega, pow_add]
        rw [mul_assoc, mul_comm (cb ^ r), ← mul_pow, hab, one_pow, mul_one]
      rw [h1, h2, mul_comm (P (n + r)), pow_add (X : R⟦X⟧) E]
      calc _ = (cb ^ n * ca ^ r + cb ^ n * cb ^ r) * ((X : R⟦X⟧) ^ E * (X : R⟦X⟧) ^ (r * r)) *
            PowerSeries.invOfUnit (P (n - r) * P (n + r)) 1 := by ring
        _ = _ := by rw [hcb_pos, ← pow_add]; ring
  have hX_eq : (X : R⟦X⟧) ^ E * β = (X : R⟦X⟧) ^ E * S := by
    have hcacb : ca ^ n * cb ^ n = 1 := by rw [← mul_pow, hab, one_pow]
    calc (X : R⟦X⟧) ^ E * β = (ca ^ n * cb ^ n) * ((X : R⟦X⟧) ^ E * β) := by rw [hcacb, one_mul]
      _ = ca ^ n * (cb ^ n * ((X : R⟦X⟧) ^ E * S)) := by rw [mul_assoc, ← hfin', ← hsum_eq]
      _ = (X : R⟦X⟧) ^ E * S := by rw [← mul_assoc, hcacb, one_mul]
  ext d
  simpa [PowerSeries.coeff_X_pow_mul'] using congrArg (PowerSeries.coeff (d + E)) hX_eq

/-- Parametric Jacobi Triple Product evaluation:
`f(a x³, a⁻¹ x³) = 1 + ∑_{r ≥ 1} (a^r + a^{-r}) x^{3r²}` for any unit `a : Rˣ`. -/
private theorem fTheta_param_cube (a : Rˣ) :
    fTheta (PowerSeries.C (a : R) * (X : R⟦X⟧) ^ 3)
      (PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ 3) =
      psSum fun r ↦
        if r = 0 then (1 : R⟦X⟧) else
          PowerSeries.C ((a : R) ^ r + ((a⁻¹ : Rˣ) : R) ^ r) * (X : R⟦X⟧) ^ (3 * (r * r)) := by
  let ev : LaurentPolynomial R →+* R := LaurentPolynomial.eval₂ (RingHom.id R) a
  have hevT : ∀ m : ℤ, ev (LaurentPolynomial.T m) = (a ^ m : Rˣ) := fun m ↦ by simp [ev]
  have h1 := congrArg (fun f ↦ (PowerSeries.map ev f).expand 3 (by decide))
    (jacobi_triple_product_symm R)
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  simp only [map_mul, map_neg, map_pow, map_eulerProdPow, map_qPochhammerInf, PowerSeries.map_C,
    PowerSeries.map_X, hevT, zpow_one, zpow_neg_one] at h1
  rw [show eulerProdPow R 2 = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) from rfl,
    expand_qPochhammerInf (by decide) hX2, expand_qPochhammerInf (by decide) hX2,
    expand_qPochhammerInf (by decide) hX2] at h1
  simp only [map_mul, map_neg, map_pow, PowerSeries.expand_C, PowerSeries.expand_X] at h1
  have hmul : PowerSeries.C (a : R) * (X : R⟦X⟧) ^ 3 *
      (PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ 3) = (X : R⟦X⟧) ^ 6 := by
    calc _ = (PowerSeries.C (a : R) * PowerSeries.C ((a⁻¹ : Rˣ) : R)) * (X : R⟦X⟧) ^ 6 := by ring
      _ = _ := by rw [← map_mul, Units.mul_inv, map_one, one_mul]
  rw [show fTheta (PowerSeries.C (a : R) * (X : R⟦X⟧) ^ 3)
      (PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ 3) =
      (PowerSeries.map ev (jtpSymmSeries R)).expand 3 (by decide) by
    rw [← h1]; unfold fTheta; rw [hmul, show ((X : R⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring]; ring]
  ext d
  rw [coeff_psSum_sq_terms _ (by decide)]
  by_cases hdiv : 3 ∣ d
  · obtain ⟨m, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, jtpSymmSeries, PowerSeries.coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp only [hm0, show 3 * m ≠ 0 by omega, ↓reduceIte]
      by_cases hsq : ∃ k : ℕ, k * k = m
      · have hsq3 : ∃ r : ℕ, 3 * (r * r) = 3 * m := by obtain ⟨k, rfl⟩ := hsq; exact ⟨k, rfl⟩
        rw [dite_eq_left hsq, dite_eq_left hsq3,
          show hsq.choose = hsq3.choose by nlinarith [hsq.choose_spec, hsq3.choose_spec],
          map_add, hevT, hevT, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow,
          Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      · rw [dite_eq_right hsq, dite_eq_right (fun ⟨r, hr⟩ ↦ hsq ⟨r, by omega⟩), map_zero]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hdiv,
      ite_eq_right (fun h0 ↦ hdiv ⟨0, by omega⟩),
      dite_eq_right (fun ⟨r, hr⟩ ↦ hdiv ⟨r * r, hr.symm⟩)]

/-- Cleared-denominator form of `LN_p033_qs_01`:
`f(-x²) * ∑_{n ≥ 0} x^{2n²} (-a x; x²)_n (-a⁻¹ x; x²)_n / (x²; x²)_{2n} = f(a x³, a⁻¹ x³)`. -/
theorem eulerProdPow2_mul_p33Series1 (a : Rˣ) :
    eulerProdPow R 2 * p33Series1 R a =
      fTheta (PowerSeries.C (a : R) * (X : R⟦X⟧) ^ 3)
        (PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ 3) := by
  have hlim := bailey_pair_limit (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0)
    (masterBaileyPairP33 R a)
  rw [one_mul, show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) = eulerProdPow R 2 from rfl] at hlim
  refine (congrArg (eulerProdPow R 2 * ·) ?_).trans (hlim.trans ?_)
  · exact psSum_congr fun k ↦ by
      rw [one_pow, one_mul, ← pow_mul, show 2 * (k * k) = 2 * k * k by ring]; ring
  · rw [fTheta_param_cube R a]
    refine psSum_congr fun r ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0; simp
    · simp only [hr0, ↓reduceIte, one_pow, one_mul, ← pow_mul, map_add]
      rw [mul_left_comm, ← pow_add, show 2 * (r * r) + r * r = 3 * (r * r) by ring]

/-- Catalog ID: LN_p033_qs_01 -/
theorem p33_qs_01 (a : Rˣ) :
    p33Series1 R a =
      fTheta (PowerSeries.C (a : R) * (X : R⟦X⟧) ^ 3)
        (PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ 3) *
      PowerSeries.invOfUnit (eulerProdPow R 2) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow2_mul_p33Series1 R a)

end MasterP33

/-! ### Section 3: Second Entry (`LN_p033_qs_02`) via `a = i` Specialization -/

section Entry2P33

variable (R : Type*) [CommRing R]

/-- The LHS Eulerian series of Book p. 33, Entry 2 (`LN_p033_qs_02`):
`∑_{n ≥ 0} x^{n²} (-x; x²)_n / (x; x)_{2n}`. -/
noncomputable def p33Series2 : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (n * n) * qPochhammer (-X : R⟦X⟧) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * n)) 1

private theorem map_p33Series2 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (p33Series2 R) = p33Series2 S := by
  simp only [p33Series2, map_psSum]
  refine psSum_congr fun n ↦ by
    simp [map_qPochhammer, map_invOfUnit_of_eq_one φ
      (constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (2 * n))]

/-- Product identity: `f(-x) * f(x², x⁴) = f(-x, -x³) * φ(-x⁶)`. -/
private theorem eulerProd_mul_fTheta_two_four :
    eulerProd R * fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 4) =
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 3)) *
        (negSubst R (ramanujanPhi R)).expand 6 (by decide) := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hf13 : fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 3)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 4 := by
    have hs := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧)) hX2
    rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring, show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring] at hs
    unfold fTheta
    rw [show (-X : R⟦X⟧) * (-((X : R⟦X⟧) ^ 3)) = X ^ 4 by ring, neg_neg, neg_neg, hs]; rfl
  have hneg2 : qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) =
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6) := by
    have hm := qPochhammerInf_trisection (a := -((X : R⟦X⟧) ^ 2)) hX2
    rwa [show ((X : R⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring,
      show -((X : R⟦X⟧) ^ 2) * X ^ 2 = -((X : R⟦X⟧) ^ 4) by ring,
      show -((X : R⟦X⟧) ^ 2) * ((X : R⟦X⟧) ^ 2) ^ 2 = -((X : R⟦X⟧) ^ 6) by ring] at hm
  have hphi6 : (negSubst R (ramanujanPhi R)).expand 6 (by decide) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6) = eulerProdPow R 6 := by
    have hphi := congrArg (PowerSeries.expand 6 (by decide)) (negSubst_ramanujanPhi_eq_prod R)
    rw [map_mul, show eulerProd R = qPochhammerInf (X : R⟦X⟧) X from rfl,
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      expand_qPochhammerInf (by decide) hX2] at hphi
    simp only [map_pow, PowerSeries.expand_X] at hphi
    rw [show ((X : R⟦X⟧) ^ 6) ^ 2 = X ^ (2 * 6) by ring] at hphi
    rw [hphi, mul_assoc, euler_odd_distinct_expand (R := R) (k := 6) (by decide), mul_one]; rfl
  apply (isUnit_qPochhammerInf (a := -((X : R⟦X⟧) ^ 2)) (q := X ^ 2) (by simp)).mul_right_cancel
  rw [hf13, eulerProd_split_even_odd R, eulerProdPow_split_even_odd (R := R) (k := 2) (by decide),
    show fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 4) =
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6) * eulerProdPow R 6 by
        unfold fTheta; rw [show (X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 4 = X ^ 6 by ring]; rfl]
  calc _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 4 *
        (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2)) *
        (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6) *
          eulerProdPow R 6) := by ring
    _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 4 *
        (negSubst R (ramanujanPhi R)).expand 6 (by decide) *
        (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6) *
          qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6)) := by
        rw [euler_odd_distinct_expand (R := R) (k := 2) (by decide), mul_one, ← hphi6]; ring
    _ = _ := by rw [← hneg2]

/-- Core identity over `ℤ`: `f(-x) * p33Series2 ℤ = φ(-x⁶)`, proved by specializing
`LN_p033_qs_01` at `a = i ∈ ℤ[i]` (`GaussianInt`). -/
private theorem eulerProd_mul_p33Series2_int :
    eulerProd ℤ * p33Series2 ℤ = (negSubst ℤ (ramanujanPhi ℤ)).expand 6 (by decide) := by
  let giUnit : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> decide, by ext <;> decide⟩
  have h1 := eulerProdPow2_mul_p33Series1 GaussianInt giUnit
  let ι : ℤ →+* GaussianInt := Int.castRingHom GaussianInt
  have hι_inj : Function.Injective ι := fun _ _ h ↦ by simpa [ι] using congrArg Zsqrtd.re h
  have hgi_inv : ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt) = -(giUnit : GaussianInt) := by
    ext <;> decide
  have hgi_sq : (giUnit : GaussianInt) ^ 2 = -1 := by ext <;> decide
  have hLHS : eulerProdPow GaussianInt 2 * p33Series1 GaussianInt giUnit =
      (PowerSeries.map ι (eulerProd ℤ * p33Series2 ℤ)).expand 2 (by decide) := by
    rw [map_mul, map_eulerProd, map_p33Series2, map_mul, ← eulerProdPow_eq_expand GaussianInt (by decide)]
    congr 1
    rw [p33Series2, expand_psSum (by decide) fun n d hd ↦ by
      rw [mul_assoc, mul_comm ((X : GaussianInt⟦X⟧) ^ (n * n))]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith), p33Series1]
    refine psSum_congr fun n ↦ ?_
    have hcc := constantCoeff_qPochhammer_eq_one (a := (X : GaussianInt⟦X⟧)) (q := X)
      PowerSeries.constantCoeff_X (2 * n)
    rw [map_mul, map_mul, map_pow, PowerSeries.expand_X, expand_qPochhammer (by decide),
      expand_invOfUnit_of_eq_one (by decide) hcc, expand_qPochhammer (by decide)]
    simp only [map_neg, map_pow, PowerSeries.expand_X, ← pow_mul,
      show 2 * (n * n) = 2 * n * n by ring, show ((X : GaussianInt⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring]
    have hpoch := qPochhammer_neg_mul
      (-(PowerSeries.C (giUnit : GaussianInt) * (X : GaussianInt⟦X⟧))) (X ^ 2) n
    rw [neg_neg, neg_sq, mul_pow, ← map_pow, hgi_sq, map_neg, map_one, neg_one_mul,
      show ((X : GaussianInt⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at hpoch
    rw [hgi_inv, map_neg, neg_mul, neg_neg, mul_assoc ((X : GaussianInt⟦X⟧) ^ (2 * n * n)), hpoch]
  have hRHS : fTheta (PowerSeries.C (giUnit : GaussianInt) * (X : GaussianInt⟦X⟧) ^ 3)
        (PowerSeries.C ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt) * (X : GaussianInt⟦X⟧) ^ 3) =
      (PowerSeries.map ι ((negSubst ℤ (ramanujanPhi ℤ)).expand 6 (by decide))).expand 2 (by decide) := by
    rw [fTheta_param_cube GaussianInt giUnit]
    have hpow_gi : ∀ r : ℕ,
        (giUnit : GaussianInt) ^ r + ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt) ^ r =
          if Even r then (2 * (-1 : ℤ) ^ (r / 2) : ℤ) else 0 := by
      intro r; rw [hgi_inv]
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [ite_eq_left ⟨t, rfl⟩, show (t + t) / 2 = t by omega, show t + t = 2 * t by omega,
          pow_mul, pow_mul, neg_sq, hgi_sq]; push_cast; ring
      · rw [ite_eq_right (by intro ⟨s, hs⟩; omega), pow_succ, pow_succ, pow_mul, pow_mul, neg_sq,
          hgi_sq]; ring
    refine PowerSeries.ext fun d ↦ ?_
    rw [coeff_psSum_sq_terms _ (by decide)]
    by_cases h12 : 12 ∣ d
    · obtain ⟨m, rfl⟩ := h12
      rw [show 12 * m = 2 * (6 * m) by ring, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map,
        PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_ramanujanPhi]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp only [hm0, show 2 * (6 * m) ≠ 0 by omega, ↓reduceIte]
        by_cases hsq : IsSquare m
        · obtain ⟨k, rfl⟩ := hsq
          have hsq3 : ∃ r : ℕ, 3 * (r * r) = 2 * (6 * (k * k)) := ⟨2 * k, by ring⟩
          rw [dite_eq_left hsq3, ite_eq_left ⟨k, rfl⟩,
            show hsq3.choose = 2 * k by nlinarith [hsq3.choose_spec],
            hpow_gi, ite_eq_left ⟨k, by omega⟩, show 2 * k / 2 = k by omega]
          have hsign : (-1 : ℤ) ^ (k * k) = (-1 : ℤ) ^ k := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · rw [show (t + t) * (t + t) = 2 * (2 * t * t) by ring, show t + t = 2 * t by omega]
              simp only [pow_mul, neg_one_sq, one_pow]
            · rw [show (2 * t + 1) * (2 * t + 1) = 2 * (2 * t * t + 2 * t) + 1 by ring,
                pow_succ, pow_succ]
              simp only [pow_mul, neg_one_sq, one_pow]
          rw [hsign]; simp [ι]; ring
        · have hnsq3 : ¬ ∃ r : ℕ, 3 * (r * r) = 2 * (6 * m) := by
            rintro ⟨r, hr⟩
            rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact hsq ⟨k, by nlinarith⟩
            · have : 3 * ((2 * k + 1) * (2 * k + 1)) = 2 * (6 * k * k + 6 * k + 1) + 1 := by ring
              omega
          rw [dite_eq_right hnsq3, ite_eq_right hsq, mul_zero, map_zero]
    · have hRHS0 : ((PowerSeries.map ι
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 6 (by decide))).expand 2 (by decide)).coeff d = 0 := by
        by_cases h2 : 2 ∣ d
        · obtain ⟨s, rfl⟩ := h2
          rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_map,
            PowerSeries.coeff_expand_of_not_dvd 6 (by decide) _ (fun ⟨t, ht⟩ ↦ h12 ⟨t, by omega⟩),
            map_zero]
        · exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2
      rw [hRHS0, ite_eq_right (fun h0 ↦ h12 ⟨0, by omega⟩)]
      split_ifs with h
      · rw [hpow_gi, ite_eq_right (fun ⟨k, hk⟩ ↦ h12 ⟨k * k, by nlinarith [h.choose_spec]⟩)]; rfl
      · rfl
  rw [hLHS, hRHS] at h1
  have h2 := expand_injective (by decide : 2 ≠ 0) h1
  refine PowerSeries.ext fun d ↦ hι_inj ?_
  have hd := congrArg (PowerSeries.coeff d) h2
  rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at hd

/-- Cleared-denominator form of `LN_p033_qs_02`:
`f(-x, -x³) * ∑_{n ≥ 0} x^{n²} (-x; x²)_n / (x; x)_{2n} = f(x², x⁴)`. -/
theorem fTheta_neg_one_three_mul_p33Series2 :
    fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 3)) * p33Series2 R =
      fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 4) := by
  have hlift : eulerProd R * p33Series2 R = (negSubst R (ramanujanPhi R)).expand 6 (by decide) := by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) eulerProd_mul_p33Series2_int
    rw [map_mul, map_eulerProd, map_p33Series2] at h
    rw [h]; ext d
    by_cases h6 : 6 ∣ d
    · obtain ⟨m, rfl⟩ := h6
      rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
        coeff_negSubst, coeff_negSubst, map_mul, map_pow, map_neg, map_one,
        ← PowerSeries.coeff_map, map_ramanujanPhi]
    · simp [PowerSeries.coeff_expand_of_not_dvd 6 (by decide) _ h6]
  apply (isUnit_eulerProd R).mul_left_cancel
  rw [eulerProd_mul_fTheta_two_four R, ← hlift]; ring

/-- Catalog ID: LN_p033_qs_02 -/
theorem p33_qs_02 :
    p33Series2 R =
      fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 4) *
        PowerSeries.invOfUnit (fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 3))) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_fTheta_eq_one (by simp) (by simp))
    (fTheta_neg_one_three_mul_p33Series2 R)

end Entry2P33

/-! ### Section 4: Third Entry (`LN_p033_qs_03`) via `a = -1` Specialization -/

section Entry3P33

variable (R : Type*) [CommRing R]

/-- The LHS Eulerian series of Book p. 33, Entry 3 (`LN_p033_qs_03`):
`∑_{n ≥ 0} x^{2n²} (x; x²)_n² / (x²; x²)_{2n}`. -/
noncomputable def p33Series3 : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (2 * n * n) * qPochhammer (X : R⟦X⟧) (X ^ 2) n ^ 2 *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1

/-- Product identity: `f(-x³) * (x³; x⁶)_∞ = (x; x²)_∞ * f(x, x²)`, equivalently
`f(-x³, -x³) = (x; x²)_∞ * f(x, x²)`. -/
private theorem fTheta_neg_cube_eq_odd_mul_fTheta_one_two :
    fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 3)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) := by
  have hneg : qPochhammerInf (-X : R⟦X⟧) X =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 3) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 3) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 3) := by
    have hm := qPochhammerInf_trisection (a := (-X : R⟦X⟧)) PowerSeries.constantCoeff_X
    rwa [show (-X : R⟦X⟧) * X = -((X : R⟦X⟧) ^ 2) by ring,
      show (-X : R⟦X⟧) * (X : R⟦X⟧) ^ 2 = -((X : R⟦X⟧) ^ 3) by ring] at hm
  apply (isUnit_qPochhammerInf (a := (-X : R⟦X⟧)) (q := X) (by simp)).mul_right_cancel
  unfold fTheta
  rw [show (-((X : R⟦X⟧) ^ 3)) * (-((X : R⟦X⟧) ^ 3)) = X ^ 6 by ring,
    show (X : R⟦X⟧) * (X : R⟦X⟧) ^ 2 = X ^ 3 by ring, neg_neg]
  calc _ = qPochhammerInf (-X : R⟦X⟧) (X ^ 3) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 3) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * eulerProdPow R 6) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 3)) := by
        rw [hneg]; unfold eulerProdPow; ring
    _ = qPochhammerInf (-X : R⟦X⟧) (X ^ 3) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 3) *
        eulerProdPow R 3 * (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) := by
        rw [euler_odd_distinct_expand (R := R) (k := 3) (by decide),
          ← eulerProdPow_split_even_odd (R := R) (k := 3) (by decide), euler_odd_distinct R]
    _ = _ := by unfold eulerProdPow; ring

/-- Cleared-denominator form of `LN_p033_qs_03`:
`ψ(x) * ∑_{n ≥ 0} x^{2n²} (x; x²)_n² / (x²; x²)_{2n} = f(x, x²)`. -/
theorem ramanujanPsi_mul_p33Series3 :
    ramanujanPsi R * p33Series3 R = fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) := by
  have h1 := eulerProdPow2_mul_p33Series1 R (-1 : Rˣ)
  rw [show p33Series1 R (-1 : Rˣ) = p33Series3 R from psSum_congr fun n ↦ by simp; ring] at h1
  simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, map_neg, map_one, neg_one_mul] at h1
  apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2)
    PowerSeries.constantCoeff_X).mul_left_cancel
  rw [← mul_assoc, ramanujanPsi_mul_qPochhammerInf, h1, fTheta_neg_cube_eq_odd_mul_fTheta_one_two]

/-- Catalog ID: LN_p033_qs_03 -/
theorem p33_qs_03 :
    p33Series3 R =
      fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) * PowerSeries.invOfUnit (ramanujanPsi R) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_ramanujanPsi R) (ramanujanPsi_mul_p33Series3 R)

end Entry3P33

/-! ### Section 5: Fourth Entry (`LN_p033_qs_04`) via 1-Parameter Bailey Chain -/

section Entry4P33

variable (R : Type*) [CommRing R]

/-- The LHS Eulerian series of Book p. 33, Entry 6 (`LN_p033_qs_04`):
`∑_{n ≥ 0} x^{n²} (-x; x²)_n / (x⁴; x⁴)_n`. -/
noncomputable def p33Series4 : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (n * n) * qPochhammer (-X : R⟦X⟧) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- Slater's Bailey pair `C(1)` at base `X²`:
`α_0 = 1`, `α_r = 2 (-1)^r X^{2r²}` for `r ≥ 1`, and `β_n = 1 / (X⁴; X⁴)_n`.
Derived directly from `unitBaileyPair` expanded to `X²` via `bailey_lemma_one_param`
with `ρ = -1, c = -X²`. -/
private theorem slaterPairC1_sq :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ if r = 0 then (1 : R⟦X⟧) else 2 * (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1) := by
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hunit2 : IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ (unitBaileyAlpha R r).expand 2 (by decide)) (unitBaileyBeta R) := by
    intro n
    have h := congrArg (PowerSeries.expand 2 (by decide)) (unitBaileyPair R n)
    rw [show (unitBaileyBeta R n).expand 2 (by decide) = unitBaileyBeta R n by
      cases n <;> simp [unitBaileyBeta], map_sum] at h
    rw [h]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcc : (qPochhammer (X : R⟦X⟧) X (n - r) *
        qPochhammer (1 * (X : R⟦X⟧)) X (n + r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X]
    rw [map_mul, expand_invOfUnit_of_eq_one (by decide) hcc, map_mul,
      expand_qPochhammer (by decide), expand_qPochhammer (by decide)]
    simp [PowerSeries.expand_X]
  have h1 := bailey_lemma_one_param (a := (1 : R⟦X⟧)) (ρ := (-1 : R⟦X⟧))
    (c := -((X : R⟦X⟧) ^ 2)) (q := (X : R⟦X⟧) ^ 2) (by simp) hQ (by ring) hunit2
  intro n; dsimp only; have h1n := h1 n; dsimp only at h1n
  rw [Finset.sum_eq_single 0] at h1n
  · simp only [qPochhammer_zero, pow_zero, zero_mul, Nat.zero_div, mul_one, one_mul,
      Nat.sub_zero, unitBaileyBeta] at h1n
    rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one (by simp) n)
      (constantCoeff_qPochhammer_eq_one hQ n), mul_comm, qPochhammer_neg_mul,
      show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h1n
    rw [h1n, one_mul]; refine Finset.sum_congr rfl fun r _ ↦ congrArg (· * _) ?_
    cases r with
    | zero => simp [unitBaileyAlpha, invOfUnit_one_eq_one]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), neg_neg, qPochhammer_succ', neg_one_mul,
        show (1 : R⟦X⟧) - -1 = 2 by ring, Nat.add_sub_cancel]
      have hden : qPochhammer (-((X : R⟦X⟧) ^ 2)) ((X : R⟦X⟧) ^ 2) (m + 1) =
          qPochhammer (-((X : R⟦X⟧) ^ 2)) ((X : R⟦X⟧) ^ 2) m * (1 + (X : R⟦X⟧) ^ (2 * (m + 1))) := by
        rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add,
          show 2 + 2 * m = 2 * (m + 1) by ring]
      have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one
        (a := -((X : R⟦X⟧) ^ 2)) (q := (X : R⟦X⟧) ^ 2) (by simp) (m + 1))
      have hexp : 2 * (m + 1) + 2 * ((m + 1) * m / 2) + 2 * ((m + 1) * m / 2) =
          2 * (m + 1) * (m + 1) := by
        have h2 := two_mul_triPred (m + 1); simp at h2; nlinarith
      simp only [unitBaileyAlpha, map_mul, map_add, map_neg, map_one, map_pow,
        PowerSeries.expand_X, ← pow_mul]
      calc _ = 2 * (-1 : R⟦X⟧) ^ (m + 1) *
            ((X : R⟦X⟧) ^ (2 * (m + 1)) * (X : R⟦X⟧) ^ (2 * ((m + 1) * m / 2)) *
              (X : R⟦X⟧) ^ (2 * ((m + 1) * m / 2))) *
            (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1) *
              PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1)) 1) := by
            rw [hden]; ring
        _ = _ := by rw [hinv, mul_one, ← pow_add, ← pow_add, hexp]
  · intro k _ hk0; cases k with | zero => exact absurd rfl hk0 | succ m => simp [unitBaileyBeta]
  · simp

/-- Cleared-denominator form of `LN_p033_qs_04`:
`f(-x⁴) * ∑_{n ≥ 0} x^{n²} (-x; x²)_n / (x⁴; x⁴)_n = f(x, x²)`. -/
theorem eulerProdPow4_mul_p33Series4 :
    eulerProdPow R 4 * p33Series4 R = fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) := by
  have hlim := bailey_pair_limit_one_param (a := (1 : R⟦X⟧)) (ρ := (-X : R⟦X⟧))
    (c := (-X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp) (by simp) (by ring) (slaterPairC1_sq R)
  rw [one_mul, show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) = eulerProdPow R 2 from rfl] at hlim
  have hpow : ∀ k, (-(-X : R⟦X⟧)) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) =
      (X : R⟦X⟧) ^ (k * k) := fun k ↦ by
    rw [neg_neg, ← pow_mul, two_mul_triPred, ← pow_add, add_mul_pred_self]
  have hlim' : eulerProdPow R 2 * p33Series4 R =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 3)) := by
    refine (congrArg (eulerProdPow R 2 * ·) ?_).trans (hlim.trans (congrArg _ ?_))
    · exact psSum_congr fun k ↦ by rw [mul_assoc (qPochhammer _ _ k), hpow]; ring
    · have hft := fTheta_param_cube R (-1 : Rˣ)
      simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, map_neg, map_one, neg_one_mul] at hft
      rw [hft]; refine psSum_congr fun r ↦ ?_
      have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one
        (a := (-X : R⟦X⟧)) (q := X ^ 2) (by simp) r)
      rw [mul_assoc (qPochhammer _ _ r), hpow, mul_right_comm (qPochhammer _ _ r), hinv, one_mul]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp only [hr0, ↓reduceIte, map_add, map_pow, map_neg, map_one]
        rw [show (X : R⟦X⟧) ^ (r * r) * (2 * (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r)) =
            ((-1 : R⟦X⟧) ^ r + (-1 : R⟦X⟧) ^ r) *
              ((X : R⟦X⟧) ^ (r * r) * (X : R⟦X⟧) ^ (2 * r * r)) by ring,
          ← pow_add, show r * r + 2 * r * r = 3 * (r * r) by ring]
  have hprod4 : eulerProdPow R 2 * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) = eulerProdPow R 4 := by
    have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧) ^ 2) (q := X ^ 2) (by simp)
    rwa [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h
  have hneg_split : qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) =
      qPochhammerInf (-X : R⟦X⟧) X := by
    have h := (qPochhammerInf_split_even_odd (a := (-X : R⟦X⟧)) PowerSeries.constantCoeff_X).symm
    rwa [show (-X : R⟦X⟧) * X = -((X : R⟦X⟧) ^ 2) by ring] at h
  calc eulerProdPow R 4 * p33Series4 R
      = qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) * (eulerProdPow R 2 * p33Series4 R) := by
          rw [← hprod4]; ring
    _ = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) *
          fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) := by
          rw [hlim', fTheta_neg_cube_eq_odd_mul_fTheta_one_two, ← hneg_split]; ring
    _ = fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) := by rw [euler_odd_distinct R, one_mul]

/-- Catalog ID: LN_p033_qs_04 -/
theorem p33_qs_04 :
    p33Series4 R =
      fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) * PowerSeries.invOfUnit (eulerProdPow R 4) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow4_mul_p33Series4 R)

end Entry4P33

end LostNotebook.Wave3.SlaterP33
