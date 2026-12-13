/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.BilateralTheta

/-!
# Rogers–Fine & Flagship Partial Theta Identities (Wave 3A, Slice 1 — Part 1)

This module formalizes 8 of the 9 Rogers–Fine and partial-theta identities from Ramanujan's
Lost Notebook (`catalog/pages/lost_notebook_partial_theta.json`, pp. 28, 29, 36, 37) over
any commutative ring `R`, without field division or analytic convergence hypotheses.

## Main results
* `LN_p028_pt_sq`: `∑_{n ≥ 0} a^n q^{n²} = 1 + ∑_{n ≥ 0} a^{n+1} q^{(n+1)(n+2)/2} (-q; q)_n / (-a q²; q²)_{n+1}`.
* `LN_p028_pt_tri`: `∑_{n ≥ 0} (-a)^n q^{n(n+1)/2} = ∑_{n ≥ 0} (-1)^n a^{2n} q^{n(n+1)} (q; q²)_n / (-a q; q)_{2n+1}`.
* `LN_p029_pt_01`: `∑_{n ≥ 0} (-a q)^n (-a q; q²)_n / (-a q²; q²)_n = ∑_{n ≥ 0} (-a)^n q^{n(n+1)/2}`.
* `LN_p036_pt_rf1`: `∑_{n ≥ 0} (-a)^n q^{n(n+1)/2} / (-a q; q)_n = ∑_{n ≥ 0} (-a q)^n / (-a q²; q²)_n`.
* `LN_p037_pt_01`: `∑_{n ≥ 0} (a^{3n} q^{n(3n+1)/2} - a^{3n+2} q^{(n+1)(3n+2)/2}) = ∑_{n ≥ 0} (-1)^n a^{2n} q^{n(n+1)/2} / (-a q; q)_n`.
* `LN_p036_pt_rf2`: `∑_{n ≥ 0} (-q)^n / (-q²; q²)_n = ∑_{n ≥ 0} (q^{n(3n+1)/2} - q^{(n+1)(3n+2)/2})`.
* `LN_p037_pt_02a`: `∑_{n ≥ 0} (q^{n(3n+1)/2} - q^{(n+1)(3n+2)/2}) = ∑_{n ≥ 0} q^{n(2n+1)} / (-q; q)_{2n+1}`.
* `LN_p037_pt_02b`: `∑_{n ≥ 0} (q^{n(3n+1)/2} - q^{(n+1)(3n+2)/2}) = 1 - ∑_{n ≥ 0} q^{(n+1)(2n+1)} / (-q; q)_{2n+2}`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook.Wave3.PartialThetaRF

open LostNotebook

/-! ### Section 1: Formal Telescoping, Pairing, and Contraction Uniqueness Helpers -/

section Helpers

variable {R : Type*} [CommRing R]

private lemma psSum_telescope {T : ℕ → R⟦X⟧} (hT : ∀ n d, d < n → (T n).coeff d = 0) :
    psSum (fun n ↦ T n - T (n + 1)) = T 0 := by
  ext d
  rw [coeff_psSum, Finset.sum_range_sub', map_sub, hT (d + 1) d (by omega), sub_zero]

private lemma psSum_telescope_neg {T : ℕ → R⟦X⟧} (hT : ∀ n d, d < n → (T n).coeff d = 0) :
    psSum (fun n ↦ T (n + 1) - T n) = -T 0 := by
  rw [← psSum_telescope hT, ← psSum_neg]
  exact psSum_congr fun _ ↦ by ring

private lemma psSum_pair_even_odd {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum f = psSum (fun m ↦ f (2 * m) + f (2 * m + 1)) := by
  ext d
  rw [coeff_psSum_eq_sum hf (N := 2 * (d + 1)) (by omega), coeff_psSum]
  congr 1
  induction (d + 1) with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma psSum_pair_odd_even {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum f = f 0 + psSum (fun m ↦ f (2 * m + 1) + f (2 * m + 2)) := by
  rw [psSum_succ hf, psSum_pair_even_odd (fun n d hd ↦ hf (n + 1) d (by omega))]

private lemma eq_of_qdiff_eq {q s : R⟦X⟧} (hq : q.constantCoeff = 0)
    (c m F G : R⟦X⟧ → R⟦X⟧)
    (hF : ∀ a, F a = c a + m a * q * F (a * s))
    (hG : ∀ a, G a = c a + m a * q * G (a * s)) :
    ∀ a, F a = G a := by
  have hdiff : ∀ d : ℕ, ∀ a : R⟦X⟧, (F a - G a).coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a
      rw [show F a - G a = m a * (q * (F (a * s) - G (a * s))) by rw [hF a, hG a]; ring]
      refine coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ ?_
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have := HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hq, zero_mul]
      · rw [ih p.2 (by omega) (a * s), mul_zero]
  exact fun a ↦ PowerSeries.ext fun d ↦ sub_eq_zero.mp (by rw [← map_sub, hdiff d a])

private lemma inv_of_eq_mul {u v x : R⟦X⟧} (hu : u.constantCoeff = 1) (hv : v.constantCoeff = 1)
    (h : v = u * x) : PowerSeries.invOfUnit u 1 = x * PowerSeries.invOfUnit v 1 := by
  apply (isUnit_of_constantCoeff_eq_one hu).mul_left_cancel
  rw [mul_invOfUnit_of_eq_one hu, ← mul_assoc, ← h, mul_invOfUnit_of_eq_one hv]

private lemma coeff_mul_pow_mul_zero {a b z : R⟦X⟧} (hz : z.constantCoeff = 0) {n d : ℕ}
    (h : d < n) : (a * z ^ n * b).coeff d = 0 := by
  rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hz h

private lemma tri_succ (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring, Nat.add_mul_div_left _ _ two_pos]

private lemma tri3_succ (n : ℕ) : (n + 1) * (n + 4) / 2 = n * (n + 3) / 2 + (n + 2) := by
  rw [show (n + 1) * (n + 4) = n * (n + 3) + 2 * (n + 2) by ring, Nat.add_mul_div_left _ _ two_pos]

private lemma pent_succ (n : ℕ) :
    (n + 1) * (3 * n + 4) / 2 = n * (3 * n + 1) / 2 + (3 * n + 2) := by
  rw [show (n + 1) * (3 * n + 4) = n * (3 * n + 1) + 2 * (3 * n + 2) by ring,
    Nat.add_mul_div_left _ _ two_pos]

private lemma pent_comp (n : ℕ) :
    (n + 1) * (3 * n + 2) / 2 = n * (3 * n + 1) / 2 + (2 * n + 1) := by
  rw [show (n + 1) * (3 * n + 2) = n * (3 * n + 1) + 2 * (2 * n + 1) by ring,
    Nat.add_mul_div_left _ _ two_pos]

private lemma tri_succ_eq_tri3_add_one (n : ℕ) :
    (n + 1) * (n + 2) / 2 = n * (n + 3) / 2 + 1 := by
  rw [show (n + 1) * (n + 2) = n * (n + 3) + 2 * 1 by ring, Nat.add_mul_div_left _ _ two_pos]

private lemma le_pent (n : ℕ) : n ≤ n * (3 * n + 1) / 2 := by
  cases n with
  | zero => simp
  | succ k =>
    have : 2 * (k + 1) ≤ (k + 1) * (3 * (k + 1) + 1) := by nlinarith
    omega

private lemma le_tri (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  cases n with
  | zero => simp
  | succ k =>
    have : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by nlinarith
    omega

private lemma le_tri3 (n : ℕ) : n ≤ n * (n + 3) / 2 := by
  have : 2 * n ≤ n * (n + 3) := by nlinarith
  omega

private lemma cc_neg_qPochhammer {q : R⟦X⟧} (hq : q.constantCoeff = 0) (a : R⟦X⟧) (n : ℕ) :
    (qPochhammer (-a * q) q n).constantCoeff = 1 :=
  constantCoeff_qPochhammer_eq_one (by simp [hq]) n

private lemma qPochhammer_neg_mul_succ (a q : R⟦X⟧) (n : ℕ) :
    qPochhammer (-a * q) q (n + 1) = qPochhammer (-a * q) q n * (1 + a * q ^ (n + 1)) := by
  rw [qPochhammer_succ, show (-a * q) * q ^ n = -(a * q ^ (n + 1)) by rw [pow_succ']; ring,
    sub_neg_eq_add]

private lemma qPochhammer_neg_mul_succ' (a q : R⟦X⟧) (n : ℕ) :
    qPochhammer (-a * q) q (n + 1) = qPochhammer (-(a * q) * q) q n * (1 + a * q) := by
  rw [qPochhammer_succ', neg_mul, sub_neg_eq_add, mul_comm]

private lemma tri_alt_fe (b : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-b) ^ n * q ^ (n * (n + 1) / 2)) =
      1 - b * q * psSum (fun n ↦ (-(b * q)) ^ n * q ^ (n * (n + 1) / 2)) := by
  rw [psSum_succ (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_tri n))),
    ← psSum_mul_left (b * q) (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_tri n))),
    sub_eq_add_neg, ← psSum_neg]
  simp only [pow_zero, Nat.zero_mul, Nat.zero_div, mul_one]
  congr 1
  refine psSum_congr fun n ↦ ?_
  rw [tri_succ, pow_add q, show -(b * q) = (-b) * q by ring, mul_pow, pow_succ (-b), pow_succ q]
  ring

end Helpers

/-! ### Section 2: Flagship Partial Theta Identities (`LN_p028_pt_sq`, `LN_p028_pt_tri`, `LN_p029_pt_01`) -/

section FlagshipPartialTheta

variable {R : Type*} [CommRing R]

/-- Catalog ID: LN_p028_pt_sq
Lost Notebook p. 28 (Andrews & Berndt, Part II, Entry 6.3.1), flagship square-exponent partial theta
expansion over any commutative ring `R`:
$$\sum_{n=0}^{\infty} a^n q^{n^2}
  = 1 + \sum_{n=0}^{\infty} \frac{a^{n+1} q^{(n+1)(n+2)/2} (-q; q)_n}{(-a q^2; q^2)_{n+1}}.$$ -/
theorem LN_p028_pt_sq (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ a ^ n * q ^ (n * n)) =
      1 + psSum (fun n ↦ a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) *
        qPochhammer (-q) q n *
        PowerSeries.invOfUnit (qPochhammer (-a * q ^ 2) (q ^ 2) (n + 1)) 1) := by
  let L : R⟦X⟧ → R⟦X⟧ := fun b ↦ psSum (fun n ↦ b ^ n * q ^ (n * n))
  let S : R⟦X⟧ → R⟦X⟧ := fun b ↦
    psSum (fun n ↦ b ^ n * q ^ (n * (n + 3) / 2) * qPochhammer (-q) q n *
      PowerSeries.invOfUnit (qPochhammer (-b * q ^ 2) (q ^ 2) (n + 1)) 1)
  let RHS : R⟦X⟧ → R⟦X⟧ := fun b ↦ 1 + b * q * S b
  have hordS : ∀ c : R⟦X⟧, ∀ n d, d < n →
      (c ^ n * q ^ (n * (n + 3) / 2) * qPochhammer (-q) q n *
        PowerSeries.invOfUnit (qPochhammer (-c * q ^ 2) (q ^ 2) (n + 1)) 1).coeff d = 0 :=
    fun c n d hd ↦ by
      rw [mul_assoc (c ^ n * q ^ (n * (n + 3) / 2))]
      exact coeff_mul_pow_mul_zero hq (lt_of_lt_of_le hd (le_tri3 n))
  have hRHS_eq : ∀ b, RHS b =
      1 + psSum (fun n ↦ b ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) *
        qPochhammer (-q) q n *
        PowerSeries.invOfUnit (qPochhammer (-b * q ^ 2) (q ^ 2) (n + 1)) 1) := by
    intro b; dsimp only [RHS, S]
    rw [← psSum_mul_left (b * q) (hordS b)]
    congr 1; refine psSum_congr fun n ↦ ?_
    rw [tri_succ_eq_tri3_add_one, pow_add, pow_one, pow_succ']; ring
  have hL_fe : ∀ b, L b = 1 + b * q * L (b * q ^ 2) := by
    intro b; dsimp only [L]
    rw [psSum_succ (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)),
      ← psSum_mul_left (b * q) (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hq (by nlinarith))]
    simp only [pow_zero, Nat.mul_zero, mul_one]
    congr 1; refine psSum_congr fun n ↦ ?_
    rw [mul_pow, ← pow_mul, show (n + 1) * (n + 1) = 1 + (2 * n + n * n) by ring,
      pow_add, pow_add, pow_one, pow_succ']; ring
  have hS_fe : ∀ b, S b = 1 + b * q ^ 3 * S (b * q ^ 2) := by
    intro b
    have h1bq2 : (1 + b * q ^ 2).constantCoeff = 1 := by simp [hq]
    apply (isUnit_of_constantCoeff_eq_one h1bq2).mul_left_cancel
    suffices hmul : (1 + b * q ^ 2) * S b - (1 + b * q ^ 2) * (b * q ^ 3 * S (b * q ^ 2)) =
        1 + b * q ^ 2 by linear_combination hmul
    let T : ℕ → R⟦X⟧ := fun m ↦
      b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q m *
        PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) m) 1
    have hT_ord : ∀ m d, d < m → (T m).coeff d = 0 := fun m d hd ↦ by
      dsimp only [T]
      rw [mul_assoc (b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2))]
      exact coeff_mul_pow_mul_zero hq (lt_of_lt_of_le (by omega) (le_tri3 (m + 1)))
    have hSb : (1 + b * q ^ 2) * S b =
        1 + psSum (fun m ↦ b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q (m + 1) *
          PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1) := by
      dsimp only [S]
      rw [psSum_succ (hordS b), mul_add, ← psSum_mul_left (1 + b * q ^ 2) (fun m d hd ↦ hordS b (m + 1) d (by omega))]
      congr 1
      · simp only [pow_zero, Nat.zero_mul, Nat.zero_div, zero_add, qPochhammer_zero,
          qPochhammer_one, mul_one, one_mul, neg_mul, sub_neg_eq_add]
        exact mul_invOfUnit_of_eq_one h1bq2
      · refine psSum_congr fun m ↦ ?_
        have hcc : (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp [hq]) (m + 1)
        have hpoch : qPochhammer (-b * q ^ 2) (q ^ 2) (m + 2) =
            (1 + b * q ^ 2) * qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1) := by
          rw [qPochhammer_succ', neg_mul, sub_neg_eq_add]; congr 2; ring
        rw [show m + 1 + 1 = m + 2 by omega, hpoch, ← invOfUnit_mul_invOfUnit h1bq2 hcc,
          show m + 1 + 3 = m + 4 by omega]
        linear_combination (b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q (m + 1) *
          PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1) *
          mul_invOfUnit_of_eq_one h1bq2
    have hSq : (1 + b * q ^ 2) * (b * q ^ 3 * S (b * q ^ 2)) =
        psSum (fun m ↦ (1 + b * q ^ 2) * b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2 + (m + 1)) *
          qPochhammer (-q) q m *
          PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1) := by
      dsimp only [S]
      rw [← mul_assoc, ← psSum_mul_left _ (hordS (b * q ^ 2))]
      refine psSum_congr fun m ↦ ?_
      rw [show -(b * q ^ 2) * q ^ 2 = -b * q ^ 4 by ring, mul_pow, ← pow_mul,
        show (m + 1) * (m + 4) / 2 + (m + 1) = 3 + (2 * m + m * (m + 3) / 2) by
          have := tri3_succ m; omega,
        pow_add q, pow_add q, pow_succ']; ring
    rw [hSb, hSq, add_sub_assoc, ← psSum_sub]
    have hcongr : psSum (fun m ↦
          b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q (m + 1) *
            PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1 -
          (1 + b * q ^ 2) * b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2 + (m + 1)) *
            qPochhammer (-q) q m *
            PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1) =
        psSum (fun m ↦ T m - T (m + 1)) := by
      refine psSum_congr fun m ↦ ?_
      dsimp only [T]
      have hpsucc : qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1) =
          qPochhammer (-b * q ^ 4) (q ^ 2) m * (1 + b * q ^ (2 * m + 4)) := by
        rw [qPochhammer_succ, ← pow_mul, show (-b * q ^ 4) * q ^ (2 * m) = -(b * q ^ (2 * m + 4)) by
          rw [show 2 * m + 4 = 4 + 2 * m by omega, pow_add]; ring, sub_neg_eq_add]
      rw [inv_of_eq_mul (constantCoeff_qPochhammer_eq_one (by simp [hq]) m)
          (constantCoeff_qPochhammer_eq_one (by simp [hq]) (m + 1)) hpsucc,
        qPochhammer_succ (-q) q m, neg_mul, ← pow_succ', sub_neg_eq_add,
        tri3_succ (m + 1), pow_add q, pow_add q, pow_succ b,
        show 2 * m + 4 = (m + 3) + (m + 1) by omega, pow_add q (m + 3),
        show q ^ (m + 3) = q ^ 2 * q ^ (m + 1) by rw [← pow_add]; congr 1; omega]
      ring
    rw [hcongr, psSum_telescope hT_ord]
    simp [T, invOfUnit_one_eq_one]
  rw [← hRHS_eq a]
  exact eq_of_qdiff_eq hq (fun _ ↦ 1) (fun b ↦ b) L RHS hL_fe
    (fun b ↦ by dsimp only [RHS]; rw [hS_fe b]; ring) a

/-- Catalog ID: LN_p028_pt_tri
Lost Notebook p. 28 (Andrews & Berndt, Part II, Ch. 6), flagship triangular-exponent partial theta
expansion over any commutative ring `R`:
$$\sum_{n=0}^{\infty} (-a)^n q^{n(n+1)/2}
  = \sum_{n=0}^{\infty} \frac{(-1)^n a^{2n} q^{n(n+1)} (q; q^2)_n}{(-a q; q)_{2n+1}}.$$ -/
theorem LN_p028_pt_tri (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-a) ^ n * q ^ (n * (n + 1) / 2)) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) *
        qPochhammer q (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * n + 1)) 1) := by
  let L : R⟦X⟧ → R⟦X⟧ := fun b ↦ psSum (fun n ↦ (-b) ^ n * q ^ (n * (n + 1) / 2))
  let RHS : R⟦X⟧ → R⟦X⟧ := fun b ↦
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) *
      qPochhammer q (q ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 1)) 1)
  have hL_fe : ∀ b, L b = 1 + (-b) * q * L (b * q) := fun b ↦ by
    have := tri_alt_fe b hq; dsimp only [L]; linear_combination this
  have hRHS_fe : ∀ b, RHS b = 1 + (-b) * q * RHS (b * q) := by
    intro b
    have hordR : ∀ c : R⟦X⟧, ∀ n d, d < n →
        ((-1 : R⟦X⟧) ^ n * c ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-c * q) q (2 * n + 1)) 1).coeff d = 0 :=
      fun c n d hd ↦ by
        rw [mul_assoc ((-1 : R⟦X⟧) ^ n * c ^ (2 * n) * q ^ (n * (n + 1)))]
        exact coeff_mul_pow_mul_zero hq (by nlinarith)
    let U : ℕ → R⟦X⟧ := fun n ↦
      (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n)) 1
    have hU_ord : ∀ n d, d < n → (U n).coeff d = 0 := fun n d hd ↦ by
      dsimp only [U]
      rw [mul_assoc ((-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)))]
      exact coeff_mul_pow_mul_zero hq (by nlinarith)
    suffices hsum : RHS b + b * q * RHS (b * q) = 1 by linear_combination hsum
    dsimp only [RHS]
    rw [← psSum_mul_left (b * q) (hordR (b * q)), ← psSum_add]
    have hcongr : psSum (fun n ↦
          (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 1)) 1 +
          b * q * ((-1 : R⟦X⟧) ^ n * (b * q) ^ (2 * n) * q ^ (n * (n + 1)) *
            qPochhammer q (q ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-(b * q) * q) q (2 * n + 1)) 1)) =
        psSum (fun n ↦ U n - U (n + 1)) := by
      refine psSum_congr fun n ↦ ?_
      dsimp only [U]
      have hcc2 := cc_neg_qPochhammer hq b (2 * n + 2)
      have hp_21 := qPochhammer_neg_mul_succ b q (2 * n + 1)
      have hp_20 : qPochhammer (-b * q) q (2 * n + 2) =
          qPochhammer (-b * q) q (2 * n) * ((1 + b * q ^ (2 * n + 1)) * (1 + b * q ^ (2 * n + 2))) := by
        rw [hp_21, qPochhammer_neg_mul_succ, mul_assoc]
      have hp_2s := qPochhammer_neg_mul_succ' b q (2 * n + 1)
      rw [show 2 * (n + 1) = 2 * n + 2 by omega,
        inv_of_eq_mul (cc_neg_qPochhammer hq b (2 * n + 1)) hcc2 hp_21,
        inv_of_eq_mul (constantCoeff_qPochhammer_eq_one (by simp [hq]) (2 * n + 1)) hcc2 hp_2s,
        inv_of_eq_mul (cc_neg_qPochhammer hq b (2 * n)) hcc2 hp_20,
        qPochhammer_succ q (q ^ 2) n, ← pow_mul, ← pow_succ',
        show (n + 1) * (n + 1 + 1) = n * (n + 1) + (2 * n + 2) by ring,
        pow_add q (n * (n + 1)) (2 * n + 2), pow_add b (2 * n) 2, pow_succ (-1 : R⟦X⟧), mul_pow,
        show 2 * n + 1 + 1 = 2 * n + 2 from rfl,
        show q ^ (2 * n + 2) = q ^ (2 * n + 1) * q by rw [pow_succ],
        show q ^ (2 * n + 1) = q ^ (2 * n) * q by rw [pow_succ]]
      ring
    rw [hcongr, psSum_telescope hU_ord]
    simp [U, invOfUnit_one_eq_one]
  exact eq_of_qdiff_eq hq (fun _ ↦ 1) (fun b ↦ -b) L RHS hL_fe hRHS_fe a

/-- Catalog ID: LN_p029_pt_01
Lost Notebook p. 29 (Andrews & Berndt, Part II, Ch. 6), top parametric partial theta identity
over any commutative ring `R`:
$$\sum_{n=0}^{\infty} (-a q)^n \frac{(-a q; q^2)_n}{(-a q^2; q^2)_n}
  = \sum_{n=0}^{\infty} (-a)^n q^{n(n+1)/2}.$$ -/
theorem LN_p029_pt_01 (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-a * q) ^ n * qPochhammer (-a * q) (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-a * q ^ 2) (q ^ 2) n) 1) =
      psSum (fun n ↦ (-a) ^ n * q ^ (n * (n + 1) / 2)) := by
  let u : R⟦X⟧ → ℕ → R⟦X⟧ := fun b n ↦
    (-b * q) ^ n * qPochhammer (-b * q) (q ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (-b * q ^ 2) (q ^ 2) n) 1
  let F : R⟦X⟧ → R⟦X⟧ := fun b ↦ psSum (u b)
  let G : R⟦X⟧ → R⟦X⟧ := fun b ↦ psSum (fun n ↦ (-b) ^ n * q ^ (n * (n + 1) / 2))
  have hord : ∀ c n d, d < n → (u c n).coeff d = 0 := fun c n d hd ↦ by
    dsimp only [u]
    rw [show (-c * q) ^ n = (-c) ^ n * q ^ n by rw [← mul_pow], mul_assoc ((-c) ^ n * q ^ n)]
    exact coeff_mul_pow_mul_zero hq hd
  have hF_fe : ∀ b, F b = (1 - b * q) + b ^ 2 * q ^ 2 * q * F (b * q ^ 2) := by
    intro b
    have h1bq : (1 + b * q).constantCoeff = 1 := by simp [hq]
    apply (isUnit_of_constantCoeff_eq_one h1bq).mul_left_cancel
    suffices hsub : (1 + b * q) * F b - 1 - (1 + b * q) * (b ^ 2 * q ^ 2 * q * F (b * q ^ 2)) =
        -(b ^ 2 * q ^ 2) by linear_combination hsub
    let V : ℕ → R⟦X⟧ := fun m ↦ b ^ 2 * q ^ (2 * m + 2) * u b m
    have hV_ord : ∀ m d, d < m → (V m).coeff d = 0 := fun m d hd ↦
      coeff_mul_pow_mul_zero hq (by omega)
    dsimp only [F]
    rw [add_mul, one_mul, ← psSum_mul_left (b * q) (hord b), psSum_succ (hord b),
      show u b 0 = 1 by simp [u, invOfUnit_one_eq_one], add_assoc, add_sub_cancel_left,
      ← mul_assoc, ← psSum_mul_left _ (hord (b * q ^ 2)), ← psSum_add, ← psSum_sub]
    have hcongr : psSum (fun m ↦ u b (m + 1) + b * q * u b m -
          (1 + b * q) * (b ^ 2 * q ^ 2 * q) * u (b * q ^ 2) m) =
        psSum (fun m ↦ V (m + 1) - V m) := by
      refine psSum_congr fun m ↦ ?_
      dsimp only [V, u]
      have hcc1 : (qPochhammer (-b * q ^ 2) (q ^ 2) (m + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp [hq]) (m + 1)
      have hp_r : qPochhammer (-b * q ^ 2) (q ^ 2) (m + 1) =
          qPochhammer (-b * q ^ 2) (q ^ 2) m * (1 + b * q ^ (2 * m + 2)) := by
        rw [qPochhammer_succ, ← pow_mul, show (-b * q ^ 2) * q ^ (2 * m) = -(b * q ^ (2 * m + 2)) by
          rw [show 2 * m + 2 = 2 + 2 * m by omega, pow_add]; ring, sub_neg_eq_add]
      have hp_l : qPochhammer (-b * q ^ 2) (q ^ 2) (m + 1) =
          qPochhammer (-(b * q ^ 2) * q ^ 2) (q ^ 2) m * (1 + b * q ^ 2) := by
        rw [qPochhammer_succ', neg_mul, sub_neg_eq_add, mul_comm]
      have hnum_l : (1 + b * q) * qPochhammer (-(b * q ^ 2) * q) (q ^ 2) m =
          qPochhammer (-b * q) (q ^ 2) (m + 1) := by
        rw [qPochhammer_succ', show (1 : R⟦X⟧) - -b * q = 1 + b * q by ring,
          show -(b * q ^ 2) * q = -b * q * q ^ 2 by ring]
      rw [inv_of_eq_mul (constantCoeff_qPochhammer_eq_one (by simp [hq]) m) hcc1 hp_r,
        inv_of_eq_mul (constantCoeff_qPochhammer_eq_one (by simp [hq]) m) hcc1 hp_l,
        show (-(b * q ^ 2) * q) ^ m = (-b * q) ^ m * q ^ (2 * m) by
          rw [show -(b * q ^ 2) * q = (-b * q) * q ^ 2 by ring, mul_pow, ← pow_mul]]
      have hshift : (1 + b * q) * (b ^ 2 * q ^ 2 * q) *
          ((-b * q) ^ m * q ^ (2 * m) * qPochhammer (-(b * q ^ 2) * q) (q ^ 2) m *
            ((1 + b * q ^ 2) * PowerSeries.invOfUnit (qPochhammer (-b * q ^ 2) (q ^ 2) (m + 1)) 1)) =
          b ^ 2 * q ^ 3 * (-b * q) ^ m * q ^ (2 * m) * qPochhammer (-b * q) (q ^ 2) (m + 1) *
            (1 + b * q ^ 2) * PowerSeries.invOfUnit (qPochhammer (-b * q ^ 2) (q ^ 2) (m + 1)) 1 := by
        rw [← hnum_l]; ring
      rw [hshift, qPochhammer_succ (-b * q) (q ^ 2) m, ← pow_mul,
        show (-b * q) * q ^ (2 * m) = -(b * q ^ (2 * m + 1)) by rw [pow_succ']; ring,
        sub_neg_eq_add, pow_succ (-b * q),
        show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
        show q ^ (2 * m + 4) = q ^ (2 * m) * q ^ 4 by rw [← pow_add],
        show q ^ (2 * m + 2) = q ^ (2 * m) * q ^ 2 by rw [← pow_add],
        show q ^ (2 * m + 1) = q ^ (2 * m) * q by rw [← pow_succ]]
      ring
    rw [hcongr, psSum_telescope_neg hV_ord]
    simp [V, u, invOfUnit_one_eq_one]
  have hG_fe : ∀ b, G b = (1 - b * q) + b ^ 2 * q ^ 2 * q * G (b * q ^ 2) := fun b ↦ by
    have h1 := tri_alt_fe b hq
    have h2 := tri_alt_fe (b * q) hq
    rw [show b * q * q = b * q ^ 2 by ring] at h2
    dsimp only [G]
    linear_combination h1 - b * q * h2
  exact eq_of_qdiff_eq hq (fun b ↦ 1 - b * q) (fun b ↦ b ^ 2 * q ^ 2) F G hF_fe hG_fe a

end FlagshipPartialTheta

/-! ### Section 3: Rogers–Fine Transformation & Pentagonal Partial Theta Chain
(`LN_p036_pt_rf1`, `LN_p037_pt_01`, `LN_p036_pt_rf2`, `LN_p037_pt_02a`, `LN_p037_pt_02b`) -/

section RogersFinePentagonal

variable {R : Type*} [CommRing R]

private lemma tri_poch_pair_add (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) (k : ℕ) :
    (-a) ^ k * q ^ (k * (k + 1) / 2) * PowerSeries.invOfUnit (qPochhammer (-a * q) q k) 1 +
      (-a) ^ (k + 1) * q ^ ((k + 1) * (k + 1 + 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q (k + 1)) 1 =
      (-a) ^ k * q ^ (k * (k + 1) / 2) * PowerSeries.invOfUnit (qPochhammer (-a * q) q (k + 1)) 1 := by
  rw [inv_of_eq_mul (cc_neg_qPochhammer hq a k) (cc_neg_qPochhammer hq a (k + 1))
      (qPochhammer_neg_mul_succ a q k),
    tri_succ k, pow_add q, pow_succ (-a)]
  ring

private lemma rf1_lhs_eq_odd_chain (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-a) ^ n * q ^ (n * (n + 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q n) 1) =
      psSum (fun m ↦ a ^ (2 * m) * q ^ (m * (2 * m + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * m + 1)) 1) := by
  rw [psSum_pair_even_odd (fun n d hd ↦ coeff_mul_pow_mul_zero hq (lt_of_lt_of_le hd (le_tri n)))]
  refine psSum_congr fun m ↦ ?_
  rw [tri_poch_pair_add a hq (2 * m), pow_mul, neg_sq, ← pow_mul,
    show 2 * m * (2 * m + 1) / 2 = m * (2 * m + 1) by
      rw [show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring, Nat.mul_div_cancel_left _ two_pos]]

/-- Catalog ID: LN_p036_pt_rf1
Lost Notebook pp. 36, 38 (Andrews & Berndt, Part II, Ch. 6), parametric Rogers–Fine transformation
over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \frac{(-a)^n q^{n(n+1)/2}}{(-a q; q)_n}
  = \sum_{n=0}^{\infty} \frac{(-a q)^n}{(-a q^2; q^2)_n}.$$ -/
theorem LN_p036_pt_rf1 (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-a) ^ n * q ^ (n * (n + 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q n) 1) =
      psSum (fun n ↦ (-a * q) ^ n *
        PowerSeries.invOfUnit (qPochhammer (-a * q ^ 2) (q ^ 2) n) 1) := by
  have hrf := rogers_fine_identity (0 : R⟦X⟧) (-a) (by simp [hq] : (q ^ 2).constantCoeff = 0)
    (by simp [hq] : (-a * q).constantCoeff = 0)
  have hrf_lhs : rogersFineLHS (0 : R⟦X⟧) (-a) (q ^ 2) (-a * q) =
      psSum (fun n ↦ (-a * q) ^ n *
        PowerSeries.invOfUnit (qPochhammer (-a * q ^ 2) (q ^ 2) n) 1) :=
    psSum_congr fun n ↦ by simp [rogersFineLHSTerm, mul_comm]
  have hrf_rhs : rogersFineRHS (0 : R⟦X⟧) (-a) (q ^ 2) (-a * q) =
      psSum (fun m ↦ a ^ (2 * m) * q ^ (m * (2 * m + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * m + 1)) 1) := by
    refine psSum_congr fun m ↦ ?_
    have hden : qPochhammer (-a * q ^ 2) (q ^ 2) m * qPochhammer (-a * q) (q ^ 2) (m + 1) =
        qPochhammer (-a * q) q (2 * m + 1) := by
      rw [qPochhammer_succ' (-a * q) q (2 * m), qPochhammer_mul_two,
        qPochhammer_succ' (-a * q) (q ^ 2) m, show -a * q * q = -a * q ^ 2 by ring,
        show -a * q * q ^ 2 = -a * q ^ 2 * q by ring]; ring
    simp only [rogersFineRHSTerm, zero_mul, qPochhammer_zero_left, one_mul, qPochhammerHom,
      sub_zero, Finset.prod_const, Finset.card_range, mul_one, hden]
    rw [← pow_mul, show -a * q = (-a) * q by ring, mul_pow,
      show m * (2 * m + 1) = m + 2 * (m * m) by ring, pow_add q,
      show a ^ (2 * m) = (-a) ^ m * (-a) ^ m by rw [← mul_pow, neg_mul_neg, ← sq, ← pow_mul]]
    ring
  rw [rf1_lhs_eq_odd_chain a hq, ← hrf_rhs, ← hrf, hrf_lhs]

/-- Catalog ID: LN_p037_pt_01
Lost Notebook p. 37 (Andrews & Berndt, Part II, Entry 6.3.11), flagship parametric pentagonal
partial theta identity over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \left(a^{3n} q^{n(3n+1)/2} - a^{3n+2} q^{(n+1)(3n+2)/2}\right)
  = \sum_{n=0}^{\infty} \frac{(-1)^n a^{2n} q^{n(n+1)/2}}{(-a q; q)_n}.$$ -/
theorem LN_p037_pt_01 (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ a ^ (3 * n) * q ^ (n * (3 * n + 1) / 2) -
        a ^ (3 * n + 2) * q ^ ((n + 1) * (3 * n + 2) / 2)) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * a ^ (2 * n) * q ^ (n * (n + 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q n) 1) := by
  let L : R⟦X⟧ → R⟦X⟧ := fun b ↦
    psSum (fun n ↦ b ^ (3 * n) * q ^ (n * (3 * n + 1) / 2) -
      b ^ (3 * n + 2) * q ^ ((n + 1) * (3 * n + 2) / 2))
  let RHS : R⟦X⟧ → R⟦X⟧ := fun b ↦
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer (-b * q) q n) 1)
  have hL_ord : ∀ b : R⟦X⟧, ∀ n d, d < n →
      (b ^ (3 * n) * q ^ (n * (3 * n + 1) / 2) -
        b ^ (3 * n + 2) * q ^ ((n + 1) * (3 * n + 2) / 2)).coeff d = 0 := fun b n d hd ↦ by
    rw [map_sub, coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_pent n)),
      coeff_mul_pow_eq_zero_of_lt hq (by have := le_pent n; have := pent_comp n; omega), sub_zero]
  have hL_fe : ∀ b, L b = (1 - b ^ 2 * q) + (b ^ 3 * q) * q * L (b * q) := by
    intro b; dsimp only [L]
    rw [psSum_succ (hL_ord b), ← psSum_mul_left (b ^ 3 * q * q) (hL_ord (b * q))]
    congr 1
    · simp
    · refine psSum_congr fun n ↦ ?_
      have h1 : (n + 1) * (3 * (n + 1) + 1) / 2 = 2 + (3 * n + n * (3 * n + 1) / 2) := by
        rw [show 3 * (n + 1) + 1 = 3 * n + 4 by omega]; have := pent_succ n; omega
      have h2 : (n + 1 + 1) * (3 * (n + 1) + 2) / 2 = 2 + (3 * n + 2 + (n + 1) * (3 * n + 2) / 2) := by
        have hp1 := pent_comp (n + 1); have hp2 := pent_succ n; have hp3 := pent_comp n
        rw [show 3 * (n + 1) + 1 = 3 * n + 4 by omega] at hp1; omega
      rw [h1, h2, mul_pow, mul_pow, show 3 * (n + 1) = 3 * n + 3 by omega,
        show 3 * n + 3 + 2 = 3 * n + 5 by omega,
        pow_add q, pow_add q, pow_add q, pow_add q,
        pow_add b (3 * n) 3, pow_add b (3 * n) 5, pow_add b (3 * n) 2]
      ring
  have hRHS_fe : ∀ b, RHS b = (1 - b ^ 2 * q) + (b ^ 3 * q) * q * RHS (b * q) := by
    intro b
    have hordR : ∀ c : R⟦X⟧, ∀ n d, d < n →
        ((-1 : R⟦X⟧) ^ n * c ^ (2 * n) * q ^ (n * (n + 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-c * q) q n) 1).coeff d = 0 :=
      fun c n d hd ↦ coeff_mul_pow_mul_zero hq (lt_of_lt_of_le hd (le_tri n))
    let V : ℕ → R⟦X⟧ := fun n ↦
      (-1 : R⟦X⟧) ^ n * b ^ (2 * n + 2) * q ^ ((n + 1) * (n + 2) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-b * q) q n) 1
    have hV_ord : ∀ n d, d < n → (V n).coeff d = 0 := fun n d hd ↦
      coeff_mul_pow_mul_zero hq (lt_of_lt_of_le (by omega) (le_tri (n + 1)))
    suffices hsub : RHS b - 1 - b ^ 3 * q * q * RHS (b * q) = -(b ^ 2 * q) by linear_combination hsub
    dsimp only [RHS]
    rw [psSum_succ (hordR b),
      show (-1 : R⟦X⟧) ^ 0 * b ^ (2 * 0) * q ^ (0 * (0 + 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-b * q) q 0) 1 = 1 by simp [invOfUnit_one_eq_one],
      add_sub_cancel_left, ← psSum_mul_left (b ^ 3 * q * q) (hordR (b * q)), ← psSum_sub]
    have hcongr : psSum (fun n ↦
          (-1 : R⟦X⟧) ^ (n + 1) * b ^ (2 * (n + 1)) * q ^ ((n + 1) * (n + 1 + 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (-b * q) q (n + 1)) 1 -
          b ^ 3 * q * q * ((-1 : R⟦X⟧) ^ n * (b * q) ^ (2 * n) * q ^ (n * (n + 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (-(b * q) * q) q n) 1)) =
        psSum (fun n ↦ V (n + 1) - V n) := by
      refine psSum_congr fun n ↦ ?_
      dsimp only [V]
      have hcc1 := cc_neg_qPochhammer hq b (n + 1)
      rw [inv_of_eq_mul (cc_neg_qPochhammer hq b n) hcc1 (qPochhammer_neg_mul_succ b q n),
        inv_of_eq_mul (constantCoeff_qPochhammer_eq_one (by simp [hq]) n) hcc1
          (qPochhammer_neg_mul_succ' b q n),
        tri_succ (n + 1), show (n + 1) * (n + 1 + 1) / 2 = (n + 1) * (n + 2) / 2 from rfl,
        tri_succ n, show 2 * (n + 1) = 2 * n + 2 by omega,
        show 2 * n + 2 + 2 = (2 * n + 2) + 2 from rfl,
        mul_pow, pow_add q (n * (n + 1) / 2 + (n + 1)), pow_add q (n * (n + 1) / 2),
        pow_add b (2 * n + 2) 2, pow_add b (2 * n) 2, pow_succ (-1 : R⟦X⟧),
        show q ^ (n + 2) = q ^ (n + 1) * q by rw [pow_succ],
        show q ^ (2 * n) = q ^ n * q ^ n by rw [← pow_add, two_mul],
        show q ^ (n + 1) = q ^ n * q by rw [pow_succ]]
      ring
    rw [hcongr, psSum_telescope_neg hV_ord]
    simp [V, invOfUnit_one_eq_one]
  exact eq_of_qdiff_eq hq (fun b ↦ 1 - b ^ 2 * q) (fun b ↦ b ^ 3 * q) L RHS hL_fe hRHS_fe a

/-- Catalog ID: LN_p036_pt_rf2
Lost Notebook p. 36, false pentagonal specialization (`a = 1` of `LN_p036_pt_rf1` + `LN_p037_pt_01`)
over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \frac{(-q)^n}{(-q^2; q^2)_n}
  = \sum_{n=0}^{\infty} \left(q^{n(3n+1)/2} - q^{(n+1)(3n+2)/2}\right).$$ -/
theorem LN_p036_pt_rf2 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-q) ^ n * PowerSeries.invOfUnit (qPochhammer (-(q ^ 2)) (q ^ 2) n) 1) =
      psSum (fun n ↦ q ^ (n * (3 * n + 1) / 2) - q ^ ((n + 1) * (3 * n + 2) / 2)) := by
  have h1 := LN_p036_pt_rf1 (1 : R⟦X⟧) hq
  have h2 := LN_p037_pt_01 (1 : R⟦X⟧) hq
  simp only [one_pow, one_mul, mul_one, neg_one_mul] at h1 h2
  rw [← h1, ← h2]

/-- Catalog ID: LN_p037_pt_02a
Lost Notebook p. 37, false pentagonal series odd-index Eulerian chain I over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \left(q^{n(3n+1)/2} - q^{(n+1)(3n+2)/2}\right)
  = \sum_{n=0}^{\infty} \frac{q^{n(2n+1)}}{(-q; q)_{2n+1}}.$$ -/
theorem LN_p037_pt_02a {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ q ^ (n * (3 * n + 1) / 2) - q ^ ((n + 1) * (3 * n + 2) / 2)) =
      psSum (fun n ↦ q ^ (n * (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n + 1)) 1) := by
  have h1 := LN_p037_pt_01 (1 : R⟦X⟧) hq
  have h2 := rf1_lhs_eq_odd_chain (1 : R⟦X⟧) hq
  simp only [one_pow, one_mul, mul_one, neg_one_mul] at h1 h2
  rw [h1, h2]

/-- Catalog ID: LN_p037_pt_02b
Lost Notebook p. 37, false pentagonal series even-index Eulerian chain II over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \left(q^{n(3n+1)/2} - q^{(n+1)(3n+2)/2}\right)
  = 1 - \sum_{n=0}^{\infty} \frac{q^{(n+1)(2n+1)}}{(-q; q)_{2n+2}}.$$ -/
theorem LN_p037_pt_02b {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ q ^ (n * (3 * n + 1) / 2) - q ^ ((n + 1) * (3 * n + 2) / 2)) =
      1 - psSum (fun n ↦ q ^ ((n + 1) * (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n + 2)) 1) := by
  have h1 := LN_p037_pt_01 (1 : R⟦X⟧) hq
  simp only [one_pow, one_mul, mul_one, neg_one_mul] at h1
  rw [h1, psSum_pair_odd_even (fun n d hd ↦ coeff_mul_pow_mul_zero hq (lt_of_lt_of_le hd (le_tri n)))]
  simp only [pow_zero, Nat.zero_mul, Nat.zero_div, qPochhammer_zero, invOfUnit_one_eq_one, mul_one]
  rw [sub_eq_add_neg, ← psSum_neg]
  congr 1
  refine psSum_congr fun m ↦ ?_
  have hp := tri_poch_pair_add (1 : R⟦X⟧) hq (2 * m + 1)
  simp only [neg_one_mul] at hp
  rw [hp, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul,
    show (2 * m + 1) * (2 * m + 1 + 1) / 2 = (m + 1) * (2 * m + 1) by
      rw [show (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((m + 1) * (2 * m + 1)) by ring,
        Nat.mul_div_cancel_left _ two_pos]]
  ring

end RogersFinePentagonal

end LostNotebook.Wave3.PartialThetaRF
