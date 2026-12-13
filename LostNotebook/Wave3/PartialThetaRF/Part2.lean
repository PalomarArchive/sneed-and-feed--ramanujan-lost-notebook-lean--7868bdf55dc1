/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.HeckeBaileyPairs

/-!
# Bailey Base-Change (`q → q²`) & False Pentagonal Theta Series (Wave 3A, Slice 1 — Part 2)

This module proves the `q → q²` Bailey base-change engine, derives Slater's Bailey pair `B(1)`
relative to `(q², q²)`, and applies the 2-parameter Bailey Lemma (`bailey_lemma_two_param`)
to prove Ramanujan's iconic false pentagonal theta series `LN_p029_pt_02` over any commutative
ring `R`.

## Main results
* `LN_p029_pt_02`:
  `∑_{n ≥ 0} q^n (q; q²)_n / (-q; q)_{2n} = ∑_{n ≥ 0} (-1)^n (q^{n(3n+1)/2} + q^{(n+1)(3n+2)/2})`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook.Wave3.PartialThetaRF

open LostNotebook

section FalsePentagonalBailey

variable {R : Type*} [CommRing R]

private lemma inv_of_eq_mul {u v x : R⟦X⟧} (hu : u.constantCoeff = 1) (hv : v.constantCoeff = 1)
    (h : v = u * x) : PowerSeries.invOfUnit u 1 = x * PowerSeries.invOfUnit v 1 := by
  apply (isUnit_of_constantCoeff_eq_one hu).mul_left_cancel
  rw [mul_invOfUnit_of_eq_one hu, ← mul_assoc, ← h, mul_invOfUnit_of_eq_one hv]

private lemma coeff_invOfUnit_eq_of_forall_coeff_eq {d : ℕ} {u v : R⟦X⟧}
    (hu : u.constantCoeff = 1) (hv : v.constantCoeff = 1)
    (huv : ∀ j ≤ d, u.coeff j = v.coeff j) :
    ∀ j ≤ d, (PowerSeries.invOfUnit u 1).coeff j = (PowerSeries.invOfUnit v 1).coeff j := by
  have hrel : PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1 =
      PowerSeries.invOfUnit u 1 * (PowerSeries.invOfUnit v 1 * (v - u)) := by
    linear_combination -PowerSeries.invOfUnit u 1 * invOfUnit_mul_of_eq_one hv +
      PowerSeries.invOfUnit v 1 * invOfUnit_mul_of_eq_one hu
  intro j hj
  refine sub_eq_zero.mp (by
    rw [← map_sub, hrel]
    exact coeff_mul_eq_zero_of_right_forall_le fun t ht ↦
      coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ by rw [map_sub, huv s (by omega), sub_self])

private lemma tri_succ' (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring, Nat.add_mul_div_left _ _ two_pos]

private lemma pent_comp' (n : ℕ) :
    (n + 1) * (3 * n + 2) / 2 = n * (3 * n + 1) / 2 + (2 * n + 1) := by
  rw [show (n + 1) * (3 * n + 2) = n * (3 * n + 1) + 2 * (2 * n + 1) by ring,
    Nat.add_mul_div_left _ _ two_pos]

private lemma le_pent' (n : ℕ) : n ≤ n * (3 * n + 1) / 2 := by
  cases n with
  | zero => simp
  | succ k =>
    have : 2 * (k + 1) ≤ (k + 1) * (3 * (k + 1) + 1) := by nlinarith
    omega

private lemma two_dvd_pent_minus' (n : ℕ) : 2 ∣ n * (3 * n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) - 1), by ring⟩
  · refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
    rw [show 3 * (2 * k + 1) - 1 = 2 * (3 * k + 1) by omega]; ring

private lemma two_dvd_mul_pred' (n : ℕ) : 2 ∣ n * (n - 1) := by
  cases n with
  | zero => simp
  | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd

private lemma qPochhammer_sq_succ (q : R⟦X⟧) (m : ℕ) :
    qPochhammer (q ^ 2) (q ^ 2) (m + 1) = qPochhammer (q ^ 2) (q ^ 2) m * (1 - q ^ (2 * (m + 1))) := by
  rw [qPochhammer_succ, ← pow_mul, ← pow_add, show 2 + 2 * m = 2 * (m + 1) by omega]

private lemma qPochhammer_self_succ (q : R⟦X⟧) (m : ℕ) :
    qPochhammer q q (m + 1) = qPochhammer q q m * (1 - q ^ (m + 1)) := by
  rw [qPochhammer_succ, ← pow_succ']

/-- Base-change kernel at `A = 0`:
`∑_{m=0}^N (-1)^m q^{m²} / ((q²; q²)_m (q; q)_{N-m}) = 1 / (q²; q²)_N`. -/
private lemma base_change_kernel_zero {q : R⟦X⟧} (hq : q.constantCoeff = 0) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        (-1 : R⟦X⟧) ^ m * q ^ (m * m) *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) m * qPochhammer q q (N - m)) 1 =
      PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) N) 1 := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  let e : ℕ → R⟦X⟧ := fun m ↦
    (-1 : R⟦X⟧) ^ m * q ^ (m * m) * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) m) 1
  let f : ℕ → R⟦X⟧ := fun j ↦ PowerSeries.invOfUnit (qPochhammer q q j) 1
  let c : ℕ → R⟦X⟧ := fun n ↦ ∑ m ∈ Finset.range (n + 1), e m * f (n - m)
  let d : ℕ → R⟦X⟧ := fun n ↦ ∑ m ∈ Finset.range (n + 1), e m * (q ^ (n - m) * f (n - m))
  have hf_rec : ∀ j : ℕ, f (j + 1) - f j = q ^ (j + 1) * f (j + 1) := fun j ↦ by
    dsimp only [f]
    rw [inv_of_eq_mul (constantCoeff_qPochhammer_eq_one hq j)
      (constantCoeff_qPochhammer_eq_one hq (j + 1)) (qPochhammer_self_succ q j)]
    ring
  have he_rec : ∀ m : ℕ, (1 - q ^ (2 * (m + 1))) * e (m + 1) = -q ^ (2 * m + 1) * e m := fun m ↦ by
    dsimp only [e]
    rw [inv_of_eq_mul (constantCoeff_qPochhammer_eq_one hq2 m)
      (constantCoeff_qPochhammer_eq_one hq2 (m + 1)) (qPochhammer_sq_succ q m),
      pow_succ (-1 : R⟦X⟧), show (m + 1) * (m + 1) = (2 * m + 1) + m * m by ring, pow_add q]
    ring
  have hc_sub : ∀ n : ℕ, c (n + 1) - c n = d (n + 1) := fun n ↦ by
    dsimp only [c, d]
    rw [Finset.sum_range_succ (fun m ↦ e m * f (n + 1 - m)),
      Finset.sum_range_succ (fun m ↦ e m * (q ^ (n + 1 - m) * f (n + 1 - m))),
      add_sub_right_comm, ← Finset.sum_sub_distrib, Nat.sub_self, pow_zero, one_mul]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show n + 1 - m = (n - m) + 1 by omega, ← mul_sub, hf_rec (n - m)]
  have hd_eq : ∀ n : ℕ, d (n + 1) = q ^ (2 * (n + 1)) * c (n + 1) := by
    intro n
    have h1 : d (n + 1) - ∑ m ∈ Finset.range (n + 2),
        q ^ (2 * m) * e m * (q ^ (n + 1 - m) * f (n + 1 - m)) =
        -(∑ k ∈ Finset.range (n + 1), q ^ (2 * k) * e k * (q ^ (n + 1 - k) * f (n - k))) := by
      dsimp only [d]
      rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', pow_zero, one_mul, sub_self, add_zero,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub_e : e (k + 1) - q ^ (2 * (k + 1)) * e (k + 1) = -q ^ (2 * k + 1) * e k := by
        linear_combination he_rec k
      rw [← sub_mul, hsub_e, show n + 1 - (k + 1) = n - k by omega,
        show n + 1 - k = (n - k) + 1 by omega, pow_succ q (n - k), pow_succ q (2 * k)]
      ring
    have h2 : (∑ m ∈ Finset.range (n + 2),
          q ^ (2 * m) * e m * (q ^ (n + 1 - m) * f (n + 1 - m))) -
        (∑ k ∈ Finset.range (n + 1), q ^ (2 * k) * e k * (q ^ (n + 1 - k) * f (n - k))) =
        q ^ (2 * (n + 1)) * c (n + 1) := by
      dsimp only [c]
      rw [Finset.mul_sum, Finset.sum_range_succ (fun m ↦ q ^ (2 * m) * e m * (q ^ (n + 1 - m) * f (n + 1 - m))),
        Finset.sum_range_succ (fun m ↦ q ^ (2 * (n + 1)) * (e m * f (n + 1 - m))),
        add_sub_right_comm, ← Finset.sum_sub_distrib, Nat.sub_self, pow_zero, one_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show n + 1 - k = (n - k) + 1 by omega,
          show 2 * (n + 1) = 2 * k + (n - k + 1) + (n - k + 1) by omega, pow_add q, pow_add q]
        linear_combination (q ^ (2 * k) * e k * q ^ (n - k + 1)) * hf_rec (n - k)
      · ring
    linear_combination h1 + h2
  have hc_eq : ∀ n : ℕ, c n = PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 := by
    intro n
    induction n with
    | zero => simp [c, e, f, invOfUnit_one_eq_one]
    | succ n ih =>
      have h1q : (1 - q ^ (2 * (n + 1))).constantCoeff = 1 := by
        simp [map_pow, zero_pow (by omega : 2 * (n + 1) ≠ 0), hq]
      apply (isUnit_of_constantCoeff_eq_one h1q).mul_left_cancel
      have hrec : (1 - q ^ (2 * (n + 1))) * c (n + 1) = c n := by
        linear_combination hc_sub n + hd_eq n
      rw [hrec, ih, inv_of_eq_mul (constantCoeff_qPochhammer_eq_one hq2 n)
        (constantCoeff_qPochhammer_eq_one hq2 (n + 1)) (qPochhammer_sq_succ q n)]
  rw [← hc_eq N]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [e, f]
  rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq2 m)
    (constantCoeff_qPochhammer_eq_one hq (N - m))]
  ring

/-- General base-change kernel (`q → q²`):
for `A.constantCoeff = 0`, `q.constantCoeff = 0`, and any `N : ℕ`,
`∑_{j=0}^N (-1)^{N-j} q^{(N-j)²} / ((q²; q²)_{N-j} (q; q)_j (A; q)_j)
  = (-A q^N; q)_N / ((q²; q²)_N (A; q)_N)`. -/
private lemma base_change_kernel {q : R⟦X⟧} (hq : q.constantCoeff = 0) (N : ℕ) :
    ∀ A : R⟦X⟧, A.constantCoeff = 0 →
      ∑ j ∈ Finset.range (N + 1),
          (-1 : R⟦X⟧) ^ (N - j) * q ^ ((N - j) * (N - j)) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (N - j) * qPochhammer q q j * qPochhammer A q j) 1 =
        qPochhammer (-A * q ^ N) q N *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer A q N) 1 := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  let K : ℕ → R⟦X⟧ → R⟦X⟧ := fun n A ↦
    ∑ j ∈ Finset.range (n + 1),
      (-1 : R⟦X⟧) ^ (n - j) * q ^ ((n - j) * (n - j)) *
        PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - j) * qPochhammer q q j * qPochhammer A q j) 1
  let RHS : ℕ → R⟦X⟧ → R⟦X⟧ := fun n A ↦
    qPochhammer (-A * q ^ n) q n *
      PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer A q n) 1
  change ∀ A, A.constantCoeff = 0 → K N A = RHS N A
  induction N with
  | zero => intro A _; simp [K, RHS, invOfUnit_one_eq_one]
  | succ N ih =>
    have hK_rec : ∀ A : R⟦X⟧, A.constantCoeff = 0 →
        (1 - A) * (1 - A * q) * (K (N + 1) A - K (N + 1) (A * q)) = A * K N (A * q ^ 2) := by
      intro A hA
      have hAq : (A * q).constantCoeff = 0 := by simp [hA]
      have hAq2 : (A * q ^ 2).constantCoeff = 0 := by simp [hA]
      dsimp only [K]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ']
      simp only [Nat.sub_zero, qPochhammer_zero, mul_one, sub_self, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show N + 1 - (k + 1) = N - k by omega]
      have hcc_D : (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
          qPochhammer A q (k + 2)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
          constantCoeff_qPochhammer_eq_one hA]
      have hD1 : qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
          qPochhammer A q (k + 2) =
          (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) * qPochhammer A q (k + 1)) *
            (1 - A * q ^ (k + 1)) := by rw [qPochhammer_succ A q (k + 1)]; ring
      have hD2 : qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
          qPochhammer A q (k + 2) =
          (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
            qPochhammer (A * q) q (k + 1)) * (1 - A) := by rw [qPochhammer_succ' A q (k + 1)]; ring
      have hD3 : qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
          qPochhammer A q (k + 2) =
          (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q k *
            qPochhammer (A * q ^ 2) q k) * ((1 - q ^ (k + 1)) * (1 - A) * (1 - A * q)) := by
        rw [qPochhammer_self_succ q k, qPochhammer_succ' A q (k + 1),
          qPochhammer_succ' (A * q) q k, show A * q * q = A * q ^ 2 by ring]; ring
      rw [inv_of_eq_mul (by simp [constantCoeff_qPochhammer_eq_one hq2,
            constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hA]) hcc_D hD1,
        inv_of_eq_mul (by simp [constantCoeff_qPochhammer_eq_one hq2,
            constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hAq]) hcc_D hD2,
        inv_of_eq_mul (by simp [constantCoeff_qPochhammer_eq_one hq2,
            constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hAq2]) hcc_D hD3]
      ring
    have hR_rec : ∀ A : R⟦X⟧, A.constantCoeff = 0 →
        (1 - A) * (1 - A * q) * (RHS (N + 1) A - RHS (N + 1) (A * q)) = A * RHS N (A * q ^ 2) := by
      intro A hA
      have hAq : (A * q).constantCoeff = 0 := by simp [hA]
      have hAq2 : (A * q ^ 2).constantCoeff = 0 := by simp [hA]
      dsimp only [RHS]
      have hcc_D : (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 2)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hA]
      have hD1 : qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 2) =
          (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 1)) * (1 - A * q ^ (N + 1)) := by
        rw [qPochhammer_succ A q (N + 1)]; ring
      have hD2 : qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 2) =
          (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer (A * q) q (N + 1)) * (1 - A) := by
        rw [qPochhammer_succ' A q (N + 1)]; ring
      have hD3 : qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 2) =
          (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q ^ 2) q N) *
            ((1 - q ^ (2 * (N + 1))) * (1 - A) * (1 - A * q)) := by
        rw [qPochhammer_sq_succ q N, qPochhammer_succ' A q (N + 1),
          qPochhammer_succ' (A * q) q N, show A * q * q = A * q ^ 2 by ring]; ring
      have hnum1 : qPochhammer (-A * q ^ (N + 1)) q (N + 1) =
          (1 + A * q ^ (N + 1)) * qPochhammer (-(A * q ^ 2) * q ^ N) q N := by
        rw [qPochhammer_succ', neg_mul, sub_neg_eq_add]; congr 2; rw [pow_succ', pow_succ']; ring
      have hnum2 : qPochhammer (-(A * q) * q ^ (N + 1)) q (N + 1) =
          qPochhammer (-(A * q ^ 2) * q ^ N) q N * (1 + A * q ^ (2 * (N + 1))) := by
        rw [qPochhammer_succ, show -(A * q) * q ^ (N + 1) = -(A * q ^ 2) * q ^ N by
          rw [pow_succ', pow_succ']; ring]
        congr 1
        rw [show -(A * q ^ 2) * q ^ N * q ^ N = -(A * q ^ (2 * (N + 1))) by
          rw [show 2 * (N + 1) = 2 + N + N by omega, pow_add, pow_add]; ring, sub_neg_eq_add]
      rw [inv_of_eq_mul (by simp [constantCoeff_qPochhammer_eq_one hq2,
            constantCoeff_qPochhammer_eq_one hA]) hcc_D hD1,
        inv_of_eq_mul (by simp [constantCoeff_qPochhammer_eq_one hq2,
            constantCoeff_qPochhammer_eq_one hAq]) hcc_D hD2,
        inv_of_eq_mul (by simp [constantCoeff_qPochhammer_eq_one hq2,
            constantCoeff_qPochhammer_eq_one hAq2]) hcc_D hD3,
        hnum1, hnum2, show q ^ (2 * (N + 1)) = (q ^ (N + 1)) ^ 2 by rw [← pow_mul, mul_comm]]
      ring
    have hshift : ∀ A : R⟦X⟧, A.constantCoeff = 0 →
        K (N + 1) A - RHS (N + 1) A = K (N + 1) (A * q) - RHS (N + 1) (A * q) := by
      intro A hA
      have hu : IsUnit ((1 - A) * (1 - A * q)) := isUnit_of_constantCoeff_eq_one (by simp [hA])
      exact sub_eq_zero.mp (hu.mul_left_cancel (by
        rw [mul_zero]
        linear_combination hK_rec A hA - hR_rec A hA + A * ih (A * q ^ 2) (by simp [hA])))
    have hiter : ∀ m : ℕ, ∀ A : R⟦X⟧, A.constantCoeff = 0 →
        K (N + 1) A - RHS (N + 1) A = K (N + 1) (A * q ^ m) - RHS (N + 1) (A * q ^ m) := by
      intro m; induction m with
      | zero => intro A _; simp
      | succ m ihm =>
        intro A hA; rw [hshift A hA, ihm (A * q) (by simp [hA]), mul_assoc, ← pow_succ']
    have hzero : K (N + 1) 0 = RHS (N + 1) 0 := by
      dsimp only [K, RHS]
      simp only [neg_zero, zero_mul, qPochhammer_zero_left, mul_one, one_mul]
      rw [← Finset.sum_range_reflect]
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl fun x hx ↦ by
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]]
      exact base_change_kernel_zero hq (N + 1)
    intro A hA
    ext d
    have hcoeff_eq : ∀ (n : ℕ) (B : R⟦X⟧), (∀ j ≤ d, B.coeff j = 0) →
        ∀ j ≤ d, (qPochhammer B q n).coeff j = (1 : R⟦X⟧).coeff j := by
      intro n B hB; induction n with
      | zero => intro j _; simp
      | succ n ihn =>
        intro j hj; rw [qPochhammer_succ]
        have h1 : ∀ t ≤ j, (1 - B * q ^ n).coeff t = (1 : R⟦X⟧).coeff t := fun t ht ↦ by
          rw [map_sub, sub_eq_self, mul_comm]
          exact coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ hB s (by omega)
        simpa using coeff_mul_eq_of_forall_coeff_eq (fun t ht ↦ ihn t (by omega)) h1
    have hB0 : ∀ j ≤ d, (A * q ^ (d + 1)).coeff j = 0 :=
      fun j hj ↦ coeff_mul_pow_eq_zero_of_lt hq (by omega)
    have hBneg : ∀ j ≤ d, (-(A * q ^ (d + 1)) * q ^ (N + 1)).coeff j = 0 := fun j hj ↦ by
      rw [show -(A * q ^ (d + 1)) * q ^ (N + 1) = (-A * q ^ (N + 1)) * q ^ (d + 1) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
    have hK_eq : (K (N + 1) (A * q ^ (d + 1))).coeff d = (K (N + 1) 0).coeff d := by
      dsimp only [K]; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦
        coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun t ht ↦
          coeff_invOfUnit_eq_of_forall_coeff_eq
            (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
              constantCoeff_qPochhammer_eq_one (by simp [hA] : (A * q ^ (d + 1)).constantCoeff = 0)])
            (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq])
            (fun s hs ↦ by
              rw [qPochhammer_zero_left]
              exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl)
                (fun r hr ↦ hcoeff_eq j (A * q ^ (d + 1)) hB0 r (by omega))) t ht
    have hR_eq : (RHS (N + 1) (A * q ^ (d + 1))).coeff d = (RHS (N + 1) 0).coeff d := by
      dsimp only [RHS]; rw [neg_zero, zero_mul, qPochhammer_zero_left]
      exact coeff_mul_eq_of_forall_coeff_eq
        (fun t ht ↦ hcoeff_eq (N + 1) (-(A * q ^ (d + 1)) * q ^ (N + 1)) hBneg t ht) fun t ht ↦
          coeff_invOfUnit_eq_of_forall_coeff_eq
            (by simp [constantCoeff_qPochhammer_eq_one hq2,
              constantCoeff_qPochhammer_eq_one (by simp [hA] : (A * q ^ (d + 1)).constantCoeff = 0)])
            (by simp [constantCoeff_qPochhammer_eq_one hq2])
            (fun s hs ↦ coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl)
              (fun r hr ↦ hcoeff_eq (N + 1) (A * q ^ (d + 1)) hB0 r (by omega))) t ht
    exact sub_eq_zero.mp (by rw [← map_sub, hiter (d + 1) A hA, map_sub, hK_eq, hR_eq, hzero, sub_self])

/-- **Base-Change Lemma (`q → q²`) for Bailey Pairs Relative to `a = 1`**:
if `(α, β)` is a Bailey pair relative to `(1, q)`, then `(α, β')` with
`β'_n = (1 / (-q; q)_{2n}) * ∑_{k=0}^n (-1)^{n-k} q^{(n-k)²} / (q²; q²)_{n-k} * β_k`
is a Bailey pair relative to `(1, q²)`. -/
private lemma bailey_base_change_one {q : R⟦X⟧} (hq : q.constantCoeff = 0)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair 1 q α β) :
    IsBaileyPair 1 (q ^ 2) α
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n)) 1 *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - k)) 1 * β k) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  intro n; dsimp only; simp only [one_mul]
  have hsub : ∑ k ∈ Finset.range (n + 1),
      (-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - k)) 1 * β k =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if r ≤ k then
          α r * ((-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer q q (k - r) *
                qPochhammer q q (k + r)) 1)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpair k, Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hinv : PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (k - r) * qPochhammer q q (k + r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer q q (k - r) *
              qPochhammer q q (k + r)) 1 := by
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq2 _)
          (by simp [constantCoeff_qPochhammer_eq_one hq])]
        congr 1; ring
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), one_mul, ← hinv]; ring
    · intro r _ hnot; rw [Finset.mem_range, not_lt] at hnot; rw [ite_eq_right (by omega)]
  rw [hsub, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfilter : ∑ k ∈ Finset.range (n + 1),
      (if r ≤ k then
        α r * ((-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer q q (k - r) *
              qPochhammer q q (k + r)) 1)
      else 0) =
      ∑ k ∈ Finset.Ico r (n + 1),
        α r * ((-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer q q (k - r) *
              qPochhammer q q (k + r)) 1) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega)
      fun _ _ ↦ rfl
  rw [hfilter, Finset.sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega]
  have hqr : (q ^ (2 * r + 1)).constantCoeff = 0 := by
    simp [map_pow, zero_pow (by omega : 2 * r + 1 ≠ 0), hq]
  have hreindex : ∑ j ∈ Finset.range (n - r + 1),
      α r * ((-1 : R⟦X⟧) ^ (n - (r + j)) * q ^ ((n - (r + j)) * (n - (r + j))) *
        PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - (r + j)) * qPochhammer q q (r + j - r) *
            qPochhammer q q (r + j + r)) 1) =
      (α r * PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1) *
        ∑ j ∈ Finset.range (n - r + 1),
          (-1 : R⟦X⟧) ^ (n - r - j) * q ^ ((n - r - j) * (n - r - j)) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (n - r - j) * qPochhammer q q j *
                qPochhammer (q ^ (2 * r + 1)) q j) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinv : PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1 *
        PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - r - j) * qPochhammer q q j *
            qPochhammer (q ^ (2 * r + 1)) q j) 1 =
        PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - r - j) * qPochhammer q q j *
            qPochhammer q q (2 * r + j)) 1 := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
        (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
          constantCoeff_qPochhammer_eq_one hqr])]
      congr 1; rw [qPochhammer_add, ← pow_succ']; ring
    rw [show n - (r + j) = n - r - j by omega, show r + j - r = j by omega,
      show r + j + r = 2 * r + j by omega, ← hinv]
    ring
  rw [hreindex, base_change_kernel hq (n - r) (q ^ (2 * r + 1)) hqr]
  have hcc_neg : (qPochhammer (-q) q (2 * n)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp [hq]) (2 * n)
  have hcc_2r : (qPochhammer q q (2 * r)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one hq (2 * r)
  have hcc_mid : (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
      qPochhammer (q ^ (2 * r + 1)) q (n - r)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hqr]
  have hcc_out : (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
      qPochhammer (q ^ 2) (q ^ 2) (n + r)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hq2]
  have hident : qPochhammer (-q) q (2 * n) * qPochhammer q q (2 * r) *
      (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ (2 * r + 1)) q (n - r)) =
      (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r)) *
        qPochhammer (-(q ^ (2 * r + 1)) * q ^ (n - r)) q (n - r) := by
    have hq_nr : qPochhammer q q (2 * r) * qPochhammer (q ^ (2 * r + 1)) q (n - r) =
        qPochhammer q q (n + r) := by
      rw [show n + r = 2 * r + (n - r) by omega, qPochhammer_add, ← pow_succ']
    have hneg_2n : qPochhammer (-q) q (2 * n) =
        qPochhammer (-q) q (n + r) * qPochhammer (-(q ^ (2 * r + 1)) * q ^ (n - r)) q (n - r) := by
      rw [show 2 * n = (n + r) + (n - r) by omega, qPochhammer_add]
      congr 2
      rw [neg_mul, neg_mul, ← pow_succ', ← pow_add, show 2 * r + 1 + (n - r) = n + r + 1 by omega]
    rw [← qPochhammer_neg_mul q q (n + r), ← hq_nr, hneg_2n]; ring
  rw [inv_of_eq_mul hcc_out (by simp [hcc_neg, hcc_2r, hcc_mid]) hident,
    ← invOfUnit_mul_invOfUnit (by simp [hcc_neg, hcc_2r]) hcc_mid,
    ← invOfUnit_mul_invOfUnit hcc_neg hcc_2r]
  ring

/-- **Unit Bailey Pair relative to `(1, q)`**:
`α₀(0) = 1`, `α₀(r) = (-1)^r q^{r(r-1)/2} (1 + q^r)` for `r ≥ 1`, and `β₀(n) = δ_{n, 0}`. -/
private lemma baileyPair_unit_one {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair 1 q
      (fun r ↦ if r = 0 then 1 else (-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 + q ^ r))
      (fun n ↦ if n = 0 then 1 else 0) := by
  intro n
  cases n with
  | zero => simp [invOfUnit_one_eq_one]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul]
    have h1qn : (1 - q ^ (n + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero n), hq]
    apply (isUnit_of_constantCoeff_eq_one h1qn).mul_left_cancel
    rw [mul_zero, Finset.mul_sum, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.sub_zero, add_zero, one_mul, Nat.succ_ne_zero]
    let W : ℕ → R⟦X⟧ := fun r ↦
      if r ≤ n then
        (-1 : R⟦X⟧) ^ r * q ^ (r * (r + 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + 1 + r)) 1
      else 0
    have hW0 : (1 - q ^ (n + 1)) *
        PowerSeries.invOfUnit (qPochhammer q q (n + 1) * qPochhammer q q (n + 1)) 1 = W 0 := by
      dsimp only [W]
      simp only [Nat.zero_le, ↓reduceIte, pow_zero, Nat.zero_mul, Nat.zero_div, one_mul,
        Nat.sub_zero, add_zero]
      have hp : qPochhammer q q (n + 1) * qPochhammer q q (n + 1) =
          (qPochhammer q q n * qPochhammer q q (n + 1)) * (1 - q ^ (n + 1)) := by
        rw [qPochhammer_self_succ q n]; ring
      exact (inv_of_eq_mul (by simp [constantCoeff_qPochhammer_eq_one hq])
        (by simp [constantCoeff_qPochhammer_eq_one hq]) hp).symm
    have hstep : ∀ k ∈ Finset.range (n + 1),
        (1 - q ^ (n + 1)) *
          ((-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * (k + 1 - 1) / 2) * (1 + q ^ (k + 1)) *
            PowerSeries.invOfUnit
              (qPochhammer q q (n + 1 - (k + 1)) * qPochhammer q q (n + 1 + (k + 1))) 1) =
          W (k + 1) - W k := by
      intro k hk
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [W]
      rw [ite_eq_left hkle, show n + 1 - (k + 1) = n - k by omega,
        show n + 1 + (k + 1) = n + 2 + k by omega,
        show (k + 1) * (k + 1 - 1) / 2 = k * (k + 1) / 2 by simp [mul_comm]]
      have hcc_D : (qPochhammer q q (n - k) * qPochhammer q q (n + 2 + k)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq]
      have hp_k : qPochhammer q q (n - k) * qPochhammer q q (n + 2 + k) =
          (qPochhammer q q (n - k) * qPochhammer q q (n + 1 + k)) * (1 - q ^ (n + 2 + k)) := by
        rw [show n + 2 + k = (n + 1 + k) + 1 by omega, qPochhammer_self_succ]; ring
      rw [inv_of_eq_mul (by simp [constantCoeff_qPochhammer_eq_one hq]) hcc_D hp_k]
      by_cases hlt : k + 1 ≤ n
      · have hp_k1 : qPochhammer q q (n - k) * qPochhammer q q (n + 2 + k) =
            (qPochhammer q q (n - (k + 1)) * qPochhammer q q (n + 2 + k)) * (1 - q ^ (n - k)) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, qPochhammer_self_succ]; ring
        rw [ite_eq_left hlt,
          inv_of_eq_mul (by simp [constantCoeff_qPochhammer_eq_one hq]) hcc_D hp_k1,
          tri_succ', pow_add q (k * (k + 1) / 2), pow_succ (-1 : R⟦X⟧),
          show q ^ (n + 2 + k) = q ^ (n + 1) * q ^ (k + 1) by
            rw [← pow_add]; congr 1; omega,
          show q ^ (n + 1) = q ^ (k + 1) * q ^ (n - k) by
            rw [← pow_add]; congr 1; omega]
        ring
      · have hkn : k = n := by omega
        subst k
        rw [ite_eq_right (by omega), zero_sub, pow_succ (-1 : R⟦X⟧),
          show q ^ (n + 2 + n) = q ^ (n + 1) * q ^ (n + 1) by
            rw [← pow_add]; congr 1; omega]
        ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub, hW0,
      show W (n + 1) = 0 by dsimp only [W]; rw [ite_eq_right (by omega)]]
    ring

/-- **Slater Pair `B(1)` relative to `(q², q²)`**:
`α_r = (-1)^r q^{r(3r-1)/2} (1 - q^{4r+2}) / (1 - q²)`, `β_n = 1 / ((q²; q²)_n (-q; q)_{2n})`. -/
private lemma baileyPair_B1_aq2 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair (q ^ 2) (q ^ 2)
      (fun r ↦ (1 - q ^ (4 * r + 2)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
        ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2)))
      (fun n ↦ PowerSeries.invOfUnit
        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q (2 * n)) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  let αA1 : ℕ → R⟦X⟧ := fun r ↦
    if r = 0 then 1 else (-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2) * (1 + q ^ r)
  have hA1 : IsBaileyPair 1 q αA1 (fun n ↦ PowerSeries.invOfUnit (qPochhammer q q n) 1) := by
    refine ((bailey_lemma_weak (a := (1 : R⟦X⟧)) hq (baileyPair_unit_one hq)).congr_alpha fun r ↦ ?_).congr_beta fun n ↦ ?_
    · dsimp only [αA1]
      split_ifs with hr
      · subst hr; simp
      · have hexp : r * r + r * (r - 1) / 2 = r * (3 * r - 1) / 2 := by
          have := two_dvd_mul_pred' r; have := two_dvd_pent_minus' r
          have : 2 * (r * r) + r * (r - 1) = r * (3 * r - 1) := by
            cases r with
            | zero => simp
            | succ k => rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega, Nat.add_sub_cancel]; ring
          omega
        rw [one_pow, one_mul, ← hexp, pow_add]; ring
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · simp
  have hB1_a1 : IsBaileyPair 1 (q ^ 2) αA1
      (fun n ↦ PowerSeries.invOfUnit
        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q (2 * n)) 1) := by
    refine (bailey_base_change_one hq hA1).congr_beta fun n ↦ ?_
    have hsum_eq : ∑ k ∈ Finset.range (n + 1),
        (-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q k) 1 =
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 := by
      rw [← Finset.sum_range_reflect]
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl fun m hm ↦ by
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), mul_assoc,
          invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq2 m)
            (constantCoeff_qPochhammer_eq_one hq (n - m))]]
      exact base_change_kernel_zero hq n
    rw [hsum_eq, invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one (by simp [hq]) (2 * n))
      (constantCoeff_qPochhammer_eq_one hq2 n), mul_comm]
  let α1 : ℕ → R⟦X⟧ := fun r ↦
    (1 - q ^ (4 * r + 2)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
      ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2))
  let β1 : ℕ → R⟦X⟧ := fun n ↦
    ∑ r ∈ Finset.range (n + 1),
      α1 r * PowerSeries.invOfUnit
        (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) 1
  have hpair1 : IsBaileyPair (1 * q ^ 2) (q ^ 2)
      (fun r ↦ (1 - 1 * (q ^ 2) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - 1 * q ^ 2) 1 *
        ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2))) β1 := fun n ↦
    Finset.sum_congr rfl fun r _ ↦ by
      dsimp only [α1]
      rw [one_mul, one_mul, ← pow_mul, show 2 * (2 * r + 1) = 4 * r + 2 by omega]
  have hdown := isBaileyPair_a_of_a_mul_q (a := (1 : R⟦X⟧)) (q := q ^ 2) (by simp [hq]) hq2 hpair1
  have hdown_α : ∀ r, ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2) -
      if r = 0 then 0 else 1 * (q ^ 2) ^ (2 * r - 1) *
        ((-1 : R⟦X⟧) ^ (r - 1) * q ^ ((r - 1) * (3 * (r - 1) - 1) / 2))) = αA1 r := by
    intro r; cases r with
    | zero => simp [αA1]
    | succ k =>
      dsimp only [αA1]
      simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul, Nat.add_sub_cancel]
      have hexp : 2 * (2 * (k + 1) - 1) + k * (3 * k - 1) / 2 =
          (k + 1) * (3 * (k + 1) - 1) / 2 + (k + 1) := by
        have := two_dvd_pent_minus' k; have := two_dvd_pent_minus' (k + 1)
        have : 2 * (2 * (2 * (k + 1) - 1)) + k * (3 * k - 1) =
            (k + 1) * (3 * (k + 1) - 1) + 2 * (k + 1) := by
          cases k with
          | zero => simp
          | succ t =>
            rw [show 2 * (t + 1 + 1) - 1 = 2 * t + 3 by omega,
              show 3 * (t + 1) - 1 = 3 * t + 2 by omega,
              show 3 * (t + 1 + 1) - 1 = 3 * t + 5 by omega]; ring
        omega
      rw [← pow_mul, pow_succ (-1 : R⟦X⟧) k,
        show q ^ (2 * (2 * (k + 1) - 1)) * ((-1 : R⟦X⟧) ^ k * q ^ (k * (3 * k - 1) / 2)) =
          (-1 : R⟦X⟧) ^ k * (q ^ ((k + 1) * (3 * (k + 1) - 1) / 2) * q ^ (k + 1)) by
          rw [← pow_add, ← hexp, pow_add]; ring]
      ring
  intro n; dsimp only
  have hb := hB1_a1 n; have hd := hdown n; dsimp only at hb hd
  rw [show PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q (2 * n)) 1 = β1 n by
    rw [hb, hd]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hdown_α r]]

/-- Catalog ID: LN_p029_pt_02
Lost Notebook p. 29 (Andrews & Berndt, Part II, Ch. 6), iconic false pentagonal theta series
over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \frac{q^n (q; q^2)_n}{(-q; q)_{2n}}
  = \sum_{n=0}^{\infty} (-1)^n \left(q^{n(3n+1)/2} + q^{(n+1)(3n+2)/2}\right).$$ -/
theorem LN_p029_pt_02 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ q ^ n * qPochhammer q (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n)) 1) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n *
        (q ^ (n * (3 * n + 1) / 2) + q ^ ((n + 1) * (3 * n + 2) / 2))) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hq3 : (q ^ 3).constantCoeff = 0 := by simp [hq]
  have hq4 : (q ^ 4).constantCoeff = 0 := by simp [hq]
  have h2p := bailey_lemma_two_param (a := q ^ 2) (ρ₁ := q) (ρ₂ := q ^ 2) (w := q) (q := q ^ 2)
    hq hq2 hq hq2 (by ring) (baileyPair_B1_aq2 hq)
  have hLHS_ord : ∀ k d, d < k →
      (q ^ k * qPochhammer q (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1).coeff d = 0 := fun k d hd ↦ by
    rw [show q ^ k * qPochhammer q (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1 =
      (qPochhammer q (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1) * q ^ k by ring]
    exact coeff_mul_pow_eq_zero_of_lt hq hd
  have hRHS_ord : ∀ r d, d < r →
      ((-1 : R⟦X⟧) ^ r * (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2))).coeff d = 0 :=
    fun r d hd ↦ by
      rw [mul_add, map_add, coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_pent' r)),
        coeff_mul_pow_eq_zero_of_lt hq (by have := le_pent' r; have := pent_comp' r; omega), add_zero]
  have hscaled :
      PowerSeries.invOfUnit (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
        (qPochhammerInf q (q ^ 2) * PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1) *
          psSum (fun k ↦ q ^ k * qPochhammer q (q ^ 2) k *
            PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1) =
      PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
        ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1) *
          psSum (fun r ↦ (-1 : R⟦X⟧) ^ r *
            (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2))) := by
    ext d
    set N := 2 * d + 2
    have hN := h2p N; dsimp only at hN
    have hL_match :
        (PowerSeries.invOfUnit (qPochhammer (q ^ 2 * q) (q ^ 2) N * qPochhammer (q * q) (q ^ 2) N) 1 *
          ∑ k ∈ Finset.range (N + 1),
            qPochhammer q (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) k *
              qPochhammer q (q ^ 2) (N - k) * q ^ k *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1 *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-q) q (2 * k)) 1).coeff d =
        (PowerSeries.invOfUnit (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
          (qPochhammerInf q (q ^ 2) * PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1) *
            psSum (fun k ↦ q ^ k * qPochhammer q (q ^ 2) k *
              PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1)).coeff d := by
      rw [mul_assoc (PowerSeries.invOfUnit _ 1)]
      refine coeff_mul_eq_of_forall_coeff_eq
        (fun j hj ↦ coeff_invOfUnit_eq_of_forall_coeff_eq
          (by simp [constantCoeff_qPochhammer_eq_one (by simp [hq] : (q ^ 2 * q).constantCoeff = 0),
            constantCoeff_qPochhammer_eq_one (by simp [hq] : (q * q).constantCoeff = 0)])
          (by simp [constantCoeff_qPochhammerInf_eq_one hq3, constantCoeff_qPochhammerInf_eq_one hq2])
          (fun t ht ↦ by
            rw [show q ^ 2 * q = q ^ 3 by ring, show q * q = q ^ 2 by ring]
            exact coeff_mul_eq_of_forall_coeff_eq
              (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))
              (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))) j hj)
        fun j hj ↦ ?_
      rw [← psSum_mul_left _ hLHS_ord, coeff_psSum_eq_sum (fun k t ht ↦
        coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ hLHS_ord k s (by omega)) (N := N + 1) (by omega),
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkd : d < k
      · rw [coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ hLHS_ord k s (by omega),
          show qPochhammer q (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) k *
              qPochhammer q (q ^ 2) (N - k) * q ^ k *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1 *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-q) q (2 * k)) 1 =
            (qPochhammer q (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) k *
              qPochhammer q (q ^ 2) (N - k) *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1 *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-q) q (2 * k)) 1) * q ^ k by ring,
          coeff_mul_pow_eq_zero_of_lt hq (by omega)]
      · have hcancel : qPochhammer q (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) k *
            qPochhammer q (q ^ 2) (N - k) * q ^ k *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1 *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-q) q (2 * k)) 1 =
            (qPochhammer q (q ^ 2) (N - k) *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1) *
            (q ^ k * qPochhammer q (q ^ 2) k *
              PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1) := by
          rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq2 k)
            (constantCoeff_qPochhammer_eq_one (by simp [hq]) (2 * k))]
          linear_combination (qPochhammer q (q ^ 2) (N - k) *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1 *
            (q ^ k * qPochhammer q (q ^ 2) k *
              PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1)) *
            mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq2 k)
        rw [hcancel]
        exact coeff_mul_eq_of_forall_coeff_eq (fun t ht ↦
          coeff_mul_eq_of_forall_coeff_eq
            (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))
            (fun s hs ↦ coeff_invOfUnit_eq_of_forall_coeff_eq (d := s)
              (constantCoeff_qPochhammer_eq_one hq2 _) (constantCoeff_qPochhammerInf_eq_one hq2)
              (fun r hr ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega)) s le_rfl))
          (fun _ _ ↦ rfl)
    have hR_match :
        (∑ r ∈ Finset.range (N + 1),
          (qPochhammer q (q ^ 2) r * qPochhammer (q ^ 2) (q ^ 2) r * q ^ r *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2 * q) (q ^ 2) r * qPochhammer (q * q) (q ^ 2) r) 1 *
            ((1 - q ^ (4 * r + 2)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
              ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2)))) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (N - r) *
                qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (N + r)) 1).coeff d =
        (PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
          ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1) *
            psSum (fun r ↦ (-1 : R⟦X⟧) ^ r *
              (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2)))).coeff d := by
      have hterm_simp : ∀ r : ℕ,
          qPochhammer q (q ^ 2) r * qPochhammer (q ^ 2) (q ^ 2) r * q ^ r *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2 * q) (q ^ 2) r * qPochhammer (q * q) (q ^ 2) r) 1 *
            ((1 - q ^ (4 * r + 2)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
              ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2))) =
          (1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
            ((-1 : R⟦X⟧) ^ r * (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2))) := by
        intro r
        have hcc_d : (qPochhammer (q ^ 2 * q) (q ^ 2) r * qPochhammer (q * q) (q ^ 2) r).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one (by simp [hq] : (q ^ 2 * q).constantCoeff = 0),
            constantCoeff_qPochhammer_eq_one (by simp [hq] : (q * q).constantCoeff = 0)]
        apply (isUnit_of_constantCoeff_eq_one hcc_d).mul_right_cancel
        have h1 : qPochhammer q (q ^ 2) r * (1 - q ^ (2 * r + 1)) =
            (1 - q) * qPochhammer (q ^ 2 * q) (q ^ 2) r := by
          rw [show q ^ 2 * q = q * q ^ 2 by ring, ← qPochhammer_succ' q (q ^ 2) r,
            qPochhammer_succ q (q ^ 2) r, ← pow_mul, ← pow_succ']
        have hexp : r + r * (3 * r - 1) / 2 = r * (3 * r + 1) / 2 := by
          have := two_dvd_pent_minus' r
          have h3 : 2 * r + r * (3 * r - 1) = r * (3 * r + 1) := by
            cases r with | zero => simp | succ k => rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]; ring
          omega
        have hpow : q ^ r * q ^ (r * (3 * r - 1) / 2) * (1 + q ^ (2 * r + 1)) =
            q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2) := by
          rw [← pow_add, hexp, mul_add, mul_one, ← pow_add, ← pent_comp' r]
        rw [show 1 - q ^ (4 * r + 2) = (1 - q ^ (2 * r + 1)) * (1 + q ^ (2 * r + 1)) by
            rw [show 4 * r + 2 = (2 * r + 1) + (2 * r + 1) by omega, pow_add]; ring]
        calc _ = (PowerSeries.invOfUnit _ 1 *
                (qPochhammer (q ^ 2 * q) (q ^ 2) r * qPochhammer (q * q) (q ^ 2) r)) *
              ((qPochhammer q (q ^ 2) r * (1 - q ^ (2 * r + 1))) *
                qPochhammer (q ^ 2) (q ^ 2) r * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
                ((-1 : R⟦X⟧) ^ r * (q ^ r * q ^ (r * (3 * r - 1) / 2) * (1 + q ^ (2 * r + 1))))) := by ring
          _ = _ := by rw [invOfUnit_mul_of_eq_one hcc_d, one_mul, h1, hpow, show q * q = q ^ 2 by ring]; ring
      rw [← psSum_mul_left _ hRHS_ord,
        coeff_psSum_eq_sum (fun r t ht ↦ coeff_mul_eq_zero_of_right_forall_le fun s hs ↦
          hRHS_ord r s (by omega)) (N := N + 1) (by omega), map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hterm_simp r]
      by_cases hrd : d < r
      · rw [coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ hRHS_ord r s (by omega),
          mul_right_comm, coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ hRHS_ord r s (by omega)]
      · rw [show (1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
            ((-1 : R⟦X⟧) ^ r * (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2))) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (N - r) *
                qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (N + r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (N - r) * qPochhammer (q ^ 4) (q ^ 2) (N + r)) 1 *
            ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
              ((-1 : R⟦X⟧) ^ r * (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2)))) by
            rw [show q ^ 2 * q ^ 2 = q ^ 4 by ring]; ring,
          mul_assoc (PowerSeries.invOfUnit _ 1)]
        exact coeff_mul_eq_of_forall_coeff_eq (fun j hj ↦
          coeff_invOfUnit_eq_of_forall_coeff_eq
            (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq4])
            (by simp [constantCoeff_qPochhammerInf_eq_one hq2, constantCoeff_qPochhammerInf_eq_one hq4])
            (fun t ht ↦ coeff_mul_eq_of_forall_coeff_eq
              (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))
              (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))) j hj)
          (fun _ _ ↦ rfl)
    rw [← hL_match, hN, hR_match]
  have hpref :
      PowerSeries.invOfUnit (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
        (qPochhammerInf q (q ^ 2) * PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1) =
      PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
        ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1) := by
    have hcc2 := constantCoeff_qPochhammerInf_eq_one (q := q ^ 2) hq2
    have hcc3 := constantCoeff_qPochhammerInf_eq_one (q := q ^ 2) hq3
    have hcc4 := constantCoeff_qPochhammerInf_eq_one (q := q ^ 2) hq4
    have h1 : qPochhammerInf q (q ^ 2) = (1 - q) * qPochhammerInf (q ^ 3) (q ^ 2) := by
      rw [qPochhammerInf_shift hq2, show q * q ^ 2 = q ^ 3 by ring]
    have h2 : qPochhammerInf (q ^ 2) (q ^ 2) = (1 - q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2) := by
      rw [qPochhammerInf_shift hq2, show q ^ 2 * q ^ 2 = q ^ 4 by ring]
    rw [h1, ← invOfUnit_mul_invOfUnit hcc3 hcc2,
      show PowerSeries.invOfUnit (qPochhammerInf (q ^ 3) (q ^ 2)) 1 *
          PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
          ((1 - q) * qPochhammerInf (q ^ 3) (q ^ 2) *
            PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1) =
        (1 - q) * (PowerSeries.invOfUnit (qPochhammerInf (q ^ 3) (q ^ 2)) 1 *
            qPochhammerInf (q ^ 3) (q ^ 2)) *
          (PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
            PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1) by ring,
      invOfUnit_mul_of_eq_one hcc3, mul_one, invOfUnit_mul_invOfUnit hcc2 hcc2,
      show PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
          ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1) =
        (1 - q) * (PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
          PowerSeries.invOfUnit (1 - q ^ 2) 1) by ring,
      invOfUnit_mul_invOfUnit (by simp [hcc2, hcc4]) (by simp [hq]),
      show qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2) * (1 - q ^ 2) =
        qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) by rw [h2]; ring]
  rw [hpref] at hscaled
  exact (isUnit_of_constantCoeff_eq_one (by simp [hq])).mul_left_cancel hscaled

end FalsePentagonalBailey

end LostNotebook.Wave3.PartialThetaRF
