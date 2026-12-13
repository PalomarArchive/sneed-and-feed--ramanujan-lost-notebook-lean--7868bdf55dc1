/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HeckeBaileyPairs
public import LostNotebook.MockTheta.FifthOrderConjectures.ThetaLemmas

/-!
# Andrews (1986) Bailey Pair for Fifth-Order `f₀(q)` / `f₁(q)` and Level-5 Theta Identity

Helper module for `LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof`:
1. Recursive partial-theta polynomial sequence `cNat` and `P_poly`.
2. Andrews's (1986) Bailey pair relative to `(q, q)` and `(1, q)` for `β_n = 1 / (-q; q)_n`,
   proved via `bailey_inversion_of_constantCoeff_zero` and a 1-term Gosper telescoping certificate.
3. Hecke-type expansions of `(q; q)_\infty f₀(q)` and `(q; q)_\infty f₁(q)`.
4. Level-5 theta identity `f(-q) f(-q¹⁰) (ψ(q)² - q ψ(q⁵)²) = f(-q²) f(-q⁵)³`.
-/

@[expose] public section

open Finset Filter Function PowerSeries LostNotebook LostNotebook.MockTheta

namespace LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof

/-! ### Section 1: Partial-Theta Sequence `cNat` and `P_poly` -/

/-- Recursive partial-theta polynomial sequence in `ℤ⟦X⟧`:
`cNat 0 = 1`, `cNat (m + 1) = 2 - X^{2m+1} * cNat m`.
Explicitly, `cNat m = (-1)^m X^{m²} ∑_{|j| ≤ m} (-1)^j X^{-j²}`. -/
noncomputable def cNat : ℕ → ℤ⟦X⟧
  | 0 => 1
  | m + 1 => 2 - (X : ℤ⟦X⟧) ^ (2 * m + 1) * cNat m

lemma cNat_zero : cNat 0 = 1 := rfl

lemma cNat_succ (m : ℕ) : cNat (m + 1) = 2 - (X : ℤ⟦X⟧) ^ (2 * m + 1) * cNat m := rfl

/-- Closed finite-sum form of `cNat m` (for bridging `∑ cNat m q^m` to `kroneckerSum 1 1 2`):
`cNat m = (-1)^m X^{m²} + 2 ∑_{r=0}^{m-1} (-1)^r X^{r² + 2 r (m - r)}`. -/
lemma cNat_eq_sum (m : ℕ) :
    cNat m = (-1 : ℤ⟦X⟧) ^ m * (X : ℤ⟦X⟧) ^ (m * m) +
      2 * ∑ r ∈ Finset.range m, (-1 : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * r + 2 * r * (m - r)) := by
  induction m with
  | zero => simp [cNat_zero]
  | succ m ih =>
    rw [cNat_succ, ih, Finset.sum_range_succ', mul_add ((X : ℤ⟦X⟧) ^ (2 * m + 1)), mul_add (2 : ℤ⟦X⟧)]
    simp only [pow_zero, mul_zero, zero_mul, add_zero, mul_one]
    have hpow0 : (X : ℤ⟦X⟧) ^ (2 * m + 1) * ((-1 : ℤ⟦X⟧) ^ m * (X : ℤ⟦X⟧) ^ (m * m)) =
        -((-1 : ℤ⟦X⟧) ^ (m + 1) * (X : ℤ⟦X⟧) ^ ((m + 1) * (m + 1))) := by
      rw [pow_succ, show (m + 1) * (m + 1) = 2 * m + 1 + m * m by ring, pow_add]; ring
    have hsum : (X : ℤ⟦X⟧) ^ (2 * m + 1) *
        (2 * ∑ r ∈ Finset.range m, (-1 : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * r + 2 * r * (m - r))) =
        -(2 * ∑ r ∈ Finset.range m,
          (-1 : ℤ⟦X⟧) ^ (r + 1) * (X : ℤ⟦X⟧) ^ ((r + 1) * (r + 1) + 2 * (r + 1) * (m + 1 - (r + 1)))) := by
      rw [mul_left_comm, ← mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < m := Finset.mem_range.mp hr
      have hexp : (r + 1) * (r + 1) + 2 * (r + 1) * (m + 1 - (r + 1)) =
          2 * m + 1 + (r * r + 2 * r * (m - r)) := by
        rw [show m + 1 - (r + 1) = m - r by omega]; zify [le_of_lt hrlt]; ring
      rw [pow_succ, hexp, pow_add]; ring
    rw [hpow0, hsum]; ring

/-- Scaled partial-theta polynomial `P_poly n = (-1)^n X^{n(n+1)/2} cNat n`. -/
noncomputable def P_poly (n : ℕ) : ℤ⟦X⟧ :=
  (-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ triNat n * cNat n

lemma P_poly_zero : P_poly 0 = 1 := by simp [P_poly, triNat, cNat_zero]

lemma P_poly_rec (n : ℕ) :
    P_poly (n + 1) - (X : ℤ⟦X⟧) ^ (3 * n + 2) * P_poly n =
      2 * (-1 : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ triNat (n + 1) := by
  unfold P_poly; rw [cNat_succ, mul_sub]
  have htri : triNat (n + 1) = triNat n + (n + 1) := by nlinarith [two_mul_triNat (n + 1), two_mul_triNat n]
  have hterm : (X : ℤ⟦X⟧) ^ triNat (n + 1) * (X : ℤ⟦X⟧) ^ (2 * n + 1) =
      (X : ℤ⟦X⟧) ^ (3 * n + 2) * (X : ℤ⟦X⟧) ^ triNat n := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [pow_succ (-1 : ℤ⟦X⟧), show (-1 : ℤ⟦X⟧) ^ n * -1 * (X : ℤ⟦X⟧) ^ triNat (n + 1) * ((X : ℤ⟦X⟧) ^ (2 * n + 1) * cNat n) =
    -((-1 : ℤ⟦X⟧) ^ n * ((X : ℤ⟦X⟧) ^ triNat (n + 1) * (X : ℤ⟦X⟧) ^ (2 * n + 1)) * cNat n) by ring, hterm]
  ring

/-! ### Section 2: Andrews (1986) Bailey Pairs for `β_n = 1 / (-q; q)_n` -/

private lemma qPochhammer_self_succ_Z (n : ℕ) :
    qPochhammer (X : ℤ⟦X⟧) X (n + 1) = qPochhammer (X : ℤ⟦X⟧) X n * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) := by
  rw [qPochhammer_succ, ← pow_succ']

private lemma qPochhammer_neg_succ_Z (n : ℕ) :
    qPochhammer (-X : ℤ⟦X⟧) X (n + 1) = qPochhammer (-X : ℤ⟦X⟧) X n * (1 + (X : ℤ⟦X⟧) ^ (n + 1)) := by
  rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_succ']

private lemma two_mul_choose2 (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  cases k with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd)

private lemma choose2_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  have h1 := two_mul_choose2 (k + 1); have h2 := two_mul_choose2 k
  simp only [Nat.add_sub_cancel] at h1
  cases k with | zero => rfl | succ m => simp only [Nat.add_sub_cancel] at h2 ⊢; nlinarith

private lemma baileyPair_fifth_gosper_poly {n j : ℕ} (hlt : j ≤ n) :
    (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * (X : ℤ⟦X⟧) ^ (n - j) +
      (1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (X : ℤ⟦X⟧) ^ (3 * n + 2) =
    (1 + (X : ℤ⟦X⟧) ^ j) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) * (X : ℤ⟦X⟧) ^ (2 * n + 1 - 2 * j) +
      (1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) *
        (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * (X : ℤ⟦X⟧) ^ (n - j) := by
  have he1 : n + 1 = (n - j) + j + 1 := by omega
  have he2 : n + j + 1 = (n - j) + (j + j) + 1 := by omega
  have he3 : n + 1 - j = (n - j) + 1 := by omega
  have he4 : 3 * n + 2 = (n - j) + (n - j) + (n - j) + (j + j + j) + 2 := by omega
  have he5 : 2 * n + 1 - 2 * j = (n - j) + (n - j) + 1 := by omega
  rw [he3, he2, he1, he4, he5]; simp only [pow_add, pow_one]; ring

private noncomputable def baileyFifthT (n j : ℕ) : ℤ⟦X⟧ :=
  qPochhammer (X : ℤ⟦X⟧) X (n + j) * (-1 : ℤ⟦X⟧) ^ (n - j) * (X : ℤ⟦X⟧) ^ ((n - j) * (n - j - 1) / 2) *
    PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n - j) * qPochhammer (-X : ℤ⟦X⟧) X j) 1

private noncomputable def baileyFifthG (n j : ℕ) : ℤ⟦X⟧ :=
  if j = 0 then 2 * (-1 : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ triNat (n + 1)
  else if j ≤ n + 1 then
    (-1 : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ ((n + 2 - j) * (n + 1 - j) / 2) *
      (1 - (X : ℤ⟦X⟧) ^ (n + 1)) * qPochhammer (X : ℤ⟦X⟧) X (n + j) *
      PowerSeries.invOfUnit
        (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) * qPochhammer (-X : ℤ⟦X⟧) X (j - 1)) 1
  else 0

private lemma baileyFifth_gosper_step (n j : ℕ) (hjle : j ≤ n + 1) :
    baileyFifthT (n + 1) j - (if j ≤ n then (X : ℤ⟦X⟧) ^ (3 * n + 2) * baileyFifthT n j else 0) =
      baileyFifthG n j - baileyFifthG n (j + 1) := by
  have hD_cc : ∀ a b : ℕ, (qPochhammer (X : ℤ⟦X⟧) X a * qPochhammer (-X : ℤ⟦X⟧) X b).constantCoeff = 1 :=
    fun a b ↦ by simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X,
      constantCoeff_qPochhammer_eq_one (show (-X : ℤ⟦X⟧).constantCoeff = 0 by simp)]
  have hinv : ∀ a b : ℕ, PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X a * qPochhammer (-X : ℤ⟦X⟧) X b) 1 *
      (qPochhammer (X : ℤ⟦X⟧) X a * qPochhammer (-X : ℤ⟦X⟧) X b) = 1 := fun a b ↦ invOfUnit_mul_of_eq_one (hD_cc a b)
  apply (isUnit_of_constantCoeff_eq_one (hD_cc (n + 1 - j) j)).mul_right_cancel
  rw [sub_mul, sub_mul]
  have hqsplit : j ≤ n → qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) =
      qPochhammer (X : ℤ⟦X⟧) X (n - j) * (1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) := fun hle ↦ by
    have hs : n + 1 - j = (n - j) + 1 := by omega
    conv_lhs => rw [hs]
    rw [qPochhammer_self_succ_Z, ← hs]
  have hsgn : j ≤ n → (-1 : ℤ⟦X⟧) ^ (n - j) = -((-1 : ℤ⟦X⟧) ^ (n + 1 - j)) := fun hle ↦ by
    rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]; ring
  have hT1 : baileyFifthT (n + 1) j * (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) * qPochhammer (-X : ℤ⟦X⟧) X j) =
      (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * qPochhammer (X : ℤ⟦X⟧) X (n + j) *
        (-1 : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ ((n + 1 - j) * (n - j) / 2) := by
    unfold baileyFifthT
    rw [show n + 1 + j = (n + j) + 1 by omega, show n + 1 - j - 1 = n - j by omega, qPochhammer_self_succ_Z]
    linear_combination (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * qPochhammer (X : ℤ⟦X⟧) X (n + j) *
      (-1 : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ ((n + 1 - j) * (n - j) / 2) * hinv (n + 1 - j) j
  have hT2 : (if j ≤ n then (X : ℤ⟦X⟧) ^ (3 * n + 2) * baileyFifthT n j else 0) *
        (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) * qPochhammer (-X : ℤ⟦X⟧) X j) =
      -(1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (X : ℤ⟦X⟧) ^ (3 * n + 2) *
        qPochhammer (X : ℤ⟦X⟧) X (n + j) * (-1 : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ ((n - j) * (n - j - 1) / 2) := by
    by_cases hle : j ≤ n
    · rw [ite_eq_left hle]; unfold baileyFifthT; rw [hqsplit hle, hsgn hle]
      linear_combination -(1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (X : ℤ⟦X⟧) ^ (3 * n + 2) *
        qPochhammer (X : ℤ⟦X⟧) X (n + j) * (-1 : ℤ⟦X⟧) ^ (n + 1 - j) *
        (X : ℤ⟦X⟧) ^ ((n - j) * (n - j - 1) / 2) * hinv (n - j) j
    · have hjn : j = n + 1 := by omega
      subst hjn; simp
  have hGsucc : baileyFifthG n (j + 1) * (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) * qPochhammer (-X : ℤ⟦X⟧) X j) =
      -(1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) *
        (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * qPochhammer (X : ℤ⟦X⟧) X (n + j) *
        (-1 : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ ((n + 1 - j) * (n - j) / 2) := by
    unfold baileyFifthG; rw [ite_eq_right (Nat.succ_ne_zero j)]
    by_cases hle : j + 1 ≤ n + 1
    · rw [ite_eq_left hle, show n + 1 - (j + 1) = n - j by omega, show n + 2 - (j + 1) = n + 1 - j by omega,
        show n + (j + 1) = (n + j) + 1 by omega, show j + 1 - 1 = j by omega,
        qPochhammer_self_succ_Z, hqsplit (by omega), hsgn (by omega)]
      linear_combination -(1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) *
        (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * qPochhammer (X : ℤ⟦X⟧) X (n + j) *
        (-1 : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ ((n + 1 - j) * (n - j) / 2) * hinv (n - j) j
    · have hjn : j = n + 1 := by omega
      subst hjn; simp
  rw [hT1, hT2, hGsucc]
  by_cases hj0 : j = 0
  · subst hj0; unfold baileyFifthG
    simp only [↓reduceIte, Nat.sub_zero, add_zero, qPochhammer_zero, mul_one, qPochhammer_self_succ_Z]
    have he1 := choose2_succ n
    have he2 : triNat (n + 1) = (n + 1) * n / 2 + (n + 1) := by
      have h2 := two_mul_choose2 (n + 1); simp only [Nat.add_sub_cancel] at h2
      nlinarith [two_mul_triNat (n + 1)]
    have hX1 : (X : ℤ⟦X⟧) ^ (3 * n + 2) * (X : ℤ⟦X⟧) ^ (n * (n - 1) / 2) =
        (X : ℤ⟦X⟧) ^ ((n + 1) * n / 2) * ((X : ℤ⟦X⟧) ^ (n + 1)) ^ 2 := by
      rw [← pow_add, show 3 * n + 2 + n * (n - 1) / 2 = (n + 1) * n / 2 + (n + 1) * 2 by omega,
        pow_add, pow_mul]
    rw [he2, pow_add]
    linear_combination (1 - (X : ℤ⟦X⟧) ^ (n + 1)) * qPochhammer (X : ℤ⟦X⟧) X n * (-1 : ℤ⟦X⟧) ^ (n + 1) * hX1
  · have hGj : baileyFifthG n j * (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) * qPochhammer (-X : ℤ⟦X⟧) X j) =
        (1 + (X : ℤ⟦X⟧) ^ j) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) * qPochhammer (X : ℤ⟦X⟧) X (n + j) *
          (-1 : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ ((n + 2 - j) * (n + 1 - j) / 2) := by
      unfold baileyFifthG; rw [ite_eq_right hj0, ite_eq_left hjle]
      have hnsplit : qPochhammer (-X : ℤ⟦X⟧) X j = qPochhammer (-X : ℤ⟦X⟧) X (j - 1) * (1 + (X : ℤ⟦X⟧) ^ j) := by
        have hs : j = (j - 1) + 1 := by omega
        conv_lhs => rw [hs]
        rw [qPochhammer_neg_succ_Z, ← hs]
      rw [hnsplit]
      linear_combination (1 + (X : ℤ⟦X⟧) ^ j) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) * qPochhammer (X : ℤ⟦X⟧) X (n + j) *
        (-1 : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ ((n + 2 - j) * (n + 1 - j) / 2) * hinv (n + 1 - j) (j - 1)
    rw [hGj]
    by_cases hjn : j = n + 1
    · subst hjn
      simp only [Nat.sub_self, pow_zero, sub_self, neg_zero, zero_mul, mul_zero,
        Nat.zero_div, mul_one, sub_zero, show n - (n + 1) = 0 by omega]
      rw [show n + (n + 1) + 1 = (n + 1) + (n + 1) by omega, pow_add]; ring
    · have hA : (n + 1 - j) * (n - j) / 2 = (n - j) * (n - j - 1) / 2 + (n - j) := by
        rw [show n + 1 - j = (n - j) + 1 by omega]; exact choose2_succ (n - j)
      have hB : (n + 2 - j) * (n + 1 - j) / 2 = (n + 1 - j) * (n - j) / 2 + (n + 1 - j) := by
        rw [show n + 2 - j = (n - j + 1) + 1 by omega, show n + 1 - j = n - j + 1 by omega]
        simpa only [Nat.add_sub_cancel] using choose2_succ (n - j + 1)
      rw [hA, show (n + 2 - j) * (n + 1 - j) / 2 = (n - j) * (n - j - 1) / 2 + (2 * n + 1 - 2 * j) by omega,
        pow_add, pow_add]
      linear_combination qPochhammer (X : ℤ⟦X⟧) X (n + j) * (-1 : ℤ⟦X⟧) ^ (n + 1 - j) *
        (X : ℤ⟦X⟧) ^ ((n - j) * (n - j - 1) / 2) * baileyPair_fifth_gosper_poly (n := n) (j := j) (by omega)

/-- **Andrews (1986) Fifth-Order Bailey Pair (`a = q`, base `q`, `β_n = 1 / (-q; q)_n`)**:
proved via `bailey_inversion_of_constantCoeff_zero` and a 1-term Gosper telescoping certificate. -/
theorem baileyPair_fifth_q :
    IsBaileyPair (X : ℤ⟦X⟧) X
      (fun r ↦ (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧)) 1 * P_poly r)
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X n) 1) := by
  have hX : (X : ℤ⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnX : (-X : ℤ⟦X⟧).constantCoeff = 0 := by simp
  have hS_eq : ∀ n, ∑ j ∈ Finset.range (n + 1), baileyFifthT n j = P_poly n := fun n ↦ by
    induction n with
    | zero =>
      simp [baileyFifthT, P_poly_zero, invOfUnit_one_eq_one]
    | succ n ih =>
      have hSn_pad : (X : ℤ⟦X⟧) ^ (3 * n + 2) * ∑ j ∈ Finset.range (n + 1), baileyFifthT n j =
          ∑ j ∈ Finset.range (n + 2), if j ≤ n then (X : ℤ⟦X⟧) ^ (3 * n + 2) * baileyFifthT n j else 0 := by
        symm; rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hrec : ∑ j ∈ Finset.range (n + 2), baileyFifthT (n + 1) j -
          (X : ℤ⟦X⟧) ^ (3 * n + 2) * ∑ j ∈ Finset.range (n + 1), baileyFifthT n j =
          2 * (-1 : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ triNat (n + 1) := by
        rw [hSn_pad, ← Finset.sum_sub_distrib,
          Finset.sum_congr rfl fun j hj ↦ baileyFifth_gosper_step n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
          Finset.sum_range_sub']
        simp [baileyFifthG]
      linear_combination hrec + (X : ℤ⟦X⟧) ^ (3 * n + 2) * ih - P_poly_rec n
  refine (bailey_inversion_of_constantCoeff_zero hX hX _).congr_alpha fun r ↦ ?_
  rw [← pow_succ', ← hS_eq r]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [baileyFifthT, mul_assoc, invOfUnit_mul_invOfUnit
    (constantCoeff_qPochhammer_eq_one hX (r - j)) (constantCoeff_qPochhammer_eq_one hnX j)]

/-- **Andrews (1986) Fifth-Order Bailey Pair (`a = 1`, base `q`, `β_n = 1 / (-q; q)_n`)**:
immediate corollary of `baileyPair_fifth_q` via `isBaileyPair_a_of_a_mul_q`. -/
theorem baileyPair_fifth_one :
    IsBaileyPair (1 : ℤ⟦X⟧) X
      (fun r ↦ P_poly r - if r = 0 then 0 else (X : ℤ⟦X⟧) ^ (2 * r - 1) * P_poly (r - 1))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X n) 1) :=
  (isBaileyPair_a_of_a_mul_q (a := (1 : ℤ⟦X⟧)) (q := X) (P := P_poly)
    (by simp) PowerSeries.constantCoeff_X (by simpa [one_mul] using baileyPair_fifth_q)).congr_alpha
    fun r ↦ by simp

/-! ### Section 3: Hecke-Type Series for `(q; q)_\infty f₁(q)` and `(q; q)_\infty f₀(q)` -/

/-- `(q; q)_\infty f₁(q) = ∑_{n ≥ 0} (1 - q^{2n+1}) q^{n(n+1)} P_poly n`. -/
theorem eulerProd_mul_f1_5 :
    eulerProd ℤ * f1_5 ℤ =
      psSum fun n ↦ (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) * (X : ℤ⟦X⟧) ^ (n * (n + 1)) * P_poly n := by
  have hX : (X : ℤ⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have h1X : (1 - (X : ℤ⟦X⟧)).constantCoeff = 1 := by simp
  have hRHS := congrArg ((1 - (X : ℤ⟦X⟧)) * ·) (bailey_pair_limit hX baileyPair_fifth_q)
  rw [← mul_assoc, ← qPochhammerInf_shift hX, ← eulerProd,
    show psSum (fun k ↦ (X : ℤ⟦X⟧) ^ k * (X : ℤ⟦X⟧) ^ (k * k) * PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X k) 1) =
      f1_5 ℤ from psSum_congr fun k ↦ by rw [← pow_add, show k + k * k = k * (k + 1) by ring],
    ← psSum_mul_left (1 - (X : ℤ⟦X⟧)) fun r d hd ↦ by
      rw [← pow_add]; exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)] at hRHS
  rw [hRHS]
  refine psSum_congr fun r ↦ ?_
  rw [← pow_add, show r + r * r = r * (r + 1) by ring]
  linear_combination (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * (X : ℤ⟦X⟧) ^ (r * (r + 1)) * P_poly r *
    mul_invOfUnit_of_eq_one h1X

/-- `(q; q)_\infty f₀(q) = ∑_{n ≥ 0} (1 - q^{4n+2}) q^{n²} P_poly n`. -/
theorem eulerProd_mul_f0_5 :
    eulerProd ℤ * f0_5 ℤ =
      psSum fun n ↦ (1 - (X : ℤ⟦X⟧) ^ (4 * n + 2)) * (X : ℤ⟦X⟧) ^ (n * n) * P_poly n := by
  have hlim := bailey_pair_limit PowerSeries.constantCoeff_X baileyPair_fifth_one
  simp only [one_pow, one_mul] at hlim
  change eulerProd ℤ * f0_5 ℤ = _ at hlim
  have hord2 : ∀ r d, d < r →
      ((X : ℤ⟦X⟧) ^ (r * r) * (if r = 0 then 0 else (X : ℤ⟦X⟧) ^ (2 * r - 1) * P_poly (r - 1))).coeff d = 0 :=
    fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  rw [hlim, show psSum (fun r ↦ (X : ℤ⟦X⟧) ^ (r * r) *
        (P_poly r - if r = 0 then 0 else (X : ℤ⟦X⟧) ^ (2 * r - 1) * P_poly (r - 1))) =
      psSum (fun r ↦ (X : ℤ⟦X⟧) ^ (r * r) * P_poly r) -
      psSum (fun r ↦ (X : ℤ⟦X⟧) ^ (r * r) *
        (if r = 0 then 0 else (X : ℤ⟦X⟧) ^ (2 * r - 1) * P_poly (r - 1))) by
    rw [← psSum_sub]; exact psSum_congr fun r ↦ by ring,
    psSum_succ hord2, ite_eq_left rfl, mul_zero, zero_add, ← psSum_sub]
  refine psSum_congr fun r ↦ ?_
  rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel, show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
    ← mul_assoc, ← pow_add, show (r + 1) * (r + 1) + (2 * r + 1) = (4 * r + 2) + r * r by ring, pow_add]
  ring

/-! ### Section 4: Level-5 Theta Identity for Identity B -/

/-- Level-5 theta identity `f(-q) f(-q¹⁰) (ψ(q)² - q ψ(q⁵)²) = f(-q²) f(-q⁵)³` in `ℤ⟦X⟧`,
derived directly from `LN_p237_id01_cleared` and `LN_p237_id03_cleared`. -/
theorem psi_sq_sub_X_psi5_sq_int :
    eulerProd ℤ * eulerProdPow ℤ 10 *
        ((ramanujanPsi ℤ) ^ 2 - X * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2) =
      eulerProdPow ℤ 2 * (eulerProdPow ℤ 5) ^ 3 := by
  set G1 := rogersG ℤ; set H1 := rogersH ℤ
  set Gm := negSubst ℤ (rogersG ℤ); set Hm := negSubst ℤ (rogersH ℤ)
  set f1 := eulerProd ℤ; set fm := negSubst ℤ (eulerProd ℤ)
  set f2 := eulerProdPow ℤ 2; set f4 := eulerProdPow ℤ 4
  set f5 := eulerProdPow ℤ 5; set fm5 := negSubst ℤ (eulerProdPow ℤ 5)
  set f10 := eulerProdPow ℤ 10; set f20 := eulerProdPow ℤ 20
  set ψ2 := (ramanujanPsi ℤ).expand 2 (by decide)
  set ψ10 := (ramanujanPsi ℤ).expand 10 (by decide)
  have hsum : f2 * (G1 * Hm + Gm * H1) = 2 * ψ2 := by
    have hchi2 : (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * f4 = f2 := by
      simpa only [map_mul, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using
        congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanChi_mul_eulerProdPow_two ℤ)
    have hpsi2 : f2 * ψ2 = f4 ^ 2 := by
      simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using
        congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    have hid1 : ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * (G1 * Hm + Gm * H1) = 2 :=
      LN_p237_id01_cleared ℤ
    apply ((((isUnit_expand_iff ℤ (k := 2) (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2).mul
      ((isUnit_eulerProdPow ℤ (k := 4) (by decide)).pow 2)).mul_left_cancel
    linear_combination f4 ^ 2 * f2 * hid1 - 2 * f2 * hpsi2 -
      2 * ψ2 * (f2 + (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * f4) * hchi2
  have hdiff : f2 * (G1 * Hm - Gm * H1) = 2 * (X * ψ10) := LN_p237_id03_cleared ℤ
  have hprod : f2 ^ 2 * (G1 * H1) * (Gm * Hm) = ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2 := by
    have h4 : (4 : ℤ⟦X⟧) * (f2 ^ 2 * (G1 * H1) * (Gm * Hm)) = (4 : ℤ⟦X⟧) * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) := by
      linear_combination (f2 * (G1 * Hm + Gm * H1) + 2 * ψ2) * hsum -
        (f2 * (G1 * Hm - Gm * H1) + 2 * (X * ψ10)) * hdiff
    ext d; have hd := congrArg (PowerSeries.coeff d) h4
    rw [show (4 : ℤ⟦X⟧) = PowerSeries.C 4 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd; omega
  have hGH1 : G1 * H1 * f1 = f5 := rogersG_mul_rogersH_mul_eulerProd ℤ
  have hGHm : Gm * Hm * fm = fm5 := by simpa only [map_mul] using congrArg (negSubst ℤ) (rogersG_mul_rogersH_mul_eulerProd ℤ)
  have hf1m : f1 * fm * f4 = f2 ^ 3 := eulerProd_mul_negSubst_eulerProd ℤ
  have hf5m : f5 * fm5 * f20 = f10 ^ 3 := by
    have hfm5 : (negSubst ℤ (eulerProd ℤ)).expand 5 (by decide) = fm5 := by
      dsimp [fm5]; rw [eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
      exact (negSubst_expand_odd ℤ (k := 5) (by decide) ⟨2, rfl⟩ (eulerProd ℤ)).symm
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 4) (n := 5) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide), hfm5] using
      congrArg (PowerSeries.expand 5 (by decide)) (eulerProd_mul_negSubst_eulerProd ℤ)
  have hexp2 : f2 * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) = f4 * f10 ^ 3 := by
    apply ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2).mul_left_cancel
    linear_combination -f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) * hf1m - f1 * fm * f4 * f20 * hprod +
      f2 ^ 2 * f4 * Gm * Hm * fm * f20 * hGH1 + f2 ^ 2 * f4 * f5 * f20 * hGHm + f2 ^ 2 * f4 * hf5m
  refine expand_injective ℤ (by decide : (2 : ℕ) ≠ 0) ?_
  have hψ10 : ((ramanujanPsi ℤ).expand 5 (by decide)).expand 2 (by decide) = ψ10 :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simpa only [map_mul, map_sub, map_pow, PowerSeries.expand_X, f1, f2, f4, f5, f10, f20, ψ2,
    expand_eulerProdPow ℤ (m := 10) (n := 2) (by decide) (by decide),
    expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
    expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
    ← eulerProdPow_eq_expand ℤ (k := 2) (by decide), hψ10] using hexp2

end LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof
