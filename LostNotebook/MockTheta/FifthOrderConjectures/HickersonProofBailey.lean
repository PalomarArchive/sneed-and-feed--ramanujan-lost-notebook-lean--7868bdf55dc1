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
    rw [cNat_succ, ih, Finset.sum_range_succ']
    have h0term : (-1 : ℤ⟦X⟧) ^ 0 * (X : ℤ⟦X⟧) ^ (0 * 0 + 2 * 0 * (m + 1 - 0)) = 1 := by simp
    rw [h0term, mul_add, mul_add, mul_one]
    have hpow0 : (X : ℤ⟦X⟧) ^ (2 * m + 1) * ((-1 : ℤ⟦X⟧) ^ m * (X : ℤ⟦X⟧) ^ (m * m)) =
        -((-1 : ℤ⟦X⟧) ^ (m + 1) * (X : ℤ⟦X⟧) ^ ((m + 1) * (m + 1))) := by
      have hexp : 2 * m + 1 + m * m = (m + 1) * (m + 1) := by ring
      rw [pow_succ, ← hexp, pow_add]; ring
    have hsum : (X : ℤ⟦X⟧) ^ (2 * m + 1) *
        (2 * ∑ r ∈ Finset.range m, (-1 : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * r + 2 * r * (m - r))) =
        -(2 * ∑ r ∈ Finset.range m,
          (-1 : ℤ⟦X⟧) ^ (r + 1) * (X : ℤ⟦X⟧) ^ ((r + 1) * (r + 1) + 2 * (r + 1) * (m + 1 - (r + 1)))) := by
      rw [show (X : ℤ⟦X⟧) ^ (2 * m + 1) * (2 * ∑ r ∈ Finset.range m,
            (-1 : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * r + 2 * r * (m - r))) =
          -(2 * ∑ r ∈ Finset.range m,
            -(((X : ℤ⟦X⟧) ^ (2 * m + 1)) *
              ((-1 : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * r + 2 * r * (m - r))))) by
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring]
      congr 2
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < m := Finset.mem_range.mp hr
      have hexp : 2 * m + 1 + (r * r + 2 * r * (m - r)) =
          (r + 1) * (r + 1) + 2 * (r + 1) * (m + 1 - (r + 1)) := by
        have hsub : m + 1 - (r + 1) = m - r := by omega
        rw [hsub]
        zify [le_of_lt hrlt]; ring
      rw [pow_succ, ← hexp, pow_add]; ring
    rw [hpow0, hsum]; ring

/-- Scaled partial-theta polynomial `P_poly n = (-1)^n X^{n(n+1)/2} cNat n`. -/
noncomputable def P_poly (n : ℕ) : ℤ⟦X⟧ :=
  (-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ triNat n * cNat n

lemma P_poly_zero : P_poly 0 = 1 := by simp [P_poly, triNat, cNat_zero]

lemma P_poly_rec (n : ℕ) :
    P_poly (n + 1) - (X : ℤ⟦X⟧) ^ (3 * n + 2) * P_poly n =
      2 * (-1 : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ triNat (n + 1) := by
  unfold P_poly
  rw [cNat_succ]
  have htri : triNat (n + 1) = triNat n + (n + 1) := by
    have h1 := two_mul_triNat (n + 1); have h2 := two_mul_triNat n; nlinarith
  have hexp : triNat (n + 1) + (2 * n + 1) = (3 * n + 2) + triNat n := by omega
  have hterm : (-1 : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ triNat (n + 1) *
      ((X : ℤ⟦X⟧) ^ (2 * n + 1) * cNat n) =
      -((X : ℤ⟦X⟧) ^ (3 * n + 2) * ((-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ triNat n * cNat n)) := by
    calc (-1 : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ triNat (n + 1) *
          ((X : ℤ⟦X⟧) ^ (2 * n + 1) * cNat n)
        = (-1 : ℤ⟦X⟧) ^ (n + 1) * ((X : ℤ⟦X⟧) ^ triNat (n + 1) * (X : ℤ⟦X⟧) ^ (2 * n + 1)) * cNat n := by ring
      _ = (-1 : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ ((3 * n + 2) + triNat n) * cNat n := by
            rw [← pow_add, hexp]
      _ = _ := by rw [pow_succ, pow_add]; ring
  rw [mul_sub, hterm]; ring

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
  have h1 := two_mul_choose2 (k + 1)
  have h2 := two_mul_choose2 k
  simp only [Nat.add_sub_cancel] at h1
  cases k with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel] at h2 ⊢
    nlinarith

private lemma baileyPair_fifth_gosper_poly {n j : ℕ} (hj : 1 ≤ j) (hlt : j ≤ n) :
    (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * (X : ℤ⟦X⟧) ^ (n - j) +
      (1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (X : ℤ⟦X⟧) ^ (3 * n + 2) =
    (1 + (X : ℤ⟦X⟧) ^ j) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) * (X : ℤ⟦X⟧) ^ (2 * n + 1 - 2 * j) +
      (1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) *
        (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * (X : ℤ⟦X⟧) ^ (n - j) := by
  have h1 : (X : ℤ⟦X⟧) ^ (n + j + 1) * (X : ℤ⟦X⟧) ^ (n - j) =
      (X : ℤ⟦X⟧) ^ (2 * n + 1) := by rw [← pow_add]; congr 1; omega
  have h2 : (X : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ (3 * n + 2) =
      (X : ℤ⟦X⟧) ^ (4 * n + 3 - j) := by rw [← pow_add]; congr 1; omega
  have h3 : (X : ℤ⟦X⟧) ^ j * (X : ℤ⟦X⟧) ^ (2 * n + 1 - 2 * j) =
      (X : ℤ⟦X⟧) ^ (2 * n + 1 - j) := by rw [← pow_add]; congr 1; omega
  have h4 : (X : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ (2 * n + 1 - 2 * j) =
      (X : ℤ⟦X⟧) ^ (3 * n + 2 - 2 * j) := by rw [← pow_add]; congr 1; omega
  have h5 : (X : ℤ⟦X⟧) ^ j * (X : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ (2 * n + 1 - 2 * j) =
      (X : ℤ⟦X⟧) ^ (3 * n + 2 - j) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have h6 : (X : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ (n - j) =
      (X : ℤ⟦X⟧) ^ (2 * n + 1 - 2 * j) := by rw [← pow_add]; congr 1; omega
  have h7 : (X : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ (n - j) =
      (X : ℤ⟦X⟧) ^ (2 * n + 1 - j) := by rw [← pow_add]; congr 1; omega
  have h8 : (X : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ (n - j) =
      (X : ℤ⟦X⟧) ^ (3 * n + 2 - 2 * j) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have h9 : (X : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ (n + j + 1) * (X : ℤ⟦X⟧) ^ (n - j) =
      (X : ℤ⟦X⟧) ^ (3 * n + 2 - j) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have h10 : (X : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ (n + j + 1) * (X : ℤ⟦X⟧) ^ (n - j) =
      (X : ℤ⟦X⟧) ^ (3 * n + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have h11 : (X : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ (n + 1) *
      (X : ℤ⟦X⟧) ^ (n + j + 1) * (X : ℤ⟦X⟧) ^ (n - j) =
      (X : ℤ⟦X⟧) ^ (4 * n + 3 - j) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  calc (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * (X : ℤ⟦X⟧) ^ (n - j) +
        (1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (X : ℤ⟦X⟧) ^ (3 * n + 2)
      = (X : ℤ⟦X⟧) ^ (n - j) - (X : ℤ⟦X⟧) ^ (n + j + 1) * (X : ℤ⟦X⟧) ^ (n - j) +
        (X : ℤ⟦X⟧) ^ (3 * n + 2) - (X : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ (3 * n + 2) := by ring
    _ = (X : ℤ⟦X⟧) ^ (n - j) - (X : ℤ⟦X⟧) ^ (2 * n + 1) +
        (X : ℤ⟦X⟧) ^ (3 * n + 2) - (X : ℤ⟦X⟧) ^ (4 * n + 3 - j) := by rw [h1, h2]
    _ = ((X : ℤ⟦X⟧) ^ (2 * n + 1 - 2 * j) + (X : ℤ⟦X⟧) ^ (2 * n + 1 - j) -
          (X : ℤ⟦X⟧) ^ (3 * n + 2 - 2 * j) - (X : ℤ⟦X⟧) ^ (3 * n + 2 - j)) +
        ((X : ℤ⟦X⟧) ^ (n - j) - (X : ℤ⟦X⟧) ^ (2 * n + 1 - 2 * j) - (X : ℤ⟦X⟧) ^ (2 * n + 1 - j) +
          (X : ℤ⟦X⟧) ^ (3 * n + 2 - 2 * j) - (X : ℤ⟦X⟧) ^ (2 * n + 1) +
          (X : ℤ⟦X⟧) ^ (3 * n + 2 - j) + (X : ℤ⟦X⟧) ^ (3 * n + 2) -
          (X : ℤ⟦X⟧) ^ (4 * n + 3 - j)) := by ring
    _ = ((X : ℤ⟦X⟧) ^ (2 * n + 1 - 2 * j) + (X : ℤ⟦X⟧) ^ j * (X : ℤ⟦X⟧) ^ (2 * n + 1 - 2 * j) -
          (X : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ (2 * n + 1 - 2 * j) -
          (X : ℤ⟦X⟧) ^ j * (X : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ (2 * n + 1 - 2 * j)) +
        ((X : ℤ⟦X⟧) ^ (n - j) - (X : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ (n - j) -
          (X : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ (n - j) +
          (X : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ (n - j) -
          (X : ℤ⟦X⟧) ^ (n + j + 1) * (X : ℤ⟦X⟧) ^ (n - j) +
          (X : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ (n + j + 1) * (X : ℤ⟦X⟧) ^ (n - j) +
          (X : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ (n + j + 1) * (X : ℤ⟦X⟧) ^ (n - j) -
          (X : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ (n + 1) *
            (X : ℤ⟦X⟧) ^ (n + j + 1) * (X : ℤ⟦X⟧) ^ (n - j)) := by
        rw [h3, h4, h5, h6, h7, h8, h1, h9, h10, h11]
    _ = _ := by ring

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
  have hX : (X : ℤ⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnX : (-X : ℤ⟦X⟧).constantCoeff = 0 := by simp
  have hD_cc : (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) *
      qPochhammer (-X : ℤ⟦X⟧) X j).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hX, constantCoeff_qPochhammer_eq_one hnX]
  apply (isUnit_of_constantCoeff_eq_one hD_cc).mul_right_cancel
  have hinvD := invOfUnit_mul_of_eq_one hD_cc
  rw [sub_mul, sub_mul]
  have hT1 : baileyFifthT (n + 1) j * (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) *
        qPochhammer (-X : ℤ⟦X⟧) X j) =
      (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * qPochhammer (X : ℤ⟦X⟧) X (n + j) *
        (-1 : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ ((n + 1 - j) * (n - j) / 2) := by
    unfold baileyFifthT
    have h1 : n + 1 + j = (n + j) + 1 := by omega
    have h2 : n + 1 - j - 1 = n - j := by omega
    rw [h1, h2, qPochhammer_self_succ_Z]
    calc _ = (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * qPochhammer (X : ℤ⟦X⟧) X (n + j) *
            (-1 : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ ((n + 1 - j) * (n - j) / 2) *
            (PowerSeries.invOfUnit
                (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) * qPochhammer (-X : ℤ⟦X⟧) X j) 1 *
              (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) * qPochhammer (-X : ℤ⟦X⟧) X j)) := by ring
      _ = _ := by rw [hinvD, mul_one]
  have hT2 : (if j ≤ n then (X : ℤ⟦X⟧) ^ (3 * n + 2) * baileyFifthT n j else 0) *
        (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) * qPochhammer (-X : ℤ⟦X⟧) X j) =
      -(1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (X : ℤ⟦X⟧) ^ (3 * n + 2) *
        qPochhammer (X : ℤ⟦X⟧) X (n + j) * (-1 : ℤ⟦X⟧) ^ (n + 1 - j) *
        (X : ℤ⟦X⟧) ^ ((n - j) * (n - j - 1) / 2) := by
    by_cases hle : j ≤ n
    · rw [ite_eq_left hle]
      unfold baileyFifthT
      have hD' : (qPochhammer (X : ℤ⟦X⟧) X (n - j) *
          qPochhammer (-X : ℤ⟦X⟧) X j).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hX, constantCoeff_qPochhammer_eq_one hnX]
      have hinv' := invOfUnit_mul_of_eq_one hD'
      have hqsplit : qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) =
          qPochhammer (X : ℤ⟦X⟧) X (n - j) * (1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) := by
        have hs : n + 1 - j = (n - j) + 1 := by omega
        conv_lhs => rw [hs]
        rw [qPochhammer_self_succ_Z, ← hs]
      have hsgn : (-1 : ℤ⟦X⟧) ^ (n - j) = -((-1 : ℤ⟦X⟧) ^ (n + 1 - j)) := by
        have hs : n + 1 - j = (n - j) + 1 := by omega
        rw [hs, pow_succ]; ring
      rw [hqsplit, hsgn]
      calc _ = -(1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (X : ℤ⟦X⟧) ^ (3 * n + 2) *
              qPochhammer (X : ℤ⟦X⟧) X (n + j) * (-1 : ℤ⟦X⟧) ^ (n + 1 - j) *
              (X : ℤ⟦X⟧) ^ ((n - j) * (n - j - 1) / 2) *
              (PowerSeries.invOfUnit
                  (qPochhammer (X : ℤ⟦X⟧) X (n - j) * qPochhammer (-X : ℤ⟦X⟧) X j) 1 *
                (qPochhammer (X : ℤ⟦X⟧) X (n - j) * qPochhammer (-X : ℤ⟦X⟧) X j)) := by ring
        _ = _ := by rw [hinv', mul_one]
    · have hjn : j = n + 1 := by omega
      subst hjn; simp
  have hGsucc : baileyFifthG n (j + 1) * (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) *
        qPochhammer (-X : ℤ⟦X⟧) X j) =
      -(1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) *
        (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * qPochhammer (X : ℤ⟦X⟧) X (n + j) *
        (-1 : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ ((n + 1 - j) * (n - j) / 2) := by
    unfold baileyFifthG
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    by_cases hle : j + 1 ≤ n + 1
    · rw [ite_eq_left hle]
      have h1 : n + 1 - (j + 1) = n - j := by omega
      have h2 : n + 2 - (j + 1) = n + 1 - j := by omega
      have h3 : n + (j + 1) = (n + j) + 1 := by omega
      have h4 : j + 1 - 1 = j := by omega
      rw [h1, h2, h3, h4, qPochhammer_self_succ_Z]
      have hD' : (qPochhammer (X : ℤ⟦X⟧) X (n - j) *
          qPochhammer (-X : ℤ⟦X⟧) X j).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hX, constantCoeff_qPochhammer_eq_one hnX]
      have hinv' := invOfUnit_mul_of_eq_one hD'
      have hqsplit : qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) =
          qPochhammer (X : ℤ⟦X⟧) X (n - j) * (1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) := by
        have hs : n + 1 - j = (n - j) + 1 := by omega
        conv_lhs => rw [hs]
        rw [qPochhammer_self_succ_Z, ← hs]
      have hsgn : (-1 : ℤ⟦X⟧) ^ (n - j) = -((-1 : ℤ⟦X⟧) ^ (n + 1 - j)) := by
        have hs : n + 1 - j = (n - j) + 1 := by omega
        rw [hs, pow_succ]; ring
      rw [hqsplit, hsgn]
      calc _ = -(1 - (X : ℤ⟦X⟧) ^ (n + 1 - j)) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) *
              (1 - (X : ℤ⟦X⟧) ^ (n + j + 1)) * qPochhammer (X : ℤ⟦X⟧) X (n + j) *
              (-1 : ℤ⟦X⟧) ^ (n + 1 - j) * (X : ℤ⟦X⟧) ^ ((n + 1 - j) * (n - j) / 2) *
              (PowerSeries.invOfUnit
                  (qPochhammer (X : ℤ⟦X⟧) X (n - j) * qPochhammer (-X : ℤ⟦X⟧) X j) 1 *
                (qPochhammer (X : ℤ⟦X⟧) X (n - j) * qPochhammer (-X : ℤ⟦X⟧) X j)) := by ring
        _ = _ := by rw [hinv', mul_one]
    · have hjn : j = n + 1 := by omega
      subst hjn; simp
  rw [hT1, hT2, hGsucc]
  by_cases hj0 : j = 0
  · subst hj0
    unfold baileyFifthG
    rw [ite_eq_left rfl]
    simp only [Nat.sub_zero, add_zero, qPochhammer_zero, mul_one]
    rw [qPochhammer_self_succ_Z]
    have he1 : (n + 1) * n / 2 = n * (n - 1) / 2 + n := choose2_succ n
    have he2 : triNat (n + 1) = (n + 1) * n / 2 + (n + 1) := by
      have h1 := two_mul_triNat (n + 1); have h2 := two_mul_choose2 (n + 1)
      simp only [Nat.add_sub_cancel] at h2; nlinarith
    have hexpA : 3 * n + 2 + n * (n - 1) / 2 = (n + 1) * n / 2 + (2 * n + 2) := by omega
    have hX1 : (X : ℤ⟦X⟧) ^ (3 * n + 2) * (X : ℤ⟦X⟧) ^ (n * (n - 1) / 2) =
        (X : ℤ⟦X⟧) ^ ((n + 1) * n / 2) * ((X : ℤ⟦X⟧) ^ (n + 1)) ^ 2 := by
      rw [← pow_add, hexpA, pow_add, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring]
    have hX2 : (X : ℤ⟦X⟧) ^ triNat (n + 1) =
        (X : ℤ⟦X⟧) ^ ((n + 1) * n / 2) * (X : ℤ⟦X⟧) ^ (n + 1) := by
      rw [he2, pow_add]
    calc (1 - (X : ℤ⟦X⟧) ^ (n + 1)) * qPochhammer (X : ℤ⟦X⟧) X n *
          (-1 : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ ((n + 1) * n / 2) -
        -(1 - (X : ℤ⟦X⟧) ^ (n + 1)) * (X : ℤ⟦X⟧) ^ (3 * n + 2) *
          qPochhammer (X : ℤ⟦X⟧) X n * (-1 : ℤ⟦X⟧) ^ (n + 1) *
          (X : ℤ⟦X⟧) ^ (n * (n - 1) / 2)
        = (1 - (X : ℤ⟦X⟧) ^ (n + 1)) * qPochhammer (X : ℤ⟦X⟧) X n *
            (-1 : ℤ⟦X⟧) ^ (n + 1) *
            ((X : ℤ⟦X⟧) ^ ((n + 1) * n / 2) +
              (X : ℤ⟦X⟧) ^ (3 * n + 2) * (X : ℤ⟦X⟧) ^ (n * (n - 1) / 2)) := by ring
      _ = (1 - (X : ℤ⟦X⟧) ^ (n + 1)) * qPochhammer (X : ℤ⟦X⟧) X n *
            (-1 : ℤ⟦X⟧) ^ (n + 1) *
            ((X : ℤ⟦X⟧) ^ ((n + 1) * n / 2) * (1 + ((X : ℤ⟦X⟧) ^ (n + 1)) ^ 2)) := by
            rw [hX1]; ring
      _ = 2 * (-1 : ℤ⟦X⟧) ^ (n + 1) * ((X : ℤ⟦X⟧) ^ ((n + 1) * n / 2) * (X : ℤ⟦X⟧) ^ (n + 1)) *
            (qPochhammer (X : ℤ⟦X⟧) X n * (1 - (X : ℤ⟦X⟧) ^ (n + 1))) -
          -(1 - (X : ℤ⟦X⟧) ^ (n + 1)) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) *
            (1 - (X : ℤ⟦X⟧) ^ (n + 1)) * qPochhammer (X : ℤ⟦X⟧) X n *
            (-1 : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ ((n + 1) * n / 2) := by ring
      _ = _ := by rw [← hX2]
  · have hGj : baileyFifthG n j * (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) *
          qPochhammer (-X : ℤ⟦X⟧) X j) =
        (1 + (X : ℤ⟦X⟧) ^ j) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) *
          qPochhammer (X : ℤ⟦X⟧) X (n + j) * (-1 : ℤ⟦X⟧) ^ (n + 1 - j) *
          (X : ℤ⟦X⟧) ^ ((n + 2 - j) * (n + 1 - j) / 2) := by
      unfold baileyFifthG
      rw [ite_eq_right hj0, ite_eq_left hjle]
      have hD' : (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) *
          qPochhammer (-X : ℤ⟦X⟧) X (j - 1)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hX, constantCoeff_qPochhammer_eq_one hnX]
      have hinv' := invOfUnit_mul_of_eq_one hD'
      have hnsplit : qPochhammer (-X : ℤ⟦X⟧) X j =
          qPochhammer (-X : ℤ⟦X⟧) X (j - 1) * (1 + (X : ℤ⟦X⟧) ^ j) := by
        have hs : j = (j - 1) + 1 := by omega
        conv_lhs => rw [hs]
        rw [qPochhammer_neg_succ_Z, ← hs]
      rw [hnsplit]
      calc _ = (1 + (X : ℤ⟦X⟧) ^ j) * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) *
              qPochhammer (X : ℤ⟦X⟧) X (n + j) * (-1 : ℤ⟦X⟧) ^ (n + 1 - j) *
              (X : ℤ⟦X⟧) ^ ((n + 2 - j) * (n + 1 - j) / 2) *
              (PowerSeries.invOfUnit
                  (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) * qPochhammer (-X : ℤ⟦X⟧) X (j - 1)) 1 *
                (qPochhammer (X : ℤ⟦X⟧) X (n + 1 - j) * qPochhammer (-X : ℤ⟦X⟧) X (j - 1))) := by ring
        _ = _ := by rw [hinv', mul_one]
    rw [hGj]
    by_cases hjn : j = n + 1
    · subst hjn
      simp only [Nat.sub_self, pow_zero, sub_self, neg_zero, zero_mul, mul_zero,
        Nat.zero_div, mul_one, sub_zero, show n - (n + 1) = 0 by omega]
      have hexp : n + (n + 1) + 1 = (n + 1) + (n + 1) := by omega
      rw [hexp, pow_add]; ring
    · have hlt : j ≤ n := by omega
      have hA : (n + 1 - j) * (n - j) / 2 = (n - j) * (n - j - 1) / 2 + (n - j) := by
        rw [show n + 1 - j = (n - j) + 1 by omega]
        exact choose2_succ (n - j)
      have hB : (n + 2 - j) * (n + 1 - j) / 2 =
          (n + 1 - j) * (n - j) / 2 + (n + 1 - j) := by
        rw [show n + 2 - j = (n - j + 1) + 1 by omega, show n + 1 - j = n - j + 1 by omega]
        simpa only [Nat.add_sub_cancel] using choose2_succ (n - j + 1)
      have hC : (n + 2 - j) * (n + 1 - j) / 2 =
          (n - j) * (n - j - 1) / 2 + (2 * n + 1 - 2 * j) := by omega
      rw [hA, hC, pow_add, pow_add]
      have hpoly := baileyPair_fifth_gosper_poly (n := n) (j := j) (by omega) hlt
      linear_combination
        qPochhammer (X : ℤ⟦X⟧) X (n + j) * (-1 : ℤ⟦X⟧) ^ (n + 1 - j) *
          (X : ℤ⟦X⟧) ^ ((n - j) * (n - j - 1) / 2) * hpoly

/-- **Andrews (1986) Fifth-Order Bailey Pair (`a = q`, base `q`, `β_n = 1 / (-q; q)_n`)**:
proved via `bailey_inversion_of_constantCoeff_zero` and a 1-term Gosper telescoping certificate. -/
theorem baileyPair_fifth_q :
    IsBaileyPair (X : ℤ⟦X⟧) X
      (fun r ↦ (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧)) 1 * P_poly r)
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X n) 1) := by
  have hX : (X : ℤ⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnX : (-X : ℤ⟦X⟧).constantCoeff = 0 := by simp
  have hbase := bailey_inversion_of_constantCoeff_zero hX hX
    (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X n) 1)
  have hS_eq : ∀ n, ∑ j ∈ Finset.range (n + 1), baileyFifthT n j = P_poly n := by
    intro n
    induction n with
    | zero =>
      rw [show (0 : ℕ) + 1 = 1 by rfl, Finset.range_one, Finset.sum_singleton, P_poly_zero]
      unfold baileyFifthT
      simp only [Nat.sub_zero, add_zero, pow_zero, zero_mul, Nat.zero_div, mul_one,
        qPochhammer_zero, invOfUnit_one_eq_one]
    | succ n ih =>
      have hSn_pad : (X : ℤ⟦X⟧) ^ (3 * n + 2) * ∑ j ∈ Finset.range (n + 1), baileyFifthT n j =
          ∑ j ∈ Finset.range (n + 2),
            if j ≤ n then (X : ℤ⟦X⟧) ^ (3 * n + 2) * baileyFifthT n j else 0 := by
        symm
        rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      have hrec : ∑ j ∈ Finset.range (n + 2), baileyFifthT (n + 1) j -
          (X : ℤ⟦X⟧) ^ (3 * n + 2) * ∑ j ∈ Finset.range (n + 1), baileyFifthT n j =
          2 * (-1 : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ triNat (n + 1) := by
        rw [hSn_pad, ← Finset.sum_sub_distrib]
        have htele : ∀ j ∈ Finset.range (n + 2),
            baileyFifthT (n + 1) j -
              (if j ≤ n then (X : ℤ⟦X⟧) ^ (3 * n + 2) * baileyFifthT n j else 0) =
              baileyFifthG n j - baileyFifthG n (j + 1) := fun j hj ↦
          baileyFifth_gosper_step n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        rw [Finset.sum_congr rfl htele, Finset.sum_range_sub']
        have hG0 : baileyFifthG n 0 =
            2 * (-1 : ℤ⟦X⟧) ^ (n + 1) * (X : ℤ⟦X⟧) ^ triNat (n + 1) := by
          unfold baileyFifthG; rw [ite_eq_left rfl]
        have hGtop : baileyFifthG n (n + 2) = 0 := by
          unfold baileyFifthG
          rw [ite_eq_right (by omega : n + 2 ≠ 0), ite_eq_right (by omega : ¬ n + 2 ≤ n + 1)]
        rw [hG0, hGtop, sub_zero]
      have hp := P_poly_rec n
      linear_combination hrec + (X : ℤ⟦X⟧) ^ (3 * n + 2) * ih - hp
  refine hbase.congr_alpha fun r ↦ ?_
  rw [← pow_succ', ← hS_eq r]
  refine congrArg (((1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧)) 1) * ·) ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold baileyFifthT
  have h1 : (qPochhammer (X : ℤ⟦X⟧) X (r - j)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one hX (r - j)
  have h2 : (qPochhammer (-X : ℤ⟦X⟧) X j).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one hnX j
  rw [mul_assoc, invOfUnit_mul_invOfUnit h1 h2]

/-- **Andrews (1986) Fifth-Order Bailey Pair (`a = 1`, base `q`, `β_n = 1 / (-q; q)_n`)**:
immediate corollary of `baileyPair_fifth_q` via `isBaileyPair_a_of_a_mul_q`. -/
theorem baileyPair_fifth_one :
    IsBaileyPair (1 : ℤ⟦X⟧) X
      (fun r ↦ P_poly r - if r = 0 then 0 else (X : ℤ⟦X⟧) ^ (2 * r - 1) * P_poly (r - 1))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X n) 1) := by
  have h := isBaileyPair_a_of_a_mul_q (a := (1 : ℤ⟦X⟧)) (q := X) (P := P_poly)
    (by simp) PowerSeries.constantCoeff_X (by simpa [one_mul] using baileyPair_fifth_q)
  exact h.congr_alpha fun r ↦ by simp

/-! ### Section 3: Hecke-Type Series for `(q; q)_\infty f₁(q)` and `(q; q)_\infty f₀(q)` -/

/-- `(q; q)_\infty f₁(q) = ∑_{n ≥ 0} (1 - q^{2n+1}) q^{n(n+1)} P_poly n`. -/
theorem eulerProd_mul_f1_5 :
    eulerProd ℤ * f1_5 ℤ =
      psSum fun n ↦ (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) * (X : ℤ⟦X⟧) ^ (n * (n + 1)) * P_poly n := by
  have hX : (X : ℤ⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hlim := bailey_pair_limit hX baileyPair_fifth_q
  have h1X : (1 - (X : ℤ⟦X⟧)).constantCoeff = 1 := by simp
  have hmul : (1 - (X : ℤ⟦X⟧)) * qPochhammerInf ((X : ℤ⟦X⟧) * X) X = eulerProd ℤ := by
    rw [eulerProd, ← qPochhammerInf_shift hX]
  have hLHS : (1 - (X : ℤ⟦X⟧)) *
      (qPochhammerInf ((X : ℤ⟦X⟧) * X) X *
        psSum fun k ↦ (X : ℤ⟦X⟧) ^ k * (X : ℤ⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X k) 1) =
      eulerProd ℤ * f1_5 ℤ := by
    rw [← mul_assoc, hmul]; congr 1
    unfold f1_5
    refine psSum_congr fun k ↦ ?_
    rw [← pow_add, show k + k * k = k * (k + 1) by ring]
  have hord : ∀ r d, d < r →
      ((X : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * r) *
        ((1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧)) 1 * P_poly r)).coeff d = 0 := by
    intro r d hd
    have hre : (X : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * r) *
        ((1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧)) 1 * P_poly r) =
        (X : ℤ⟦X⟧) ^ (r + r * r) *
          ((1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧)) 1 * P_poly r) := by
      rw [← pow_add]
    rw [hre]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  have hRHS := congrArg ((1 - (X : ℤ⟦X⟧)) * ·) hlim
  rw [hLHS, ← psSum_mul_left (1 - (X : ℤ⟦X⟧)) hord] at hRHS
  rw [hRHS]
  refine psSum_congr fun r ↦ ?_
  have hinv := mul_invOfUnit_of_eq_one h1X
  calc (1 - (X : ℤ⟦X⟧)) * ((X : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * r) *
          ((1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧)) 1 * P_poly r))
      = (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * ((X : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * r)) * P_poly r *
          ((1 - (X : ℤ⟦X⟧)) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧)) 1) := by ring
    _ = _ := by rw [hinv, mul_one, ← pow_add, show r + r * r = r * (r + 1) by ring]

/-- `(q; q)_\infty f₀(q) = ∑_{n ≥ 0} (1 - q^{4n+2}) q^{n²} P_poly n`. -/
theorem eulerProd_mul_f0_5 :
    eulerProd ℤ * f0_5 ℤ =
      psSum fun n ↦ (1 - (X : ℤ⟦X⟧) ^ (4 * n + 2)) * (X : ℤ⟦X⟧) ^ (n * n) * P_poly n := by
  have hX : (X : ℤ⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hlim := bailey_pair_limit hX baileyPair_fifth_one
  simp only [one_pow, one_mul] at hlim
  have hLHS : qPochhammerInf (X : ℤ⟦X⟧) X *
      psSum (fun k ↦ (X : ℤ⟦X⟧) ^ (k * k) * PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X k) 1) =
      eulerProd ℤ * f0_5 ℤ := rfl
  rw [hLHS] at hlim
  rw [hlim]
  have hord1 : ∀ r d, d < r → ((X : ℤ⟦X⟧) ^ (r * r) * P_poly r).coeff d = 0 :=
    fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  have hord2 : ∀ r d, d < r →
      ((X : ℤ⟦X⟧) ^ (r * r) * (if r = 0 then 0 else (X : ℤ⟦X⟧) ^ (2 * r - 1) * P_poly (r - 1))).coeff d = 0 :=
    fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  have hsplit : psSum (fun r ↦ (X : ℤ⟦X⟧) ^ (r * r) *
        (P_poly r - if r = 0 then 0 else (X : ℤ⟦X⟧) ^ (2 * r - 1) * P_poly (r - 1))) =
      psSum (fun r ↦ (X : ℤ⟦X⟧) ^ (r * r) * P_poly r) -
      psSum (fun r ↦ (X : ℤ⟦X⟧) ^ (r * r) *
        (if r = 0 then 0 else (X : ℤ⟦X⟧) ^ (2 * r - 1) * P_poly (r - 1))) := by
    rw [← psSum_sub]
    refine psSum_congr fun r ↦ by ring
  rw [hsplit, psSum_succ hord2, ite_eq_left rfl, mul_zero, zero_add, ← psSum_sub]
  refine psSum_congr fun r ↦ ?_
  rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel, show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
  have hexp : (r + 1) * (r + 1) + (2 * r + 1) = (4 * r + 2) + r * r := by ring
  calc (X : ℤ⟦X⟧) ^ (r * r) * P_poly r -
        (X : ℤ⟦X⟧) ^ ((r + 1) * (r + 1)) * ((X : ℤ⟦X⟧) ^ (2 * r + 1) * P_poly r)
      = (X : ℤ⟦X⟧) ^ (r * r) * P_poly r -
        ((X : ℤ⟦X⟧) ^ ((r + 1) * (r + 1)) * (X : ℤ⟦X⟧) ^ (2 * r + 1)) * P_poly r := by ring
    _ = (X : ℤ⟦X⟧) ^ (r * r) * P_poly r -
        (X : ℤ⟦X⟧) ^ ((4 * r + 2) + r * r) * P_poly r := by rw [← pow_add, hexp]
    _ = _ := by rw [pow_add]; ring

/-! ### Section 4: Level-5 Theta Identity for Identity B -/

/-- Level-5 theta identity `f(-q) f(-q¹⁰) (ψ(q)² - q ψ(q⁵)²) = f(-q²) f(-q⁵)³` in `ℤ⟦X⟧`,
derived directly from `LN_p237_id01_cleared` and `LN_p237_id03_cleared`. -/
theorem psi_sq_sub_X_psi5_sq_int :
    eulerProd ℤ * eulerProdPow ℤ 10 *
        ((ramanujanPsi ℤ) ^ 2 - X * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2) =
      eulerProdPow ℤ 2 * (eulerProdPow ℤ 5) ^ 3 := by
  set G1 := rogersG ℤ
  set H1 := rogersH ℤ
  set Gm := negSubst ℤ (rogersG ℤ)
  set Hm := negSubst ℤ (rogersH ℤ)
  set f1 := eulerProd ℤ
  set fm := negSubst ℤ (eulerProd ℤ)
  set f2 := eulerProdPow ℤ 2
  set f4 := eulerProdPow ℤ 4
  set f5 := eulerProdPow ℤ 5
  set fm5 := negSubst ℤ (eulerProdPow ℤ 5)
  set f10 := eulerProdPow ℤ 10
  set f20 := eulerProdPow ℤ 20
  set ψ2 := (ramanujanPsi ℤ).expand 2 (by decide)
  set ψ10 := (ramanujanPsi ℤ).expand 10 (by decide)
  have hsum : f2 * (G1 * Hm + Gm * H1) = 2 * ψ2 := by
    have hid1 := LN_p237_id01_cleared ℤ
    have hchi2 : (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * f4 = f2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanChi_mul_eulerProdPow_two ℤ)
      simpa only [map_mul, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
    have hpsi2 : f2 * ψ2 = f4 ^ 2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
      simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
    have hu : IsUnit (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * f4 ^ 2) :=
      (((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2).mul
        ((isUnit_eulerProdPow ℤ (k := 4) (by decide)).pow 2)
    apply hu.mul_left_cancel
    calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * f4 ^ 2 *
            (f2 * (G1 * Hm + Gm * H1))
        = (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * (G1 * Hm + Gm * H1)) *
            (f4 ^ 2 * f2) := by ring
      _ = 2 * (f4 ^ 2 * f2) := by rw [hid1]
      _ = 2 * ((f2 * ψ2) * f2) := by rw [← hpsi2]
      _ = 2 * f2 ^ 2 * ψ2 := by ring
      _ = 2 * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * f4) ^ 2 * ψ2 := by rw [hchi2]
      _ = ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * f4 ^ 2 * (2 * ψ2) := by ring
  have hdiff : f2 * (G1 * Hm - Gm * H1) = 2 * (X * ψ10) := LN_p237_id03_cleared ℤ
  have hprod4 : (4 : ℤ⟦X⟧) * (f2 ^ 2 * (G1 * H1) * (Gm * Hm)) =
      (4 : ℤ⟦X⟧) * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) := by
    have hsq1 := congrArg (· ^ 2) hsum
    have hsq2 := congrArg (· ^ 2) hdiff
    have hsub : (f2 * (G1 * Hm + Gm * H1)) ^ 2 - (f2 * (G1 * Hm - Gm * H1)) ^ 2 =
        (2 * ψ2) ^ 2 - (2 * (X * ψ10)) ^ 2 := by rw [hsq1, hsq2]
    linear_combination hsub
  have hprod : f2 ^ 2 * (G1 * H1) * (Gm * Hm) = ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2 := by
    ext d
    have hd := congrArg (PowerSeries.coeff d) hprod4
    rw [show (4 : ℤ⟦X⟧) = PowerSeries.C 4 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
    omega
  have hGH1 : G1 * H1 * f1 = f5 := rogersG_mul_rogersH_mul_eulerProd ℤ
  have hGHm : Gm * Hm * fm = fm5 := by
    have h := congrArg (negSubst ℤ) (rogersG_mul_rogersH_mul_eulerProd ℤ)
    simpa only [map_mul] using h
  have hf1m : f1 * fm * f4 = f2 ^ 3 := eulerProd_mul_negSubst_eulerProd ℤ
  have hf5m : f5 * fm5 * f20 = f10 ^ 3 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (eulerProd_mul_negSubst_eulerProd ℤ)
    have hfm5 : (negSubst ℤ (eulerProd ℤ)).expand 5 (by decide) = fm5 := by
      dsimp [fm5]
      rw [eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
      exact (negSubst_expand_odd ℤ (k := 5) (by decide) ⟨2, rfl⟩ (eulerProd ℤ)).symm
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 4) (n := 5) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide), hfm5] using h
  have hexp2 : f2 * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) = f4 * f10 ^ 3 := by
    apply ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2).mul_left_cancel
    calc f2 ^ 2 * (f2 * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2))
        = (f2 ^ 3) * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) := by ring
      _ = (f1 * fm * f4) * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) := by rw [← hf1m]
      _ = (f1 * fm * f4 * f20) * (f2 ^ 2 * (G1 * H1) * (Gm * Hm)) := by rw [← hprod]
      _ = f2 ^ 2 * (f4 * ((G1 * H1 * f1) * (Gm * Hm * fm) * f20)) := by ring
      _ = f2 ^ 2 * (f4 * (f5 * fm5 * f20)) := by rw [hGH1, hGHm]
      _ = f2 ^ 2 * (f4 * f10 ^ 3) := by rw [hf5m]
  refine expand_injective ℤ (by decide : (2 : ℕ) ≠ 0) ?_
  have hψ10 : ((ramanujanPsi ℤ).expand 5 (by decide)).expand 2 (by decide) = ψ10 :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simpa only [map_mul, map_sub, map_pow, PowerSeries.expand_X, f1, f2, f4, f5, f10, f20, ψ2,
    expand_eulerProdPow ℤ (m := 10) (n := 2) (by decide) (by decide),
    expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
    expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
    ← eulerProdPow_eq_expand ℤ (k := 2) (by decide), hψ10] using hexp2

end LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof
