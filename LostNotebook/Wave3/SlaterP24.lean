/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.HeckeBaileyPairs

/-!
# Book p. 24: Rogers–Ramanujan–Slater & Rogers–Selberg Mod-5 / Mod-7 Identities

Formal proofs of all six cataloged Rogers–Ramanujan–Slater identities from Book p. 24 of
Ramanujan's Lost Notebook (`catalog/pages/lost_notebook_qseries_lambert.json`), over any
commutative ring `R`, entirely within formal power series `R⟦X⟧`:

* `LN_p024_qs_01` (`p24_qs_01`): `∑_{n ≥ 0} (-1)^n q^{3n²} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q², -q³) / f(-q²)`.
* `LN_p024_qs_02a` (`p24_qs_02a`): `∑_{n ≥ 0} (-1)^n q^{3n²-2n} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q, -q⁴) / f(-q²)`.
* `LN_p024_qs_02b` (`p24_qs_02b`): `∑_{n ≥ 0} (-1)^n q^{3n²+2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n) = f(-q, -q⁴) / f(-q²)`.
* `LN_p024_qs_03` (`p24_qs_03`): `∑_{n ≥ 0} q^{2n²+2n} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q², -q⁵) / f(-q²)`.
* `LN_p024_qs_04` (`p24_qs_04`): `∑_{n ≥ 0} q^{2n²} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q³, -q⁴) / f(-q²)`.
* `LN_p024_qs_05` (`p24_qs_05`): `∑_{n ≥ 0} q^{2n²+2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n) = f(-q, -q⁶) / f(-q²)`.

All six identities are derived uniformly from **Bressoud's change-of-base lemma** `(a, q) → (a², q²)`
applied to the unit Bailey pairs at `(1, q)` and `(q, q)` and their first weak-Bailey iterates,
together with `isBaileyPair_a_of_a_mul_q` and a direct telescoping identity between `02a` and `02b`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial

namespace LostNotebook.Wave3.SlaterP24

open LostNotebook
open LostNotebook.Core.BilateralTheta

/-! ### Section 1: Bressoud's Change-of-Base Kernel and Lemma (`(a, q) → (a², q²)`) -/

section BressoudChangeBase

variable {R : Type*} [CommRing R]

private lemma eq_mul_invOfUnit_of_mul_eq {u a b : R⟦X⟧} (hu : u.constantCoeff = 1)
    (h : u * a = b) : a = b * PowerSeries.invOfUnit u 1 := by
  rw [← h, mul_comm u, mul_assoc, mul_invOfUnit_of_eq_one hu, mul_one]

private lemma invOfUnit_mul_cancel {u a : R⟦X⟧} (hu : u.constantCoeff = 1) :
    a * PowerSeries.invOfUnit u 1 * u = a := by
  rw [mul_assoc, invOfUnit_mul_of_eq_one hu, mul_one]

private lemma invOfUnit_mul_of_eq {u v w : R⟦X⟧} (hu : u.constantCoeff = 1)
    (hv : v.constantCoeff = 1) (h : u * v = w) :
    PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1 = PowerSeries.invOfUnit w 1 := by
  rw [invOfUnit_mul_invOfUnit hu hv, h]

private lemma qPochhammer_neg_X_denom (n : ℕ) :
    qPochhammer (-X : R⟦X⟧) X (2 * n) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n =
      qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n := by
  have h1 := qPochhammer_mul_two (-X : R⟦X⟧) X n
  have h2 := qPochhammer_neg_mul ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) n
  rw [show (-X : R⟦X⟧) * X = -((X : R⟦X⟧) ^ 2) by ring] at h1
  rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = (X : R⟦X⟧) ^ 4 by ring] at h2
  rw [h1, ← h2]; ring

private lemma inv_neg_X_denom (n : ℕ) :
    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n)) 1 *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 =
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 :=
  invOfUnit_mul_of_eq (constantCoeff_qPochhammer_eq_one (by simp) _)
    (constantCoeff_qPochhammer_eq_one (by simp) _) (qPochhammer_neg_X_denom n)

private lemma inv_neg_X_denom_succ (n : ℕ) :
    PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
        PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X (2 * n)) 1 *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 =
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 := by
  have h1 : (qPochhammer (-((X : R⟦X⟧) ^ 2)) X (2 * n)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) _
  rw [invOfUnit_mul_invOfUnit (by simp) h1]
  refine invOfUnit_mul_of_eq (by simp [h1]) (constantCoeff_qPochhammer_eq_one (by simp) _) ?_
  have h0 : (1 + (X : R⟦X⟧)) * qPochhammer (-((X : R⟦X⟧) ^ 2)) X (2 * n) =
      qPochhammer (-X : R⟦X⟧) X (2 * n + 1) := by
    simpa [show (-X : R⟦X⟧) * X = -((X : R⟦X⟧) ^ 2) by ring] using
      (qPochhammer_succ' (-X : R⟦X⟧) X (2 * n)).symm
  rw [h0, qPochhammer_succ, qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
  linear_combination (1 + (X : R⟦X⟧) ^ (2 * n + 1)) * qPochhammer_neg_X_denom (R := R) n

private lemma one_sub_sq_mul_inv_add_mul_inv_sub :
    (1 - (X : R⟦X⟧) ^ 2) *
      (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1) = 1 := by
  rw [invOfUnit_mul_of_eq (by simp) (by simp) (show (1 + (X : R⟦X⟧)) * (1 - X) = 1 - X ^ 2 by ring),
    mul_invOfUnit_of_eq_one (by simp)]

private lemma sum_range_sum_range_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (k + 1), f k r =
      ∑ r ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - r + 1), f (r + m) r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; symm
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_one, add_zero,
      Finset.sum_range_succ (fun r ↦ f (n + 1) r), ← add_assoc]
    congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show n + 1 - r = n - r + 1 by omega, Finset.sum_range_succ,
      show r + (n - r + 1) = n + 1 by omega]

/-- Finite kernel identity for **Bressoud's Change-of-Base Lemma** (`(a, q) → (a², q²)`):
for any `A` and `q` with `q.constantCoeff = 0`,
`∑_{m=0}^N (-1)^{N-m} q^{(N-m)²} / ((q²; q²)_{N-m} (q; q)_m (A q; q)_m)
  = (-A q^{N+1}; q)_N / ((q²; q²)_N (A q; q)_N)`. -/
theorem bressoud_change_base_kernel (A : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        (-1 : R⟦X⟧) ^ (N - m) * q ^ ((N - m) * (N - m)) *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m * qPochhammer (A * q) q m) 1 =
      qPochhammer (-A * q ^ (N + 1)) q N *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q) q N) 1 := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  let S : ℕ → ℕ → R⟦X⟧ := fun N m ↦ (-1 : R⟦X⟧) ^ (N - m) * q ^ ((N - m) * (N - m))
  let D : R⟦X⟧ → ℕ → ℕ → R⟦X⟧ := fun A N m ↦
    qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m * qPochhammer (A * q) q m
  let T : R⟦X⟧ → ℕ → ℕ → R⟦X⟧ := fun A N m ↦ S N m * PowerSeries.invOfUnit (D A N m) 1
  have hD : ∀ A N m, (D A N m).constantCoeff = 1 := fun A N m ↦ by
    simp [D, constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
      constantCoeff_qPochhammer_mul_eq_one hq]
  change ∑ m ∈ Finset.range (N + 1), T A N m = _
  induction N generalizing A with
  | zero => simp [T, S, D, invOfUnit_one_eq_one]
  | succ N ih =>
    have hfac_cc : ((1 - q ^ (2 * (N + 1))) * (1 - A * q)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 2 * (N + 1) ≠ 0), hq]
    apply (isUnit_of_constantCoeff_eq_one hfac_cc).mul_left_cancel
    rw [Finset.mul_sum]
    have hsplit : ∀ m ∈ Finset.range (N + 2),
        ((1 - q ^ (2 * (N + 1))) * (1 - A * q)) * T A (N + 1) m =
        (if m ≤ N then (-q ^ (2 * N + 1 - m)) * (1 - A * q ^ (m + 1)) * T (A * q) N m else 0) +
        (if 1 ≤ m then (1 + q ^ (2 * N + 2 - m)) * T (A * q) N (m - 1) else 0) := by
      intro m hm
      have hmle : m ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      apply (isUnit_of_constantCoeff_eq_one (hD A (N + 1) m)).mul_right_cancel
      rw [mul_assoc, invOfUnit_mul_cancel (hD A (N + 1) m), add_mul]
      have hA : (if m ≤ N then (-q ^ (2 * N + 1 - m)) * (1 - A * q ^ (m + 1)) * T (A * q) N m
            else 0) * D A (N + 1) m =
          q ^ m * (1 - q ^ (2 * (N + 1 - m))) * (1 - A * q) * S (N + 1) m := by
        by_cases hle : m ≤ N
        · rw [ite_eq_left hle]
          have hsub : N + 1 - m = (N - m) + 1 := by omega
          have hDm : (1 - A * q ^ (m + 1)) * D A (N + 1) m =
              (1 - q ^ (2 * (N + 1 - m))) * (1 - A * q) * D (A * q) N m := by
            have hp : qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) =
                qPochhammer (q ^ 2) (q ^ 2) (N - m) * (1 - q ^ (2 * (N + 1 - m))) := by
              conv_lhs => rw [hsub]
              rw [qPochhammer_succ, ← pow_succ', ← pow_mul, ← hsub]
            have ha : (1 - A * q ^ (m + 1)) * qPochhammer (A * q) q m =
                (1 - A * q) * qPochhammer (A * q * q) q m := by
              rw [← qPochhammer_succ', qPochhammer_succ, mul_assoc, ← pow_succ']; ring
            dsimp only [D]; rw [hp]
            linear_combination qPochhammer (q ^ 2) (q ^ 2) (N - m) *
              (1 - q ^ (2 * (N + 1 - m))) * qPochhammer q q m * ha
          have hS : (-q ^ (2 * N + 1 - m)) * S N m = q ^ m * S (N + 1) m := by
            dsimp only [S]
            have hqp : q ^ (2 * N + 1 - m) * q ^ ((N - m) * (N - m)) =
                q ^ m * q ^ ((N + 1 - m) * (N + 1 - m)) := by
              rw [← pow_add, ← pow_add]; congr 1
              have : (N + 1 - m) * (N + 1 - m) = (N - m) * (N - m) + 2 * (N - m) + 1 := by
                rw [hsub]; ring
              omega
            rw [hsub, pow_succ (-1 : R⟦X⟧), ← hsub]
            linear_combination -((-1 : R⟦X⟧) ^ (N - m)) * hqp
          calc (-q ^ (2 * N + 1 - m)) * (1 - A * q ^ (m + 1)) * T (A * q) N m * D A (N + 1) m
              = (1 - q ^ (2 * (N + 1 - m))) * (1 - A * q) * (-q ^ (2 * N + 1 - m)) *
                  (T (A * q) N m * D (A * q) N m) := by
                  linear_combination (-q ^ (2 * N + 1 - m)) * T (A * q) N m * hDm
            _ = _ := by
                  rw [invOfUnit_mul_cancel (hD (A * q) N m)]
                  linear_combination (1 - q ^ (2 * (N + 1 - m))) * (1 - A * q) * hS
        · have hmeq : m = N + 1 := by omega
          simp [hmeq]
      have hB : (if 1 ≤ m then (1 + q ^ (2 * N + 2 - m)) * T (A * q) N (m - 1) else 0) *
            D A (N + 1) m =
          (1 + q ^ (2 * N + 2 - m)) * (1 - q ^ m) * (1 - A * q) * S (N + 1) m := by
        by_cases h1 : 1 ≤ m
        · rw [ite_eq_left h1]
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
          have hDm : D A (N + 1) (k + 1) = (1 - q ^ (k + 1)) * (1 - A * q) * D (A * q) N k := by
            dsimp only [D]
            rw [Nat.succ_sub_succ_eq_sub, qPochhammer_succ q q k, ← pow_succ',
              qPochhammer_succ' (A * q) q k]; ring
          calc (1 + q ^ (2 * N + 2 - (k + 1))) * T (A * q) N (k + 1 - 1) * D A (N + 1) (k + 1)
              = (1 + q ^ (2 * N + 2 - (k + 1))) * (1 - q ^ (k + 1)) * (1 - A * q) *
                  (T (A * q) N k * D (A * q) N k) := by
                  simp only [Nat.add_sub_cancel]; rw [hDm]; ring
            _ = _ := by
                  rw [invOfUnit_mul_cancel (hD (A * q) N k)]
                  simp only [S, Nat.succ_sub_succ_eq_sub]
        · have hm0 : m = 0 := by omega
          simp [hm0]
      rw [hA, hB]
      have hp1 : q ^ m * q ^ (2 * (N + 1 - m)) = q ^ (2 * N + 2 - m) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : q ^ (2 * N + 2 - m) * q ^ m = q ^ (2 * (N + 1)) := by
        rw [← pow_add]; congr 1; omega
      linear_combination (hp1 + hp2) * ((1 - A * q) * S (N + 1) m)
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    conv_lhs => arg 1; rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
    conv_lhs => arg 2; rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero]
    rw [← Finset.sum_add_distrib]
    have hcomb : ∑ k ∈ Finset.range (N + 1),
        ((if k ≤ N then (-q ^ (2 * N + 1 - k)) * (1 - A * q ^ (k + 1)) * T (A * q) N k else 0) +
         (if 1 ≤ k + 1 then (1 + q ^ (2 * N + 2 - (k + 1))) * T (A * q) N (k + 1 - 1) else 0)) =
        (1 + A * q ^ (2 * N + 2)) * ∑ k ∈ Finset.range (N + 1), T (A * q) N k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ite_eq_left hkle, ite_eq_left (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have hqp : q ^ (2 * N + 1 - k) * q ^ (k + 1) = q ^ (2 * N + 2) := by
        rw [← pow_add]; congr 1; omega
      linear_combination A * T (A * q) N k * hqp
    rw [hcomb, ih (A * q)]
    have hD1 : (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer (A * q) q (N + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_mul_eq_one hq]
    have hD0 : (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q * q) q N).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_mul_eq_one hq]
    apply (isUnit_of_constantCoeff_eq_one hD1).mul_right_cancel
    have hDrel : qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer (A * q) q (N + 1) =
        (1 - q ^ (2 * (N + 1))) * (1 - A * q) *
          (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q * q) q N) := by
      rw [qPochhammer_succ (q ^ 2), ← pow_succ', ← pow_mul, qPochhammer_succ' (A * q)]; ring
    have hnum : qPochhammer (-(A * q) * q ^ (N + 1)) q N * (1 + A * q ^ (2 * N + 2)) =
        qPochhammer (-A * q ^ (N + 1 + 1)) q (N + 1) := by
      rw [show -(A * q) * q ^ (N + 1) = -A * q ^ (N + 1 + 1) by rw [pow_succ]; ring,
        qPochhammer_succ, show -A * q ^ (N + 1 + 1) * q ^ N = -(A * q ^ (2 * N + 2)) by
          rw [neg_mul, neg_mul, mul_assoc, ← pow_add, show N + 1 + 1 + N = 2 * N + 2 by omega],
        sub_neg_eq_add]
    rw [mul_assoc ((1 - q ^ (2 * (N + 1))) * (1 - A * q)), invOfUnit_mul_cancel hD1, hDrel]
    linear_combination
      (1 - q ^ (2 * (N + 1))) * (1 - A * q) * qPochhammer (-(A * q) * q ^ (N + 1)) q N *
        (1 + A * q ^ (2 * N + 2)) * invOfUnit_mul_of_eq_one hD0 +
      (1 - q ^ (2 * (N + 1))) * (1 - A * q) * hnum

/-- Special case `A = 0` of `bressoud_change_base_kernel`:
`∑_{m=0}^N (-1)^{N-m} q^{(N-m)²} / ((q²; q²)_{N-m} (q; q)_m) = 1 / (q²; q²)_N`. -/
theorem bressoud_change_base_kernel_zero {q : R⟦X⟧} (hq : q.constantCoeff = 0) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        (-1 : R⟦X⟧) ^ (N - m) * q ^ ((N - m) * (N - m)) *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m) 1 =
      PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) N) 1 := by
  simpa using bressoud_change_base_kernel (0 : R⟦X⟧) hq N

/-- **Bressoud's Change-of-Base Lemma** (`(a, q) → (a², q²)`):
if `(α, β)` is a Bailey pair relative to `(a, q)` with `q.constantCoeff = 0`, then `(α, B)` is
a Bailey pair relative to `(a², q²)` with
`B_n = (1 / (-a q; q)_{2n}) * ∑_{k=0}^n (-1)^{n-k} q^{(n-k)²} / (q²; q²)_{n-k} * β_k`. -/
theorem bressoud_change_base {a q : R⟦X⟧} (hq : q.constantCoeff = 0) {α β : ℕ → R⟦X⟧}
    (hpair : IsBaileyPair a q α β) :
    IsBaileyPair (a ^ 2) (q ^ 2) α
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-(a * q)) q (2 * n)) 1 *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - k)) 1 * β k) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hnaq : (-(a * q)).constantCoeff = 0 := by simp [hq]
  intro n; dsimp only
  rw [Finset.sum_congr rfl (fun k _ ↦ by rw [hpair k, Finset.mul_sum]),
    sum_range_sum_range_swap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hreindex : ∑ m ∈ Finset.range (n - r + 1),
      (-1 : R⟦X⟧) ^ (n - (r + m)) * q ^ ((n - (r + m)) * (n - (r + m))) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - (r + m))) 1 *
        (α r * PowerSeries.invOfUnit
          (qPochhammer q q (r + m - r) * qPochhammer (a * q) q (r + m + r)) 1) =
      (α r * PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1) *
        ∑ m ∈ Finset.range (n - r + 1),
          (-1 : R⟦X⟧) ^ (n - r - m) * q ^ ((n - r - m) * (n - r - m)) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (n - r - m) * qPochhammer q q m *
                qPochhammer (a * q ^ (2 * r) * q) q m) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpoch : qPochhammer (a * q) q (2 * r + m) =
        qPochhammer (a * q) q (2 * r) * qPochhammer (a * q ^ (2 * r) * q) q m := by
      rw [qPochhammer_add]; congr 2; ring
    have hinv : PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - r - m)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer (a * q) q (2 * r + m)) 1 =
        PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - r - m) * qPochhammer q q m *
            qPochhammer (a * q ^ (2 * r) * q) q m) 1 := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq2 _)
          (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq]),
        invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
          (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
            constantCoeff_qPochhammer_mul_eq_one hq])]
      congr 1; rw [hpoch]; ring
    rw [show n - (r + m) = n - r - m by omega, show r + m - r = m by omega,
      show r + m + r = 2 * r + m by omega]
    linear_combination α r * (-1 : R⟦X⟧) ^ (n - r - m) * q ^ ((n - r - m) * (n - r - m)) * hinv
  rw [hreindex, bressoud_change_base_kernel (a * q ^ (2 * r)) hq (n - r)]
  let P := qPochhammer (-(a * q)) q (2 * n)
  let Q := qPochhammer (a * q) q (2 * r)
  let R1 := qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (a * q ^ (2 * r) * q) q (n - r)
  let T := qPochhammer (-(a * q ^ (2 * r)) * q ^ (n - r + 1)) q (n - r)
  let D := qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) (n + r)
  have hP : P.constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hnaq _
  have hQ : Q.constantCoeff = 1 := constantCoeff_qPochhammer_mul_eq_one hq _
  have hR1 : R1.constantCoeff = 1 := by
    simp [R1, constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_mul_eq_one hq]
  have hD : D.constantCoeff = 1 := by
    simp [D, constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_mul_eq_one hq2]
  have hrel : P * Q * R1 = T * D := by
    have h1 : P = qPochhammer (-(a * q)) q (n + r) * T := by
      dsimp only [P, T]
      conv_lhs => rw [show 2 * n = (n + r) + (n - r) by omega, qPochhammer_add]
      congr 2; rw [show n + r = 2 * r + (n - r) by omega, pow_add, pow_succ]; ring
    have h2 : qPochhammer (a * q) q (n + r) = Q * qPochhammer (a * q ^ (2 * r) * q) q (n - r) := by
      dsimp only [Q]; rw [show n + r = 2 * r + (n - r) by omega, qPochhammer_add]; congr 2; ring
    have h3 : qPochhammer (a * q) q (n + r) * qPochhammer (-(a * q)) q (n + r) =
        qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) (n + r) := by
      simpa [mul_pow] using qPochhammer_neg_mul (a * q) q (n + r)
    dsimp only [R1, D]; rw [h1, ← h3, h2]; ring
  apply (isUnit_of_constantCoeff_eq_one
    (by simp [hP, hQ, hR1, hD] : (P * Q * R1 * D).constantCoeff = 1)).mul_right_cancel
  calc PowerSeries.invOfUnit P 1 * (α r * PowerSeries.invOfUnit Q 1 * (T * PowerSeries.invOfUnit R1 1)) *
        (P * Q * R1 * D)
      = α r * (T * D) * (PowerSeries.invOfUnit P 1 * P) * (PowerSeries.invOfUnit Q 1 * Q) *
          (PowerSeries.invOfUnit R1 1 * R1) := by ring
    _ = α r * (P * Q * R1) * (PowerSeries.invOfUnit D 1 * D) := by
          rw [invOfUnit_mul_of_eq_one hP, invOfUnit_mul_of_eq_one hQ, invOfUnit_mul_of_eq_one hR1,
            invOfUnit_mul_of_eq_one hD, ← hrel]; ring
    _ = _ := by ring

private theorem isBaileyPair_mul_const {a q : R⟦X⟧} {α β : ℕ → R⟦X⟧} (c : R⟦X⟧)
    (h : IsBaileyPair a q α β) :
    IsBaileyPair a q (fun r ↦ c * α r) (fun n ↦ c * β n) := fun n ↦ by
  dsimp only; rw [h n, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_unitBaileyBeta (R : Type*) [CommRing R] (f : ℕ → R⟦X⟧) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k * unitBaileyBeta R k = f 0 := by
  rw [Finset.sum_eq_single 0]
  · simp [unitBaileyBeta]
  · rintro (_ | m) _ h <;> simp_all [unitBaileyBeta]
  · simp

private lemma sum_weak_unitBaileyBeta (a : R⟦X⟧) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        a ^ k * (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 * unitBaileyBeta R k =
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 := by
  simpa using sum_unitBaileyBeta R (fun k ↦ a ^ k * (X : R⟦X⟧) ^ (k * k) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1) n

private lemma bressoud_sum_qPochhammer_X (R : Type*) [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R⟦X⟧) ^ (n - k) * (X : R⟦X⟧) ^ ((n - k) * (n - k)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 =
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 := by
  rw [← bressoud_change_base_kernel_zero PowerSeries.constantCoeff_X n]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_assoc, invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one (by simp) _)
      (constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X _)]

/-- Unit Bailey pair relative to `(q, q)` via `bailey_inversion_of_constantCoeff_zero`:
`α_r = (1 - q^{2r+1})/(1 - q) * (-1)^r * q^{r(r-1)/2}`, `β_0 = 1`, `β_{n+1} = 0`. -/
private theorem unitBaileyPair_q (R : Type*) [CommRing R] :
    IsBaileyPair (X : R⟦X⟧) (X : R⟦X⟧)
      (fun r ↦ (1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 *
        (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2))
      (unitBaileyBeta R) := by
  refine (bailey_inversion_of_constantCoeff_zero (a := (X : R⟦X⟧)) (q := X)
    PowerSeries.constantCoeff_X PowerSeries.constantCoeff_X (unitBaileyBeta R)).congr_alpha fun r ↦ ?_
  rw [sum_unitBaileyBeta]
  have hmul := mul_invOfUnit_of_eq_one
    (constantCoeff_qPochhammer_eq_one (a := (X : R⟦X⟧)) (q := X) PowerSeries.constantCoeff_X r)
  simp only [add_zero, Nat.sub_zero, ← pow_succ']
  linear_combination (1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - X) 1 *
    (-1 : R⟦X⟧) ^ r * X ^ (r * (r - 1) / 2) * hmul

end BressoudChangeBase

/-! ### Section 2: Bilateral JTP Pairing Helpers (`jtpPowSeries` → `psSum`) -/

section JTPHelpers

variable (R : Type*) [CommRing R]

private lemma nat_eq_of_two_mul_int {a b : ℕ} (h : (2 : ℤ) * a = 2 * b) : a = b := by omega

private lemma two_mul_triPred_int (r : ℕ) :
    (2 : ℤ) * ((r * (r - 1) / 2 : ℕ) : ℤ) = r * (r - 1) := by
  cases r with
  | zero => simp
  | succ t =>
    have h' : (2 : ℤ) * (((t + 1) * t / 2 : ℕ) : ℤ) = (t + 1) * t := by
      exact_mod_cast Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
    simpa using h'

private lemma two_mul_pentPred_int (r : ℕ) :
    (2 : ℤ) * ((r * (3 * r - 1) / 2 : ℕ) : ℤ) = r * (3 * r - 1) := by
  cases r with
  | zero => simp
  | succ t =>
    have h' : (2 : ℤ) * (((t + 1) * (3 * t + 2) / 2 : ℕ) : ℤ) = (t + 1) * (3 * t + 2) := by
      exact_mod_cast Nat.mul_div_cancel' (by
        rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · exact ⟨(s + s + 1) * (3 * s + 1), by ring⟩
        · exact ⟨(s + 1) * (3 * (2 * s + 1) + 2), by ring⟩)
    rw [show 3 * (t + 1) - 1 = 3 * t + 2 by omega]
    exact h'.trans (by push_cast; ring)

private lemma two_mul_jtpPowExp {k s : ℕ} (hs0 : 0 < s) (hsk : s < k) (m : ℤ) :
    (2 : ℤ) * jtpPowExp k s m = k * (m * (m + 1)) - 2 * s * m := by
  linear_combination 2 * jtpPowExp_cast hs0 hsk m + (k : ℤ) * two_mul_triInt m

private lemma jtpPowExp_neg_succ {k s : ℕ} (hs0 : 0 < s) (hsk : s < k) (r : ℕ) :
    jtpPowExp k s (-(r + 1 : ℤ)) = jtpPowExp k s (r : ℤ) + (2 * s * r + s) :=
  nat_eq_of_two_mul_int <| by
    push_cast
    linear_combination two_mul_jtpPowExp hs0 hsk (-(r + 1 : ℤ)) - two_mul_jtpPowExp hs0 hsk (r : ℤ)

private lemma negOnePow_nat_cast (n : ℕ) :
    ((((n : ℕ) : ℤ).negOnePow : ℤ) : R⟦X⟧) = (-1 : R⟦X⟧) ^ n := by
  rw [Int.coe_negOnePow_natCast]; simp

private lemma negOnePow_neg_succ (n : ℕ) :
    (((-(n + 1 : ℤ)).negOnePow : ℤ) : R⟦X⟧) = (-1 : R⟦X⟧) ^ (n + 1) := by
  rw [Int.negOnePow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
    Int.coe_negOnePow_natCast]; simp

/-- Symmetric pairing of `jtpPowSeries R (2*c + 1) c` against `unitBaileyAlpha`:
`∑_{r ≥ 0} q^{c r²} * unitBaileyAlpha R r = f(-q^c, -q^{c+1})` for `c ≥ 1`. -/
private theorem psSum_X_pow_mul_unitBaileyAlpha {c : ℕ} (hc : 0 < c) :
    psSum (fun r ↦ (X : R⟦X⟧) ^ (c * r * r) * unitBaileyAlpha R r) =
      fTheta (-((X : R⟦X⟧) ^ c)) (-((X : R⟦X⟧) ^ (c + 1))) := by
  have hlt : c < 2 * c + 1 := by omega
  have hft := jacobi_triple_product_neg_pow R (k := 2 * c + 1) (r := c) hc hlt
  rw [show 2 * c + 1 - c = c + 1 by omega, jtpPowSeries_eq_psBilateralSum R hc hlt,
    psBilateralSum] at hft
  rw [hft]
  have hord_pos : ∀ (n d : ℕ), d < n →
      (((n : ℤ).negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ jtpPowExp (2 * c + 1) c (n : ℤ)).coeff d = 0 :=
    fun n d hd ↦ by
      rw [mul_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right
        (not_le.mpr (lt_of_lt_of_le hd (by simpa using natAbs_le_jtpPowExp hc hlt (n : ℤ))))]
  have hord_lhs : ∀ (n d : ℕ), d < n → ((X : R⟦X⟧) ^ (c * n * n) * unitBaileyAlpha R n).coeff d = 0 :=
    fun n d hd ↦ by
      have h1 : n ≤ c * n := Nat.le_mul_of_pos_left n hc
      have h2 : c * n ≤ c * n * n := Nat.le_mul_of_pos_right _ (by omega)
      rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
  have h0 : jtpPowExp (2 * c + 1) c 0 = 0 := by
    have := two_mul_jtpPowExp hc hlt 0; simp at this; omega
  rw [psSum_succ hord_lhs, psSum_succ hord_pos, Nat.cast_zero, h0, Int.negOnePow_zero,
    Units.val_one, Int.cast_one, pow_zero, mul_one, mul_zero, pow_zero, one_mul, unitBaileyAlpha,
    add_assoc, ← psSum_add]
  congr 1
  refine psSum_congr fun m ↦ ?_
  have he1 : c * (m + 1) * (m + 1) + (m + 1) * m / 2 = jtpPowExp (2 * c + 1) c (-(m + 1 : ℤ)) :=
    nat_eq_of_two_mul_int <| by
      have h1 := two_mul_jtpPowExp hc hlt (-(m + 1 : ℤ))
      have h2 := two_mul_triPred_int (m + 1)
      simp only [Nat.add_sub_cancel] at h2
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1 h2 ⊢
      linear_combination h2 - h1
  have he2 : jtpPowExp (2 * c + 1) c (-(m + 1 : ℤ)) + (m + 1) =
      jtpPowExp (2 * c + 1) c ((m + 1 : ℕ) : ℤ) :=
    nat_eq_of_two_mul_int <| by
      have h1 := two_mul_jtpPowExp hc hlt (-(m + 1 : ℤ))
      have h2 := two_mul_jtpPowExp hc hlt ((m + 1 : ℕ) : ℤ)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1 h2 ⊢
      linear_combination h1 - h2
  rw [unitBaileyAlpha, negOnePow_nat_cast, negOnePow_neg_succ, ← he2, pow_add, ← he1, pow_add]; ring

/-- Factored paired form of `jtpPowSeries R k s` (`m = r` and `m = -(r+1)` for `r ≥ 0`):
`f(-q^s, -q^{k-s}) = ∑_{r ≥ 0} (-1)^r q^{jtpPowExp k s r} (1 - q^{2sr + s})`. -/
private theorem fTheta_neg_eq_psSum_pairs {k s : ℕ} (hs0 : 0 < s) (hsk : s < k) :
    fTheta (-((X : R⟦X⟧) ^ s)) (-((X : R⟦X⟧) ^ (k - s))) =
      psSum fun r ↦
        (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ jtpPowExp k s (r : ℤ) *
          (1 - (X : R⟦X⟧) ^ (2 * s * r + s)) := by
  rw [jacobi_triple_product_neg_pow R hs0 hsk, jtpPowSeries_eq_psBilateralSum R hs0 hsk,
    psBilateralSum, ← psSum_add]
  refine psSum_congr fun r ↦ ?_
  rw [negOnePow_nat_cast, negOnePow_neg_succ, jtpPowExp_neg_succ hs0 hsk r, pow_add, pow_succ]; ring

/-- Helper converting `bailey_pair_limit` at `(a, q) = (1, X²)` into `eulerProdPow R 2`. -/
private theorem eulerProdPow2_mul_bailey_one {α β : ℕ → R⟦X⟧}
    (hpair : IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2) α β) :
    eulerProdPow R 2 * psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k * k) * β k) =
      psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * r * r) * α r) := by
  have hlim := bailey_pair_limit (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0) hpair
  have hexp : ∀ k : ℕ, (1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * k) = (X : R⟦X⟧) ^ (2 * k * k) :=
    fun k ↦ by rw [one_pow, one_mul, ← pow_mul]; congr 1; ring
  simp_rw [one_mul, hexp] at hlim
  exact hlim

/-- Helper converting `bailey_pair_limit` at `(a, q) = (X², X²)` into `eulerProdPow R 2`. -/
private theorem eulerProdPow2_mul_bailey_sq {α β : ℕ → R⟦X⟧}
    (hpair : IsBaileyPair ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) α β) :
    eulerProdPow R 2 * psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k * k + 2 * k) * β k) =
      psSum (fun r ↦ (1 - (X : R⟦X⟧) ^ 2) * ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) * α r)) := by
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hlim := congrArg ((1 - (X : R⟦X⟧) ^ 2) * ·) (bailey_pair_limit hQ hpair)
  have hexp : ∀ k : ℕ, ((X : R⟦X⟧) ^ 2) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * k) =
      (X : R⟦X⟧) ^ (2 * k * k + 2 * k) := fun k ↦ by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hord : ∀ r d, d < r → ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) * α r).coeff d = 0 := fun r d hd ↦ by
    rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  rw [← mul_assoc, (qPochhammerInf_shift (a := (X : R⟦X⟧) ^ 2) hQ).symm] at hlim
  simp_rw [hexp] at hlim
  rwa [← psSum_mul_left _ hord] at hlim

end JTPHelpers

/-! ### Section 3: Mod-5 Triple (`LN_p024_qs_01`, `LN_p024_qs_02a`, `LN_p024_qs_02b`) -/

section Mod5P24

variable (R : Type*) [CommRing R]

/-- LHS series of Book p. 24, Entry 1 (`LN_p024_qs_01`):
`∑_{n ≥ 0} (-1)^n q^{3n²} / ((-q; q²)_n (q⁴; q⁴)_n)`. -/
noncomputable def p24Series1 : R⟦X⟧ :=
  psSum fun n ↦
    (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- LHS series of Book p. 24, Entry 2a (`LN_p024_qs_02a`):
`∑_{n ≥ 0} (-1)^n q^{3n² - 2n} / ((-q; q²)_n (q⁴; q⁴)_n)`. -/
noncomputable def p24Series2a : R⟦X⟧ :=
  psSum fun n ↦
    (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n - 2 * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- LHS series of Book p. 24, Entry 2b (`LN_p024_qs_02b`):
`∑_{n ≥ 0} (-1)^n q^{3n² + 2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n)`. -/
noncomputable def p24Series2b : R⟦X⟧ :=
  psSum fun n ↦
    (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n + 2 * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- Cleared-denominator form of `LN_p024_qs_01`:
`f(-q²) * ∑_{n ≥ 0} (-1)^n q^{3n²} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q², -q³)`. -/
theorem eulerProdPow2_mul_p24Series1 :
    eulerProdPow R 2 * p24Series1 R = fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) := by
  have hb := bressoud_change_base PowerSeries.constantCoeff_X (unitBaileyPair R)
  rw [one_pow, one_mul] at hb
  have hlim := eulerProdPow2_mul_bailey_one R (hb.congr_beta
    (β' := fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1)
    fun n ↦ by rw [sum_unitBaileyBeta, Nat.sub_zero, ← inv_neg_X_denom]; ring)
  exact (congrArg (eulerProdPow R 2 * ·) (psSum_congr fun k ↦ by
    rw [show 3 * k * k = 2 * k * k + k * k by ring, pow_add]; ring)).trans
    (hlim.trans (psSum_X_pow_mul_unitBaileyAlpha R (c := 2) (by decide)))

/-- Catalog ID: LN_p024_qs_01 -/
theorem p24_qs_01 :
    p24Series1 R =
      fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * PowerSeries.invOfUnit (eulerProdPow R 2) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow2_mul_p24Series1 R)

/-- Cleared-denominator form of `LN_p024_qs_02b`:
`f(-q²) * ∑_{n ≥ 0} (-1)^n q^{3n² + 2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n) = f(-q, -q⁴)`. -/
theorem eulerProdPow2_mul_p24Series2b :
    eulerProdPow R 2 * p24Series2b R = fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) := by
  have hb := isBaileyPair_mul_const (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1)
    (bressoud_change_base PowerSeries.constantCoeff_X (unitBaileyPair_q R))
  have hlim := eulerProdPow2_mul_bailey_sq R (hb.congr_beta
    (β' := fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1)
    fun n ↦ by
      rw [sum_unitBaileyBeta, Nat.sub_zero, show (X : R⟦X⟧) * X = X ^ 2 by ring,
        ← inv_neg_X_denom_succ]; ring)
  have hft := fTheta_neg_eq_psSum_pairs R (k := 5) (s := 1) (by decide) (by decide)
  rw [pow_one, show 5 - 1 = 4 by decide] at hft
  rw [hft]
  refine (congrArg (eulerProdPow R 2 * ·) (psSum_congr fun k ↦ by
    rw [show 3 * k * k + 2 * k = (2 * k * k + 2 * k) + k * k by ring, pow_add]; ring)).trans
    (hlim.trans (psSum_congr fun r ↦ ?_))
  have he : 2 * r * r + 2 * r + r * (r - 1) / 2 = jtpPowExp 5 1 (r : ℤ) :=
    nat_eq_of_two_mul_int <| by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination two_mul_triPred_int r -
        two_mul_jtpPowExp (k := 5) (s := 1) (by decide) (by decide) (r : ℤ)
  rw [← he, pow_add, show 2 * 1 * r + 1 = 2 * r + 1 by omega]
  linear_combination (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 2 * r) *
    (X : R⟦X⟧) ^ (r * (r - 1) / 2) * (1 - (X : R⟦X⟧) ^ (2 * r + 1)) *
    one_sub_sq_mul_inv_add_mul_inv_sub (R := R)

/-- Catalog ID: LN_p024_qs_02b -/
theorem p24_qs_02b :
    p24Series2b R =
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * PowerSeries.invOfUnit (eulerProdPow R 2) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow2_mul_p24Series2b R)

/-- Direct telescoping identity between `LN_p024_qs_02a` and `LN_p024_qs_02b`:
`T_n - U_n = H_n - H_{n-1}` where `H_n = (-1)^n q^{3n² + 4n + 1} / ((-q; q²)_{n+1} (q⁴; q⁴)_n)`. -/
theorem p24Series2a_eq_p24Series2b : p24Series2a R = p24Series2b R := by
  let D : ℕ → R⟦X⟧ := fun n ↦
    qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n
  let D' : ℕ → R⟦X⟧ := fun n ↦
    qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n
  have hD : ∀ n, (D n).constantCoeff = 1 := fun n ↦ by
    simp [D, constantCoeff_qPochhammer_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0),
      constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 4).constantCoeff = 0)]
  have hD' : ∀ n, (D' n).constantCoeff = 1 := fun n ↦ by
    simp [D', constantCoeff_qPochhammer_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0),
      constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 4).constantCoeff = 0)]
  have hodd : ∀ n, D' n = (1 + (X : R⟦X⟧) ^ (2 * n + 1)) * D n := fun n ↦ by
    dsimp only [D, D']
    rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']; ring
  let T : ℕ → R⟦X⟧ := fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n - 2 * n) * PowerSeries.invOfUnit (D n) 1
  let U : ℕ → R⟦X⟧ := fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n + 2 * n) * PowerSeries.invOfUnit (D' n) 1
  let H : ℕ → R⟦X⟧
    | 0 => 0
    | n + 1 => (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n + 4 * n + 1) * PowerSeries.invOfUnit (D' n) 1
  have htele : ∀ n : ℕ, T n - U n = H (n + 1) - H n := by
    intro n
    apply (isUnit_of_constantCoeff_eq_one (hD' n)).mul_right_cancel
    rw [sub_mul, sub_mul, invOfUnit_mul_cancel (hD' n), invOfUnit_mul_cancel (hD' n)]
    have hT : T n * D' n = (1 + (X : R⟦X⟧) ^ (2 * n + 1)) * (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n - 2 * n) := by
      dsimp only [T]; rw [hodd]
      linear_combination (1 + (X : R⟦X⟧) ^ (2 * n + 1)) * (-1 : R⟦X⟧) ^ n *
        (X : R⟦X⟧) ^ (3 * n * n - 2 * n) * invOfUnit_mul_of_eq_one (hD n)
    rw [hT]
    cases n with
    | zero => simp [H]
    | succ m =>
      have hD'step : D' (m + 1) =
          (1 + (X : R⟦X⟧) ^ (2 * m + 3)) * (1 - (X : R⟦X⟧) ^ (4 * m + 4)) * D' m := by
        dsimp only [D']
        rw [qPochhammer_succ (-X), qPochhammer_succ ((X : R⟦X⟧) ^ 4), neg_mul, sub_neg_eq_add,
          ← pow_mul, ← pow_succ', ← pow_succ', ← pow_mul,
          show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 4 * (m + 1) = 4 * m + 4 by omega]; ring
      have hH0 : H (m + 1) * D' (m + 1) =
          (1 + (X : R⟦X⟧) ^ (2 * m + 3)) * (1 - (X : R⟦X⟧) ^ (4 * m + 4)) *
            (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 4 * m + 1) := by
        dsimp only [H]; rw [hD'step]
        linear_combination (1 + (X : R⟦X⟧) ^ (2 * m + 3)) * (1 - (X : R⟦X⟧) ^ (4 * m + 4)) *
          (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 4 * m + 1) * invOfUnit_mul_of_eq_one (hD' m)
      rw [hH0,
        show 3 * (m + 1) * (m + 1) - 2 * (m + 1) = 3 * m * m + 4 * m + 1 by
          have : 2 * (m + 1) ≤ 3 * (m + 1) * (m + 1) := by nlinarith
          zify [this]; ring,
        show 3 * (m + 1) * (m + 1) + 2 * (m + 1) = (3 * m * m + 4 * m + 1) + (4 * m + 4) by ring,
        show 3 * (m + 1) * (m + 1) + 4 * (m + 1) + 1 =
          (3 * m * m + 4 * m + 1) + (4 * m + 4) + (2 * m + 3) by ring,
        show 2 * (m + 1) + 1 = 2 * m + 3 by omega, pow_add, pow_add, pow_succ (-1 : R⟦X⟧)]; ring
  ext d
  rw [← sub_eq_zero, ← map_sub]
  change (psSum T - psSum U).coeff d = 0
  rw [← psSum_sub, coeff_psSum, Finset.sum_congr rfl (fun n _ ↦ htele n), Finset.sum_range_sub]
  simp only [H, sub_zero]
  rw [show (-1 : R⟦X⟧) ^ d * (X : R⟦X⟧) ^ (3 * d * d + 4 * d + 1) * PowerSeries.invOfUnit (D' d) 1 =
    ((-1 : R⟦X⟧) ^ d * PowerSeries.invOfUnit (D' d) 1) * (X : R⟦X⟧) ^ (3 * d * d + 4 * d + 1) by ring]
  exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)

/-- Catalog ID: LN_p024_qs_02a -/
theorem p24_qs_02a :
    p24Series2a R =
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * PowerSeries.invOfUnit (eulerProdPow R 2) 1 := by
  rw [p24Series2a_eq_p24Series2b, p24_qs_02b]

end Mod5P24

/-! ### Section 4: Mod-7 Rogers–Selberg Triple (`LN_p024_qs_03`, `LN_p024_qs_04`, `LN_p024_qs_05`) -/

section Mod7P24

variable (R : Type*) [CommRing R]

/-- LHS series of Book p. 24, Entry 3 (`LN_p024_qs_03`):
`∑_{n ≥ 0} q^{2n² + 2n} / ((-q; q²)_n (q⁴; q⁴)_n)`. -/
noncomputable def p24Series3 : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (2 * n * n + 2 * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- LHS series of Book p. 24, Entry 4 (`LN_p024_qs_04`):
`∑_{n ≥ 0} q^{2n²} / ((-q; q²)_n (q⁴; q⁴)_n)`. -/
noncomputable def p24Series4 : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (2 * n * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- LHS series of Book p. 24, Entry 5 (`LN_p024_qs_05`):
`∑_{n ≥ 0} q^{2n² + 2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n)`. -/
noncomputable def p24Series5 : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (2 * n * n + 2 * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- Rogers–Selberg Bailey pair relative to `(1, q²)` for `LN_p024_qs_04`:
`α_r = q^{r²} * unitBaileyAlpha R r`, `β_n = 1 / ((-q; q²)_n (q⁴; q⁴)_n)`. -/
private theorem rogersSelbergPair4 :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ (X : R⟦X⟧) ^ (r * r) * unitBaileyAlpha R r)
      (fun n ↦ PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1) := by
  have hw := bailey_lemma_weak PowerSeries.constantCoeff_X (unitBaileyPair R)
  have hb := bressoud_change_base PowerSeries.constantCoeff_X
    ((hw.congr_alpha fun _ ↦ by rw [one_pow, one_mul]).congr_beta (sum_weak_unitBaileyBeta 1))
  rw [one_pow, one_mul] at hb
  exact hb.congr_beta fun n ↦ by rw [bressoud_sum_qPochhammer_X, inv_neg_X_denom]

/-- Cleared-denominator form of `LN_p024_qs_04`:
`f(-q²) * ∑_{n ≥ 0} q^{2n²} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q³, -q⁴)`. -/
theorem eulerProdPow2_mul_p24Series4 :
    eulerProdPow R 2 * p24Series4 R = fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 4)) := by
  have hlim := eulerProdPow2_mul_bailey_one R (rogersSelbergPair4 R)
  exact hlim.trans ((psSum_congr fun r ↦ by
    rw [← mul_assoc, ← pow_add, show 2 * r * r + r * r = 3 * r * r by ring]).trans
    (psSum_X_pow_mul_unitBaileyAlpha R (c := 3) (by decide)))

/-- Catalog ID: LN_p024_qs_04 -/
theorem p24_qs_04 :
    p24Series4 R =
      fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 4)) * PowerSeries.invOfUnit (eulerProdPow R 2) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow2_mul_p24Series4 R)

/-- Cleared-denominator form of `LN_p024_qs_03`:
`f(-q²) * ∑_{n ≥ 0} q^{2n² + 2n} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q², -q⁵)`.
Derived from `rogersSelbergPair4` via `isBaileyPair_a_of_a_mul_q`. -/
theorem eulerProdPow2_mul_p24Series3 :
    eulerProdPow R 2 * p24Series3 R = fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 5)) := by
  let P : ℕ → R⟦X⟧ := fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (3 * r - 1) / 2)
  let α3 : ℕ → R⟦X⟧ := fun r ↦
    (1 - (X : R⟦X⟧) ^ (4 * r + 2)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ 2) 1 * P r
  let β3tilde : ℕ → R⟦X⟧ := fun n ↦
    ∑ r ∈ Finset.range (n + 1),
      α3 r * PowerSeries.invOfUnit
        (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
          qPochhammer ((X : R⟦X⟧) ^ 2 * (X ^ 2)) (X ^ 2) (n + r)) 1
  have hpair3_raw : IsBaileyPair ((1 : R⟦X⟧) * (X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ (1 - (1 : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1)) *
        PowerSeries.invOfUnit (1 - (1 : R⟦X⟧) * (X : R⟦X⟧) ^ 2) 1 * P r)
      β3tilde := fun n ↦
    Finset.sum_congr rfl fun r _ ↦ by
      simp only [α3, one_mul, ← pow_mul, show 2 * (2 * r + 1) = 4 * r + 2 by ring]
  have hdrop := isBaileyPair_a_of_a_mul_q (a := (1 : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2)
    (by simp) (by simp) hpair3_raw
  have hα_match : ∀ r, (P r - if r = 0 then 0 else (1 : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (2 * r - 1) * P (r - 1)) =
      (X : R⟦X⟧) ^ (r * r) * unitBaileyAlpha R r := by
    rintro (_ | m)
    · simp [P, unitBaileyAlpha]
    · rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, one_mul, ← pow_mul]
      dsimp only [P]; rw [unitBaileyAlpha]
      have h2 := two_mul_triPred_int (m + 1)
      simp only [Nat.add_sub_cancel] at h2
      have he1 : (m + 1) * (3 * (m + 1) - 1) / 2 = (m + 1) * (m + 1) + (m + 1) * m / 2 :=
        nat_eq_of_two_mul_int <| by
          have h1 := two_mul_pentPred_int (m + 1)
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h1 h2 ⊢
          linear_combination h1 - h2
      have he2 : 2 * (2 * (m + 1) - 1) + m * (3 * m - 1) / 2 =
          (m + 1) * (m + 1) + (m + 1) * m / 2 + (m + 1) :=
        nat_eq_of_two_mul_int <| by
          have h1 := two_mul_pentPred_int m
          rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1 h2 ⊢
          linear_combination h1 - h2
      rw [← mul_assoc, mul_comm ((X : R⟦X⟧) ^ _), mul_assoc, ← pow_add, he1, he2, pow_add,
        pow_add, pow_succ (-1 : R⟦X⟧)]; ring
  have hpair3 : IsBaileyPair ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) α3
      (fun n ↦ PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1) :=
    fun n ↦ by rw [rogersSelbergPair4 R n, ← (hdrop.congr_alpha hα_match) n]
  have hlim := eulerProdPow2_mul_bailey_sq R hpair3
  have hft := fTheta_neg_eq_psSum_pairs R (k := 7) (s := 2) (by decide) (by decide)
  rw [show 7 - 2 = 5 by decide] at hft
  rw [hft]
  refine hlim.trans (psSum_congr fun r ↦ ?_)
  dsimp only [α3, P]
  have he : 2 * r * r + 2 * r + r * (3 * r - 1) / 2 = jtpPowExp 7 2 (r : ℤ) :=
    nat_eq_of_two_mul_int <| by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination two_mul_pentPred_int r -
        two_mul_jtpPowExp (k := 7) (s := 2) (by decide) (by decide) (r : ℤ)
  have hinv := mul_invOfUnit_of_eq_one (u := 1 - (X : R⟦X⟧) ^ 2) (by simp)
  rw [← he, pow_add, show 2 * 2 * r + 2 = 4 * r + 2 by omega]
  linear_combination (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 2 * r) *
    (X : R⟦X⟧) ^ (r * (3 * r - 1) / 2) * (1 - (X : R⟦X⟧) ^ (4 * r + 2)) * hinv

/-- Catalog ID: LN_p024_qs_03 -/
theorem p24_qs_03 :
    p24Series3 R =
      fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 5)) * PowerSeries.invOfUnit (eulerProdPow R 2) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow2_mul_p24Series3 R)

/-- Cleared-denominator form of `LN_p024_qs_05`:
`f(-q²) * ∑_{n ≥ 0} q^{2n² + 2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n) = f(-q, -q⁶)`.
Derived from `unitBaileyPair_q` via `bailey_lemma_weak` and `bressoud_change_base`. -/
theorem eulerProdPow2_mul_p24Series5 :
    eulerProdPow R 2 * p24Series5 R = fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 6)) := by
  have hw := bailey_lemma_weak PowerSeries.constantCoeff_X (unitBaileyPair_q R)
  have hb := isBaileyPair_mul_const (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1)
    (bressoud_change_base PowerSeries.constantCoeff_X (hw.congr_beta (sum_weak_unitBaileyBeta X)))
  have hlim := eulerProdPow2_mul_bailey_sq R (hb.congr_beta fun n ↦ by
    rw [bressoud_sum_qPochhammer_X, show (X : R⟦X⟧) * X = X ^ 2 by ring, ← mul_assoc,
      inv_neg_X_denom_succ])
  have hft := fTheta_neg_eq_psSum_pairs R (k := 7) (s := 1) (by decide) (by decide)
  rw [pow_one, show 7 - 1 = 6 by decide] at hft
  rw [hft]
  refine hlim.trans (psSum_congr fun r ↦ ?_)
  have he : 2 * r * r + 2 * r + r + r * r + r * (r - 1) / 2 = jtpPowExp 7 1 (r : ℤ) :=
    nat_eq_of_two_mul_int <| by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination two_mul_triPred_int r -
        two_mul_jtpPowExp (k := 7) (s := 1) (by decide) (by decide) (r : ℤ)
  have hpow : (X : R⟦X⟧) ^ jtpPowExp 7 1 (r : ℤ) =
      (X : R⟦X⟧) ^ (2 * r * r + 2 * r) * X ^ r * X ^ (r * r) * X ^ (r * (r - 1) / 2) := by
    rw [← he, pow_add, pow_add, pow_add]
  rw [hpow, show 2 * 1 * r + 1 = 2 * r + 1 by omega]
  linear_combination (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 2 * r) * (X : R⟦X⟧) ^ r *
    (X : R⟦X⟧) ^ (r * r) * (X : R⟦X⟧) ^ (r * (r - 1) / 2) * (1 - (X : R⟦X⟧) ^ (2 * r + 1)) *
    one_sub_sq_mul_inv_add_mul_inv_sub (R := R)

/-- Catalog ID: LN_p024_qs_05 -/
theorem p24_qs_05 :
    p24Series5 R =
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 6)) * PowerSeries.invOfUnit (eulerProdPow R 2) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow2_mul_p24Series5 R)

end Mod7P24

end LostNotebook.Wave3.SlaterP24
