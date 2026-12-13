/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG.AppellFamily

/-!
# Hickerson's Universal Mock Theta Function `g(x, q)` and `m = 3` Dissection

Proves Hickerson's (1988) universal mock theta Bailey pair and Appell–Lerch representation
purely algebraically over `R⟦X⟧` and `LSQ = HahnSeries ℤ ℚ`:
* `gBaileyPair`: for `x = X^a`, `y = X^{Q-a}`, `q = X^Q` (`0 < a < Q`), constructs an explicit
  Bailey pair relative to `(1, q)` with `β_n = ((x; q)_{n+1} (y; q)_n)⁻¹` via an elementary
  induction reducing to `unitBaileyPair`.
* `toLSQ_eulerProdPow_mul_universalG`: via `bailey_pair_limit` and `jTheta_euler`, proves
  `(q^Q; q^Q)_∞ * (-1 + ∑_{n ≥ 0} q^{Q n²} / ((q^a; q^Q)_{n+1} (q^{Q-a}; q^Q)_n))`
  `= ∑_{m ∈ ℤ} (-1)^m q^{3 Q m(m+1)/2 + a} / (1 - q^{a + Q m})`.
* `toLSQ_eulerProdPow_mul_universalG_dissect3`: `m = 3` Appell–Lerch dissection expressing the
  above in terms of `kroneckerSum` and two `appellM` terms at level `3 Q`.
* `toLSQ_Phi5_expand2`, `toLSQ_Psi5_expand2`: exact level-30 Appell–Lerch + Kronecker
  decompositions of `(q^{10}; q^{10})_∞ * Φ₅(q²)` and `(q^{10}; q^{10})_∞ * Ψ₅(q²)`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook

namespace LostNotebook.Core.HickersonG

/-! ### Section 1: Power-Series `expand` Helpers and Universal `g(x, q)` Bailey Pair -/

private lemma expand_qPochhammer {R : Type*} [CommRing R] {Q : ℕ} (hQ : Q ≠ 0)
    (a q : R⟦X⟧) (n : ℕ) :
    PowerSeries.expand Q hQ (qPochhammer a q n) =
      qPochhammer (PowerSeries.expand Q hQ a) (PowerSeries.expand Q hQ q) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [qPochhammer_succ, map_mul, map_sub, map_pow, ih]

private lemma expand_invOfUnit {R : Type*} [CommRing R] {Q : ℕ} (hQ : Q ≠ 0) {u : R⟦X⟧}
    (hu : u.constantCoeff = 1) :
    PowerSeries.expand Q hQ (PowerSeries.invOfUnit u 1) =
      PowerSeries.invOfUnit (PowerSeries.expand Q hQ u) 1 := by
  have h1 : PowerSeries.expand Q hQ u * PowerSeries.expand Q hQ (PowerSeries.invOfUnit u 1) = 1 := by
    rw [← map_mul, mul_invOfUnit_of_eq_one hu, map_one]
  have hu' : (PowerSeries.expand Q hQ u).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand]; exact hu
  calc PowerSeries.expand Q hQ (PowerSeries.invOfUnit u 1)
      = PowerSeries.invOfUnit (PowerSeries.expand Q hQ u) 1 *
          (PowerSeries.expand Q hQ u * PowerSeries.expand Q hQ (PowerSeries.invOfUnit u 1)) := by
          rw [← mul_assoc, invOfUnit_mul_of_eq_one hu', one_mul]
    _ = PowerSeries.invOfUnit (PowerSeries.expand Q hQ u) 1 := by rw [h1, mul_one]

/-- Unit Bailey `α` sequence parameterized by `q`. -/
noncomputable def unitBaileyAlphaQ {R : Type*} [CommRing R] (q : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | n + 1 => (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * n / 2) * (1 + q ^ (n + 1))

lemma unitBaileyPair_X_pow (R : Type*) [CommRing R] {Q : ℕ} (hQ : Q ≠ 0) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1),
      unitBaileyAlphaQ ((X : R⟦X⟧) ^ Q) r *
        PowerSeries.invOfUnit
          (qPochhammer ((X : R⟦X⟧) ^ Q) (X ^ Q) (n - r) *
            qPochhammer ((X : R⟦X⟧) ^ Q) (X ^ Q) (n + r)) 1 =
      if n = 0 then 1 else 0 := by
  have h0 := congrArg (PowerSeries.expand Q hQ) (unitBaileyPair R n)
  rw [map_sum] at h0
  have hLHS : PowerSeries.expand Q hQ (unitBaileyBeta R n) = if n = 0 then 1 else 0 := by
    cases n <;> simp [unitBaileyBeta]
  rw [hLHS] at h0
  rw [h0]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcc : (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (X : R⟦X⟧) X (n + r)).constantCoeff = 1 := by
    rw [map_mul, constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X,
      constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X, mul_one]
  rw [one_mul, map_mul, expand_invOfUnit hQ hcc, map_mul, expand_qPochhammer, expand_qPochhammer,
    PowerSeries.expand_X]
  congr 1
  cases r with
  | zero => simp [unitBaileyAlpha, unitBaileyAlphaQ]
  | succ r' => simp [unitBaileyAlpha, unitBaileyAlphaQ, map_mul, map_add, map_pow, PowerSeries.expand_X]

/-- Positive half of Hickerson's universal `g(x, q)` Bailey `α` sequence:
`A_pos r = (-1)^r q^{r(r+1)/2} (1 - x q^r)⁻¹`. -/
noncomputable def gAlphaPos {R : Type*} [CommRing R] (x q : R⟦X⟧) (r : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ r * q ^ (r * (r + 1) / 2) * PowerSeries.invOfUnit (1 - x * q ^ r) 1

/-- Negative half of Hickerson's universal `g(x, q)` Bailey `α` sequence:
`A_neg k = (-1)^k q^{k(k+1)/2 + k} y (1 - y q^k)⁻¹`. -/
noncomputable def gAlphaNeg {R : Type*} [CommRing R] (y q : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ k * q ^ (k * (k + 1) / 2 + k) * y * PowerSeries.invOfUnit (1 - y * q ^ k) 1

/-- Hickerson's universal `g(x, q)` Bailey `α` sequence. -/
noncomputable def gAlpha {R : Type*} [CommRing R] (x y q : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => gAlphaPos x q 0
  | r + 1 => gAlphaPos x q (r + 1) + gAlphaNeg y q r

/-- Hickerson's universal `g(x, q)` Bailey `β` sequence: `((x; q)_{n+1} (y; q)_n)⁻¹`. -/
noncomputable def gBeta {R : Type*} [CommRing R] (x y q : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  PowerSeries.invOfUnit (qPochhammer x q (n + 1) * qPochhammer y q n) 1

private lemma tri_add_self (r : ℕ) : r * (r + 1) / 2 = r * (r - 1) / 2 + r := by
  cases r with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hmul : (k + 1) * (k + 1 + 1) = (k + 1) * k + (k + 1) * 2 := by ring
    rw [hmul, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

/-- **Hickerson's Universal `g(x, q)` Bailey Pair** relative to `(1, q)` over any commutative ring `R`,
assuming `x.constantCoeff = y.constantCoeff = q.constantCoeff = 0`, `x * y = q`, and the unit
Bailey pair holds for `q`. -/
theorem gBaileyPair {R : Type*} [CommRing R] {x y q : R⟦X⟧}
    (hx : x.constantCoeff = 0) (hy : y.constantCoeff = 0) (hq : q.constantCoeff = 0)
    (hxy : x * y = q)
    (hunit : ∀ n : ℕ, 1 ≤ n →
      ∑ r ∈ Finset.range (n + 1),
        unitBaileyAlphaQ q r *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r)) 1 = 0) :
    IsBaileyPair (1 : R⟦X⟧) q (gAlpha x y q) (gBeta x y q) := by
  let D : ℕ → ℕ → R⟦X⟧ := fun n r ↦
    PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r)) 1
  have hcc_q : ∀ m : ℕ, (qPochhammer q q m).constantCoeff = 1 :=
    fun m ↦ constantCoeff_qPochhammer_eq_one hq m
  have hcc_D : ∀ n r : ℕ, (qPochhammer q q (n - r) * qPochhammer q q (n + r)).constantCoeff = 1 :=
    fun n r ↦ by rw [map_mul, hcc_q, hcc_q, mul_one]
  have hcc_x : ∀ m : ℕ, (1 - x * q ^ m).constantCoeff = 1 := by
    intro m; simp [hx]
  have hcc_y : ∀ m : ℕ, (1 - y * q ^ m).constantCoeff = 1 := by
    intro m; simp [hy]
  have hD_step : ∀ n r : ℕ, r ≤ n →
      D n r = (1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r)) * D (n + 1) r := by
    intro n r hr
    have hpoch : qPochhammer q q (n + 1 - r) * qPochhammer q q (n + 1 + r) =
        (qPochhammer q q (n - r) * qPochhammer q q (n + r)) *
          ((1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r))) := by
      have h1 : n + 1 - r = (n - r) + 1 := by omega
      have h2 : n + 1 + r = (n + r) + 1 := by omega
      rw [h1, h2, qPochhammer_succ, qPochhammer_succ]
      have hp1 : q * q ^ (n - r) = q ^ (n - r + 1) := by rw [← pow_succ']
      have hp2 : q * q ^ (n + r) = q ^ (n + r + 1) := by rw [← pow_succ']
      rw [hp1, hp2]; ring
    have hmul : (qPochhammer q q (n - r) * qPochhammer q q (n + r)) *
        ((1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r)) * D (n + 1) r) = 1 := by
      calc (qPochhammer q q (n - r) * qPochhammer q q (n + r)) *
            ((1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r)) * D (n + 1) r)
          = (qPochhammer q q (n + 1 - r) * qPochhammer q q (n + 1 + r)) * D (n + 1) r := by
              rw [hpoch]; ring
        _ = 1 := mul_invOfUnit_of_eq_one (hcc_D (n + 1) r)
    calc D n r
        = D n r * ((qPochhammer q q (n - r) * qPochhammer q q (n + r)) *
            ((1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r)) * D (n + 1) r)) := by rw [hmul, mul_one]
      _ = (D n r * (qPochhammer q q (n - r) * qPochhammer q q (n + r))) *
            ((1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r)) * D (n + 1) r) := by ring
      _ = (1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r)) * D (n + 1) r := by
            rw [invOfUnit_mul_of_eq_one (hcc_D n r), one_mul]
  have hsplit : ∀ n : ℕ,
      ∑ r ∈ Finset.range (n + 1), gAlpha x y q r * D n r =
        (∑ r ∈ Finset.range (n + 1), gAlphaPos x q r * D n r) +
        (∑ k ∈ Finset.range n, gAlphaNeg y q k * D n (k + 1)) := by
    intro n
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [gAlpha, add_mul, Finset.sum_add_distrib]
    ring
  intro n
  simp only [one_mul]
  change gBeta x y q n = ∑ r ∈ Finset.range (n + 1), gAlpha x y q r * D n r
  induction n with
  | zero =>
    simp [gBeta, gAlpha, gAlphaPos, D, qPochhammer_succ, invOfUnit_one_eq_one]
  | succ n ih =>
    set F : R⟦X⟧ := (1 - x * q ^ (n + 1)) * (1 - y * q ^ n)
    have hF_cc : F.constantCoeff = 1 := by
      simp [F, hx, hy]
    have hF_beta : F * gBeta x y q (n + 1) = gBeta x y q n := by
      have hcc_n : (qPochhammer x q (n + 1) * qPochhammer y q n).constantCoeff = 1 := by
        rw [map_mul, constantCoeff_qPochhammer_eq_one hx, constantCoeff_qPochhammer_eq_one hy, mul_one]
      have hcc_n1 : (qPochhammer x q (n + 2) * qPochhammer y q (n + 1)).constantCoeff = 1 := by
        rw [map_mul, constantCoeff_qPochhammer_eq_one hx, constantCoeff_qPochhammer_eq_one hy, mul_one]
      have hprod : qPochhammer x q (n + 2) * qPochhammer y q (n + 1) =
          (qPochhammer x q (n + 1) * qPochhammer y q n) * F := by
        rw [qPochhammer_succ x q (n + 1), qPochhammer_succ y q n]; simp only [F]; ring
      have h1 : (qPochhammer x q (n + 1) * qPochhammer y q n) * (F * gBeta x y q (n + 1)) = 1 := by
        calc (qPochhammer x q (n + 1) * qPochhammer y q n) * (F * gBeta x y q (n + 1))
            = (qPochhammer x q (n + 2) * qPochhammer y q (n + 1)) * gBeta x y q (n + 1) := by
                rw [hprod]; ring
          _ = 1 := mul_invOfUnit_of_eq_one hcc_n1
      have hg : gBeta x y q n * (qPochhammer x q (n + 1) * qPochhammer y q n) = 1 :=
        invOfUnit_mul_of_eq_one hcc_n
      calc F * gBeta x y q (n + 1)
          = (gBeta x y q n * (qPochhammer x q (n + 1) * qPochhammer y q n)) *
              (F * gBeta x y q (n + 1)) := by
              rw [hg, one_mul]
        _ = gBeta x y q n * ((qPochhammer x q (n + 1) * qPochhammer y q n) *
              (F * gBeta x y q (n + 1))) := by ring
        _ = gBeta x y q n := by rw [h1, mul_one]
    suffices hstep : F * (∑ r ∈ Finset.range (n + 2), gAlpha x y q r * D (n + 1) r) =
        ∑ r ∈ Finset.range (n + 1), gAlpha x y q r * D n r by
      have hEq : F * gBeta x y q (n + 1) =
          F * (∑ r ∈ Finset.range (n + 2), gAlpha x y q r * D (n + 1) r) := by
        rw [hF_beta, ih, ← hstep]
      have hmul := congrArg (PowerSeries.invOfUnit F 1 * ·) hEq
      simpa [← mul_assoc, invOfUnit_mul_of_eq_one hF_cc] using hmul
    rw [← sub_eq_zero, hsplit (n + 1), hsplit n]
    -- Rewrite the `n`-sums over the `(n + 1)` ranges by appending a zero boundary term
    have hpos_n : ∑ r ∈ Finset.range (n + 1), gAlphaPos x q r * D n r =
        ∑ r ∈ Finset.range (n + 2),
          gAlphaPos x q r * ((1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r)) * D (n + 1) r) := by
      symm
      rw [Finset.sum_range_succ]
      have hlast : n + 1 - (n + 1) = 0 := Nat.sub_self _
      rw [hlast, pow_zero, sub_self, zero_mul, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hD_step n r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    have hneg_n : ∑ k ∈ Finset.range n, gAlphaNeg y q k * D n (k + 1) =
        ∑ k ∈ Finset.range (n + 1),
          gAlphaNeg y q k * ((1 - q ^ (n - k)) * (1 - q ^ (n + 2 + k)) * D (n + 1) (k + 1)) := by
      rw [Finset.sum_range_succ]
      have hlast : n - n = 0 := Nat.sub_self _
      rw [hlast, pow_zero, sub_self, zero_mul, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k + 1 ≤ n := Finset.mem_range.mp hk
      have hstep' := hD_step n (k + 1) hk_le
      have h1 : n + 1 - (k + 1) = n - k := by omega
      have h2 : n + 1 + (k + 1) = n + 2 + k := by omega
      rw [h1, h2] at hstep'
      rw [hstep']
    rw [hpos_n, hneg_n, mul_add, add_sub_add_comm, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    -- Simplify the positive-half difference term-by-term
    have hpos_diff : ∀ r ∈ Finset.range (n + 2),
        F * (gAlphaPos x q r * D (n + 1) r) -
          gAlphaPos x q r * ((1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r)) * D (n + 1) r) =
        ((-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * q ^ (n + 1) -
          y * q ^ n * ((-1 : R⟦X⟧) ^ r * q ^ (r * (r + 1) / 2))) * D (n + 1) r := by
      intro r hr
      have hr_le : r ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hfactor : F - (1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r)) =
          (q ^ (n + 1 - r) - y * q ^ n) * (1 - x * q ^ r) := by
        simp only [F]
        have h1 : x * q ^ (n + 1) * (y * q ^ n) = q ^ (n + 1 - r) * q ^ (n + 1 + r) := by
          have hexp : (n + 1 - r) + (n + 1 + r) = 2 * n + 2 := by omega
          rw [← pow_add, hexp]
          calc x * q ^ (n + 1) * (y * q ^ n)
              = (x * y) * (q ^ (n + 1) * q ^ n) := by ring
            _ = q * q ^ (n + 1 + n) := by rw [hxy, ← pow_add]
            _ = q ^ (2 * n + 2) := by rw [← pow_succ']; congr 1; omega
        have h2 : q ^ (n + 1 - r) * (x * q ^ r) = x * q ^ (n + 1) := by
          calc q ^ (n + 1 - r) * (x * q ^ r) = x * (q ^ (n + 1 - r) * q ^ r) := by ring
            _ = x * q ^ (n + 1 - r + r) := by rw [← pow_add]
            _ = x * q ^ (n + 1) := by rw [Nat.sub_add_cancel hr_le]
        have h3 : y * q ^ n * (x * q ^ r) = q ^ (n + 1 + r) := by
          calc y * q ^ n * (x * q ^ r) = (x * y) * (q ^ n * q ^ r) := by ring
            _ = q * q ^ (n + r) := by rw [hxy, ← pow_add]
            _ = q ^ (n + 1 + r) := by rw [← pow_succ']; congr 1; omega
        linear_combination h1 + h2 - h3
      have hcancel : (F - (1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r))) * gAlphaPos x q r =
          (-1 : R⟦X⟧) ^ r * q ^ (r * (r + 1) / 2) * (q ^ (n + 1 - r) - y * q ^ n) := by
        rw [hfactor, gAlphaPos]
        calc (q ^ (n + 1 - r) - y * q ^ n) * (1 - x * q ^ r) *
              ((-1 : R⟦X⟧) ^ r * q ^ (r * (r + 1) / 2) * PowerSeries.invOfUnit (1 - x * q ^ r) 1)
            = (-1 : R⟦X⟧) ^ r * q ^ (r * (r + 1) / 2) * (q ^ (n + 1 - r) - y * q ^ n) *
                ((1 - x * q ^ r) * PowerSeries.invOfUnit (1 - x * q ^ r) 1) := by ring
          _ = (-1 : R⟦X⟧) ^ r * q ^ (r * (r + 1) / 2) * (q ^ (n + 1 - r) - y * q ^ n) := by
                rw [mul_invOfUnit_of_eq_one (hcc_x r), mul_one]
      have hqpow : q ^ (r * (r + 1) / 2) * q ^ (n + 1 - r) = q ^ (r * (r - 1) / 2) * q ^ (n + 1) := by
        rw [← pow_add, ← pow_add, tri_add_self r]
        congr 1; omega
      calc F * (gAlphaPos x q r * D (n + 1) r) -
            gAlphaPos x q r * ((1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r)) * D (n + 1) r)
          = ((F - (1 - q ^ (n + 1 - r)) * (1 - q ^ (n + 1 + r))) * gAlphaPos x q r) * D (n + 1) r := by
              ring
        _ = ((-1 : R⟦X⟧) ^ r * (q ^ (r * (r + 1) / 2) * q ^ (n + 1 - r)) -
              y * q ^ n * ((-1 : R⟦X⟧) ^ r * q ^ (r * (r + 1) / 2))) * D (n + 1) r := by
              rw [hcancel]; ring
        _ = ((-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * q ^ (n + 1) -
              y * q ^ n * ((-1 : R⟦X⟧) ^ r * q ^ (r * (r + 1) / 2))) * D (n + 1) r := by
              rw [hqpow]; ring
    -- Simplify the negative-half difference term-by-term
    have hneg_diff : ∀ k ∈ Finset.range (n + 1),
        F * (gAlphaNeg y q k * D (n + 1) (k + 1)) -
          gAlphaNeg y q k * ((1 - q ^ (n - k)) * (1 - q ^ (n + 2 + k)) * D (n + 1) (k + 1)) =
        ((-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * (k + 2) / 2) * q ^ (n + 1) -
          y * q ^ n * ((-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * k / 2))) * D (n + 1) (k + 1) := by
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfactor : F - (1 - q ^ (n - k)) * (1 - q ^ (n + 2 + k)) =
          (q ^ (n - k) - x * q ^ (n + 1)) * (1 - y * q ^ k) := by
        simp only [F]
        have h1 : x * q ^ (n + 1) * (y * q ^ n) = q ^ (n - k) * q ^ (n + 2 + k) := by
          have hexp : (n - k) + (n + 2 + k) = 2 * n + 2 := by omega
          rw [← pow_add, hexp]
          calc x * q ^ (n + 1) * (y * q ^ n)
              = (x * y) * (q ^ (n + 1) * q ^ n) := by ring
            _ = q * q ^ (n + 1 + n) := by rw [hxy, ← pow_add]
            _ = q ^ (2 * n + 2) := by rw [← pow_succ']; congr 1; omega
        have h2 : q ^ (n - k) * (y * q ^ k) = y * q ^ n := by
          calc q ^ (n - k) * (y * q ^ k) = y * (q ^ (n - k) * q ^ k) := by ring
            _ = y * q ^ (n - k + k) := by rw [← pow_add]
            _ = y * q ^ n := by rw [Nat.sub_add_cancel hk_le]
        have h3 : x * q ^ (n + 1) * (y * q ^ k) = q ^ (n + 2 + k) := by
          calc x * q ^ (n + 1) * (y * q ^ k) = (x * y) * (q ^ (n + 1) * q ^ k) := by ring
            _ = q * q ^ (n + 1 + k) := by rw [hxy, ← pow_add]
            _ = q ^ (n + 2 + k) := by rw [← pow_succ']; congr 1; omega
        linear_combination h1 + h2 - h3
      have hcancel : (F - (1 - q ^ (n - k)) * (1 - q ^ (n + 2 + k))) * gAlphaNeg y q k =
          (-1 : R⟦X⟧) ^ k * q ^ (k * (k + 1) / 2 + k) * y * (q ^ (n - k) - x * q ^ (n + 1)) := by
        rw [hfactor, gAlphaNeg]
        calc (q ^ (n - k) - x * q ^ (n + 1)) * (1 - y * q ^ k) *
              ((-1 : R⟦X⟧) ^ k * q ^ (k * (k + 1) / 2 + k) * y * PowerSeries.invOfUnit (1 - y * q ^ k) 1)
            = (-1 : R⟦X⟧) ^ k * q ^ (k * (k + 1) / 2 + k) * y * (q ^ (n - k) - x * q ^ (n + 1)) *
                ((1 - y * q ^ k) * PowerSeries.invOfUnit (1 - y * q ^ k) 1) := by ring
          _ = (-1 : R⟦X⟧) ^ k * q ^ (k * (k + 1) / 2 + k) * y * (q ^ (n - k) - x * q ^ (n + 1)) := by
                rw [mul_invOfUnit_of_eq_one (hcc_y k), mul_one]
      have hq1 : q ^ (k * (k + 1) / 2 + k) * q ^ (n - k) = q ^ ((k + 1) * k / 2) * q ^ n := by
        rw [← pow_add, ← pow_add]
        congr 1; rw [mul_comm (k + 1) k]; omega
      have hq2 : q ^ (k * (k + 1) / 2 + k) * (x * y) = q ^ ((k + 1) * (k + 2) / 2) := by
        rw [hxy, ← pow_succ]
        congr 1
        have htri := tri_add_self (k + 1)
        simp only [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 from rfl] at htri
        rw [mul_comm (k + 1) k] at htri
        omega
      calc F * (gAlphaNeg y q k * D (n + 1) (k + 1)) -
            gAlphaNeg y q k * ((1 - q ^ (n - k)) * (1 - q ^ (n + 2 + k)) * D (n + 1) (k + 1))
          = ((F - (1 - q ^ (n - k)) * (1 - q ^ (n + 2 + k))) * gAlphaNeg y q k) * D (n + 1) (k + 1) := by
              ring
        _ = ((-1 : R⟦X⟧) ^ k * y * (q ^ (k * (k + 1) / 2 + k) * q ^ (n - k)) -
              (-1 : R⟦X⟧) ^ k * (q ^ (k * (k + 1) / 2 + k) * (x * y)) * q ^ (n + 1)) *
              D (n + 1) (k + 1) := by
              rw [hcancel]; ring
        _ = ((-1 : R⟦X⟧) ^ k * y * (q ^ ((k + 1) * k / 2) * q ^ n) -
              (-1 : R⟦X⟧) ^ k * q ^ ((k + 1) * (k + 2) / 2) * q ^ (n + 1)) * D (n + 1) (k + 1) := by
              rw [hq1, hq2]
        _ = ((-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * (k + 2) / 2) * q ^ (n + 1) -
              y * q ^ n * ((-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * k / 2))) * D (n + 1) (k + 1) := by
              rw [pow_succ]; ring
    rw [Finset.sum_congr rfl hpos_diff, Finset.sum_congr rfl hneg_diff]
    -- Recombine into `(q^{n+1} - y q^n) * ∑ unitBaileyAlphaQ q r * D (n + 1) r = 0`
    have hcomb :
        (∑ r ∈ Finset.range (n + 2),
          ((-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * q ^ (n + 1) -
            y * q ^ n * ((-1 : R⟦X⟧) ^ r * q ^ (r * (r + 1) / 2))) * D (n + 1) r) +
        (∑ k ∈ Finset.range (n + 1),
          ((-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * (k + 2) / 2) * q ^ (n + 1) -
            y * q ^ n * ((-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * k / 2))) * D (n + 1) (k + 1)) =
        (q ^ (n + 1) - y * q ^ n) *
          ∑ r ∈ Finset.range (n + 2), unitBaileyAlphaQ q r * D (n + 1) r := by
      rw [Finset.sum_range_succ' (n := n + 1), Finset.sum_range_succ' (n := n + 1),
        mul_add (q ^ (n + 1) - y * q ^ n), Finset.mul_sum]
      have h0 :
          ((-1 : R⟦X⟧) ^ 0 * q ^ (0 * (0 - 1) / 2) * q ^ (n + 1) -
            y * q ^ n * ((-1 : R⟦X⟧) ^ 0 * q ^ (0 * (0 + 1) / 2))) * D (n + 1) 0 =
          (q ^ (n + 1) - y * q ^ n) * (unitBaileyAlphaQ q 0 * D (n + 1) 0) := by
        simp [unitBaileyAlphaQ]
      have hrest :
          (∑ k ∈ Finset.range (n + 1),
            ((-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * (k + 1 - 1) / 2) * q ^ (n + 1) -
              y * q ^ n * ((-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * (k + 1 + 1) / 2))) *
              D (n + 1) (k + 1)) +
          (∑ k ∈ Finset.range (n + 1),
            ((-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * (k + 2) / 2) * q ^ (n + 1) -
              y * q ^ n * ((-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * k / 2))) *
              D (n + 1) (k + 1)) =
          ∑ k ∈ Finset.range (n + 1),
            (q ^ (n + 1) - y * q ^ n) * (unitBaileyAlphaQ q (k + 1) * D (n + 1) (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have htri : (k + 1) * (k + 2) / 2 = (k + 1) * k / 2 + (k + 1) := by
          simpa [Nat.add_sub_cancel] using tri_add_self (k + 1)
        simp only [unitBaileyAlphaQ, Nat.add_sub_cancel]
        rw [show k + 1 + 1 = k + 2 from rfl, htri, pow_add q ((k + 1) * k / 2) (k + 1)]
        ring
      rw [add_right_comm, hrest, h0]
    rw [hcomb, hunit (n + 1) (Nat.succ_pos n), mul_zero]

/-! ### Section 2: Hickerson's Universal Mock Theta Series `universalG` and Bilateral Formula -/

/-- Hickerson's universal mock theta sum over `R⟦X⟧`:
`universalG R a Q = -1 + ∑_{n ≥ 0} q^{Q n²} / ((q^a; q^Q)_{n+1} (q^{Q-a}; q^Q)_n)`. -/
noncomputable def universalG (R : Type*) [CommRing R] (a Q : ℕ) : R⟦X⟧ :=
  -1 + psSum fun n ↦ (X : R⟦X⟧) ^ (Q * n * n) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ a) (X ^ Q) (n + 1) *
      qPochhammer ((X : R⟦X⟧) ^ (Q - a)) (X ^ Q) n) 1

lemma Phi5_eq_universalG (R : Type*) [CommRing R] : Phi5 R = universalG R 1 5 := by
  simp [Phi5, universalG]

lemma Psi5_eq_universalG (R : Type*) [CommRing R] : Psi5 R = universalG R 2 5 := rfl

lemma expand_universalG (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) {a Q : ℕ}
    (ha0 : 0 < a) (haQ : a < Q) :
    PowerSeries.expand k hk (universalG R a Q) = universalG R (k * a) (k * Q) := by
  have hQ0 : 0 < Q := lt_trans ha0 haQ
  have hQ_sub : k * (Q - a) = k * Q - k * a := Nat.mul_sub_left_distrib k Q a
  have hcc : ∀ n : ℕ, (qPochhammer ((X : R⟦X⟧) ^ a) (X ^ Q) (n + 1) *
      qPochhammer ((X : R⟦X⟧) ^ (Q - a)) (X ^ Q) n).constantCoeff = 1 := by
    intro n
    rw [map_mul, constantCoeff_qPochhammer_eq_one (by simp [show a ≠ 0 by omega]),
      constantCoeff_qPochhammer_eq_one (by simp [show Q - a ≠ 0 by omega]), mul_one]
  unfold universalG
  rw [map_add, map_neg, map_one]
  congr 1
  have hord1 : ∀ n d : ℕ, d < n →
      ((X : R⟦X⟧) ^ (Q * n * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ a) (X ^ Q) (n + 1) *
          qPochhammer ((X : R⟦X⟧) ^ (Q - a)) (X ^ Q) n) 1).coeff d = 0 := by
    intro n d hd
    have hle : n ≤ Q * n * n := by
      calc n ≤ n * n := Nat.le_mul_self n
        _ ≤ Q * (n * n) := Nat.le_mul_of_pos_left _ hQ0
        _ = Q * n * n := by ring
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hord2 : ∀ n d : ℕ, d < n →
      ((X : R⟦X⟧) ^ (k * Q * n * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (k * a)) (X ^ (k * Q)) (n + 1) *
          qPochhammer ((X : R⟦X⟧) ^ (k * Q - k * a)) (X ^ (k * Q)) n) 1).coeff d = 0 := by
    intro n d hd
    have hkQ : 0 < k * Q := Nat.mul_pos (Nat.pos_of_ne_zero hk) hQ0
    have hle : n ≤ k * Q * n * n := by
      calc n ≤ n * n := Nat.le_mul_self n
        _ ≤ (k * Q) * (n * n) := Nat.le_mul_of_pos_left _ hkQ
        _ = k * Q * n * n := by ring
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hterm : ∀ n : ℕ,
      PowerSeries.expand k hk ((X : R⟦X⟧) ^ (Q * n * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ a) (X ^ Q) (n + 1) *
          qPochhammer ((X : R⟦X⟧) ^ (Q - a)) (X ^ Q) n) 1) =
      (X : R⟦X⟧) ^ (k * Q * n * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (k * a)) (X ^ (k * Q)) (n + 1) *
          qPochhammer ((X : R⟦X⟧) ^ (k * Q - k * a)) (X ^ (k * Q)) n) 1 := by
    intro n
    rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, expand_invOfUnit hk (hcc n),
      map_mul, expand_qPochhammer, expand_qPochhammer, map_pow, map_pow, map_pow,
      PowerSeries.expand_X, ← pow_mul, ← pow_mul, ← pow_mul,
      show k * (Q * n * n) = k * Q * n * n by ring,
      show k * (Q - a) = k * Q - k * a from hQ_sub]
  ext d
  by_cases hd : k ∣ d
  · rcases hd with ⟨m, rfl⟩
    rw [PowerSeries.coeff_expand_mul k hk, coeff_psSum_eq_sum hord1 (N := m + 1) (by omega),
      coeff_psSum_eq_sum hord2 (N := k * m + 1) (by omega), map_sum, map_sum]
    have hord2_ext : ∀ n ∈ Finset.range (k * m + 1), n ∉ Finset.range (m + 1) →
        ((X : R⟦X⟧) ^ (k * Q * n * n) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (k * a)) (X ^ (k * Q)) (n + 1) *
            qPochhammer ((X : R⟦X⟧) ^ (k * Q - k * a)) (X ^ (k * Q)) n) 1).coeff (k * m) = 0 := by
      intro n _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      have hle : k * m < k * Q * n * n := by
        have h1 : m < n := by omega
        have h2 : n ≤ n * n := Nat.le_mul_self n
        have h3 : n * n ≤ Q * (n * n) := Nat.le_mul_of_pos_left _ hQ0
        have h4 : m < Q * (n * n) := lt_of_lt_of_le h1 (le_trans h2 h3)
        have h5 := Nat.mul_lt_mul_of_pos_left h4 (Nat.pos_of_ne_zero hk)
        have h6 : k * (Q * (n * n)) = k * Q * n * n := by ring
        omega
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
    rw [← Finset.sum_subset (Finset.range_mono (by
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      nlinarith : m + 1 ≤ k * m + 1)) hord2_ext]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← PowerSeries.coeff_expand_mul k hk, hterm n]
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ hd]
    rw [coeff_psSum_eq_sum hord2 (N := d + 1) (by omega), map_sum]
    symm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [← hterm n, PowerSeries.coeff_expand_of_not_dvd k hk _ hd]

private lemma toLSQ_invOfUnit_one_sub_X_pow {m : ℕ} (hm : 0 < m) :
    toLSQ (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ m) 1) = invOneSub 1 (m : ℤ) := by
  have hcc : (1 - (X : ℤ⟦X⟧) ^ m).constantCoeff = 1 := by simp [show m ≠ 0 by omega]
  have h1 : (1 - zC 1 * qPow (m : ℤ)) * toLSQ (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ m) 1) = 1 := by
    have hmul := congrArg toLSQ (mul_invOfUnit_of_eq_one hcc)
    simpa [map_mul, map_sub, map_one, toLSQ_X_pow, zC_one] using hmul
  calc toLSQ (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ m) 1)
      = (invOneSub 1 (m : ℤ) * (1 - zC 1 * qPow (m : ℤ))) *
          toLSQ (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ m) 1) := by
          rw [invOneSub_mul (by norm_num) (m : ℤ) (by omega), one_mul]
    _ = invOneSub 1 (m : ℤ) * ((1 - zC 1 * qPow (m : ℤ)) *
          toLSQ (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ m) 1)) := by ring
    _ = invOneSub 1 (m : ℤ) := by rw [h1, mul_one]

private lemma toLSQ_psSum {f : ℕ → ℤ⟦X⟧}
    (hf : ∀ (n d : ℕ), d < n → (f n).coeff d = 0) :
    ∃ hsum : IsSummableLS (fun m : ℤ ↦ if 0 ≤ m then toLSQ (f m.toNat) else 0),
      toLSQ (psSum f) = lsSum (fun m : ℤ ↦ if 0 ≤ m then toLSQ (f m.toNat) else 0) hsum := by
  have hsum : IsSummableLS (fun m : ℤ ↦ if 0 ≤ m then toLSQ (f m.toNat) else 0) :=
    { bddBelow := ⟨0, fun m d hd ↦ by
        split_ifs
        · exact coeff_toLSQ_neg _ hd
        · simp⟩
      finCutoff := fun d ↦ by
        cases d with
        | ofNat k =>
          refine ⟨k, fun m hm ↦ ?_⟩
          split_ifs with h0
          · change (toLSQ (f m.toNat)).coeff (k : ℤ) = 0
            rw [coeff_toLSQ_ofNat, hf m.toNat k (by omega), Int.cast_zero]
          · simp
        | negSucc k =>
          exact ⟨0, fun m _ ↦ by
            split_ifs
            · exact coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)
            · simp⟩ }
  refine ⟨hsum, ?_⟩
  ext d
  cases d with
  | ofNat k =>
    change (toLSQ (psSum f)).coeff (k : ℤ) =
      (lsSum (fun m : ℤ ↦ if 0 ≤ m then toLSQ (f m.toNat) else 0) hsum).coeff (k : ℤ)
    rw [coeff_toLSQ_ofNat, coeff_psSum_eq_sum hf (N := k + 1) (by omega), map_sum, Int.cast_sum]
    rw [coeff_lsSum_eq_Icc hsum (M := k) (fun m hm ↦ by
      split_ifs with h0
      · rw [coeff_toLSQ_ofNat, hf m.toNat k (by omega), Int.cast_zero]
      · simp)]
    symm
    have hfilt :
        ∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          (if 0 ≤ m then toLSQ (f m.toNat) else 0).coeff (k : ℤ) =
        ∑ m ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)).filter (fun m : ℤ ↦ 0 ≤ m),
          (toLSQ (f m.toNat)).coeff (k : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_nbij' (fun m : ℤ ↦ m.toNat) (fun n : ℕ ↦ (n : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
    · intro m hm; simp only [Finset.mem_filter] at hm; omega
    · intro n _; simp
    · intro m _; exact coeff_toLSQ_ofNat (f m.toNat) k
  | negSucc k =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero k),
      coeff_lsSum_eq_Icc hsum (M := 0) (fun m _ ↦ by
        split_ifs
        · exact coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)
        · simp)]
    simp [coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)]

lemma isSummableLS_universalG_rhs {a Q : ℤ} (hQ : 0 < Q) :
    IsSummableLS (fun m : ℤ ↦
      zSignPow (-1) m * qPow (3 * Q * (m * (m + 1) / 2) + a) * invOneSub 1 (a + Q * m)) := by
  have h3Q : 0 < 3 * Q := by omega
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear h3Q (3 * Q)
  have hexp_eq : ∀ m : ℤ, 3 * Q * (m * (m + 1) / 2) + a = jExp (3 * Q) (3 * Q) m + a := by
    intro m; unfold jExp
    have h1 := two_mul_div_two_mul_pred m
    have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
      have := two_mul_div_two_mul_pred (m + 1)
      have hmul : (m + 1) * (m + 1 - 1) = m * (m + 1) := by ring
      rw [hmul] at this; exact this
    have hmul : 2 * (3 * Q * (m * (m + 1) / 2) + a) =
        2 * (3 * Q * (m * (m - 1) / 2) + 3 * Q * m + a) := by
      linear_combination 3 * Q * h2 - 3 * Q * h1
    omega
  refine ⟨⟨B + a, fun m d hd ↦ ?_⟩, fun d ↦ ⟨(d - a).natAbs + C + 1, fun m hm ↦ ?_⟩⟩
  · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul, hexp_eq m,
      coeff_invOneSub_eq_zero_of_lt_zero (by norm_num) _ _ (by have := (hBC m).1; unfold jExp; omega),
      mul_zero]
  · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul, hexp_eq m,
      coeff_invOneSub_eq_zero_of_lt_zero (by norm_num) _ _ (by
        have := (hBC m).2 (d - a) (by omega); unfold jExp; omega),
      mul_zero]

private lemma universalG_term_nonneg {a Q : ℕ} (ha0 : 0 < a) (_haQ : a < Q) {m : ℤ} (hm : 0 ≤ m) :
    toLSQ (((X : ℤ⟦X⟧) ^ Q) ^ (m.toNat * m.toNat) * gAlphaPos ((X : ℤ⟦X⟧) ^ a) (X ^ Q) m.toNat) -
      zSignPow (-1) m * qPow (jExp (3 * (Q : ℤ)) (Q : ℤ) (-m)) =
    zSignPow (-1) m * qPow (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) *
      invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) := by
  set r : ℕ := m.toNat
  have hmr : (r : ℤ) = m := Int.toNat_of_nonneg hm
  have h2r : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self r).two_dvd
  have h2rz : (2 : ℤ) * ((r * (r + 1) / 2 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) + 1) := by
    exact_mod_cast h2r
  have hpos_val : toLSQ (((X : ℤ⟦X⟧) ^ Q) ^ (r * r) * gAlphaPos ((X : ℤ⟦X⟧) ^ a) (X ^ Q) r) =
      zSignPow (-1) m * qPow ((Q : ℤ) * ((r : ℤ) * (r : ℤ) + ((r * (r + 1) / 2 : ℕ) : ℤ))) *
        invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) := by
    simp only [gAlphaPos, map_mul, map_pow, map_neg, map_one, ← pow_mul]
    have hinv : toLSQ (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ a * X ^ (Q * r)) 1) =
        invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) := by
      rw [← pow_add, toLSQ_invOfUnit_one_sub_X_pow (by omega)]
      congr 1; push_cast; rw [hmr]
    rw [hinv, ← map_pow, ← map_pow, toLSQ_X_pow, toLSQ_X_pow]
    have hsign : (-1 : LSQ) ^ r = zSignPow (-1) m := by
      rw [← hmr]; unfold zSignPow
      rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht, ite_eq_left (by omega), show t + t = 2 * t by omega, pow_mul, neg_one_sq, one_pow]
      · rw [ht, ite_eq_right (by omega), pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
          zC_neg, zC_one]
    rw [hsign]
    calc qPow ((Q * (r * r) : ℕ) : ℤ) * (zSignPow (-1) m * qPow ((Q * (r * (r + 1) / 2) : ℕ) : ℤ) *
          invOneSub 1 ((a : ℤ) + (Q : ℤ) * m))
        = zSignPow (-1) m * (qPow ((Q * (r * r) : ℕ) : ℤ) * qPow ((Q * (r * (r + 1) / 2) : ℕ) : ℤ)) *
            invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) := by ring
      _ = zSignPow (-1) m * qPow ((Q : ℤ) * ((r : ℤ) * (r : ℤ) + ((r * (r + 1) / 2 : ℕ) : ℤ))) *
            invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) := by
          rw [qPow_mul_qPow, show ((Q * (r * r) : ℕ) : ℤ) + ((Q * (r * (r + 1) / 2) : ℕ) : ℤ) =
            (Q : ℤ) * ((r : ℤ) * (r : ℤ) + ((r * (r + 1) / 2 : ℕ) : ℤ)) by push_cast; ring]
  have hexp1 : jExp (3 * (Q : ℤ)) (Q : ℤ) (-m) =
      (Q : ℤ) * ((r : ℤ) * (r : ℤ) + ((r * (r + 1) / 2 : ℕ) : ℤ)) := by
    unfold jExp
    have h1 := two_mul_div_two_mul_pred (-m)
    have hmul : 2 * (3 * (Q : ℤ) * ((-m) * (-m - 1) / 2) + (Q : ℤ) * (-m)) =
        2 * ((Q : ℤ) * ((r : ℤ) * (r : ℤ) + ((r * (r + 1) / 2 : ℕ) : ℤ))) := by
      rw [← hmr] at h1 ⊢
      linear_combination 3 * (Q : ℤ) * h1 - (Q : ℤ) * h2rz
    omega
  have hexp2 : (Q : ℤ) * ((r : ℤ) * (r : ℤ) + ((r * (r + 1) / 2 : ℕ) : ℤ)) + ((a : ℤ) + (Q : ℤ) * m) =
      3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ) := by
    have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
      have := two_mul_div_two_mul_pred (m + 1)
      have hm' : (m + 1) * (m + 1 - 1) = m * (m + 1) := by ring
      rw [hm'] at this; exact this
    have hmul : 2 * ((Q : ℤ) * ((r : ℤ) * (r : ℤ) + ((r * (r + 1) / 2 : ℕ) : ℤ)) +
          ((a : ℤ) + (Q : ℤ) * m)) =
        2 * (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) := by
      rw [← hmr] at h2 ⊢
      linear_combination (Q : ℤ) * h2rz - 3 * (Q : ℤ) * h2
    omega
  have hinv_sub : invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) - 1 =
      qPow ((a : ℤ) + (Q : ℤ) * m) * invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) := by
    have h1 := invOneSub_mul (by norm_num : (1 : ℤ) ^ 2 = 1) ((a : ℤ) + (Q : ℤ) * m) (by
      intro ⟨_, hz⟩; nlinarith)
    rw [zC_one, one_mul, mul_sub, mul_one] at h1
    linear_combination h1
  rw [hpos_val, hexp1]
  calc zSignPow (-1) m * qPow ((Q : ℤ) * ((r : ℤ) * (r : ℤ) + ((r * (r + 1) / 2 : ℕ) : ℤ))) *
          invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) -
        zSignPow (-1) m * qPow ((Q : ℤ) * ((r : ℤ) * (r : ℤ) + ((r * (r + 1) / 2 : ℕ) : ℤ)))
      = zSignPow (-1) m * qPow ((Q : ℤ) * ((r : ℤ) * (r : ℤ) + ((r * (r + 1) / 2 : ℕ) : ℤ))) *
          (invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) - 1) := by ring
    _ = zSignPow (-1) m * (qPow ((Q : ℤ) * ((r : ℤ) * (r : ℤ) + ((r * (r + 1) / 2 : ℕ) : ℤ))) *
          qPow ((a : ℤ) + (Q : ℤ) * m)) * invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) := by
          rw [hinv_sub]; ring
    _ = zSignPow (-1) m * qPow (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) *
          invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) := by
          rw [qPow_mul_qPow, hexp2]

private lemma universalG_term_neg {a Q : ℕ} (_ha0 : 0 < a) (haQ : a < Q) {m : ℤ} (hm : m < 0) :
    toLSQ (((X : ℤ⟦X⟧) ^ Q) ^ (m.natAbs * m.natAbs) *
        gAlphaNeg ((X : ℤ⟦X⟧) ^ (Q - a)) (X ^ Q) (m.natAbs - 1)) -
      zSignPow (-1) m * qPow (jExp (3 * (Q : ℤ)) (Q : ℤ) (-m)) =
    zSignPow (-1) m * qPow (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) *
      invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) := by
  set k : ℕ := m.natAbs - 1
  have hmk : m = -((k : ℤ) + 1) := by omega
  have hnat : m.natAbs = k + 1 := by omega
  have h2k : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have h2kz : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast h2k
  have hneg_val : toLSQ (((X : ℤ⟦X⟧) ^ Q) ^ (m.natAbs * m.natAbs) *
        gAlphaNeg ((X : ℤ⟦X⟧) ^ (Q - a)) (X ^ Q) k) =
      -zSignPow (-1) m *
        qPow ((Q : ℤ) * (((k : ℤ) + 1) * ((k : ℤ) + 1) + ((k * (k + 1) / 2 : ℕ) : ℤ) + (k : ℤ) + 1) - (a : ℤ)) *
        invOneSub 1 (-((a : ℤ) + (Q : ℤ) * m)) := by
    rw [hnat]
    simp only [gAlphaNeg, map_mul, map_pow, map_neg, map_one, ← pow_mul]
    have hinv : toLSQ (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (Q - a) * X ^ (Q * k)) 1) =
        invOneSub 1 (-((a : ℤ) + (Q : ℤ) * m)) := by
      rw [← pow_add, toLSQ_invOfUnit_one_sub_X_pow (by omega)]
      congr 1; rw [hmk]; zify [le_of_lt haQ]; ring
    rw [hinv, ← map_pow, ← map_pow, ← map_pow, toLSQ_X_pow, toLSQ_X_pow, toLSQ_X_pow]
    have hsign : (-1 : LSQ) ^ k = -zSignPow (-1) m := by
      rw [hmk, zSignPow_neg]; unfold zSignPow
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht, ite_eq_right (by omega), show t + t = 2 * t by omega, pow_mul, neg_one_sq,
          one_pow, zC_neg, zC_one, neg_neg]
      · rw [ht, ite_eq_left (by omega), pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hsign]
    have hexp_n : ((Q * ((k + 1) * (k + 1)) : ℕ) : ℤ) +
          ((Q * (k * (k + 1) / 2 + k) : ℕ) : ℤ) + ((Q - a : ℕ) : ℤ) =
        (Q : ℤ) * (((k : ℤ) + 1) * ((k : ℤ) + 1) + ((k * (k + 1) / 2 : ℕ) : ℤ) + (k : ℤ) + 1) - (a : ℤ) := by
      zify [le_of_lt haQ]; ring
    calc qPow ((Q * ((k + 1) * (k + 1)) : ℕ) : ℤ) *
          (-zSignPow (-1) m * qPow ((Q * (k * (k + 1) / 2 + k) : ℕ) : ℤ) *
            qPow ((Q - a : ℕ) : ℤ) * invOneSub 1 (-((a : ℤ) + (Q : ℤ) * m)))
        = -zSignPow (-1) m * (qPow ((Q * ((k + 1) * (k + 1)) : ℕ) : ℤ) *
            qPow ((Q * (k * (k + 1) / 2 + k) : ℕ) : ℤ) * qPow ((Q - a : ℕ) : ℤ)) *
            invOneSub 1 (-((a : ℤ) + (Q : ℤ) * m)) := by ring
      _ = -zSignPow (-1) m *
            qPow ((Q : ℤ) * (((k : ℤ) + 1) * ((k : ℤ) + 1) + ((k * (k + 1) / 2 : ℕ) : ℤ) + (k : ℤ) + 1) - (a : ℤ)) *
            invOneSub 1 (-((a : ℤ) + (Q : ℤ) * m)) := by
          rw [qPow_mul_qPow, qPow_mul_qPow, hexp_n]
  have hexp1 : jExp (3 * (Q : ℤ)) (Q : ℤ) (-m) + (-((a : ℤ) + (Q : ℤ) * m)) =
      (Q : ℤ) * (((k : ℤ) + 1) * ((k : ℤ) + 1) + ((k * (k + 1) / 2 : ℕ) : ℤ) + (k : ℤ) + 1) - (a : ℤ) := by
    unfold jExp
    have h1 := two_mul_div_two_mul_pred (-m)
    have hmul : 2 * (3 * (Q : ℤ) * ((-m) * (-m - 1) / 2) + (Q : ℤ) * (-m) +
          (-((a : ℤ) + (Q : ℤ) * m))) =
        2 * ((Q : ℤ) * (((k : ℤ) + 1) * ((k : ℤ) + 1) + ((k * (k + 1) / 2 : ℕ) : ℤ) +
          (k : ℤ) + 1) - (a : ℤ)) := by
      rw [hmk] at h1 ⊢
      linear_combination 3 * (Q : ℤ) * h1 - (Q : ℤ) * h2kz
    omega
  have hexp2 : jExp (3 * (Q : ℤ)) (Q : ℤ) (-m) + ((a : ℤ) + (Q : ℤ) * m) =
      3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ) := by
    unfold jExp
    have h1 := two_mul_div_two_mul_pred (-m)
    have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
      have := two_mul_div_two_mul_pred (m + 1)
      have hm' : (m + 1) * (m + 1 - 1) = m * (m + 1) := by ring
      rw [hm'] at this; exact this
    have hmul : 2 * (3 * (Q : ℤ) * ((-m) * (-m - 1) / 2) + (Q : ℤ) * (-m) +
          ((a : ℤ) + (Q : ℤ) * m)) =
        2 * (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) := by
      linear_combination 3 * (Q : ℤ) * h1 - 3 * (Q : ℤ) * h2
    omega
  have hinv_add : qPow (-((a : ℤ) + (Q : ℤ) * m)) * invOneSub 1 (-((a : ℤ) + (Q : ℤ) * m)) + 1 =
      invOneSub 1 (-((a : ℤ) + (Q : ℤ) * m)) := by
    have h1 := invOneSub_mul (by norm_num : (1 : ℤ) ^ 2 = 1) (-((a : ℤ) + (Q : ℤ) * m)) (by
      intro ⟨_, hz⟩; nlinarith)
    rw [zC_one, one_mul, mul_sub, mul_one] at h1
    linear_combination -h1
  have hinv_flip : -invOneSub 1 (-((a : ℤ) + (Q : ℤ) * m)) =
      qPow ((a : ℤ) + (Q : ℤ) * m) * invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) := by
    have h1 := invOneSub_neg_arg (by norm_num : (1 : ℤ) ^ 2 = 1) (-((a : ℤ) + (Q : ℤ) * m))
    rw [neg_neg, zC_one] at h1
    have hmul := congrArg (qPow ((a : ℤ) + (Q : ℤ) * m) * ·) h1
    have hq0 : qPow ((a : ℤ) + (Q : ℤ) * m) * qPow (-((a : ℤ) + (Q : ℤ) * m)) = 1 := by
      rw [qPow_mul_qPow, add_neg_cancel, qPow_zero]
    linear_combination -hmul + invOneSub 1 (-((a : ℤ) + (Q : ℤ) * m)) * hq0
  rw [hneg_val, ← hexp1, ← qPow_mul_qPow]
  calc -zSignPow (-1) m * (qPow (jExp (3 * (Q : ℤ)) (Q : ℤ) (-m)) *
          qPow (-((a : ℤ) + (Q : ℤ) * m))) * invOneSub 1 (-((a : ℤ) + (Q : ℤ) * m)) -
        zSignPow (-1) m * qPow (jExp (3 * (Q : ℤ)) (Q : ℤ) (-m))
      = -zSignPow (-1) m * qPow (jExp (3 * (Q : ℤ)) (Q : ℤ) (-m)) *
          (qPow (-((a : ℤ) + (Q : ℤ) * m)) * invOneSub 1 (-((a : ℤ) + (Q : ℤ) * m)) + 1) := by
          ring
    _ = zSignPow (-1) m * qPow (jExp (3 * (Q : ℤ)) (Q : ℤ) (-m)) *
          (-invOneSub 1 (-((a : ℤ) + (Q : ℤ) * m))) := by rw [hinv_add]; ring
    _ = zSignPow (-1) m * (qPow (jExp (3 * (Q : ℤ)) (Q : ℤ) (-m)) *
          qPow ((a : ℤ) + (Q : ℤ) * m)) * invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) := by
          rw [hinv_flip]; ring
    _ = zSignPow (-1) m * qPow (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) *
          invOneSub 1 ((a : ℤ) + (Q : ℤ) * m) := by
          rw [qPow_mul_qPow, hexp2]

/-- **Hickerson's Bilateral Representation of `universalG`**:
For `0 < a < Q`:
$$(q^Q; q^Q)_\infty \cdot \left(-1 + \sum_{n=0}^{\infty} \frac{q^{Q n^2}}{(q^a; q^Q)_{n+1}(q^{Q-a}; q^Q)_n}\right)
  = \sum_{m \in \mathbb{Z}} (-1)^m \frac{q^{3 Q m(m+1)/2 + a}}{1 - q^{a + Q m}}.$$ -/
theorem toLSQ_eulerProdPow_mul_universalG {a Q : ℕ} (ha0 : 0 < a) (haQ : a < Q) :
    toLSQ (eulerProdPow ℤ Q * universalG ℤ a Q) =
      lsSum (fun m : ℤ ↦
        zSignPow (-1) m * qPow (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) *
          invOneSub 1 ((a : ℤ) + (Q : ℤ) * m))
        (isSummableLS_universalG_rhs (by omega)) := by
  have hQ0 : 0 < Q := lt_trans ha0 haQ
  have hQne : Q ≠ 0 := by omega
  set q : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ Q
  set x : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ a
  set y : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ (Q - a)
  have hx : x.constantCoeff = 0 := by simp [x, show a ≠ 0 by omega]
  have hy : y.constantCoeff = 0 := by simp [y, show Q - a ≠ 0 by omega]
  have hq : q.constantCoeff = 0 := by simp [q, hQne]
  have hxy : x * y = q := by
    simp only [x, y, q, ← pow_add, Nat.add_sub_cancel' (le_of_lt haQ)]
  have hunit : ∀ n : ℕ, 1 ≤ n →
      ∑ r ∈ Finset.range (n + 1),
        unitBaileyAlphaQ q r *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r)) 1 = 0 := by
    intro n hn
    simpa [q, show n ≠ 0 by omega] using unitBaileyPair_X_pow ℤ hQne n
  have hpair := gBaileyPair hx hy hq hxy hunit
  have hlim := bailey_pair_limit hq hpair
  simp only [one_mul, one_pow] at hlim
  have hprod_eq : eulerProdPow ℤ Q * universalG ℤ a Q =
      psSum (fun r ↦ q ^ (r * r) * gAlpha x y q r) - eulerProdPow ℤ Q := by
    have hbeta : psSum (fun k ↦ q ^ (k * k) * gBeta x y q k) =
        psSum (fun n ↦ (X : ℤ⟦X⟧) ^ (Q * n * n) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ a) (X ^ Q) (n + 1) *
            qPochhammer ((X : ℤ⟦X⟧) ^ (Q - a)) (X ^ Q) n) 1) := by
      refine psSum_congr fun n ↦ ?_
      simp only [q, x, y, gBeta, ← pow_mul, mul_assoc]
    unfold universalG
    have heul : qPochhammerInf q q = eulerProdPow ℤ Q := rfl
    rw [heul, hbeta] at hlim
    linear_combination hlim
  rw [hprod_eq, map_sub]
  have hord : ∀ n d : ℕ, d < n → (q ^ (n * n) * gAlpha x y q n).coeff d = 0 := by
    intro n d hd
    have hre : q ^ (n * n) * gAlpha x y q n = (X : ℤ⟦X⟧) ^ (Q * (n * n)) * gAlpha x y q n := by
      simp [q, ← pow_mul]
    have hle : n ≤ Q * (n * n) := le_trans (Nat.le_mul_self n) (Nat.le_mul_of_pos_left _ hQ0)
    rw [hre, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  obtain ⟨hsum_ps, hps_eq⟩ := toLSQ_psSum hord
  rw [hps_eq, ← jTheta_euler hQ0]
  unfold jTheta
  rw [← lsSum_neg_idx (isSummableLS_jTheta 1 (Q : ℤ) (by omega))]
  let fPos : ℤ → LSQ := fun m ↦
    if 0 ≤ m then toLSQ (q ^ (m.toNat * m.toNat) * gAlphaPos x q m.toNat) else 0
  let fNeg : ℤ → LSQ := fun m ↦
    if m < 0 then toLSQ (q ^ (m.natAbs * m.natAbs) * gAlphaNeg y q (m.natAbs - 1)) else 0
  have hsum_pos : IsSummableLS fPos :=
    { bddBelow := ⟨0, fun m d hd ↦ by
        simp only [fPos]; split_ifs
        · exact coeff_toLSQ_neg _ hd
        · simp⟩
      finCutoff := fun d ↦ by
        cases d with
        | ofNat k =>
          refine ⟨k, fun m hm ↦ ?_⟩
          simp only [fPos]; split_ifs with h0
          · change (toLSQ _).coeff (k : ℤ) = 0
            rw [coeff_toLSQ_ofNat]
            have hre : q ^ (m.toNat * m.toNat) * gAlphaPos x q m.toNat =
                (X : ℤ⟦X⟧) ^ (Q * (m.toNat * m.toNat)) * gAlphaPos x q m.toNat := by
              simp [q, ← pow_mul]
            have hle : m.toNat ≤ Q * (m.toNat * m.toNat) :=
              le_trans (Nat.le_mul_self _) (Nat.le_mul_of_pos_left _ hQ0)
            rw [hre, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), Int.cast_zero]
          · simp
        | negSucc k =>
          exact ⟨0, fun m _ ↦ by
            simp only [fPos]; split_ifs
            · exact coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)
            · simp⟩ }
  have hsum_neg : IsSummableLS fNeg :=
    { bddBelow := ⟨0, fun m d hd ↦ by
        simp only [fNeg]; split_ifs
        · exact coeff_toLSQ_neg _ hd
        · simp⟩
      finCutoff := fun d ↦ by
        cases d with
        | ofNat k =>
          refine ⟨k, fun m hm ↦ ?_⟩
          simp only [fNeg]; split_ifs with h0
          · change (toLSQ _).coeff (k : ℤ) = 0
            rw [coeff_toLSQ_ofNat]
            have hre : q ^ (m.natAbs * m.natAbs) * gAlphaNeg y q (m.natAbs - 1) =
                (X : ℤ⟦X⟧) ^ (Q * (m.natAbs * m.natAbs)) * gAlphaNeg y q (m.natAbs - 1) := by
              simp [q, ← pow_mul]
            have hle : m.natAbs ≤ Q * (m.natAbs * m.natAbs) :=
              le_trans (Nat.le_mul_self _) (Nat.le_mul_of_pos_left _ hQ0)
            rw [hre, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), Int.cast_zero]
          · simp
        | negSucc k =>
          exact ⟨0, fun m _ ↦ by
            simp only [fNeg]; split_ifs
            · exact coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)
            · simp⟩ }
  have hps_split :
      lsSum (fun m : ℤ ↦ if 0 ≤ m then toLSQ (q ^ (m.toNat * m.toNat) * gAlpha x y q m.toNat) else 0) hsum_ps =
      lsSum (fun m : ℤ ↦ fPos m + fNeg m) (isSummableLS_add hsum_pos hsum_neg) := by
    rw [lsSum_add hsum_pos hsum_neg, ← lsSum_neg_idx hsum_neg, ← lsSum_add hsum_pos (isSummableLS_neg_idx hsum_neg)]
    refine lsSum_congr _ _ fun m ↦ ?_
    simp only [fPos, fNeg]
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    · simp [gAlpha]
    · have hm0 : 0 ≤ m := by omega
      have hneg : -m < 0 := by omega
      rw [ite_eq_left hm0, ite_eq_left hm0, ite_eq_left hneg]
      have hnat : (-m).natAbs = m.toNat := by omega
      obtain ⟨r, hr⟩ : ∃ r : ℕ, m.toNat = r + 1 := ⟨m.toNat - 1, by omega⟩
      rw [hnat, hr, Nat.add_sub_cancel, gAlpha, mul_add, map_add]
  rw [hps_split, ← lsSum_sub (isSummableLS_add hsum_pos hsum_neg)
    (isSummableLS_neg_idx (isSummableLS_jTheta 1 (Q : ℤ) (by omega)))]
  refine lsSum_congr _ _ fun m ↦ ?_
  rw [zSignPow_neg]
  rcases le_or_gt 0 m with hm | hm
  · simp only [fPos, fNeg, ite_eq_left hm, ite_eq_right (by omega : ¬ m < 0), add_zero]
    exact universalG_term_nonneg ha0 haQ hm
  · simp only [fPos, fNeg, ite_eq_right (by omega : ¬ 0 ≤ m), ite_eq_left hm, zero_add]
    exact universalG_term_neg ha0 haQ hm

/-! ### Section 3: `m = 3` Appell–Lerch Dissection and Level-30 `Φ₅(q²)`, `Ψ₅(q²)` Formulas -/

private lemma invOneSub_dissect3 {u : ℤ} (hu : u ≠ 0) :
    invOneSub 1 u = (1 + qPow u + qPow (2 * u)) * invOneSub 1 (3 * u) := by
  have hfac : (1 - zC 1 * qPow u) * (1 + qPow u + qPow (2 * u)) = 1 - zC 1 * qPow (3 * u) := by
    rw [zC_one, one_mul, one_mul]
    have h2 : qPow u * qPow u = qPow (2 * u) := by rw [qPow_mul_qPow]; congr 1; ring
    have h3 : qPow u * qPow (2 * u) = qPow (3 * u) := by rw [qPow_mul_qPow]; congr 1; ring
    linear_combination -h2 - h3
  have hmul : (1 - zC 1 * qPow u) * ((1 + qPow u + qPow (2 * u)) * invOneSub 1 (3 * u)) = 1 := by
    rw [← mul_assoc, hfac, mul_comm, invOneSub_mul (by norm_num) (3 * u) (by omega)]
  calc invOneSub 1 u
      = invOneSub 1 u * ((1 - zC 1 * qPow u) * ((1 + qPow u + qPow (2 * u)) * invOneSub 1 (3 * u))) := by
          rw [hmul, mul_one]
    _ = (invOneSub 1 u * (1 - zC 1 * qPow u)) * ((1 + qPow u + qPow (2 * u)) * invOneSub 1 (3 * u)) := by
          ring
    _ = (1 + qPow u + qPow (2 * u)) * invOneSub 1 (3 * u) := by
          rw [invOneSub_mul (by norm_num) u (by omega), one_mul]

/-- **`m = 3` Appell–Lerch Dissection of `universalG`** (Hickerson 1988, Theorem 1.1 specialization):
For `0 < a < Q`:
$$(q^Q; q^Q)_\infty \cdot \mathrm{universalG}(a, Q)
  = q^a \cdot K(q^{3a}, q^{3Q}) - q^{2a - Q} M(q^{3a - Q}, q^{3Q}, q^Q) - q^{3a - 2Q} M(q^{3a - 2Q}, q^{3Q}, q^{2Q}).$$ -/
theorem toLSQ_eulerProdPow_mul_universalG_dissect3 {a Q : ℕ} (ha0 : 0 < a) (haQ : a < Q) :
    toLSQ (eulerProdPow ℤ Q * universalG ℤ a Q) =
      qPow (a : ℤ) * kroneckerSum (by norm_num : (1 : ℤ) ^ 2 = 1) (3 * (a : ℤ)) (3 * (Q : ℤ)) (by omega) -
      qPow (2 * (a : ℤ) - (Q : ℤ)) *
        appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (3 * (a : ℤ) - (Q : ℤ)) (3 * (Q : ℤ))
          (by norm_num : (1 : ℤ) ^ 2 = 1) (Q : ℤ) (by omega) -
      qPow (3 * (a : ℤ) - 2 * (Q : ℤ)) *
        appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (3 * (a : ℤ) - 2 * (Q : ℤ)) (3 * (Q : ℤ))
          (by norm_num : (1 : ℤ) ^ 2 = 1) (2 * (Q : ℤ)) (by omega) := by
  have h3Q : (0 : ℤ) < 3 * (Q : ℤ) := by omega
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  -- Rewrite the two shifted `appellM` terms via `appellM_shift_z`
  have hm1 : -qPow (2 * (a : ℤ) - (Q : ℤ)) * appellM h1 (3 * (a : ℤ) - (Q : ℤ)) (3 * (Q : ℤ)) h1 (Q : ℤ) h3Q =
      qPow (2 * (a : ℤ)) * appellM h1 (3 * (a : ℤ) - (Q : ℤ)) (3 * (Q : ℤ)) h1 (4 * (Q : ℤ)) h3Q := by
    have hs := appellM_shift_z h1 (3 * (a : ℤ) - (Q : ℤ)) h1 (Q : ℤ) h3Q
    rw [show (Q : ℤ) + 3 * (Q : ℤ) = 4 * (Q : ℤ) by ring, zC_one] at hs
    rw [hs]
    calc -qPow (2 * (a : ℤ) - (Q : ℤ)) * appellM h1 (3 * (a : ℤ) - (Q : ℤ)) (3 * (Q : ℤ)) h1 (Q : ℤ) h3Q
        = -(qPow (2 * (a : ℤ)) * qPow (-(Q : ℤ))) *
            appellM h1 (3 * (a : ℤ) - (Q : ℤ)) (3 * (Q : ℤ)) h1 (Q : ℤ) h3Q := by
            rw [qPow_mul_qPow]; congr 2
      _ = qPow (2 * (a : ℤ)) * (-1 * qPow (-(Q : ℤ)) *
            appellM h1 (3 * (a : ℤ) - (Q : ℤ)) (3 * (Q : ℤ)) h1 (Q : ℤ) h3Q) := by ring
  have hm2 : -qPow (3 * (a : ℤ) - 2 * (Q : ℤ)) *
        appellM h1 (3 * (a : ℤ) - 2 * (Q : ℤ)) (3 * (Q : ℤ)) h1 (2 * (Q : ℤ)) h3Q =
      qPow (3 * (a : ℤ)) * appellM h1 (3 * (a : ℤ) - 2 * (Q : ℤ)) (3 * (Q : ℤ)) h1 (5 * (Q : ℤ)) h3Q := by
    have hs := appellM_shift_z h1 (3 * (a : ℤ) - 2 * (Q : ℤ)) h1 (2 * (Q : ℤ)) h3Q
    rw [show 2 * (Q : ℤ) + 3 * (Q : ℤ) = 5 * (Q : ℤ) by ring, zC_one] at hs
    rw [hs]
    calc -qPow (3 * (a : ℤ) - 2 * (Q : ℤ)) *
            appellM h1 (3 * (a : ℤ) - 2 * (Q : ℤ)) (3 * (Q : ℤ)) h1 (2 * (Q : ℤ)) h3Q
        = -(qPow (3 * (a : ℤ)) * qPow (-(2 * (Q : ℤ)))) *
            appellM h1 (3 * (a : ℤ) - 2 * (Q : ℤ)) (3 * (Q : ℤ)) h1 (2 * (Q : ℤ)) h3Q := by
            rw [qPow_mul_qPow]; congr 2
      _ = qPow (3 * (a : ℤ)) * (-1 * qPow (-(2 * (Q : ℤ))) *
            appellM h1 (3 * (a : ℤ) - 2 * (Q : ℤ)) (3 * (Q : ℤ)) h1 (2 * (Q : ℤ)) h3Q) := by ring
  rw [toLSQ_eulerProdPow_mul_universalG ha0 haQ,
    show qPow (a : ℤ) * kroneckerSum h1 (3 * (a : ℤ)) (3 * (Q : ℤ)) h3Q -
        qPow (2 * (a : ℤ) - (Q : ℤ)) * appellM h1 (3 * (a : ℤ) - (Q : ℤ)) (3 * (Q : ℤ)) h1 (Q : ℤ) h3Q -
        qPow (3 * (a : ℤ) - 2 * (Q : ℤ)) * appellM h1 (3 * (a : ℤ) - 2 * (Q : ℤ)) (3 * (Q : ℤ)) h1 (2 * (Q : ℤ)) h3Q =
      qPow (a : ℤ) * kroneckerSum h1 (3 * (a : ℤ)) (3 * (Q : ℤ)) h3Q +
        (-qPow (2 * (a : ℤ) - (Q : ℤ)) * appellM h1 (3 * (a : ℤ) - (Q : ℤ)) (3 * (Q : ℤ)) h1 (Q : ℤ) h3Q) +
        (-qPow (3 * (a : ℤ) - 2 * (Q : ℤ)) * appellM h1 (3 * (a : ℤ) - 2 * (Q : ℤ)) (3 * (Q : ℤ)) h1 (2 * (Q : ℤ)) h3Q) by
      ring,
    hm1, hm2]
  unfold kroneckerSum appellM
  rw [← lsSum_mul_left, ← lsSum_mul_left, ← lsSum_mul_left, ← lsSum_add, ← lsSum_add]
  refine lsSum_congr _ _ fun m ↦ ?_
  have hu : (a : ℤ) + (Q : ℤ) * m ≠ 0 := by
    intro h0
    have hdiv : (Q : ℤ) ∣ (a : ℤ) := ⟨-m, by linarith⟩
    have hpos := Int.le_of_dvd (by omega) hdiv
    omega
  rw [invOneSub_dissect3 hu]
  have h3u : 3 * ((a : ℤ) + (Q : ℤ) * m) = 3 * (a : ℤ) + 3 * (Q : ℤ) * m := by ring
  have harg1 : 3 * (a : ℤ) - (Q : ℤ) + 4 * (Q : ℤ) + 3 * (Q : ℤ) * (m - 1) =
      3 * (a : ℤ) + 3 * (Q : ℤ) * m := by ring
  have harg2 : 3 * (a : ℤ) - 2 * (Q : ℤ) + 5 * (Q : ℤ) + 3 * (Q : ℤ) * (m - 1) =
      3 * (a : ℤ) + 3 * (Q : ℤ) * m := by ring
  have h2m : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    have := two_mul_div_two_mul_pred (m + 1)
    have hm' : (m + 1) * (m + 1 - 1) = m * (m + 1) := by ring
    rw [hm'] at this; exact this
  have h2m' := two_mul_div_two_mul_pred m
  have he0 : 3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ) =
      (a : ℤ) + jExp (3 * (Q : ℤ)) (3 * (Q : ℤ)) m := by
    unfold jExp
    have : 2 * (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) =
        2 * ((a : ℤ) + (3 * (Q : ℤ) * (m * (m - 1) / 2) + 3 * (Q : ℤ) * m)) := by
      linear_combination 3 * (Q : ℤ) * h2m - 3 * (Q : ℤ) * h2m'
    omega
  have he1 : 3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ) + ((a : ℤ) + (Q : ℤ) * m) =
      2 * (a : ℤ) + jExp (3 * (Q : ℤ)) (4 * (Q : ℤ)) m := by
    unfold jExp
    have : 2 * (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ) + ((a : ℤ) + (Q : ℤ) * m)) =
        2 * (2 * (a : ℤ) + (3 * (Q : ℤ) * (m * (m - 1) / 2) + 4 * (Q : ℤ) * m)) := by
      linear_combination 3 * (Q : ℤ) * h2m - 3 * (Q : ℤ) * h2m'
    omega
  have he2 : 3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ) + 2 * ((a : ℤ) + (Q : ℤ) * m) =
      3 * (a : ℤ) + jExp (3 * (Q : ℤ)) (5 * (Q : ℤ)) m := by
    unfold jExp
    have : 2 * (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ) + 2 * ((a : ℤ) + (Q : ℤ) * m)) =
        2 * (3 * (a : ℤ) + (3 * (Q : ℤ) * (m * (m - 1) / 2) + 5 * (Q : ℤ) * m)) := by
      linear_combination 3 * (Q : ℤ) * h2m - 3 * (Q : ℤ) * h2m'
    omega
  rw [h3u, harg1, harg2, mul_one]
  have hq0 : qPow (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) =
      qPow (a : ℤ) * qPow (jExp (3 * (Q : ℤ)) (3 * (Q : ℤ)) m) := by
    rw [he0, qPow_mul_qPow]
  have hq1 : qPow (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) * qPow ((a : ℤ) + (Q : ℤ) * m) =
      qPow (2 * (a : ℤ)) * qPow (jExp (3 * (Q : ℤ)) (4 * (Q : ℤ)) m) := by
    rw [qPow_mul_qPow, he1, qPow_mul_qPow]
  have hq2 : qPow (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) * qPow (2 * ((a : ℤ) + (Q : ℤ) * m)) =
      qPow (3 * (a : ℤ)) * qPow (jExp (3 * (Q : ℤ)) (5 * (Q : ℤ)) m) := by
    rw [qPow_mul_qPow, he2, qPow_mul_qPow]
  calc zSignPow (-1) m * qPow (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) *
        ((1 + qPow ((a : ℤ) + (Q : ℤ) * m) + qPow (2 * ((a : ℤ) + (Q : ℤ) * m))) *
          invOneSub 1 (3 * (a : ℤ) + 3 * (Q : ℤ) * m))
      = zSignPow (-1) m * qPow (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) *
          invOneSub 1 (3 * (a : ℤ) + 3 * (Q : ℤ) * m) +
        zSignPow (-1) m * (qPow (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) *
          qPow ((a : ℤ) + (Q : ℤ) * m)) * invOneSub 1 (3 * (a : ℤ) + 3 * (Q : ℤ) * m) +
        zSignPow (-1) m * (qPow (3 * (Q : ℤ) * (m * (m + 1) / 2) + (a : ℤ)) *
          qPow (2 * ((a : ℤ) + (Q : ℤ) * m))) * invOneSub 1 (3 * (a : ℤ) + 3 * (Q : ℤ) * m) := by
          ring
    _ = qPow (a : ℤ) * (zSignPow (-1) m * qPow (jExp (3 * (Q : ℤ)) (3 * (Q : ℤ)) m) *
          invOneSub 1 (3 * (a : ℤ) + 3 * (Q : ℤ) * m)) +
        qPow (2 * (a : ℤ)) * (zSignPow (-1) m * qPow (jExp (3 * (Q : ℤ)) (4 * (Q : ℤ)) m) *
          invOneSub 1 (3 * (a : ℤ) + 3 * (Q : ℤ) * m)) +
        qPow (3 * (a : ℤ)) * (zSignPow (-1) m * qPow (jExp (3 * (Q : ℤ)) (5 * (Q : ℤ)) m) *
          invOneSub 1 (3 * (a : ℤ) + 3 * (Q : ℤ) * m)) := by
          rw [hq2, hq1, hq0]; ring

/-- **Level-30 Decomposition of `(q^{10}; q^{10})_∞ * Φ₅(q²)`**:
$$(q^{10}; q^{10})_\infty \cdot \Phi_5(q^2)
  = q^2 K(q^6, q^{30}) - q^{-6} M(q^{-4}, q^{30}, q^{10}) - q^{-14} M(q^{-14}, q^{30}, q^{20}).$$ -/
theorem toLSQ_Phi5_expand2 :
    toLSQ (eulerProdPow ℤ 10 * (Phi5 ℤ).expand 2 (by decide)) =
      qPow 2 * kroneckerSum (by norm_num : (1 : ℤ) ^ 2 = 1) 6 30 (by omega) -
      qPow (-6) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (-4) 30 (by norm_num : (1 : ℤ) ^ 2 = 1) 10 (by omega) -
      qPow (-14) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (-14) 30 (by norm_num : (1 : ℤ) ^ 2 = 1) 20 (by omega) := by
  rw [Phi5_eq_universalG ℤ, expand_universalG ℤ (by decide) (by omega) (by omega)]
  have h := toLSQ_eulerProdPow_mul_universalG_dissect3 (a := 2) (Q := 10) (by omega) (by omega)
  norm_num only at h
  exact h

/-- **Level-30 Decomposition of `(q^{10}; q^{10})_∞ * Ψ₅(q²)`**:
$$(q^{10}; q^{10})_\infty \cdot \Psi_5(q^2)
  = q^4 K(q^{12}, q^{30}) - q^{-4} M(q^{-2}, q^{30}, q^{20}) - M(q^8, q^{30}, q^{10}).$$ -/
theorem toLSQ_Psi5_expand2 :
    toLSQ (eulerProdPow ℤ 10 * (Psi5 ℤ).expand 2 (by decide)) =
      qPow 4 * kroneckerSum (by norm_num : (1 : ℤ) ^ 2 = 1) 12 30 (by omega) -
      qPow (-4) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (-2) 30 (by norm_num : (1 : ℤ) ^ 2 = 1) 20 (by omega) -
      appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 8 30 (by norm_num : (1 : ℤ) ^ 2 = 1) 10 (by omega) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h30 : (0 : ℤ) < 30 := by omega
  rw [Psi5_eq_universalG ℤ, expand_universalG ℤ (by decide) (by omega) (by omega)]
  have hraw := toLSQ_eulerProdPow_mul_universalG_dissect3 (a := 4) (Q := 10) (by omega) (by omega)
  norm_num only at hraw
  rw [hraw]
  -- Invert `appellM h1 2 30 h1 10` → `qPow (-2) * appellM h1 (-2) 30 h1 20`
  have hinv1 : appellM h1 (-2) 30 h1 20 h30 = qPow 2 * appellM h1 2 30 h1 10 h30 := by
    have hs := appellM_shift_z h1 (-2) h1 (-10) h30
    have hi := appellM_inv h1 2 h1 10 h30
    rw [show (-10 : ℤ) + 30 = 20 by norm_num, zC_one, neg_neg] at hs
    rw [mul_one, zC_one, show (2 : ℤ) - 10 = -8 by norm_num] at hi
    rw [hs, hi]
    calc -1 * qPow 10 * (-1 * qPow (-8) * appellM h1 2 30 h1 10 h30)
        = (qPow 10 * qPow (-8)) * appellM h1 2 30 h1 10 h30 := by ring
      _ = qPow 2 * appellM h1 2 30 h1 10 h30 := by rw [qPow_mul_qPow]; norm_num
  -- Invert `appellM h1 (-8) 30 h1 20` → `qPow 8 * appellM h1 8 30 h1 10`
  have hinv2 : appellM h1 8 30 h1 10 h30 = qPow (-8) * appellM h1 (-8) 30 h1 20 h30 := by
    have hs := appellM_shift_z h1 8 h1 (-20) h30
    have hi := appellM_inv h1 (-8) h1 20 h30
    rw [show (-20 : ℤ) + 30 = 10 by norm_num, zC_one, neg_neg] at hs
    rw [mul_one, zC_one, neg_neg, show (-8 : ℤ) - 20 = -28 by norm_num] at hi
    rw [hs, hi]
    calc -1 * qPow 20 * (-1 * qPow (-28) * appellM h1 (-8) 30 h1 20 h30)
        = (qPow 20 * qPow (-28)) * appellM h1 (-8) 30 h1 20 h30 := by ring
      _ = qPow (-8) * appellM h1 (-8) 30 h1 20 h30 := by rw [qPow_mul_qPow]; norm_num
  have hterm1 : qPow (-4) * appellM h1 (-2) 30 h1 20 h30 = qPow (-2) * appellM h1 2 30 h1 10 h30 := by
    rw [hinv1, ← mul_assoc, qPow_mul_qPow]; norm_num
  rw [hterm1, hinv2]

end LostNotebook.Core.HickersonG
