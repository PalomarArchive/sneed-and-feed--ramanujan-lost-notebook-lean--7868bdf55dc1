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
public import LostNotebook.Wave3.FalseTheta

/-!
# Remaining Tier-1 Partial & False Theta Identities (Wave 3A, Slice 7 — Part 1)

This module formalizes four of the eight remaining Tier-1 identities from
`catalog/pages/lost_notebook_partial_theta.json` over any commutative ring `R`:

* **`LN_p003_pt_01`** (Book p. 3, fifth identity; parametric partial theta Eulerian series):
  `∑_{n≥0} (a q)^n (q; q²)_n (a q; q²)_n / (-a q; q)_{2n+1} = ∑_{n≥0} (-a)^n q^{n(n+1)}`,
  proved via a 1-term telescoping certificate and formal `q`-difference contraction.
* **`LN_p012_pt_01`** (Book p. 12, top entry; parametric partial-theta Eulerian identity):
  `(q; q)_∞ * ∑_{n≥0} (-a q^{n+1}; q)_n / (q; q)_n * q^n = ∑_{k≥0} a^k q^{3 k(k+1)/2}`,
  both division-free and partition-generating-function forms.
* **`LN_p041_pt_02`** (Book p. 41, seventh entry):
  `ψ(q) * ∑_{n≥0} (-1)^n (q; q²)_n / (q⁴; q⁴)_n * q^{n(n+2)} = f(q, q⁵)`,
  proved from the scaled unit Bailey pair relative to `(q², q²)` via `bailey_lemma_one_param`,
  `bailey_pair_limit_one_param`, and `negSubst`.
* **`LN_p006_pt_05`** (Book p. 6, third entry from bottom; repeated on pp. 16, 35):
  `φ(-q²) * ∑_{n≥0} (-q²; q²)_n / (q; q)_{2n+1} * q^{n(n+1)} = f(q, q⁵)`,
  proved from the same scaled unit Bailey pair relative to `(q², q²)`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.Wave3.PartialThetaExtra

open LostNotebook LostNotebook.Core.BilateralTheta LostNotebook.Wave3.FalseTheta

/-! ### Section 1: Shared Helpers & Scaled Unit Bailey Pair Relative to `(q, q)` -/

section SharedHelpers

variable {R : Type*} [CommRing R]

lemma eq_of_qdiff_eq {q s : R⟦X⟧} (hq : q.constantCoeff = 0)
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
      have hsum : p.1 + p.2 = j := HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hq, zero_mul]
      · rw [ih p.2 (by omega) (a * s), mul_zero]
  intro a
  ext d
  exact sub_eq_zero.mp (by rw [← map_sub, hdiff d a])

lemma psSum_telescope {T : ℕ → R⟦X⟧} (hT : ∀ n d, d < n → (T n).coeff d = 0) :
    psSum (fun n ↦ T n - T (n + 1)) = T 0 := by
  ext d
  rw [coeff_psSum, Finset.sum_range_sub', map_sub, hT (d + 1) d (by omega), sub_zero]

lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  cases n with
  | zero => simp
  | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd

private lemma two_mul_triPred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (two_dvd_mul_pred n)

private lemma euler_odd_distinct_pow (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ (2 * k)) *
      qPochhammerInf (-((X : R⟦X⟧) ^ k)) (X ^ k) = 1 := by
  have h := congrArg (PowerSeries.expand k hk) (euler_odd_distinct R)
  rw [map_mul, map_one, expand_qPochhammerInf hk (by simp),
    expand_qPochhammerInf hk PowerSeries.constantCoeff_X, map_neg, map_pow,
    PowerSeries.expand_X, ← pow_mul, mul_comm k 2] at h
  exact h

/-- Scaled unit Bailey pair relative to `(q, q)` for any `q` with `q.constantCoeff = 0`:
`α_r = (-1)^r q^{r(r-1)/2} (1 - q^{2r+1})`, `β_0 = 1 - q`, `β_n = 0` (`n ≥ 1`). -/
theorem scaledUnitBaileyPair_qq {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair q q
      (fun r ↦ (-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 - q ^ (2 * r + 1)))
      (fun n ↦ if n = 0 then 1 - q else 0) := by
  have hinv := bailey_inversion_of_constantCoeff_zero hq hq (fun n ↦ if n = 0 then 1 - q else 0)
  intro n
  rw [hinv n]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  dsimp only
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.add_zero, Nat.sub_zero, ite_true]
    have h1q : (1 - q).constantCoeff = 1 := by simp [hq]
    have hqq : (qPochhammer q q r).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq r
    calc _ = (-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 - q * q ^ (2 * r)) *
          (PowerSeries.invOfUnit (1 - q) 1 * (1 - q)) *
          (qPochhammer q q r * PowerSeries.invOfUnit (qPochhammer q q r) 1) := by ring
      _ = _ := by
          rw [invOfUnit_mul_of_eq_one h1q, mul_invOfUnit_of_eq_one hqq, mul_one, mul_one,
            ← pow_succ']
  · intro j _ hj0; rw [ite_eq_right hj0, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos r)) h

/-- Bilateral series expansion of `f(q, q⁵) = ∑_{n≥0} (q^{3n²+2n} + q^{3n²+4n+1})`. -/
theorem fTheta_X_X_five_eq_psSum (R : Type*) [CommRing R] :
    fTheta (X : R⟦X⟧) (X ^ 5) =
      psSum fun n ↦ (X : R⟦X⟧) ^ (3 * n * n + 2 * n) + (X : R⟦X⟧) ^ (3 * n * n + 4 * n + 1) := by
  have hjtp := jacobi_triple_product_pos_pow R (k := 6) (r := 1) (by decide) (by decide)
  rw [show 6 - 1 = 5 by rfl, pow_one] at hjtp
  rw [hjtp, jtpPosPowSeries, psBilateralSum, ← psSum_add]
  refine psSum_congr fun n ↦ ?_
  have ht : (2 : ℤ) * (triNat n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    exact_mod_cast two_mul_triNat n
  have hpos : jtpPowExp 6 1 (n : ℤ) = 3 * n * n + 2 * n := by
    have hc := jtpPowExp_cast (k := 6) (r := 1) (by decide) (by decide) (n : ℤ)
    rw [triInt_ofNat] at hc; norm_num at hc
    have hlin : (jtpPowExp 6 1 (n : ℤ) : ℤ) = 3 * (n : ℤ) * (n : ℤ) + 2 * (n : ℤ) := by nlinarith
    exact_mod_cast hlin
  have hneg : jtpPowExp 6 1 (-(n + 1 : ℤ)) = 3 * n * n + 4 * n + 1 := by
    have hc := jtpPowExp_cast (k := 6) (r := 1) (by decide) (by decide) (-(n + 1 : ℤ))
    rw [triInt_neg_succ] at hc; simp only [Nat.cast_ofNat, Nat.cast_one] at hc
    have hlin : (jtpPowExp 6 1 (-(n + 1 : ℤ)) : ℤ) = 3 * (n : ℤ) * (n : ℤ) + 4 * (n : ℤ) + 1 := by
      nlinarith
    exact_mod_cast hlin
  rw [hpos, hneg]

end SharedHelpers

/-! ### Section 2: Book p. 3 Fifth Identity (`LN_p003_pt_01`) -/

section BookP03Entry01

variable {R : Type*} [CommRing R]

/-- Catalog ID: LN_p003_pt_01
Lost Notebook p. 3, fifth identity (Andrews & Berndt, Part II, Ch. 6) over any commutative ring `R`,
for arbitrary formal parameter `a : R⟦X⟧` and `q` with `q.constantCoeff = 0`:
$$\sum_{n=0}^{\infty} \frac{(a q)^n (q; q^2)_n (a q; q^2)_n}{(-a q; q)_{2n+1}}
  = \sum_{n=0}^{\infty} (-a)^n q^{n(n+1)}.$$ -/
theorem LN_p003_pt_01 (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (a * q) ^ n * qPochhammer q (q ^ 2) n * qPochhammer (a * q) (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * n + 1)) 1) =
      psSum (fun n ↦ (-a) ^ n * q ^ (n * (n + 1))) := by
  let L : R⟦X⟧ → R⟦X⟧ := fun b ↦
    psSum fun n ↦ (b * q) ^ n * qPochhammer q (q ^ 2) n * qPochhammer (b * q) (q ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 1)) 1
  let P : R⟦X⟧ → R⟦X⟧ := fun b ↦ psSum fun n ↦ (-b) ^ n * q ^ (n * (n + 1))
  have hP_fe : ∀ b : R⟦X⟧, P b = 1 + (-b * q) * q * P (b * q ^ 2) := fun b ↦ by
    have hord : ∀ c : R⟦X⟧, ∀ n d, d < n → ((-c) ^ n * q ^ (n * (n + 1))).coeff d = 0 :=
      fun c n d hd ↦ coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
    dsimp only [P]
    rw [psSum_succ (hord b), pow_zero, Nat.zero_mul, pow_zero, mul_one,
      ← psSum_mul_left (-b * q * q) (hord (b * q ^ 2))]
    congr 1
    refine psSum_congr fun n ↦ ?_
    rw [show (n + 1) * (n + 1 + 1) = 2 + (2 * n + n * (n + 1)) by ring, pow_add, pow_add,
      show -(b * q ^ 2) = (-b) * q ^ 2 by ring, mul_pow, ← pow_mul, pow_succ']
    ring
  have hL_fe : ∀ b : R⟦X⟧, L b = 1 + (-b * q) * q * L (b * q ^ 2) := by
    intro b
    have hordL : ∀ c : R⟦X⟧, ∀ n d, d < n →
        ((c * q) ^ n * qPochhammer q (q ^ 2) n * qPochhammer (c * q) (q ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-c * q) q (2 * n + 1)) 1).coeff d = 0 := by
      intro c n d hd
      rw [mul_pow, show c ^ n * q ^ n * qPochhammer q (q ^ 2) n * qPochhammer (c * q) (q ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-c * q) q (2 * n + 1)) 1 =
        (c ^ n * qPochhammer q (q ^ 2) n * qPochhammer (c * q) (q ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-c * q) q (2 * n + 1)) 1) * q ^ n by ring]
      exact coeff_mul_pow_eq_zero_of_lt hq hd
    let U : ℕ → R⟦X⟧ := fun n ↦
      -((b * q) ^ (n + 1) * qPochhammer q (q ^ 2) n * qPochhammer (b * q ^ 3) (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 1)) 1)
    have hU_ord : ∀ n d, d < n → (U n).coeff d = 0 := by
      intro n d hd
      dsimp only [U]
      rw [map_neg, neg_eq_zero, mul_pow,
        show b ^ (n + 1) * q ^ (n + 1) * qPochhammer q (q ^ 2) n *
            qPochhammer (b * q ^ 3) (q ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 1)) 1 =
          (b ^ (n + 1) * qPochhammer q (q ^ 2) n * qPochhammer (b * q ^ 3) (q ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 1)) 1) * q ^ (n + 1) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
    have hU0 : 1 + U 0 = PowerSeries.invOfUnit (qPochhammer (-b * q) q 1) 1 := by
      have h1bq : (1 + b * q).constantCoeff = 1 := by simp [hq]
      dsimp only [U]
      simp only [Nat.zero_add, Nat.mul_zero, qPochhammer_zero, qPochhammer_one, pow_one, mul_one,
        neg_mul, sub_neg_eq_add]
      apply (isUnit_of_constantCoeff_eq_one h1bq).mul_right_cancel
      rw [add_mul, one_mul, neg_mul, mul_assoc, invOfUnit_mul_of_eq_one h1bq]; ring
    have hstep : ∀ n : ℕ,
        ((b * q) ^ (n + 1) * qPochhammer q (q ^ 2) (n + 1) * qPochhammer (b * q) (q ^ 2) (n + 1) *
            PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * (n + 1) + 1)) 1) +
          (b * q ^ 2) * ((b * q ^ 2 * q) ^ n * qPochhammer q (q ^ 2) n *
            qPochhammer (b * q ^ 2 * q) (q ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-(b * q ^ 2) * q) q (2 * n + 1)) 1) =
        U (n + 1) - U n := by
      intro n
      dsimp only [U]
      have hcc_full : (qPochhammer (-b * q) q (2 * n + 3)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp [hq]) _
      have hcc_mid : (qPochhammer (-b * q) q (2 * n + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp [hq]) _
      have hcc_shift : (qPochhammer (-(b * q ^ 2) * q) q (2 * n + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp [hq]) _
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
      apply (isUnit_of_constantCoeff_eq_one hcc_full).mul_right_cancel
      have hpoch_end : qPochhammer (-b * q) q (2 * n + 3) =
          qPochhammer (-b * q) q (2 * n + 1) * (1 + b * q ^ (2 * n + 2)) *
            (1 + b * q ^ (2 * n + 3)) := by
        rw [show 2 * n + 3 = (2 * n + 1 + 1) + 1 by omega, qPochhammer_succ, qPochhammer_succ]
        rw [show (-b * q) * q ^ (2 * n + 1) = -(b * q ^ (2 * n + 2)) by
              rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ']; ring,
            show (-b * q) * q ^ (2 * n + 1 + 1) = -(b * q ^ (2 * n + 3)) by
              rw [show 2 * n + 3 = (2 * n + 1 + 1) + 1 by omega, pow_succ']; ring]
        simp only [sub_neg_eq_add]
      have hpoch_start : qPochhammer (-b * q) q (2 * n + 3) =
          (1 + b * q) * (1 + b * q ^ 2) * qPochhammer (-(b * q ^ 2) * q) q (2 * n + 1) := by
        rw [show 2 * n + 3 = (2 * n + 1 + 1) + 1 by omega, qPochhammer_succ', qPochhammer_succ',
          show -b * q * q = -(b * q ^ 2) by ring, neg_mul, sub_neg_eq_add, sub_neg_eq_add, mul_assoc]
      have hq_succ : qPochhammer q (q ^ 2) (n + 1) =
          qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1)) := by
        rw [qPochhammer_succ, ← pow_mul, ← pow_succ']
      have hbq_succ' : qPochhammer (b * q) (q ^ 2) (n + 1) =
          (1 - b * q) * qPochhammer (b * q ^ 3) (q ^ 2) n := by
        rw [qPochhammer_succ', show b * q * q ^ 2 = b * q ^ 3 by ring]
      have hbq3_succ : qPochhammer (b * q ^ 3) (q ^ 2) (n + 1) =
          qPochhammer (b * q ^ 3) (q ^ 2) n * (1 - b * q ^ (2 * n + 3)) := by
        rw [qPochhammer_succ, ← pow_mul, mul_assoc, ← pow_add, show 3 + 2 * n = 2 * n + 3 by omega]
      have hinv_full := invOfUnit_mul_of_eq_one hcc_full
      have hinv_mid := invOfUnit_mul_of_eq_one hcc_mid
      have hinv_shift := invOfUnit_mul_of_eq_one hcc_shift
      set F := (b * q) ^ (n + 1) * qPochhammer q (q ^ 2) n * qPochhammer (b * q ^ 3) (q ^ 2) n
      have hA : (b * q) ^ (n + 1) * qPochhammer q (q ^ 2) (n + 1) * qPochhammer (b * q) (q ^ 2) (n + 1) *
            PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 3)) 1 *
            qPochhammer (-b * q) q (2 * n + 3) = F * ((1 - q ^ (2 * n + 1)) * (1 - b * q)) := by
        rw [mul_assoc _ (PowerSeries.invOfUnit _ 1), hinv_full, mul_one, hq_succ, hbq_succ']; ring
      have hB : (b * q ^ 2) * ((b * q ^ 2 * q) ^ n * qPochhammer q (q ^ 2) n *
            qPochhammer (b * q ^ 2 * q) (q ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-(b * q ^ 2) * q) q (2 * n + 1)) 1) *
            qPochhammer (-b * q) q (2 * n + 3) =
          F * (q ^ (2 * n + 1) * (1 + b * q) * (1 + b * q ^ 2)) := by
        have hpow : b * q ^ 2 * (b * q ^ 3) ^ n = (b * q) ^ (n + 1) * q ^ (2 * n + 1) := by
          rw [show b * q ^ 3 = (b * q) * q ^ 2 by ring, mul_pow, ← pow_mul, pow_succ', pow_succ']; ring
        rw [hpoch_start, show b * q ^ 2 * q = b * q ^ 3 by ring]
        linear_combination (b * q ^ 2 * (b * q ^ 3) ^ n * qPochhammer q (q ^ 2) n *
          qPochhammer (b * q ^ 3) (q ^ 2) n * ((1 + b * q) * (1 + b * q ^ 2))) * hinv_shift +
          (qPochhammer q (q ^ 2) n * qPochhammer (b * q ^ 3) (q ^ 2) n *
            ((1 + b * q) * (1 + b * q ^ 2))) * hpow
      have hC : (-((b * q) ^ (n + 2) * qPochhammer q (q ^ 2) (n + 1) *
            qPochhammer (b * q ^ 3) (q ^ 2) (n + 1) *
            PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 3)) 1)) *
            qPochhammer (-b * q) q (2 * n + 3) =
          F * (-(b * q * (1 - q ^ (2 * n + 1)) * (1 - b * q ^ (2 * n + 3)))) := by
        rw [neg_mul, mul_assoc _ (PowerSeries.invOfUnit _ 1), hinv_full, mul_one, hq_succ,
          hbq3_succ, pow_succ]; ring
      have hD : (-((b * q) ^ (n + 1) * qPochhammer q (q ^ 2) n *
            qPochhammer (b * q ^ 3) (q ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 1)) 1)) *
            qPochhammer (-b * q) q (2 * n + 3) =
          F * (-((1 + b * q ^ (2 * n + 2)) * (1 + b * q ^ (2 * n + 3)))) := by
        rw [hpoch_end]
        linear_combination -(F * ((1 + b * q ^ (2 * n + 2)) * (1 + b * q ^ (2 * n + 3)))) * hinv_mid
      rw [add_mul, sub_mul, hA, hB, hC, hD]
      have hpoly : (1 - q ^ (2 * n + 1)) * (1 - b * q) +
            q ^ (2 * n + 1) * (1 + b * q) * (1 + b * q ^ 2) =
          -(b * q * (1 - q ^ (2 * n + 1)) * (1 - b * q ^ (2 * n + 3))) -
            (-((1 + b * q ^ (2 * n + 2)) * (1 + b * q ^ (2 * n + 3)))) := by
        rw [show q ^ (2 * n + 2) = q ^ (2 * n + 1) * q by rw [pow_succ],
          show q ^ (2 * n + 3) = q ^ (2 * n + 1) * q ^ 2 by
            rw [show 2 * n + 3 = (2 * n + 1) + 2 by omega, pow_add]]
        ring
      linear_combination F * hpoly
    have hsum_add : L b + b * q ^ 2 * L (b * q ^ 2) = 1 := by
      dsimp only [L]
      rw [psSum_succ (hordL b), show (b * q) ^ 0 * qPochhammer q (q ^ 2) 0 *
            qPochhammer (b * q) (q ^ 2) 0 *
            PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * 0 + 1)) 1 =
          PowerSeries.invOfUnit (qPochhammer (-b * q) q 1) 1 by simp,
        ← psSum_mul_left (b * q ^ 2) (hordL (b * q ^ 2)), add_assoc, ← psSum_add,
        psSum_congr hstep,
        show psSum (fun n ↦ U (n + 1) - U n) = -psSum (fun n ↦ U n - U (n + 1)) by
          rw [← psSum_neg]; exact psSum_congr fun n ↦ by ring,
        psSum_telescope hU_ord, ← hU0]
      ring
    linear_combination hsum_add
  exact eq_of_qdiff_eq hq (fun _ ↦ 1) (fun b ↦ -b * q) L P hL_fe hP_fe a

end BookP03Entry01

/-! ### Section 3: Book p. 12 Top Entry (`LN_p012_pt_01`) -/

section BookP12Entry01

variable {R : Type*} [CommRing R]

/-- Catalog ID: LN_p012_pt_01
Lost Notebook p. 12, top entry (Andrews & Berndt, Part II, Ch. 6), division-free form over any
commutative ring `R` for arbitrary parameter `a : R`:
$$(q; q)_\infty \sum_{n=0}^{\infty} \frac{(-a q^{n+1}; q)_n}{(q; q)_n} q^n
  = \sum_{k=0}^{\infty} a^k q^{3 k(k+1)/2}.$$ -/
theorem LN_p012_pt_01 (a : R) :
    eulerProd R * p006Pt03ParamSeries a =
      psSum fun k ↦ PowerSeries.C (a ^ k) * (X : R⟦X⟧) ^ (3 * triNat k) :=
  p006_pt_03_param a

/-- Catalog ID: LN_p012_pt_01
Partition-generating-function form of Book p. 12, top entry over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \frac{(-a q^{n+1}; q)_n}{(q; q)_n} q^n
  = \left(\sum_{k=0}^{\infty} a^k q^{3 k(k+1)/2}\right) \cdot \mathrm{partitionGenFun}\; R.$$ -/
theorem LN_p012_pt_01_partitionGenFun (a : R) :
    p006Pt03ParamSeries a =
      (psSum fun k ↦ PowerSeries.C (a ^ k) * (X : R⟦X⟧) ^ (3 * triNat k)) *
        partitionGenFun R := by
  apply (isUnit_eulerProd R).mul_left_cancel
  rw [LN_p012_pt_01 a, mul_left_comm, eulerProd_mul_partitionGenFun R, mul_one]

end BookP12Entry01

/-! ### Section 4: Book p. 41 Seventh Entry (`LN_p041_pt_02`) & Book p. 6 Fifth Entry (`LN_p006_pt_05`) -/

section BookP41Entry02AndP06Entry05

variable (R : Type*) [CommRing R]

private lemma scaledUnit_bailey_chain {ρ₁ c₁ ρ₂ c₂ : R⟦X⟧}
    (hc₁ : c₁.constantCoeff = 0) (hc₂ : c₂.constantCoeff = 0)
    (h1 : (X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2 = ρ₁ * c₁)
    (h2 : (X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2 = ρ₂ * c₂) :
    eulerProdPow R 2 *
        psSum (fun k ↦ qPochhammer ρ₂ ((X : R⟦X⟧) ^ 2) k * (-c₂) ^ k *
          ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer c₁ (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      qPochhammerInf c₂ (X ^ 2) *
        psSum (fun r ↦ qPochhammer ρ₂ ((X : R⟦X⟧) ^ 2) r * (-c₂) ^ r *
          ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) * PowerSeries.invOfUnit (qPochhammer c₂ (X ^ 2) r) 1 *
          (qPochhammer ρ₁ (X ^ 2) r * (-c₁) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer c₁ (X ^ 2) r) 1 *
            ((-1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
              (1 - ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1))))) := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hlim := bailey_pair_limit_one_param hc₂ hX2 h2
    (bailey_lemma_one_param hc₁ hX2 h1 (scaledUnitBaileyPair_qq (R := R) hX2))
  have hord : ∀ k d, d < k →
      (qPochhammer ρ₂ ((X : R⟦X⟧) ^ 2) k * (-c₂) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer c₁ (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1).coeff d = 0 := by
    intro k d hd
    rw [show qPochhammer ρ₂ ((X : R⟦X⟧) ^ 2) k * (-c₂) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer c₁ (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
      (qPochhammer ρ₂ ((X : R⟦X⟧) ^ 2) k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer c₁ (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) *
        (-c₂) ^ k by ring]
    exact coeff_mul_pow_eq_zero_of_lt (by simp [hc₂]) hd
  have hL : psSum (fun k ↦ qPochhammer ρ₂ ((X : R⟦X⟧) ^ 2) k * (-c₂) ^ k *
        ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        (PowerSeries.invOfUnit (qPochhammer c₁ (X ^ 2) k) 1 *
          ∑ j ∈ Finset.range (k + 1),
            qPochhammer ρ₁ (X ^ 2) j * (-c₁) ^ j * ((X : R⟦X⟧) ^ 2) ^ (j * (j - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (k - j)) 1 *
              (if j = 0 then 1 - (X : R⟦X⟧) ^ 2 else 0))) =
      (1 - (X : R⟦X⟧) ^ 2) * psSum (fun k ↦ qPochhammer ρ₂ ((X : R⟦X⟧) ^ 2) k * (-c₂) ^ k *
        ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer c₁ (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by
    rw [← psSum_mul_left (1 - (X : R⟦X⟧) ^ 2) hord]
    refine psSum_congr fun k ↦ ?_
    rw [Finset.sum_eq_single 0]
    · simp only [show 0 * (0 - 1) / 2 = 0 by rfl, qPochhammer_zero, pow_zero, Nat.sub_zero,
        one_mul, ite_true]
      rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hc₁ k)
        (constantCoeff_qPochhammer_eq_one hX2 k)]; ring
    · intro j _ hj0; rw [ite_eq_right hj0, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
  rw [hL, ← mul_assoc, mul_comm (qPochhammerInf _ _), ← qPochhammerInf_shift hX2] at hlim
  exact hlim

/-- The Book p. 41 seventh entry Eulerian series for `f(q, q⁵) / ψ(q)`:
`∑_{n≥0} (-1)^n (q; q²)_n / (q⁴; q⁴)_n * q^{n(n+2)}`. -/
noncomputable def fOneFiveOverPsiSeries : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n * (X : R⟦X⟧) ^ (n * (n + 2)) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- Catalog ID: LN_p041_pt_02
Lost Notebook p. 41, seventh entry, division-free form over any commutative ring `R`:
$$\psi(q) \cdot \sum_{n=0}^{\infty} \frac{(-1)^n (q; q^2)_n}{(q^4; q^4)_n} q^{n(n+2)}
  = f(q, q^5) = \sum_{n=0}^{\infty} \left(q^{3n^2+2n} + q^{3n^2+4n+1}\right).$$ -/
theorem LN_p041_pt_02 :
    ramanujanPsi R * fOneFiveOverPsiSeries R = fTheta (X : R⟦X⟧) (X ^ 5) := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hnX2 : (-((X : R⟦X⟧) ^ 2)).constantCoeff = 0 := by simp
  have hnX3 : (-((X : R⟦X⟧) ^ 3)).constantCoeff = 0 := by simp
  have hlim := scaledUnit_bailey_chain R (ρ₁ := -((X : R⟦X⟧) ^ 2)) (c₁ := -((X : R⟦X⟧) ^ 2))
    (ρ₂ := (-X : R⟦X⟧)) (c₂ := -((X : R⟦X⟧) ^ 3)) hnX2 hnX3 (by ring) (by ring)
  have hLHS : psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) k * (-(-((X : R⟦X⟧) ^ 3))) ^ k *
        ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) k *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) k * (X : R⟦X⟧) ^ (k * (k + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1) :=
    psSum_congr fun k ↦ by
      have hexp : 3 * k + 2 * (k * (k - 1) / 2) = k * (k + 2) := by
        have h := two_mul_triPred k
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel] at h ⊢; nlinarith
      rw [mul_comm (qPochhammer (-((X : R⟦X⟧) ^ 2)) _ k), qPochhammer_neg_mul,
        show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring, neg_neg, ← pow_mul, ← pow_mul,
        mul_assoc (qPochhammer (-X : R⟦X⟧) (X ^ 2) k), ← pow_add, hexp]
  have hRHS_ord : ∀ r d, d < r → ((-1 : R⟦X⟧) ^ r *
      ((X : R⟦X⟧) ^ (3 * r * r + 2 * r) - (X : R⟦X⟧) ^ (3 * r * r + 4 * r + 1))).coeff d = 0 := by
    intro r d hd
    rw [mul_sub, map_sub, coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith),
      coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith), sub_self]
  have hRHS : psSum (fun r ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) r * (-(-((X : R⟦X⟧) ^ 3))) ^ r *
        ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 3)) (X ^ 2) r) 1 *
        (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) r * (-(-((X : R⟦X⟧) ^ 2))) ^ r *
          ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) r) 1 *
          ((-1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
            (1 - ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1))))) =
      (1 + X) * psSum (fun r ↦ (-1 : R⟦X⟧) ^ r *
        ((X : R⟦X⟧) ^ (3 * r * r + 2 * r) - (X : R⟦X⟧) ^ (3 * r * r + 4 * r + 1))) := by
    rw [← psSum_mul_left (1 + X) hRHS_ord]
    refine psSum_congr fun r ↦ ?_
    have hinv2 := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hnX2 (q := (X : R⟦X⟧) ^ 2) r)
    have hinv3 := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hnX3 (q := (X : R⟦X⟧) ^ 2) r)
    have hpoch_rel : qPochhammer (-X : R⟦X⟧) (X ^ 2) r * (1 + (X : R⟦X⟧) ^ (2 * r + 1)) =
        (1 + X) * qPochhammer (-((X : R⟦X⟧) ^ 3)) (X ^ 2) r := by
      have h1 : qPochhammer (-X : R⟦X⟧) (X ^ 2) (r + 1) =
          qPochhammer (-X : R⟦X⟧) (X ^ 2) r * (1 + (X : R⟦X⟧) ^ (2 * r + 1)) := by
        rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
      rw [← h1, qPochhammer_succ', sub_neg_eq_add, show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring]
    have hdiff : 1 - ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1) =
        (1 + (X : R⟦X⟧) ^ (2 * r + 1)) * (1 - (X : R⟦X⟧) ^ (2 * r + 1)) := by
      rw [← pow_mul, show 2 * (2 * r + 1) = (2 * r + 1) + (2 * r + 1) by omega, pow_add]; ring
    have hexp : 3 * r + 2 * r + 2 * (r * (r - 1) / 2) + 2 * (r * (r - 1) / 2) +
        2 * (r * (r - 1) / 2) = 3 * r * r + 2 * r := by
      have h := two_mul_triPred r
      cases r with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel] at h ⊢; nlinarith
    rw [neg_neg, neg_neg, hdiff, ← pow_mul, ← pow_mul, ← pow_mul]
    calc _ = (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) r *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) r) 1) *
          ((qPochhammer (-X : R⟦X⟧) (X ^ 2) r * (1 + X ^ (2 * r + 1))) *
            PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 3)) (X ^ 2) r) 1) *
          (-1 : R⟦X⟧) ^ r * (X ^ (3 * r) * X ^ (2 * r) * X ^ (2 * (r * (r - 1) / 2)) *
            X ^ (2 * (r * (r - 1) / 2)) * X ^ (2 * (r * (r - 1) / 2))) *
          (1 - X ^ (2 * r + 1)) := by ring
      _ = (1 + X) * (-1 : R⟦X⟧) ^ r * X ^ (3 * r * r + 2 * r) * (1 - X ^ (2 * r + 1)) := by
            rw [hinv2, one_mul, hpoch_rel, mul_assoc (1 + X), hinv3, mul_one,
              ← pow_add, ← pow_add, ← pow_add, ← pow_add, hexp]
      _ = _ := by
            rw [mul_sub, mul_one, mul_assoc ((1 + X) * (-1 : R⟦X⟧) ^ r), ← pow_add,
              show 3 * r * r + 2 * r + (2 * r + 1) = 3 * r * r + 4 * r + 1 by ring]; ring
  rw [hLHS, hRHS, ← mul_assoc, mul_comm (qPochhammerInf _ _),
    show (1 + (X : R⟦X⟧)) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 2) =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 2) by
        symm; rw [qPochhammerInf_shift hX2, sub_neg_eq_add, show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring]] at hlim
  have hneg := congrArg (negSubst R) hlim
  have hneg_e2 : negSubst R (eulerProdPow R 2) = eulerProdPow R 2 := by
    rw [eulerProdPow_eq_expand R (k := 2) (by decide)]
    exact negSubst_expand_two_mul R (k := 1) (by decide) (eulerProd R)
  have hneg_poch : negSubst R (qPochhammerInf (-X : R⟦X⟧) (X ^ 2)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
    rw [negSubst_qPochhammerInf, map_neg, negSubst_X, neg_neg, map_pow, negSubst_X, neg_sq]
  have hneg_LHS : negSubst R (psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
        (X : R⟦X⟧) ^ (k * (k + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1)) =
      fOneFiveOverPsiSeries R := by
    rw [negSubst_psSum, fOneFiveOverPsiSeries]
    refine psSum_congr fun k ↦ ?_
    have hcc := constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 4).constantCoeff = 0)
      (q := (X : R⟦X⟧) ^ 4) k
    have hneg_pow_k : (-1 : R⟦X⟧) ^ (k * (k + 2)) = (-1 : R⟦X⟧) ^ k := by
      rw [show k * (k + 2) = k * k + 2 * k by ring, pow_add, neg_one_pow_sq, pow_mul,
        neg_one_sq, one_pow, mul_one]
    have hnX4 : negSubst R ((X : R⟦X⟧) ^ 4) = X ^ 4 := by
      rw [map_pow, negSubst_X, show (-X : R⟦X⟧) ^ 4 = ((-X) ^ 2) ^ 2 by ring, neg_sq]; ring
    rw [map_mul, map_mul, negSubst_qPochhammer, map_neg, negSubst_X, neg_neg, map_pow,
      negSubst_X, neg_sq, map_pow, negSubst_X, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring,
      mul_pow, hneg_pow_k, negSubst_invOfUnit hcc, negSubst_qPochhammer, hnX4]
    ring
  have hneg_RHS : negSubst R (psSum (fun r ↦ (-1 : R⟦X⟧) ^ r *
        ((X : R⟦X⟧) ^ (3 * r * r + 2 * r) - (X : R⟦X⟧) ^ (3 * r * r + 4 * r + 1)))) =
      fTheta (X : R⟦X⟧) (X ^ 5) := by
    rw [negSubst_psSum, fTheta_X_X_five_eq_psSum]
    refine psSum_congr fun r ↦ ?_
    have hsign1 : (-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ (3 * r * r + 2 * r) = 1 := by
      rw [← pow_add, show r + (3 * r * r + 2 * r) = 3 * (r * r) + 3 * r by ring, pow_add,
        pow_mul (-1 : R⟦X⟧) 3 (r * r), pow_mul (-1 : R⟦X⟧) 3 r, show (-1 : R⟦X⟧) ^ 3 = -1 by ring,
        neg_one_pow_sq, ← mul_pow]; norm_num
    have hsign2 : (-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ (3 * r * r + 4 * r + 1) = -1 := by
      rw [show 3 * r * r + 4 * r + 1 = (3 * r * r + 2 * r) + (2 * r + 1) by ring, pow_add,
        ← mul_assoc, hsign1, one_mul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [map_mul, map_pow, map_neg, map_one, map_sub, map_pow, map_pow, negSubst_X,
      show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow, mul_pow, mul_sub,
      ← mul_assoc _ ((-1 : R⟦X⟧) ^ (3 * r * r + 2 * r)), hsign1, one_mul,
      ← mul_assoc _ ((-1 : R⟦X⟧) ^ (3 * r * r + 4 * r + 1)), hsign2]
    ring
  rw [map_mul, map_mul, hneg_e2, hneg_LHS, hneg_poch, hneg_RHS] at hneg
  apply (isUnit_eulerProdPow R (k := 2) (by decide)).mul_left_cancel
  calc eulerProdPow R 2 * (ramanujanPsi R * fOneFiveOverPsiSeries R)
      = ramanujanPsi R * (eulerProdPow R 2 * fOneFiveOverPsiSeries R) := by ring
    _ = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R) * fTheta (X : R⟦X⟧) (X ^ 5) := by
          rw [hneg]; ring
    _ = eulerProdPow R 2 * fTheta (X : R⟦X⟧) (X ^ 5) := by rw [ramanujanPsi_mul_qPochhammerInf R]

/-- Catalog ID: LN_p041_pt_02
Unit-inverse form of Book p. 41, seventh entry over any commutative ring `R`:
`∑_{n≥0} (-1)^n (q; q²)_n / (q⁴; q⁴)_n * q^{n(n+2)} = f(q, q⁵) * invOfUnit (ψ(q)) 1`. -/
theorem LN_p041_pt_02_invOfUnit :
    fOneFiveOverPsiSeries R = fTheta (X : R⟦X⟧) (X ^ 5) * PowerSeries.invOfUnit (ramanujanPsi R) 1 := by
  apply (isUnit_of_constantCoeff_eq_one (constantCoeff_ramanujanPsi R)).mul_left_cancel
  rw [LN_p041_pt_02 R, mul_left_comm, mul_invOfUnit_of_eq_one (constantCoeff_ramanujanPsi R), mul_one]

/-- The Book p. 6 third-from-bottom (and pp. 16, 35) Eulerian series for `f(q, q⁵) / φ(-q²)`:
`∑_{n≥0} (-q²; q²)_n / (q; q)_{2n+1} * q^{n(n+1)}`. -/
noncomputable def fOneFiveOverPhiNegSqSeries : R⟦X⟧ :=
  psSum fun n ↦ qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n * (X : R⟦X⟧) ^ (n * (n + 1)) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1

/-- Catalog ID: LN_p006_pt_05
Lost Notebook p. 6, third entry from bottom (repeated on pp. 16, 35), division-free form over any
commutative ring `R`:
$$\varphi(-q^2) \cdot \sum_{n=0}^{\infty} \frac{(-q^2; q^2)_n}{(q; q)_{2n+1}} q^{n(n+1)}
  = f(q, q^5) = \sum_{n=0}^{\infty} \left(q^{3n^2+2n} + q^{3n^2+4n+1}\right).$$ -/
theorem LN_p006_pt_05 :
    (negSubst R (ramanujanPhi R)).expand 2 (by decide) * fOneFiveOverPhiNegSqSeries R =
      fTheta (X : R⟦X⟧) (X ^ 5) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX3 : ((X : R⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  have hnX2 : (-((X : R⟦X⟧) ^ 2)).constantCoeff = 0 := by simp
  have hlim := scaledUnit_bailey_chain R (ρ₁ := (X : R⟦X⟧)) (c₁ := (X : R⟦X⟧) ^ 3)
    (ρ₂ := -((X : R⟦X⟧) ^ 2)) (c₂ := -((X : R⟦X⟧) ^ 2)) hX3 hnX2 (by ring) (by ring)
  have hLHS_ord : ∀ k d, d < k →
      (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) k * (X : R⟦X⟧) ^ (k * (k + 1)) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k + 1)) 1).coeff d = 0 := fun k d hd ↦ by
    rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hX (by nlinarith)
  have hLHS : psSum (fun k ↦ qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) k * (-(-((X : R⟦X⟧) ^ 2))) ^ k *
        ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) k *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      (1 - X) * fOneFiveOverPhiNegSqSeries R := by
    rw [fOneFiveOverPhiNegSqSeries, ← psSum_mul_left (1 - X) hLHS_ord]
    refine psSum_congr fun k ↦ ?_
    have hpoch : (1 - (X : R⟦X⟧)) * (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) k *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) = qPochhammer (X : R⟦X⟧) X (2 * k + 1) := by
      rw [← mul_assoc, show (1 - (X : R⟦X⟧)) * qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) k =
            qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1) by
              rw [qPochhammer_succ', show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring],
          qPochhammer_succ, qPochhammer_succ (X : R⟦X⟧) X (2 * k), ← pow_mul, mul_right_comm,
          qPochhammer_mul_two, sq]
    have hinv_eq : PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) k *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
        (1 - X) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k + 1)) 1 := by
      have hcc_prod : (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) k *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hX3, constantCoeff_qPochhammer_eq_one hX2]
      apply (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hX (2 * k + 1))).mul_right_cancel
      rw [mul_assoc, invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one hX (2 * k + 1)),
        mul_one, ← hpoch, mul_left_comm, invOfUnit_mul_of_eq_one hcc_prod, mul_one]
    have hexp : 2 * k + 2 * (k * (k - 1) / 2) = k * (k + 1) := by
      have h := two_mul_triPred k
      cases k with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel] at h ⊢; nlinarith
    rw [hinv_eq, neg_neg, ← pow_mul, ← pow_mul]
    calc _ = (1 - X) * (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) k *
          (X ^ (2 * k) * X ^ (2 * (k * (k - 1) / 2))) *
          PowerSeries.invOfUnit (qPochhammer X X (2 * k + 1)) 1) := by ring
      _ = _ := by rw [← pow_add, hexp]
  have hRHS_ord : ∀ r d, d < r →
      ((X : R⟦X⟧) ^ (3 * r * r + 2 * r) + (X : R⟦X⟧) ^ (3 * r * r + 4 * r + 1)).coeff d = 0 := fun r d hd ↦ by
    rw [map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), add_zero]
  have hRHS : psSum (fun r ↦ qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) r * (-(-((X : R⟦X⟧) ^ 2))) ^ r *
        ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) r) 1 *
        (qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-((X : R⟦X⟧) ^ 3)) ^ r *
          ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1 *
          ((-1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
            (1 - ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1))))) =
      (1 - X) * fTheta (X : R⟦X⟧) (X ^ 5) := by
    rw [fTheta_X_X_five_eq_psSum, ← psSum_mul_left (1 - X) hRHS_ord]
    refine psSum_congr fun r ↦ ?_
    have hinv2 := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hnX2 (q := (X : R⟦X⟧) ^ 2) r)
    have hinv3 := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hX3 (q := (X : R⟦X⟧) ^ 2) r)
    have hpoch_rel : qPochhammer (X : R⟦X⟧) (X ^ 2) r * (1 - (X : R⟦X⟧) ^ (2 * r + 1)) =
        (1 - X) * qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r := by
      have h1 : qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1) =
          qPochhammer (X : R⟦X⟧) (X ^ 2) r * (1 - (X : R⟦X⟧) ^ (2 * r + 1)) := by
        rw [qPochhammer_succ, ← pow_mul, ← pow_succ']
      rw [← h1, qPochhammer_succ', show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring]
    have hdiff : 1 - ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1) =
        (1 - (X : R⟦X⟧) ^ (2 * r + 1)) * (1 + (X : R⟦X⟧) ^ (2 * r + 1)) := by
      rw [← pow_mul, show 2 * (2 * r + 1) = (2 * r + 1) + (2 * r + 1) by omega, pow_add]; ring
    have hsign : (-((X : R⟦X⟧) ^ 3)) ^ r * (-1 : R⟦X⟧) ^ r = X ^ (3 * r) := by
      rw [← mul_pow, show -((X : R⟦X⟧) ^ 3) * (-1 : R⟦X⟧) = X ^ 3 by ring, ← pow_mul]
    have hexp : 2 * r + 3 * r + 2 * (r * (r - 1) / 2) + 2 * (r * (r - 1) / 2) +
        2 * (r * (r - 1) / 2) = 3 * r * r + 2 * r := by
      have h := two_mul_triPred r
      cases r with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel] at h ⊢; nlinarith
    rw [neg_neg, hdiff, ← pow_mul, ← pow_mul]
    calc _ = (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) r *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) r) 1) *
          ((qPochhammer (X : R⟦X⟧) (X ^ 2) r * (1 - X ^ (2 * r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1) *
          (X ^ (2 * r) * ((-((X : R⟦X⟧) ^ 3)) ^ r * (-1 : R⟦X⟧) ^ r) *
            X ^ (2 * (r * (r - 1) / 2)) * X ^ (2 * (r * (r - 1) / 2)) *
            X ^ (2 * (r * (r - 1) / 2))) * (1 + X ^ (2 * r + 1)) := by ring
      _ = (1 - X) * X ^ (3 * r * r + 2 * r) * (1 + X ^ (2 * r + 1)) := by
            rw [hinv2, one_mul, hpoch_rel, mul_assoc (1 - X), hinv3, mul_one, hsign,
              ← pow_add, ← pow_add, ← pow_add, ← pow_add, hexp]
      _ = _ := by
            rw [mul_add, mul_one, mul_assoc (1 - X), ← pow_add,
              show 3 * r * r + 2 * r + (2 * r + 1) = 3 * r * r + 4 * r + 1 by ring]; ring
  rw [hLHS, hRHS, mul_left_comm (eulerProdPow R 2), mul_left_comm (qPochhammerInf _ _)] at hlim
  have hlim' := (isUnit_of_constantCoeff_eq_one (by simp : (1 - (X : R⟦X⟧)).constantCoeff = 1)).mul_left_cancel hlim
  have hphi2 : (negSubst R (ramanujanPhi R)).expand 2 (by decide) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) = eulerProdPow R 2 := by
    rw [negSubst_ramanujanPhi_eq_prod R, map_mul, ← eulerProdPow_eq_expand R (by decide),
      expand_qPochhammerInf (by decide) (by simp), map_pow, PowerSeries.expand_X,
      show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring, mul_assoc,
      euler_odd_distinct_pow R (k := 2) (by decide), mul_one]
  apply (isUnit_qPochhammerInf (q := (X : R⟦X⟧) ^ 2) hnX2).mul_left_cancel
  calc qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
        ((negSubst R (ramanujanPhi R)).expand 2 (by decide) * fOneFiveOverPhiNegSqSeries R)
      = ((negSubst R (ramanujanPhi R)).expand 2 (by decide) *
          qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2)) * fOneFiveOverPhiNegSqSeries R := by ring
    _ = _ := by rw [hphi2, hlim']

/-- Catalog ID: LN_p006_pt_05
Unit-inverse form of Book p. 6, third entry from bottom over any commutative ring `R`:
`∑_{n≥0} (-q²; q²)_n / (q; q)_{2n+1} * q^{n(n+1)} = f(q, q⁵) * invOfUnit (φ(-q²)) 1`. -/
theorem LN_p006_pt_05_invOfUnit :
    fOneFiveOverPhiNegSqSeries R =
      fTheta (X : R⟦X⟧) (X ^ 5) *
        PowerSeries.invOfUnit ((negSubst R (ramanujanPhi R)).expand 2 (by decide)) 1 := by
  have hcc : ((negSubst R (ramanujanPhi R)).expand 2 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_negSubst, pow_zero, one_mul, coeff_ramanujanPhi]; simp
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  rw [LN_p006_pt_05 R, mul_left_comm, mul_invOfUnit_of_eq_one hcc, mul_one]

end BookP41Entry02AndP06Entry05

/-! ### Section 5: Generalized 2-Parameter Bailey Lemma & Limiting Theorem -/

section TwoParamBaileyLimit

variable {R : Type*} [CommRing R]

private lemma coeff_qPochhammerInf_mul_invOfUnit_eq_one {a q : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hq : q.constantCoeff = 0) {N d : ℕ} (hN : d < N) :
    ∀ j ≤ d, (qPochhammerInf a q * PowerSeries.invOfUnit (qPochhammer a q N) 1).coeff j =
      (1 : R⟦X⟧).coeff j := fun j hj ↦ by
  rw [coeff_mul_eq_of_forall_coeff_eq
    (fun r hr ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := N) (by omega)).symm)
    (fun _ _ ↦ rfl), mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one ha _)]

private lemma coeff_qPochhammerInf_prod_mul_invOfUnit_eq_one {a b q : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) (hq : q.constantCoeff = 0)
    {M N d : ℕ} (hM : d < M) (hN : d < N) :
    ∀ j ≤ d, ((qPochhammerInf a q * qPochhammerInf b q) *
        PowerSeries.invOfUnit (qPochhammer a q M * qPochhammer b q N) 1).coeff j =
      (1 : R⟦X⟧).coeff j := fun j hj ↦ by
  have hpeq : ∀ r ≤ j, (qPochhammerInf a q * qPochhammerInf b q).coeff r =
      (qPochhammer a q M * qPochhammer b q N).coeff r := fun r hr ↦
    coeff_mul_eq_of_forall_coeff_eq
      (fun u hu ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := M) (by omega)).symm)
      (fun u hu ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := N) (by omega)).symm)
  rw [coeff_mul_eq_of_forall_coeff_eq hpeq (fun _ _ ↦ rfl),
    mul_invOfUnit_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one ha,
      constantCoeff_qPochhammer_eq_one hb])]

/-- **Generalized 2-Parameter Bailey's Lemma** (no `ρ₁.constantCoeff = 0` hypothesis required):
only `ρ₂.constantCoeff = 0`, `w.constantCoeff = 0`, `q.constantCoeff = 0`, and `a * q = ρ₁ * ρ₂ * w`. -/
theorem bailey_lemma_two_param_gen {a ρ₁ ρ₂ w q : R⟦X⟧}
    (hρ₂ : ρ₂.constantCoeff = 0) (hw : w.constantCoeff = 0)
    (hq : q.constantCoeff = 0) (haq : a * q = ρ₁ * ρ₂ * w)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair a q α β) :
    IsBaileyPair a q
      (fun n ↦ qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * w ^ n *
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 * α n)
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
        ∑ k ∈ Finset.range (n + 1),
          qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
            PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 * β k) := by
  intro n
  dsimp only
  have hρ₂w : (ρ₂ * w).constantCoeff = 0 := by simp [hw]
  have hρ₁w : (ρ₁ * w).constantCoeff = 0 := by simp [hw]
  have hsub : ∑ k ∈ Finset.range (n + 1),
      qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
        PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 * β k =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if r ≤ k then
          α r * (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpair k, Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      have hinv : PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 := by
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
          (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])]
        congr 1; ring
      rw [← hinv]; ring
    · intro r _ hnot; simp only [Finset.mem_range, not_lt] at hnot; exact ite_eq_right (by omega)
  rw [hsub, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [← Finset.sum_filter,
    show Finset.filter (fun k ↦ r ≤ k) (Finset.range (n + 1)) = Finset.Ico r (n + 1) by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega]
  have hprod_cc : (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)).constantCoeff = 0 := by simp [hw]
  have hpoch_aq : ∀ m : ℕ, qPochhammer (a * q) q (2 * r + m) =
      qPochhammer (a * q) q (2 * r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m := fun m ↦ by
    rw [qPochhammer_add, haq]; congr 2; rw [two_mul, pow_add]; ring
  have hreindex : ∑ m ∈ Finset.range (n - r + 1),
      α r * (qPochhammer ρ₁ q (r + m) * qPochhammer ρ₂ q (r + m) * qPochhammer w q (n - (r + m)) *
        w ^ (r + m) *
        PowerSeries.invOfUnit
          (qPochhammer q q (n - (r + m)) * qPochhammer q q (r + m - r) *
            qPochhammer (a * q) q (r + m + r)) 1) =
      (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r * α r *
        PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1) *
        ∑ m ∈ Finset.range (n - r + 1),
          qPochhammer (ρ₁ * q ^ r) q m * qPochhammer (ρ₂ * q ^ r) q m *
            qPochhammer w q (n - r - m) * w ^ m *
            PowerSeries.invOfUnit
              (qPochhammer q q m * qPochhammer q q (n - r - m) *
                qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hinv : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
        PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer q q (n - r - m) *
          qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m) 1 =
        PowerSeries.invOfUnit
          (qPochhammer q q (n - r - m) * qPochhammer q q m * qPochhammer (a * q) q (2 * r + m)) 1 := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
        (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hprod_cc])]
      congr 1; rw [hpoch_aq m]; ring
    rw [show n - (r + m) = n - r - m by omega, show r + m - r = m by omega,
      show r + m + r = 2 * r + m by omega, qPochhammer_add ρ₁ q r m, qPochhammer_add ρ₂ q r m,
      pow_add, ← hinv]
    ring
  rw [hreindex, qPfaffSaalschutz (by simp [hw]) (by simp [hρ₂]) hq (n - r)]
  have hpoch_1 : qPochhammer (ρ₂ * w) q n =
      qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₂ * q ^ r * w) q (n - r) := by
    conv_lhs => rw [show n = r + (n - r) by omega, qPochhammer_add]
    congr 2; ring
  have hpoch_2 : qPochhammer (ρ₁ * w) q n =
      qPochhammer (ρ₁ * w) q r * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r) := by
    conv_lhs => rw [show n = r + (n - r) by omega, qPochhammer_add]
    congr 2; ring
  have hinv_aq : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
      PowerSeries.invOfUnit
        (qPochhammer q q (n - r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r)) 1 =
      PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1 := by
    rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hprod_cc])]
    congr 1; rw [show n + r = 2 * r + (n - r) by omega, hpoch_aq (n - r)]; ring
  have hinv_den : PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
      (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r)) =
      PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 := by
    have hcc1 : (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hρ₂w, constantCoeff_qPochhammer_eq_one hρ₁w]
    have hcc2 : (qPochhammer (ρ₂ * q ^ r * w) q (n - r) *
        qPochhammer (w * (ρ₁ * q ^ r)) q (n - r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp [hw] : (ρ₂ * q ^ r * w).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one (by simp [hw] : (w * (ρ₁ * q ^ r)).constantCoeff = 0)]
    rw [show qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n =
          (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) *
          (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r)) by
            rw [hpoch_1, hpoch_2]; ring,
        ← invOfUnit_mul_invOfUnit hcc1 hcc2, mul_assoc, invOfUnit_mul_of_eq_one hcc2, mul_one]
  calc _ = qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
        (PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
          (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r))) *
        α r * (PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r)) 1) := by ring
    _ = _ := by rw [hinv_den, hinv_aq]

/-- **2-Parameter Limiting Bailey-Pair Theorem** (`N → ∞` limit of `bailey_lemma_two_param_gen`):
$$(a q; q)_\infty (w; q)_\infty \sum_{k=0}^{\infty} (\rho_1; q)_k (\rho_2; q)_k w^k \beta_k
  = (\rho_1 w; q)_\infty (\rho_2 w; q)_\infty
    \sum_{r=0}^{\infty} \frac{(\rho_1; q)_r (\rho_2; q)_r w^r}{(\rho_2 w; q)_r (\rho_1 w; q)_r} \alpha_r.$$ -/
theorem bailey_pair_limit_two_param_gen {a ρ₁ ρ₂ w q : R⟦X⟧}
    (hρ₂ : ρ₂.constantCoeff = 0) (hw : w.constantCoeff = 0)
    (hq : q.constantCoeff = 0) (haq : a * q = ρ₁ * ρ₂ * w)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair a q α β) :
    qPochhammerInf (a * q) q * qPochhammerInf w q *
        psSum (fun k ↦ qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * w ^ k * β k) =
      qPochhammerInf (ρ₁ * w) q * qPochhammerInf (ρ₂ * w) q *
        psSum (fun r ↦ qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
          PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 * α r) := by
  have h2 := bailey_lemma_two_param_gen hρ₂ hw hq haq hpair
  have hρ₁w : (ρ₁ * w).constantCoeff = 0 := by simp [hw]
  have hρ₂w : (ρ₂ * w).constantCoeff = 0 := by simp [hw]
  have haq0 : (a * q).constantCoeff = 0 := by simp [hq]
  have hord_k : ∀ k d, d < k →
      (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * w ^ k * β k).coeff d = 0 := fun k d hd ↦ by
    rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hw hd
  have hord_r : ∀ r d, d < r →
      (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 * α r).coeff d = 0 :=
    fun r d hd ↦ by
      rw [show qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
          PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 * α r =
        (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r *
          PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 * α r) * w ^ r by ring]
      exact coeff_mul_pow_eq_zero_of_lt hw hd
  ext d
  set N := 2 * d + 1
  have hN := congrArg (fun f ↦
    (qPochhammerInf q q * qPochhammerInf (a * q) q *
      qPochhammerInf (ρ₂ * w) q * qPochhammerInf (ρ₁ * w) q * f).coeff d) (h2 N)
  have hLHS_N : (qPochhammerInf q q * qPochhammerInf (a * q) q *
      qPochhammerInf (ρ₂ * w) q * qPochhammerInf (ρ₁ * w) q *
      (PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q N * qPochhammer (ρ₁ * w) q N) 1 *
        ∑ k ∈ Finset.range (N + 1),
          qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (N - k) * w ^ k *
            PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1 * β k)).coeff d =
      (qPochhammerInf (a * q) q * qPochhammerInf w q *
        psSum (fun k ↦ qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * w ^ k * β k)).coeff d := by
    rw [← mul_assoc, Finset.mul_sum, map_sum,
      show (qPochhammerInf (a * q) q * qPochhammerInf w q *
          psSum (fun k ↦ qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * w ^ k * β k)).coeff d =
        ∑ k ∈ Finset.range (d + 1),
          (qPochhammerInf (a * q) q * qPochhammerInf w q *
            (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * w ^ k * β k)).coeff d by
        rw [← map_sum, ← Finset.mul_sum]
        exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ coeff_psSum_eq_sum hord_k (by omega)]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    · intro k _ hnot
      simp only [Finset.mem_range, not_lt] at hnot
      rw [show qPochhammerInf q q * qPochhammerInf (a * q) q *
          qPochhammerInf (ρ₂ * w) q * qPochhammerInf (ρ₁ * w) q *
          PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q N * qPochhammer (ρ₁ * w) q N) 1 *
          (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (N - k) * w ^ k *
            PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1 * β k) =
        (qPochhammerInf q q * qPochhammerInf (a * q) q *
          qPochhammerInf (ρ₂ * w) q * qPochhammerInf (ρ₁ * w) q *
          PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q N * qPochhammer (ρ₁ * w) q N) 1 *
          qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (N - k) *
          PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1 * β k) * w ^ k by ring]
      exact coeff_mul_pow_eq_zero_of_lt hw (by omega)
    · have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show qPochhammerInf q q * qPochhammerInf (a * q) q *
            qPochhammerInf (ρ₂ * w) q * qPochhammerInf (ρ₁ * w) q *
            PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q N * qPochhammer (ρ₁ * w) q N) 1 *
            (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (N - k) * w ^ k *
              PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1 * β k) =
          (((qPochhammerInf q q * PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1) *
            ((qPochhammerInf (ρ₂ * w) q * qPochhammerInf (ρ₁ * w) q) *
              PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q N * qPochhammer (ρ₁ * w) q N) 1)) *
            qPochhammer w q (N - k)) *
            (qPochhammerInf (a * q) q *
              (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * w ^ k * β k)) by ring,
          show qPochhammerInf (a * q) q * qPochhammerInf w q *
            (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * w ^ k * β k) =
          qPochhammerInf w q * (qPochhammerInf (a * q) q *
            (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * w ^ k * β k)) by ring]
      refine coeff_mul_eq_of_forall_coeff_eq (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      have hunit : ∀ s ≤ j, ((qPochhammerInf q q * PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1) *
          ((qPochhammerInf (ρ₂ * w) q * qPochhammerInf (ρ₁ * w) q) *
            PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q N * qPochhammer (ρ₁ * w) q N) 1)).coeff s =
          (1 : R⟦X⟧).coeff s := fun s hs ↦ by
        simpa using coeff_mul_eq_of_forall_coeff_eq
          (coeff_qPochhammerInf_mul_invOfUnit_eq_one hq hq (by omega))
          (coeff_qPochhammerInf_prod_mul_invOfUnit_eq_one hρ₂w hρ₁w hq (by omega) (by omega))
      simpa using coeff_mul_eq_of_forall_coeff_eq hunit
        (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega))
  have hRHS_N : (qPochhammerInf q q * qPochhammerInf (a * q) q *
      qPochhammerInf (ρ₂ * w) q * qPochhammerInf (ρ₁ * w) q *
      ∑ r ∈ Finset.range (N + 1),
        qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
          PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 * α r *
          PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1).coeff d =
      (qPochhammerInf (ρ₁ * w) q * qPochhammerInf (ρ₂ * w) q *
        psSum (fun r ↦ qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
          PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 * α r)).coeff d := by
    rw [Finset.mul_sum, map_sum,
      show (qPochhammerInf (ρ₁ * w) q * qPochhammerInf (ρ₂ * w) q *
          psSum (fun r ↦ qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
            PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 * α r)).coeff d =
        ∑ r ∈ Finset.range (d + 1),
          (qPochhammerInf (ρ₁ * w) q * qPochhammerInf (ρ₂ * w) q *
            (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
              PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 * α r)).coeff d by
        rw [← map_sum, ← Finset.mul_sum]
        exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ coeff_psSum_eq_sum hord_r (by omega)]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun r hr ↦ ?_)
    · intro r _ hnot
      simp only [Finset.mem_range, not_lt] at hnot
      rw [show qPochhammerInf q q * qPochhammerInf (a * q) q *
          qPochhammerInf (ρ₂ * w) q * qPochhammerInf (ρ₁ * w) q *
          (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
            PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 * α r *
            PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1) =
        (qPochhammerInf q q * qPochhammerInf (a * q) q *
          qPochhammerInf (ρ₂ * w) q * qPochhammerInf (ρ₁ * w) q *
          qPochhammer ρ₁ q r * qPochhammer ρ₂ q r *
          PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 * α r *
          PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1) * w ^ r by ring]
      exact coeff_mul_pow_eq_zero_of_lt hw (by omega)
    · have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [show qPochhammerInf q q * qPochhammerInf (a * q) q *
            qPochhammerInf (ρ₂ * w) q * qPochhammerInf (ρ₁ * w) q *
            (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
              PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 * α r *
              PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1) =
          ((qPochhammerInf q q * qPochhammerInf (a * q) q) *
            PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1) *
            (qPochhammerInf (ρ₁ * w) q * qPochhammerInf (ρ₂ * w) q *
              (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
                PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 * α r)) by ring]
      simpa using coeff_mul_eq_of_forall_coeff_eq
        (coeff_qPochhammerInf_prod_mul_invOfUnit_eq_one hq haq0 hq (by omega) (by omega))
        (fun _ _ ↦ rfl)
  rw [← hLHS_N, hN, hRHS_N]

end TwoParamBaileyLimit

section Part2ThetaHelpers

variable (R : Type*) [CommRing R]

lemma negSubst_ramanujanPhi_eq_sq_mul_e2 :
    negSubst R (ramanujanPhi R) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2 := by
  rw [negSubst_ramanujanPhi_eq_prod R, eulerProd_split_even_odd R]; ring

lemma constantCoeff_negSubst_ramanujanPhi :
    (negSubst R (ramanujanPhi R)).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
    coeff_ramanujanPhi]; simp

lemma fTheta_neg_X_X_sq_eq_prod :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
      (ramanujanPhi R).expand 3 (by decide) = fTheta (-X : R⟦X⟧) (X ^ 2) := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hnX3 : (-((X : R⟦X⟧) ^ 3)).constantCoeff = 0 := by simp
  have hm1 := qPochhammerInf_multisection (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) hX2 (m := 3) (by decide)
  have hm2 := qPochhammerInf_multisection (a := -((X : R⟦X⟧) ^ 2)) (q := (X : R⟦X⟧) ^ 2) hX2 (m := 3) (by decide)
  have hf1 := qPochhammerInf_multisection (a := (X : R⟦X⟧)) (q := -((X : R⟦X⟧) ^ 3)) hnX3 (m := 2) (by decide)
  have hf2 := qPochhammerInf_multisection (a := -((X : R⟦X⟧) ^ 2)) (q := -((X : R⟦X⟧) ^ 3)) hnX3 (m := 2) (by decide)
  have hf3 := qPochhammerInf_multisection (a := -((X : R⟦X⟧) ^ 3)) (q := -((X : R⟦X⟧) ^ 3)) hnX3 (m := 2) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
    pow_one] at hm1 hm2 hf1 hf2 hf3
  rw [show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring, show (X : R⟦X⟧) * (X ^ 2) ^ 2 = X ^ 5 by ring,
    show ((X : R⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring] at hm1
  rw [show -((X : R⟦X⟧) ^ 2) * X ^ 2 = -(X ^ 4) by ring,
    show -((X : R⟦X⟧) ^ 2) * (X ^ 2) ^ 2 = -(X ^ 6) by ring,
    show ((X : R⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring] at hm2
  rw [show (X : R⟦X⟧) * -((X : R⟦X⟧) ^ 3) = -(X ^ 4) by ring, show (-((X : R⟦X⟧) ^ 3)) ^ 2 = X ^ 6 by ring] at hf1
  rw [show -((X : R⟦X⟧) ^ 2) * -((X : R⟦X⟧) ^ 3) = X ^ 5 by ring, show (-((X : R⟦X⟧) ^ 3)) ^ 2 = X ^ 6 by ring] at hf2
  rw [show -((X : R⟦X⟧) ^ 3) * -((X : R⟦X⟧) ^ 3) = X ^ 6 by ring, show (-((X : R⟦X⟧) ^ 3)) ^ 2 = X ^ 6 by ring] at hf3
  have hphi3 : (ramanujanPhi R).expand 3 (by decide) =
      qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 6) ^ 2 * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 6) := by
    rw [ramanujanPhi_eq_prod R, map_mul, map_pow,
      show eulerProdPow R 2 = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) from rfl,
      show ramanujanChi R = qPochhammerInf (-X : R⟦X⟧) (X ^ 2) from rfl,
      expand_qPochhammerInf (by decide) hX2, expand_qPochhammerInf (by decide) hX2,
      map_neg, map_pow, PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring]; ring
  have hpair3 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 6) = qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 12) := by
    rw [qPochhammerInf_neg_mul (by simp : ((X : R⟦X⟧) ^ 6).constantCoeff = 0),
      show ((X : R⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring, show ((X : R⟦X⟧) ^ 6) ^ 2 = X ^ 12 by ring]
  unfold fTheta
  rw [show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring, neg_neg, hf1, hf2, hf3, hm1, hm2, hphi3]
  calc _ = (qPochhammerInf (X : R⟦X⟧) (X ^ 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6)) *
        (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) * qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 6)) *
        (qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 6) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 6)) *
        ((qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 6)) *
          qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6)) := by ring
    _ = _ := by rw [hpair3, euler_odd_distinct_pow R (k := 6) (by decide), mul_one]

end Part2ThetaHelpers

end LostNotebook.Wave3.PartialThetaExtra
