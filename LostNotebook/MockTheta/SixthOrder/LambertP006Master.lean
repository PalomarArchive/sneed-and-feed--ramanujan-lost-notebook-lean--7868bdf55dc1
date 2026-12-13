/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import LostNotebook.Core.HickersonG
public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra

/-!
# Pole-Free Degree-2 Master Function `H(z)` for `LN_p006_mt6_01`

Constructs the pole-free bilateral master series over `LP := LaurentPolynomial ℤ`:
$$H(z) = (q^2; q^2)_\infty^2 \sum_{n \in \mathbb{Z}} T_n(z) \in (\mathbb{Z}[z, z^{-1}])\llbracket q \rrbracket$$
with
- $T_n(z) = q^n (-z; q)_{2n} (-q/z; q)_\infty (q^{2n+1} z; q^2)_\infty$ for $n \ge 0$,
- $T_{-(m+1)}(z) = (-1)^{m+1} q^{(m+1)^2} z^{-(m+1)} (q/z; q^2)_{m+1} (-q^{2m+3}/z; q)_\infty (q z; q^2)_\infty$
  for $m \ge 0$.

Establishes:
1. **Degree-2 shift recurrence**: `cH_p006 (k + 2) = zC 1 * qPow (2 + 2 * k) * cH_p006 k`.
2. **Uniform summability bound** `ShiftBound 4 H_p006`, giving `IsSummableLS` at `z = 1, -1, -q`.
3. **Exact evaluations at three pole-free points**:
   - `z = 1`: `(q²; q²)²_∞ (φ₆(q) + 2 S_p006(q))`,
   - `z = -1`: `(q²; q²)²_∞ (-q; q²)_∞ (q; q)_∞ ∑_{n≥0} (-q; q²)_n q^{n²} / (q; q)_{2n}`,
   - `z = -q`: `2 (q²; q²)²_∞ (q; q)_∞ (-q²; q²)_∞ ∑_{n≥0} (-q²; q²)_n q^{n(n+1)} / (q; q)_{2n+1}`.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook LostNotebook.Core.HickersonG

namespace LostNotebook.MockTheta.SixthOrder

/-! ### Section 1: Laurent-Polynomial Power Series (`LP⟦X⟧`), `toZLSQ`, `ShiftBound`, and `ShiftRel` -/

abbrev LP : Type := LaurentPolynomial ℤ

noncomputable def zT (k : ℤ) : LP⟦X⟧ := PowerSeries.C (LaurentPolynomial.T k)

lemma zT_zero : zT 0 = 1 := by simp [zT]

lemma zT_add (m n : ℤ) : zT (m + n) = zT m * zT n := by
  simp only [zT, LaurentPolynomial.T_add, map_mul]

lemma zT_mul_neg (k : ℤ) : zT k * zT (-k) = 1 := by
  rw [← zT_add, add_neg_cancel, zT_zero]

noncomputable def cInt (c : ℤ) : LP⟦X⟧ := PowerSeries.C (LaurentPolynomial.C c)

lemma coeff_LP_C (c : ℤ) (k : ℤ) :
    (LaurentPolynomial.C c : LP).coeff k = if k = 0 then c else 0 := by
  change (Finsupp.single (0 : ℤ) c : ℤ →₀ ℤ) k = _
  rw [Finsupp.single_apply]
  by_cases h : k = 0
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

lemma coeff_LP_T (n k : ℤ) :
    (LaurentPolynomial.T n : LP).coeff k = if n = k then 1 else 0 :=
  LaurentPolynomial.T_apply k n

lemma coeff_LP_zero (k : ℤ) : (0 : LP).coeff k = 0 := rfl
lemma coeff_LP_one (k : ℤ) : (1 : LP).coeff k = if k = 0 then 1 else 0 := by
  simpa using coeff_LP_C 1 k
lemma coeff_LP_add (p q : LP) (k : ℤ) : (p + q).coeff k = p.coeff k + q.coeff k := rfl
lemma coeff_LP_sub (p q : LP) (k : ℤ) : (p - q).coeff k = p.coeff k - q.coeff k := rfl
lemma coeff_LP_neg (p : LP) (k : ℤ) : (-p).coeff k = -p.coeff k := rfl

lemma coeff_LP_sum {ι : Type*} (s : Finset ι) (f : ι → LP) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_LP_add, ih]

lemma coeff_LP_T_mul (n : ℤ) (p : LP) (k : ℤ) :
    (LaurentPolynomial.T n * p).coeff k = p.coeff (k - n) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q ihp ihq => rw [mul_add, coeff_LP_add, coeff_LP_add, ihp, ihq]
  | C_mul_T a c =>
    have hmul : LaurentPolynomial.T n * (LaurentPolynomial.C c * LaurentPolynomial.T a) =
        LaurentPolynomial.C c * LaurentPolynomial.T (a + n) := by
      rw [LaurentPolynomial.T_add]; ring
    rw [hmul]
    have hc : ∀ (x : ℤ) (r s : ℤ), (LaurentPolynomial.C x * LaurentPolynomial.T r : LP).coeff s =
        if r = s then x else 0 := fun x r s ↦ by
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      exact Finsupp.single_apply
    rw [hc, hc]
    by_cases h : a + n = k
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma coeff_LP_C_mul (c : ℤ) (p : LP) (k : ℤ) :
    (LaurentPolynomial.C c * p).coeff k = c * p.coeff k := by
  rw [← LaurentPolynomial.smul_eq_C_mul]; rfl

noncomputable def lpSupport (p : LP) : Finset ℤ := p.coeff.support

lemma mem_lpSupport_iff {p : LP} {k : ℤ} : k ∈ lpSupport p ↔ p.coeff k ≠ 0 :=
  Finsupp.mem_support_iff

lemma notMem_lpSupport_iff {p : LP} {k : ℤ} : k ∉ lpSupport p ↔ p.coeff k = 0 :=
  Finsupp.notMem_support_iff

lemma LP_eq_sum_support (p : LP) :
    p = ∑ k ∈ lpSupport p, LaurentPolynomial.C (p.coeff k) * LaurentPolynomial.T k := by
  ext k
  rw [coeff_LP_sum]
  by_cases hk : k ∈ lpSupport p
  · rw [Finset.sum_eq_single k]
    · rw [← LaurentPolynomial.single_eq_C_mul_T]; exact (Finsupp.single_eq_same).symm
    · intro i _ hne
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      exact Finsupp.single_eq_of_ne (Ne.symm hne)
    · intro hnot; exact absurd hk hnot
  · rw [notMem_lpSupport_iff.mp hk, Finset.sum_eq_zero]
    intro i hi
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    exact Finsupp.single_eq_of_ne (fun h ↦ hk (h ▸ hi))

lemma coeff_LP_mul_eq_sum {p q : LP} {S : Finset ℤ} (hS : lpSupport p ⊆ S) (k : ℤ) :
    (p * q).coeff k = ∑ i ∈ S, p.coeff i * q.coeff (k - i) := by
  conv_lhs => rw [LP_eq_sum_support p]
  rw [Finset.sum_mul, coeff_LP_sum]
  have hterm : ∀ i ∈ lpSupport p,
      (LaurentPolynomial.C (p.coeff i) * LaurentPolynomial.T i * q).coeff k =
        p.coeff i * q.coeff (k - i) := fun i _ ↦ by
    rw [mul_assoc, coeff_LP_C_mul, coeff_LP_T_mul]
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_subset hS fun i _ hi ↦ by rw [notMem_lpSupport_iff.mp hi, zero_mul]

/-- Extract the coefficient of `z^k` in `F : LP⟦X⟧` as an element of `ℤ⟦X⟧` / `LSQ`. -/
noncomputable def coeffZPS (F : LP⟦X⟧) (k : ℤ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun d : ℕ ↦ (F.coeff d).coeff k

noncomputable def toZLSQ (F : LP⟦X⟧) (k : ℤ) : LSQ :=
  toLSQ (coeffZPS F k)

lemma coeff_toZLSQ_nat (F : LP⟦X⟧) (k : ℤ) (d : ℕ) :
    (toZLSQ F k).coeff (d : ℤ) = ((F.coeff d).coeff k : ℚ) := by
  unfold toZLSQ coeffZPS
  rw [coeff_toLSQ_ofNat, PowerSeries.coeff_mk]

lemma coeff_toZLSQ_neg (F : LP⟦X⟧) (k : ℤ) {d : ℤ} (hd : d < 0) :
    (toZLSQ F k).coeff d = 0 := by
  unfold toZLSQ
  exact coeff_toLSQ_neg _ hd

lemma toZLSQ_zero (k : ℤ) : toZLSQ 0 k = 0 := by
  unfold toZLSQ coeffZPS
  have : PowerSeries.mk (fun d : ℕ ↦ ((0 : LP⟦X⟧).coeff d).coeff k) = 0 := by
    ext d; simp
  rw [this, map_zero]

lemma toZLSQ_add (F G : LP⟦X⟧) (k : ℤ) : toZLSQ (F + G) k = toZLSQ F k + toZLSQ G k := by
  unfold toZLSQ coeffZPS
  rw [← map_add]; congr 1

lemma toZLSQ_neg (F : LP⟦X⟧) (k : ℤ) : toZLSQ (-F) k = -toZLSQ F k := by
  unfold toZLSQ coeffZPS
  rw [← map_neg]; congr 1

lemma toZLSQ_one (k : ℤ) : toZLSQ 1 k = if k = 0 then 1 else 0 := by
  ext e
  rcases le_or_gt 0 e with he | he
  · lift e to ℕ using he
    rw [coeff_toZLSQ_nat, PowerSeries.coeff_one]
    by_cases hk : k = 0 <;> by_cases he0 : e = 0 <;> simp [hk, he0, coeff_LP_one, HahnSeries.coeff_one]
  · rw [coeff_toZLSQ_neg _ _ he]; split_ifs <;> simp [HahnSeries.coeff_one, ne_of_lt he]

lemma toZLSQ_sub (F G : LP⟦X⟧) (k : ℤ) : toZLSQ (F - G) k = toZLSQ F k - toZLSQ G k := by
  rw [sub_eq_add_neg, toZLSQ_add, toZLSQ_neg, ← sub_eq_add_neg]

lemma toZLSQ_zT_mul (e : ℤ) (F : LP⟦X⟧) (k : ℤ) :
    toZLSQ (zT e * F) k = toZLSQ F (k - e) := by
  unfold toZLSQ coeffZPS
  congr 1; ext d
  simp only [PowerSeries.coeff_mk, zT, PowerSeries.coeff_C_mul, coeff_LP_T_mul]

lemma toZLSQ_X_pow_mul (m : ℕ) (F : LP⟦X⟧) (k : ℤ) :
    toZLSQ ((X : LP⟦X⟧) ^ m * F) k = qPow (m : ℤ) * toZLSQ F k := by
  ext d
  rw [coeff_qPow_mul]
  rcases le_or_gt 0 d with hd | hd
  · lift d to ℕ using hd
    rw [coeff_toZLSQ_nat, PowerSeries.coeff_X_pow_mul']
    by_cases hle : m ≤ d
    · rw [ite_eq_left hle]
      have hsub : (d : ℤ) - (m : ℤ) = ((d - m : ℕ) : ℤ) := by omega
      rw [hsub, coeff_toZLSQ_nat]
    · rw [ite_eq_right hle, coeff_LP_zero, Int.cast_zero, coeff_toZLSQ_neg _ _ (by omega)]
  · rw [coeff_toZLSQ_neg _ _ hd, coeff_toZLSQ_neg _ _ (by omega)]

/-- Linear negative-`z`-degree lower bound: every nonzero `(F.coeff a).coeff k` satisfies
`3 * (-k) ≤ a + C`. Uniformly holds with `C = 4` for the entire master series `H_p006`. -/
def ShiftBound (C : ℤ) (F : LP⟦X⟧) : Prop :=
  ∀ (a : ℕ) (k : ℤ), (F.coeff a).coeff k ≠ 0 → 3 * (-k) ≤ (a : ℤ) + C

lemma ShiftBound.mono {C₁ C₂ : ℤ} {F : LP⟦X⟧} (hC : C₁ ≤ C₂) (hF : ShiftBound C₁ F) :
    ShiftBound C₂ F := fun a k hk ↦ le_trans (hF a k hk) (by omega)

lemma ShiftBound.zero (C : ℤ) : ShiftBound C 0 := fun a k h ↦ by simp at h

lemma ShiftBound.one : ShiftBound 0 1 := fun a k h ↦ by
  rw [PowerSeries.coeff_one] at h
  split_ifs at h with ha
  · rw [coeff_LP_one] at h
    split_ifs at h with hk
    · omega
    · exact absurd rfl h
  · simp at h

lemma ShiftBound.of_cInt (c : ℤ) : ShiftBound 0 (cInt c) := fun a k h ↦ by
  unfold cInt at h
  rw [PowerSeries.coeff_C] at h
  split_ifs at h with ha
  · rw [coeff_LP_C] at h
    split_ifs at h with hk
    · omega
    · exact absurd rfl h
  · simp at h

lemma ShiftBound.map_C (f : ℤ⟦X⟧) : ShiftBound 0 (PowerSeries.map LaurentPolynomial.C f) := by
  intro a k h
  rw [PowerSeries.coeff_map, coeff_LP_C] at h
  split_ifs at h with hk
  · omega
  · exact absurd rfl h

lemma ShiftBound.add {C : ℤ} {F G : LP⟦X⟧} (hF : ShiftBound C F) (hG : ShiftBound C G) :
    ShiftBound C (F + G) := by
  intro a k h
  rw [map_add, coeff_LP_add] at h
  by_cases h1 : (F.coeff a).coeff k = 0
  · rw [h1, zero_add] at h; exact hG a k h
  · exact hF a k h1

lemma ShiftBound.neg {C : ℤ} {F : LP⟦X⟧} (hF : ShiftBound C F) : ShiftBound C (-F) := by
  intro a k h
  rw [map_neg, coeff_LP_neg, neg_ne_zero] at h
  exact hF a k h

lemma ShiftBound.sub {C : ℤ} {F G : LP⟦X⟧} (hF : ShiftBound C F) (hG : ShiftBound C G) :
    ShiftBound C (F - G) := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

lemma ShiftBound.mul {C₁ C₂ : ℤ} {F G : LP⟦X⟧} (hF : ShiftBound C₁ F) (hG : ShiftBound C₂ G) :
    ShiftBound (C₁ + C₂) (F * G) := by
  intro a k h
  rw [PowerSeries.coeff_mul] at h
  have hex : ∃ pq ∈ HasAntidiagonal.antidiagonal a, (F.coeff pq.1 * G.coeff pq.2).coeff k ≠ 0 := by
    by_contra hall; push Not at hall
    apply h
    rw [coeff_LP_sum]
    exact Finset.sum_eq_zero hall
  obtain ⟨⟨a₁, a₂⟩, ha12, hmul⟩ := hex
  rw [HasAntidiagonal.mem_antidiagonal] at ha12
  rw [coeff_LP_mul_eq_sum Subset.rfl] at hmul
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul
  have h1 := hF a₁ i (left_ne_zero_of_mul hi)
  have h2 := hG a₂ (k - i) (right_ne_zero_of_mul hi)
  omega

lemma ShiftBound.X_pow (m : ℕ) : ShiftBound 0 ((X : LP⟦X⟧) ^ m) := by
  intro a k h
  rw [PowerSeries.coeff_X_pow] at h
  split_ifs at h with ha
  · rw [coeff_LP_one] at h; split_ifs at h with hk <;> omega
  · simp at h

lemma ShiftBound.zT_mul_X_pow (e : ℤ) (m : ℕ) {C : ℤ} (hC : 3 * (-e) ≤ (m : ℤ) + C) :
    ShiftBound C (zT e * (X : LP⟦X⟧) ^ m) := by
  intro a k h
  rw [zT, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at h
  split_ifs at h with ha
  · rw [mul_one, coeff_LP_T] at h
    split_ifs at h with hk
    · omega
    · exact absurd rfl h
  · rw [mul_zero, coeff_LP_zero] at h; exact absurd rfl h

lemma ShiftBound.qPochhammer_zero {a q : LP⟦X⟧} (ha : ShiftBound 0 a) (hq : ShiftBound 0 q)
    (n : ℕ) : ShiftBound 0 (qPochhammer a q n) := by
  induction n with
  | zero => simpa [qPochhammer_zero] using ShiftBound.one
  | succ k ih =>
    rw [qPochhammer_succ]
    have hpow : ShiftBound 0 (q ^ k) := by
      clear ih
      induction k with
      | zero => simpa using ShiftBound.one
      | succ j ihj => rw [pow_succ]; simpa using ihj.mul hq
    have hfac : ShiftBound 0 (1 - a * q ^ k) := ShiftBound.one.sub (by simpa using ha.mul hpow)
    simpa using ih.mul hfac

lemma ShiftBound.qPochhammerInf_zero {a q : LP⟦X⟧} (hq0 : q.constantCoeff = 0)
    (ha : ShiftBound 0 a) (hq : ShiftBound 0 q) : ShiftBound 0 (qPochhammerInf a q) := by
  intro d k h
  have hqeq : (qPochhammer a q (d + 1)).coeff d = (qPochhammerInf a q).coeff d :=
    coeff_qPochhammer_eq_coeff_qPochhammerInf hq0 (Nat.lt_succ_self d)
  rw [← hqeq] at h
  exact ShiftBound.qPochhammer_zero ha hq (d + 1) d k h

lemma ShiftBound.of_psSum {C : ℤ} {f : ℕ → LP⟦X⟧} (hord : ∀ n d, d < n → (f n).coeff d = 0)
    (hf : ∀ n, ShiftBound C (f n)) : ShiftBound C (psSum f) := by
  intro a k h
  rw [coeff_psSum_eq_sum hord (N := a + 1) (by omega), map_sum, coeff_LP_sum] at h
  obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hf n a k hn

/-- `ShiftRel s r F G` encodes `q^s z^r F(q² z) = G(z)` via
`qPow (2 * k + s) * toZLSQ F k = toZLSQ G (k + r)` for all `k : ℤ`. -/
def ShiftRel (s r : ℤ) (F G : LP⟦X⟧) : Prop :=
  ∀ k : ℤ, qPow (2 * k + s) * toZLSQ F k = toZLSQ G (k + r)

lemma ShiftRel.add {s r : ℤ} {F₁ G₁ F₂ G₂ : LP⟦X⟧}
    (h1 : ShiftRel s r F₁ G₁) (h2 : ShiftRel s r F₂ G₂) :
    ShiftRel s r (F₁ + F₂) (G₁ + G₂) := fun k ↦ by
  rw [toZLSQ_add, mul_add, h1 k, h2 k, toZLSQ_add]

lemma ShiftRel.neg {s r : ℤ} {F G : LP⟦X⟧} (h : ShiftRel s r F G) :
    ShiftRel s r (-F) (-G) := fun k ↦ by
  rw [toZLSQ_neg, mul_neg, h k, toZLSQ_neg]

lemma ShiftRel.sub {s r : ℤ} {F₁ G₁ F₂ G₂ : LP⟦X⟧}
    (h1 : ShiftRel s r F₁ G₁) (h2 : ShiftRel s r F₂ G₂) :
    ShiftRel s r (F₁ - F₂) (G₁ - G₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h1.add h2.neg

lemma ShiftRel.congr_right {s r : ℤ} {F G₁ G₂ : LP⟦X⟧}
    (h : ShiftRel s r F G₁) (heq : G₁ = G₂) : ShiftRel s r F G₂ := heq ▸ h

lemma ShiftRel.congr_left {s r : ℤ} {F₁ F₂ G : LP⟦X⟧}
    (h : ShiftRel s r F₁ G) (heq : F₁ = F₂) : ShiftRel s r F₂ G := heq ▸ h

lemma ShiftRel.shift_zT_X_pow {s r e : ℤ} {m : ℕ} {F G : LP⟦X⟧}
    (h : ShiftRel s r F (zT e * (X : LP⟦X⟧) ^ m * G)) :
    ShiftRel (s - (m : ℤ)) (r - e) F G := fun k ↦ by
  have hk := h k
  rw [mul_assoc, toZLSQ_zT_mul, toZLSQ_X_pow_mul] at hk
  have hq : qPow (-(m : ℤ)) * (qPow (2 * k + s) * toZLSQ F k) =
      qPow (-(m : ℤ)) * (qPow (m : ℤ) * toZLSQ G (k + r - e)) := congrArg (qPow (-(m : ℤ)) * ·) hk
  rw [← mul_assoc, qPow_mul_qPow, ← mul_assoc, qPow_mul_qPow, neg_add_cancel, qPow_zero,
    one_mul] at hq
  rw [show 2 * k + (s - (m : ℤ)) = -(m : ℤ) + (2 * k + s) by ring,
    show k + (r - e) = k + r - e by ring]
  exact hq

lemma ShiftRel.shift_X_pow_right {s r : ℤ} {m : ℕ} {F G : LP⟦X⟧}
    (h : ShiftRel s r F G) : ShiftRel (s + (m : ℤ)) r F ((X : LP⟦X⟧) ^ m * G) := fun k ↦ by
  rw [toZLSQ_X_pow_mul, ← h k, ← mul_assoc, qPow_mul_qPow]
  congr 2; ring

private lemma shiftRel_coeff_iff {s r : ℤ} {F G : LP⟦X⟧} (h : ShiftRel s r F G)
    (k d : ℤ) :
    (toZLSQ F k).coeff (d - (2 * k + s)) = (toZLSQ G (k + r)).coeff d := by
  have hk := congrArg (HahnSeries.coeff · d) (h k)
  rwa [coeff_qPow_mul] at hk

lemma ShiftRel.mul {s₁ r₁ s₂ r₂ : ℤ} {F₁ G₁ F₂ G₂ : LP⟦X⟧}
    (h1 : ShiftRel s₁ r₁ F₁ G₁) (h2 : ShiftRel s₂ r₂ F₂ G₂) :
    ShiftRel (s₁ + s₂) (r₁ + r₂) (F₁ * F₂) (G₁ * G₂) := by
  intro k
  ext d
  rw [coeff_qPow_mul]
  set nZ : ℤ := d - (2 * k + (s₁ + s₂))
  by_cases hn0 : nZ < 0
  · rw [coeff_toZLSQ_neg _ _ hn0]
    by_cases hd0 : d < 0
    · rw [coeff_toZLSQ_neg _ _ hd0]
    · push Not at hd0
      lift d to ℕ using hd0
      rw [coeff_toZLSQ_nat, PowerSeries.coeff_mul]
      have hsum : (∑ pq ∈ HasAntidiagonal.antidiagonal d, G₁.coeff pq.1 * G₂.coeff pq.2).coeff
          (k + (r₁ + r₂)) =
          ∑ pq ∈ HasAntidiagonal.antidiagonal d,
            (G₁.coeff pq.1 * G₂.coeff pq.2).coeff (k + (r₁ + r₂)) := coeff_LP_sum _ _ _
      rw [hsum, Int.cast_sum]
      symm
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hpq
      rw [coeff_LP_mul_eq_sum Subset.rfl, Int.cast_sum]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [Int.cast_mul]
      have h1u : ((G₁.coeff pq.1).coeff u : ℚ) =
          (toZLSQ F₁ (u - r₁)).coeff ((pq.1 : ℤ) - (2 * (u - r₁) + s₁)) := by
        have hs := shiftRel_coeff_iff h1 (u - r₁) (pq.1 : ℤ)
        rw [show (u - r₁) + r₁ = u by ring] at hs
        rw [← coeff_toZLSQ_nat, ← hs]
      have h2u : ((G₂.coeff pq.2).coeff (k + (r₁ + r₂) - u) : ℚ) =
          (toZLSQ F₂ (k - (u - r₁))).coeff ((pq.2 : ℤ) - (2 * (k - (u - r₁)) + s₂)) := by
        have hs := shiftRel_coeff_iff h2 (k - (u - r₁)) (pq.2 : ℤ)
        rw [show (k - (u - r₁)) + r₂ = k + (r₁ + r₂) - u by ring] at hs
        rw [← coeff_toZLSQ_nat, ← hs]
      rw [h1u, h2u]
      by_cases hneg1 : (pq.1 : ℤ) - (2 * (u - r₁) + s₁) < 0
      · rw [coeff_toZLSQ_neg _ _ hneg1, zero_mul]
      · have hneg2 : (pq.2 : ℤ) - (2 * (k - (u - r₁)) + s₂) < 0 := by omega
        rw [coeff_toZLSQ_neg _ _ hneg2, mul_zero]
  · push Not at hn0
    by_cases hd0 : d < 0
    · rw [coeff_toZLSQ_neg _ _ hd0]
      lift nZ to ℕ using hn0 with n hn
      rw [coeff_toZLSQ_nat, PowerSeries.coeff_mul]
      have hsum : (∑ ab ∈ HasAntidiagonal.antidiagonal n, F₁.coeff ab.1 * F₂.coeff ab.2).coeff k =
          ∑ ab ∈ HasAntidiagonal.antidiagonal n, (F₁.coeff ab.1 * F₂.coeff ab.2).coeff k :=
        coeff_LP_sum _ _ _
      rw [hsum, Int.cast_sum]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hab
      rw [coeff_LP_mul_eq_sum Subset.rfl, Int.cast_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Int.cast_mul]
      have h1i : ((F₁.coeff ab.1).coeff i : ℚ) =
          (toZLSQ G₁ (i + r₁)).coeff ((ab.1 : ℤ) + (2 * i + s₁)) := by
        rw [← coeff_toZLSQ_nat, ← shiftRel_coeff_iff h1]; congr 1; ring
      have h2i : ((F₂.coeff ab.2).coeff (k - i) : ℚ) =
          (toZLSQ G₂ ((k - i) + r₂)).coeff ((ab.2 : ℤ) + (2 * (k - i) + s₂)) := by
        rw [← coeff_toZLSQ_nat, ← shiftRel_coeff_iff h2]; congr 1; ring
      rw [h1i, h2i]
      by_cases hneg1 : (ab.1 : ℤ) + (2 * i + s₁) < 0
      · rw [coeff_toZLSQ_neg _ _ hneg1, zero_mul]
      · have hneg2 : (ab.2 : ℤ) + (2 * (k - i) + s₂) < 0 := by omega
        rw [coeff_toZLSQ_neg _ _ hneg2, mul_zero]
    · push Not at hd0
      lift nZ to ℕ using hn0 with n hn
      lift d to ℕ using hd0 with m hm
      rw [coeff_toZLSQ_nat, coeff_toZLSQ_nat, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      have hsumL : (∑ ab ∈ HasAntidiagonal.antidiagonal n, F₁.coeff ab.1 * F₂.coeff ab.2).coeff k =
          ∑ ab ∈ HasAntidiagonal.antidiagonal n, (F₁.coeff ab.1 * F₂.coeff ab.2).coeff k :=
        coeff_LP_sum _ _ _
      have hsumR : (∑ pq ∈ HasAntidiagonal.antidiagonal m, G₁.coeff pq.1 * G₂.coeff pq.2).coeff
          (k + (r₁ + r₂)) =
          ∑ pq ∈ HasAntidiagonal.antidiagonal m,
            (G₁.coeff pq.1 * G₂.coeff pq.2).coeff (k + (r₁ + r₂)) := coeff_LP_sum _ _ _
      rw [hsumL, hsumR, Int.cast_sum, Int.cast_sum]
      let SL : Finset (Σ _ : ℕ, ℤ) :=
        (Finset.range (n + 1)).sigma fun a ↦ lpSupport (F₁.coeff a)
      let SR : Finset (Σ _ : ℕ, ℤ) :=
        (Finset.range (m + 1)).sigma fun p ↦ lpSupport (G₁.coeff p)
      have hL : (∑ ab ∈ HasAntidiagonal.antidiagonal n,
            (((F₁.coeff ab.1 * F₂.coeff ab.2).coeff k : ℤ) : ℚ)) =
          ∑ x ∈ SL, ((F₁.coeff x.1).coeff x.2 : ℚ) * ((F₂.coeff (n - x.1)).coeff (k - x.2) : ℚ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_bij (fun ab _ ↦ ab.1) ?_ ?_ ?_ ?_
        · intro ab hab; rw [HasAntidiagonal.mem_antidiagonal] at hab; exact Finset.mem_range.mpr (by omega)
        · intro ab₁ h1' ab₂ h2' heq
          rw [HasAntidiagonal.mem_antidiagonal] at h1' h2'
          exact Prod.ext heq (by omega)
        · intro a ha; rw [Finset.mem_range] at ha
          exact ⟨(a, n - a), HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩
        · intro ab hab
          rw [HasAntidiagonal.mem_antidiagonal] at hab
          dsimp only
          rw [coeff_LP_mul_eq_sum Subset.rfl, Int.cast_sum, show n - ab.1 = ab.2 by omega]
          simp only [Int.cast_mul]
      have hR : (∑ pq ∈ HasAntidiagonal.antidiagonal m,
            (((G₁.coeff pq.1 * G₂.coeff pq.2).coeff (k + (r₁ + r₂)) : ℤ) : ℚ)) =
          ∑ y ∈ SR, ((G₁.coeff y.1).coeff y.2 : ℚ) *
            ((G₂.coeff (m - y.1)).coeff (k + (r₁ + r₂) - y.2) : ℚ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_bij (fun pq _ ↦ pq.1) ?_ ?_ ?_ ?_
        · intro pq hpq; rw [HasAntidiagonal.mem_antidiagonal] at hpq; exact Finset.mem_range.mpr (by omega)
        · intro pq₁ h1' pq₂ h2' heq
          rw [HasAntidiagonal.mem_antidiagonal] at h1' h2'
          exact Prod.ext heq (by omega)
        · intro p hp; rw [Finset.mem_range] at hp
          exact ⟨(p, m - p), HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩
        · intro pq hpq
          rw [HasAntidiagonal.mem_antidiagonal] at hpq
          dsimp only
          rw [coeff_LP_mul_eq_sum Subset.rfl, Int.cast_sum, show m - pq.1 = pq.2 by omega]
          simp only [Int.cast_mul]
      rw [hL, hR]
      rw [← Finset.sum_filter_ne_zero (s := SL), ← Finset.sum_filter_ne_zero (s := SR)]
      refine Finset.sum_nbij'
        (fun x ↦ ⟨((x.1 : ℤ) + 2 * x.2 + s₁).toNat, x.2 + r₁⟩)
        (fun y ↦ ⟨((y.1 : ℤ) - 2 * (y.2 - r₁) - s₁).toNat, y.2 - r₁⟩) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, mem_lpSupport_iff,
          SL, SR] at hx ⊢
        have hx1 : ((F₁.coeff x.1).coeff x.2 : ℚ) ≠ 0 := left_ne_zero_of_mul hx.2
        have hx2 : ((F₂.coeff (n - x.1)).coeff (k - x.2) : ℚ) ≠ 0 := right_ne_zero_of_mul hx.2
        have h1eq : ((F₁.coeff x.1).coeff x.2 : ℚ) =
            (toZLSQ G₁ (x.2 + r₁)).coeff ((x.1 : ℤ) + 2 * x.2 + s₁) := by
          rw [← coeff_toZLSQ_nat, ← shiftRel_coeff_iff h1]; congr 1; ring
        have h2eq : ((F₂.coeff (n - x.1)).coeff (k - x.2) : ℚ) =
            (toZLSQ G₂ ((k - x.2) + r₂)).coeff (((n - x.1 : ℕ) : ℤ) + 2 * (k - x.2) + s₂) := by
          rw [← coeff_toZLSQ_nat, ← shiftRel_coeff_iff h2]; congr 1; ring
        have hp1 : 0 ≤ (x.1 : ℤ) + 2 * x.2 + s₁ := by
          by_contra hlt; push Not at hlt
          exact hx1 (h1eq.trans (coeff_toZLSQ_neg _ _ hlt))
        have hp2 : 0 ≤ ((n - x.1 : ℕ) : ℤ) + 2 * (k - x.2) + s₂ := by
          by_contra hlt; push Not at hlt
          exact hx2 (h2eq.trans (coeff_toZLSQ_neg _ _ hlt))
        set p1 := ((x.1 : ℤ) + 2 * x.2 + s₁).toNat
        have hp1c : (p1 : ℤ) = (x.1 : ℤ) + 2 * x.2 + s₁ := Int.toNat_of_nonneg hp1
        have hp1le : p1 ≤ m := by omega
        have hp2c : ((m - p1 : ℕ) : ℤ) = ((n - x.1 : ℕ) : ℤ) + 2 * (k - x.2) + s₂ := by omega
        rw [← hp1c, coeff_toZLSQ_nat] at h1eq
        rw [← hp2c, coeff_toZLSQ_nat, show (k - x.2) + r₂ = k + (r₁ + r₂) - (x.2 + r₁) by ring] at h2eq
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · intro h0; apply hx1; rw [h1eq]; exact_mod_cast h0
        · rw [← h1eq, ← h2eq]; exact hx.2
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, mem_lpSupport_iff,
          SL, SR] at hy ⊢
        have hy1 : ((G₁.coeff y.1).coeff y.2 : ℚ) ≠ 0 := left_ne_zero_of_mul hy.2
        have hy2 : ((G₂.coeff (m - y.1)).coeff (k + (r₁ + r₂) - y.2) : ℚ) ≠ 0 :=
          right_ne_zero_of_mul hy.2
        have h1eq : ((G₁.coeff y.1).coeff y.2 : ℚ) =
            (toZLSQ F₁ (y.2 - r₁)).coeff ((y.1 : ℤ) - 2 * (y.2 - r₁) - s₁) := by
          have hs := shiftRel_coeff_iff h1 (y.2 - r₁) (y.1 : ℤ)
          rw [show (y.2 - r₁) + r₁ = y.2 by ring] at hs
          rw [← coeff_toZLSQ_nat, ← hs]; congr 1; ring
        have h2eq : ((G₂.coeff (m - y.1)).coeff (k + (r₁ + r₂) - y.2) : ℚ) =
            (toZLSQ F₂ (k - (y.2 - r₁))).coeff (((m - y.1 : ℕ) : ℤ) - 2 * (k - (y.2 - r₁)) - s₂) := by
          rw [← coeff_toZLSQ_nat, show k + (r₁ + r₂) - y.2 = (k - (y.2 - r₁)) + r₂ by ring,
            ← shiftRel_coeff_iff h2]
          congr 1; ring
        have ha1 : 0 ≤ (y.1 : ℤ) - 2 * (y.2 - r₁) - s₁ := by
          by_contra hlt; push Not at hlt
          exact hy1 (h1eq.trans (coeff_toZLSQ_neg _ _ hlt))
        have ha2 : 0 ≤ ((m - y.1 : ℕ) : ℤ) - 2 * (k - (y.2 - r₁)) - s₂ := by
          by_contra hlt; push Not at hlt
          exact hy2 (h2eq.trans (coeff_toZLSQ_neg _ _ hlt))
        set a1 := ((y.1 : ℤ) - 2 * (y.2 - r₁) - s₁).toNat
        have ha1c : (a1 : ℤ) = (y.1 : ℤ) - 2 * (y.2 - r₁) - s₁ := Int.toNat_of_nonneg ha1
        have ha1le : a1 ≤ n := by omega
        have ha2c : ((n - a1 : ℕ) : ℤ) = ((m - y.1 : ℕ) : ℤ) - 2 * (k - (y.2 - r₁)) - s₂ := by omega
        rw [← ha1c, coeff_toZLSQ_nat] at h1eq
        rw [← ha2c, coeff_toZLSQ_nat] at h2eq
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · intro h0; apply hy1; rw [h1eq]; exact_mod_cast h0
        · rw [← h1eq, ← h2eq]; exact hy.2
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, SL] at hx
        have hx1 : ((F₁.coeff x.1).coeff x.2 : ℚ) ≠ 0 := left_ne_zero_of_mul hx.2
        have h1eq : ((F₁.coeff x.1).coeff x.2 : ℚ) =
            (toZLSQ G₁ (x.2 + r₁)).coeff ((x.1 : ℤ) + 2 * x.2 + s₁) := by
          rw [← coeff_toZLSQ_nat, ← shiftRel_coeff_iff h1]; congr 1; ring
        have hp1 : 0 ≤ (x.1 : ℤ) + 2 * x.2 + s₁ := by
          by_contra hlt; push Not at hlt
          exact hx1 (h1eq.trans (coeff_toZLSQ_neg _ _ hlt))
        have hfst : (((((x.1 : ℤ) + 2 * x.2 + s₁).toNat : ℤ) - 2 * (x.2 + r₁ - r₁) - s₁).toNat) = x.1 := by
          rw [Int.toNat_of_nonneg hp1]; omega
        cases x with | mk x1 x2 =>
          dsimp only at hfst ⊢
          congr 1
          omega
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, SR] at hy
        have hy1 : ((G₁.coeff y.1).coeff y.2 : ℚ) ≠ 0 := left_ne_zero_of_mul hy.2
        have h1eq : ((G₁.coeff y.1).coeff y.2 : ℚ) =
            (toZLSQ F₁ (y.2 - r₁)).coeff ((y.1 : ℤ) - 2 * (y.2 - r₁) - s₁) := by
          have hs := shiftRel_coeff_iff h1 (y.2 - r₁) (y.1 : ℤ)
          rw [show (y.2 - r₁) + r₁ = y.2 by ring] at hs
          rw [← coeff_toZLSQ_nat, ← hs]; congr 1; ring
        have ha1 : 0 ≤ (y.1 : ℤ) - 2 * (y.2 - r₁) - s₁ := by
          by_contra hlt; push Not at hlt
          exact hy1 (h1eq.trans (coeff_toZLSQ_neg _ _ hlt))
        have hfst : (((((y.1 : ℤ) - 2 * (y.2 - r₁) - s₁).toNat : ℤ) + 2 * (y.2 - r₁) + s₁).toNat) = y.1 := by
          rw [Int.toNat_of_nonneg ha1]; omega
        cases y with | mk y1 y2 =>
          dsimp only at hfst ⊢
          congr 1
          omega
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, SL] at hx
        have hx1 : ((F₁.coeff x.1).coeff x.2 : ℚ) ≠ 0 := left_ne_zero_of_mul hx.2
        have hx2 : ((F₂.coeff (n - x.1)).coeff (k - x.2) : ℚ) ≠ 0 := right_ne_zero_of_mul hx.2
        have h1eq : ((F₁.coeff x.1).coeff x.2 : ℚ) =
            (toZLSQ G₁ (x.2 + r₁)).coeff ((x.1 : ℤ) + 2 * x.2 + s₁) := by
          rw [← coeff_toZLSQ_nat, ← shiftRel_coeff_iff h1]; congr 1; ring
        have h2eq : ((F₂.coeff (n - x.1)).coeff (k - x.2) : ℚ) =
            (toZLSQ G₂ ((k - x.2) + r₂)).coeff (((n - x.1 : ℕ) : ℤ) + 2 * (k - x.2) + s₂) := by
          rw [← coeff_toZLSQ_nat, ← shiftRel_coeff_iff h2]; congr 1; ring
        have hp1 : 0 ≤ (x.1 : ℤ) + 2 * x.2 + s₁ := by
          by_contra hlt; push Not at hlt
          exact hx1 (h1eq.trans (coeff_toZLSQ_neg _ _ hlt))
        have hp2 : 0 ≤ ((n - x.1 : ℕ) : ℤ) + 2 * (k - x.2) + s₂ := by
          by_contra hlt; push Not at hlt
          exact hx2 (h2eq.trans (coeff_toZLSQ_neg _ _ hlt))
        set p1 := ((x.1 : ℤ) + 2 * x.2 + s₁).toNat
        have hp1c : (p1 : ℤ) = (x.1 : ℤ) + 2 * x.2 + s₁ := Int.toNat_of_nonneg hp1
        have hp2c : ((m - p1 : ℕ) : ℤ) = ((n - x.1 : ℕ) : ℤ) + 2 * (k - x.2) + s₂ := by omega
        rw [← hp1c, coeff_toZLSQ_nat] at h1eq
        rw [← hp2c, coeff_toZLSQ_nat, show (k - x.2) + r₂ = k + (r₁ + r₂) - (x.2 + r₁) by ring] at h2eq
        dsimp only
        rw [h1eq, h2eq]

/-! ### Section 2: Atomic `ShiftRel` Rules & `qPochhammer` / `qPochhammerInf` / `psSum` -/

lemma ShiftRel.one : ShiftRel 0 0 1 1 := fun k ↦ by
  ext d
  rw [coeff_qPow_mul, add_zero, add_zero]
  by_cases hk : k = 0
  · subst hk; simp
  · have hzero : toZLSQ 1 k = 0 := by
      ext e
      rcases le_or_gt 0 e with he | he
      · lift e to ℕ using he
        rw [coeff_toZLSQ_nat, PowerSeries.coeff_one]
        split_ifs
        · rw [coeff_LP_one, ite_eq_right hk]; simp
        · simp
      · rw [coeff_toZLSQ_neg _ _ he]; simp
    simp [hzero]

lemma ShiftRel.of_cInt (c : ℤ) : ShiftRel 0 0 (cInt c) (cInt c) := fun k ↦ by
  ext d
  rw [coeff_qPow_mul, add_zero, add_zero]
  by_cases hk : k = 0
  · subst hk; simp
  · have hzero : toZLSQ (cInt c) k = 0 := by
      ext e
      rcases le_or_gt 0 e with he | he
      · lift e to ℕ using he
        rw [coeff_toZLSQ_nat, cInt, PowerSeries.coeff_C]
        split_ifs
        · rw [coeff_LP_C, ite_eq_right hk]; simp
        · simp
      · rw [coeff_toZLSQ_neg _ _ he]; simp
    simp [hzero]

lemma ShiftRel.map_C (f : ℤ⟦X⟧) :
    ShiftRel 0 0 (PowerSeries.map LaurentPolynomial.C f) (PowerSeries.map LaurentPolynomial.C f) := by
  intro k
  ext d
  rw [coeff_qPow_mul, add_zero, add_zero]
  by_cases hk : k = 0
  · subst hk; simp
  · have hzero : toZLSQ (PowerSeries.map LaurentPolynomial.C f) k = 0 := by
      ext e
      rcases le_or_gt 0 e with he | he
      · lift e to ℕ using he
        rw [coeff_toZLSQ_nat, PowerSeries.coeff_map, coeff_LP_C, ite_eq_right hk]; simp
      · rw [coeff_toZLSQ_neg _ _ he]; simp
    simp [hzero]

lemma ShiftRel.X_pow (m : ℕ) : ShiftRel 0 0 ((X : LP⟦X⟧) ^ m) ((X : LP⟦X⟧) ^ m) := by
  have h := ShiftRel.map_C ((X : ℤ⟦X⟧) ^ m)
  simpa only [map_pow, PowerSeries.map_X] using h

lemma ShiftRel.of_zT (e : ℤ) : ShiftRel (-2 * e) 0 (zT e) (zT e) := fun k ↦ by
  ext d
  rw [coeff_qPow_mul, add_zero]
  by_cases hk : k = e
  · subst hk; congr 1; ring
  · have hzero : toZLSQ (zT e) k = 0 := by
      ext x
      rcases le_or_gt 0 x with hx | hx
      · lift x to ℕ using hx
        rw [coeff_toZLSQ_nat, zT, PowerSeries.coeff_C]
        split_ifs
        · rw [coeff_LP_T, ite_eq_right (Ne.symm hk)]; simp
        · simp
      · rw [coeff_toZLSQ_neg _ _ hx]; simp
    simp [hzero]

lemma ShiftRel.zT_pos_X_pow (c : ℤ) (m : ℕ) :
    ShiftRel 0 0 (cInt c * zT 1 * (X : LP⟦X⟧) ^ m) (cInt c * zT 1 * (X : LP⟦X⟧) ^ (m + 2)) := by
  have h1 := ((ShiftRel.of_cInt c).mul (ShiftRel.of_zT 1)).mul (ShiftRel.X_pow m)
  have h2 := h1.shift_X_pow_right (m := 2)
  have h3 : ShiftRel (0 + -2 * 1 + 0 + (2 : ℕ)) (0 + 0 + 0)
      (cInt c * zT 1 * (X : LP⟦X⟧) ^ m) (cInt c * zT 1 * (X : LP⟦X⟧) ^ (m + 2)) :=
    h2.congr_right (by rw [pow_add]; ring)
  simpa using h3

lemma ShiftRel.zT_neg_X_pow (c : ℤ) (m : ℕ) :
    ShiftRel 0 0 (cInt c * zT (-1) * (X : LP⟦X⟧) ^ (m + 2)) (cInt c * zT (-1) * (X : LP⟦X⟧) ^ m) := by
  have h1 := ((ShiftRel.of_cInt c).mul (ShiftRel.of_zT (-1))).mul (ShiftRel.X_pow (m + 2))
  have h2 : ShiftRel 2 0 (cInt c * zT (-1) * (X : LP⟦X⟧) ^ (m + 2))
      (zT 0 * (X : LP⟦X⟧) ^ 2 * (cInt c * zT (-1) * (X : LP⟦X⟧) ^ m)) := by
    rw [zT_zero, one_mul]
    exact (h1.congr_left (by ring)).congr_right (by rw [pow_add]; ring)
  simpa using h2.shift_zT_X_pow

lemma ShiftRel.one_sub_zT_pos (c : ℤ) (m : ℕ) :
    ShiftRel 0 0 (1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ m)
      (1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ (m + 2)) :=
  ShiftRel.one.sub (ShiftRel.zT_pos_X_pow c m)

lemma ShiftRel.one_sub_zT_neg (c : ℤ) (m : ℕ) :
    ShiftRel 0 0 (1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ (m + 2))
      (1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ m) :=
  ShiftRel.one.sub (ShiftRel.zT_neg_X_pow c m)

lemma ShiftRel.one_add_zInv_X :
    ShiftRel 1 1 (1 + zT (-1) * (X : LP⟦X⟧)) (1 + zT 1 * (X : LP⟦X⟧)) := by
  intro k
  rw [toZLSQ_add, toZLSQ_add, toZLSQ_one, toZLSQ_one, toZLSQ_zT_mul, toZLSQ_zT_mul,
    show (X : LP⟦X⟧) = (X : LP⟦X⟧) ^ 1 * 1 by ring, toZLSQ_X_pow_mul, toZLSQ_X_pow_mul,
    toZLSQ_one, toZLSQ_one]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases hm1 : k = -1
    · subst hm1; simp [qPow_mul_qPow]
    · have h1 : k + 1 ≠ 0 := by omega
      simp [h0, h1]

lemma ShiftRel.one_add_zInv_X2 :
    ShiftRel 0 1 (1 + zT (-1) * (X : LP⟦X⟧) ^ 2) (1 + zT 1) := by
  intro k
  rw [toZLSQ_add, toZLSQ_add, toZLSQ_one, toZLSQ_one, toZLSQ_zT_mul,
    show (zT 1 : LP⟦X⟧) = zT 1 * 1 by ring, toZLSQ_zT_mul,
    show (X : LP⟦X⟧) ^ 2 = (X : LP⟦X⟧) ^ 2 * 1 by ring, toZLSQ_X_pow_mul,
    toZLSQ_one, toZLSQ_one]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases hm1 : k = -1
    · subst hm1; simp [qPow_mul_qPow]
    · have h1 : k + 1 ≠ 0 := by omega
      simp [h0, h1]

lemma ShiftRel.one_sub_zInv_X :
    ShiftRel 1 1 (1 - zT (-1) * (X : LP⟦X⟧)) (-(1 - zT 1 * (X : LP⟦X⟧))) := by
  intro k
  rw [toZLSQ_neg, toZLSQ_sub, toZLSQ_sub, toZLSQ_one, toZLSQ_one, toZLSQ_zT_mul, toZLSQ_zT_mul,
    show (X : LP⟦X⟧) = (X : LP⟦X⟧) ^ 1 * 1 by ring, toZLSQ_X_pow_mul, toZLSQ_X_pow_mul,
    toZLSQ_one, toZLSQ_one]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases hm1 : k = -1
    · subst hm1; simp [qPow_mul_qPow]
    · have h1 : k + 1 ≠ 0 := by omega
      simp [h0, h1]

lemma ShiftRel.qPochhammer_zT_pos (c : ℤ) (a b n : ℕ) :
    ShiftRel 0 0 (qPochhammer (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b) n)
      (qPochhammer (cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + 2)) (X ^ b) n) := by
  induction n with
  | zero => simpa [qPochhammer_zero] using ShiftRel.one
  | succ k ih =>
    rw [qPochhammer_succ, qPochhammer_succ]
    have hfac : ShiftRel 0 0 (1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ a * ((X : LP⟦X⟧) ^ b) ^ k)
        (1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + 2) * ((X : LP⟦X⟧) ^ b) ^ k) := by
      have h := ShiftRel.one_sub_zT_pos c (a + b * k)
      refine (h.congr_left ?_).congr_right ?_
      · rw [← pow_mul, mul_assoc (cInt c * zT 1), ← pow_add]
      · rw [← pow_mul, mul_assoc (cInt c * zT 1), ← pow_add, show a + b * k + 2 = a + 2 + b * k by omega]
    simpa using ih.mul hfac

lemma ShiftRel.qPochhammer_zT_neg (c : ℤ) (a b n : ℕ) :
    ShiftRel 0 0 (qPochhammer (cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + 2)) (X ^ b) n)
      (qPochhammer (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b) n) := by
  induction n with
  | zero => simpa [qPochhammer_zero] using ShiftRel.one
  | succ k ih =>
    rw [qPochhammer_succ, qPochhammer_succ]
    have hfac : ShiftRel 0 0 (1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + 2) * ((X : LP⟦X⟧) ^ b) ^ k)
        (1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ a * ((X : LP⟦X⟧) ^ b) ^ k) := by
      have h := ShiftRel.one_sub_zT_neg c (a + b * k)
      refine (h.congr_left ?_).congr_right ?_
      · rw [← pow_mul, mul_assoc (cInt c * zT (-1)), ← pow_add, show a + b * k + 2 = a + 2 + b * k by omega]
      · rw [← pow_mul, mul_assoc (cInt c * zT (-1)), ← pow_add]
    simpa using ih.mul hfac

lemma ShiftRel.qPochhammerInf_zT_pos (c : ℤ) (a b : ℕ) (hb : 0 < b) :
    ShiftRel 0 0 (qPochhammerInf (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b))
      (qPochhammerInf (cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + 2)) (X ^ b)) := by
  have hXb : ((X : LP⟦X⟧) ^ b).constantCoeff = 0 := by simp [map_pow, zero_pow hb.ne']
  intro k
  ext d
  rw [coeff_qPow_mul, add_zero, add_zero]
  set N := d.natAbs + 2 * k.natAbs + 2
  have hfin := congrArg (HahnSeries.coeff · d) (ShiftRel.qPochhammer_zT_pos c a b N k)
  rw [coeff_qPow_mul, add_zero, add_zero] at hfin
  have hL : (toZLSQ (qPochhammerInf (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b)) k).coeff (d - 2 * k) =
      (toZLSQ (qPochhammer (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b) N) k).coeff (d - 2 * k) := by
    rcases le_or_gt 0 (d - 2 * k) with h0 | h0
    · lift (d - 2 * k) to ℕ using h0 with t ht
      rw [coeff_toZLSQ_nat, coeff_toZLSQ_nat,
        coeff_qPochhammer_eq_coeff_qPochhammerInf hXb (by omega)]
    · rw [coeff_toZLSQ_neg _ _ h0, coeff_toZLSQ_neg _ _ h0]
  have hR : (toZLSQ (qPochhammerInf (cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + 2)) (X ^ b)) k).coeff d =
      (toZLSQ (qPochhammer (cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + 2)) (X ^ b) N) k).coeff d := by
    rcases le_or_gt 0 d with h0 | h0
    · lift d to ℕ using h0 with t ht
      rw [coeff_toZLSQ_nat, coeff_toZLSQ_nat,
        coeff_qPochhammer_eq_coeff_qPochhammerInf hXb (by omega)]
    · rw [coeff_toZLSQ_neg _ _ h0, coeff_toZLSQ_neg _ _ h0]
  rw [hL, hR, hfin]

lemma ShiftRel.qPochhammerInf_zT_neg (c : ℤ) (a b : ℕ) (hb : 0 < b) :
    ShiftRel 0 0 (qPochhammerInf (cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + 2)) (X ^ b))
      (qPochhammerInf (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b)) := by
  have hXb : ((X : LP⟦X⟧) ^ b).constantCoeff = 0 := by simp [map_pow, zero_pow hb.ne']
  intro k
  ext d
  rw [coeff_qPow_mul, add_zero, add_zero]
  set N := d.natAbs + 2 * k.natAbs + 2
  have hfin := congrArg (HahnSeries.coeff · d) (ShiftRel.qPochhammer_zT_neg c a b N k)
  rw [coeff_qPow_mul, add_zero, add_zero] at hfin
  have hL : (toZLSQ (qPochhammerInf (cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + 2)) (X ^ b)) k).coeff (d - 2 * k) =
      (toZLSQ (qPochhammer (cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + 2)) (X ^ b) N) k).coeff (d - 2 * k) := by
    rcases le_or_gt 0 (d - 2 * k) with h0 | h0
    · lift (d - 2 * k) to ℕ using h0 with t ht
      rw [coeff_toZLSQ_nat, coeff_toZLSQ_nat,
        coeff_qPochhammer_eq_coeff_qPochhammerInf hXb (by omega)]
    · rw [coeff_toZLSQ_neg _ _ h0, coeff_toZLSQ_neg _ _ h0]
  have hR : (toZLSQ (qPochhammerInf (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b)) k).coeff d =
      (toZLSQ (qPochhammer (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b) N) k).coeff d := by
    rcases le_or_gt 0 d with h0 | h0
    · lift d to ℕ using h0 with t ht
      rw [coeff_toZLSQ_nat, coeff_toZLSQ_nat,
        coeff_qPochhammer_eq_coeff_qPochhammerInf hXb (by omega)]
    · rw [coeff_toZLSQ_neg _ _ h0, coeff_toZLSQ_neg _ _ h0]
  rw [hL, hR, hfin]

lemma ShiftRel.of_psSum {s r : ℤ} {f g : ℕ → LP⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0)
    (hg : ∀ n d, d < n → (g n).coeff d = 0)
    (hrel : ∀ n, ShiftRel s r (f n) (g n)) :
    ShiftRel s r (psSum f) (psSum g) := by
  intro k
  ext d
  rw [coeff_qPow_mul]
  set N := d.natAbs + 2 * k.natAbs + s.natAbs + 2
  have hfin : ShiftRel s r (∑ n ∈ Finset.range N, f n) (∑ n ∈ Finset.range N, g n) := by
    induction N with
    | zero =>
      intro j; simp [toZLSQ_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact ih.add (hrel m)
  have hfin_d := congrArg (HahnSeries.coeff · d) (hfin k)
  rw [coeff_qPow_mul] at hfin_d
  have hL : (toZLSQ (psSum f) k).coeff (d - (2 * k + s)) =
      (toZLSQ (∑ n ∈ Finset.range N, f n) k).coeff (d - (2 * k + s)) := by
    rcases le_or_gt 0 (d - (2 * k + s)) with h0 | h0
    · lift (d - (2 * k + s)) to ℕ using h0 with t ht
      rw [coeff_toZLSQ_nat, coeff_toZLSQ_nat, coeff_psSum_eq_sum hf (N := N) (by omega)]
    · rw [coeff_toZLSQ_neg _ _ h0, coeff_toZLSQ_neg _ _ h0]
  have hR : (toZLSQ (psSum g) (k + r)).coeff d =
      (toZLSQ (∑ n ∈ Finset.range N, g n) (k + r)).coeff d := by
    rcases le_or_gt 0 d with h0 | h0
    · lift d to ℕ using h0 with t ht
      rw [coeff_toZLSQ_nat, coeff_toZLSQ_nat, coeff_psSum_eq_sum hg (N := N) (by omega)]
    · rw [coeff_toZLSQ_neg _ _ h0, coeff_toZLSQ_neg _ _ h0]
  rw [hL, hR, hfin_d]

/-! ### Section 3: The Master Series `H_p006` and Its Degree-2 Shift Recurrence -/

/-- Nonnegative half terms `T_n(z)` (`n ≥ 0`):
`q^n (-z; q)_{2n} (-q/z; q)_∞ (q^{2n+1} z; q²)_∞`. -/
noncomputable def T_pos (n : ℕ) : LP⟦X⟧ :=
  (X : LP⟦X⟧) ^ n *
    qPochhammer (-zT 1) X (2 * n) *
    qPochhammerInf (-zT (-1) * X) X *
    qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ (2 * n + 1)) (X ^ 2)

/-- Negative half terms `T_{-(m+1)}(z)` (`m ≥ 0`):
`(-1)^{m+1} z^{-(m+1)} q^{(m+1)²} (q/z; q²)_{m+1} (-q^{2m+3}/z; q)_∞ (q z; q²)_∞`. -/
noncomputable def T_neg (m : ℕ) : LP⟦X⟧ :=
  cInt ((-1 : ℤ) ^ (m + 1)) * zT (-(m + 1 : ℤ)) * (X : LP⟦X⟧) ^ ((m + 1) ^ 2) *
    qPochhammer (zT (-1) * X) (X ^ 2) (m + 1) *
    qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) X *
    qPochhammerInf (zT 1 * X) (X ^ 2)

/-- Bilateral pole-free series `B(z) = ∑_{n ∈ ℤ} T_n(z)`. -/
noncomputable def B_p006 : LP⟦X⟧ := psSum T_pos + psSum T_neg

/-- Master degree-2 theta function `H(z) = (q²; q²)²_∞ B(z)` in `LP⟦X⟧`. -/
noncomputable def H_p006 : LP⟦X⟧ :=
  PowerSeries.map LaurentPolynomial.C (eulerProdPow ℤ 2 ^ 2) * B_p006

/-- Exact `z^k`-coefficient of `H(z)` in `LSQ`. -/
noncomputable def cH_p006 (k : ℤ) : LSQ := toZLSQ H_p006 k

/-- The second series on the LHS of `LN_p006_mt6_01`:
`S_p006(q) = ∑_{m ≥ 0} q^{m+1} (-q; q)_{2m+1} / (q; q²)_{m+1}`. -/
noncomputable def S_p006 (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun m ↦ (X : R⟦X⟧) ^ (m + 1) * qPochhammer (-X : R⟦X⟧) X (2 * m + 1) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) 1

lemma T_pos_ord (n d : ℕ) (hd : d < n) : (T_pos n).coeff d = 0 := by
  unfold T_pos
  rw [mul_assoc, mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hd)]

lemma T_neg_ord (m d : ℕ) (hd : d < m) : (T_neg m).coeff d = 0 := by
  unfold T_neg
  have hrew : cInt ((-1 : ℤ) ^ (m + 1)) * zT (-(m + 1 : ℤ)) * (X : LP⟦X⟧) ^ ((m + 1) ^ 2) *
      qPochhammer (zT (-1) * X) (X ^ 2) (m + 1) *
      qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) X *
      qPochhammerInf (zT 1 * X) (X ^ 2) =
      (X : LP⟦X⟧) ^ ((m + 1) ^ 2) *
        (cInt ((-1 : ℤ) ^ (m + 1)) * zT (-(m + 1 : ℤ)) *
          qPochhammer (zT (-1) * X) (X ^ 2) (m + 1) *
          qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) X *
          qPochhammerInf (zT 1 * X) (X ^ 2)) := by ring
  rw [hrew, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (by nlinarith))]

lemma qPochhammerInf_split_one {a q : LP⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q = (1 - a) * qPochhammerInf (a * q) q := by
  ext d
  have h1 : ∀ j ≤ d, (qPochhammerInf a q).coeff j = (qPochhammer a q (d + 2)).coeff j :=
    fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm
  have h2 : ∀ j ≤ d, (qPochhammerInf (a * q) q).coeff j = (qPochhammer (a * q) q (d + 1)).coeff j :=
    fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm
  rw [h1 d le_rfl, qPochhammer_succ', coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) h2]

lemma ShiftBound_T_pos (n : ℕ) : ShiftBound 4 (T_pos n) := by
  have hX : (X : LP⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : LP⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hsplit : qPochhammerInf (-zT (-1) * (X : LP⟦X⟧)) X =
      (1 + zT (-1) * X) * (1 + zT (-1) * X ^ 2) *
        qPochhammerInf (-zT (-1) * X ^ 3) X := by
    rw [qPochhammerInf_split_one hX, qPochhammerInf_split_one hX]
    have h1 : 1 - -zT (-1) * (X : LP⟦X⟧) = 1 + zT (-1) * X := by ring
    have h2 : -zT (-1) * (X : LP⟦X⟧) * X = -zT (-1) * X ^ 2 := by ring
    have h3 : 1 - -zT (-1) * (X : LP⟦X⟧) ^ 2 = 1 + zT (-1) * X ^ 2 := by ring
    have h4 : -zT (-1) * (X : LP⟦X⟧) ^ 2 * X = -zT (-1) * X ^ 3 := by ring
    rw [h1, h2, h3, h4]; ring
  have h1 : ShiftBound 0 ((X : LP⟦X⟧) ^ n) := ShiftBound.X_pow n
  have h2 : ShiftBound 0 (qPochhammer (-zT 1) X (2 * n)) := by
    have ha : ShiftBound 0 (-zT 1) := by
      simpa using (ShiftBound.zT_mul_X_pow 1 0 (C := 0) (by omega)).neg
    exact ShiftBound.qPochhammer_zero ha (by simpa using ShiftBound.X_pow 1) (2 * n)
  have h3a : ShiftBound 2 (1 + zT (-1) * (X : LP⟦X⟧)) :=
    (ShiftBound.one.mono (by omega)).add (by simpa using ShiftBound.zT_mul_X_pow (-1) 1 (C := 2) (by omega))
  have h3b : ShiftBound 1 (1 + zT (-1) * (X : LP⟦X⟧) ^ 2) :=
    (ShiftBound.one.mono (by omega)).add (ShiftBound.zT_mul_X_pow (-1) 2 (C := 1) (by omega))
  have h3c : ShiftBound 0 (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ 3) X) := by
    have ha : ShiftBound 0 (-zT (-1) * (X : LP⟦X⟧) ^ 3) := by
      simpa [neg_mul] using (ShiftBound.zT_mul_X_pow (-1) 3 (C := 0) (by omega)).neg
    exact ShiftBound.qPochhammerInf_zero hX ha (by simpa using ShiftBound.X_pow 1)
  have h4 : ShiftBound 0 (qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ (2 * n + 1)) (X ^ 2)) :=
    ShiftBound.qPochhammerInf_zero hX2 (ShiftBound.zT_mul_X_pow 1 (2 * n + 1) (C := 0) (by omega))
      (ShiftBound.X_pow 2)
  unfold T_pos
  rw [hsplit]
  have htot := ((((h1.mul h2).mul (h3a.mul h3b)).mul h3c).mul h4)
  have htot4 : ShiftBound 4 (((X : LP⟦X⟧) ^ n * qPochhammer (-zT 1) X (2 * n)) *
      ((1 + zT (-1) * X) * (1 + zT (-1) * X ^ 2)) *
      qPochhammerInf (-zT (-1) * X ^ 3) X *
      qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ (2 * n + 1)) (X ^ 2)) := htot.mono (by norm_num)
  simpa only [mul_assoc] using htot4

lemma ShiftBound_T_neg (m : ℕ) : ShiftBound 4 (T_neg m) := by
  have hX : (X : LP⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : LP⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hsplit : qPochhammer (zT (-1) * (X : LP⟦X⟧)) (X ^ 2) (m + 1) =
      (1 - zT (-1) * X) * qPochhammer (zT (-1) * X ^ 3) (X ^ 2) m := by
    rw [qPochhammer_succ', show zT (-1) * (X : LP⟦X⟧) * X ^ 2 = zT (-1) * X ^ 3 by ring]
  have h0 : ShiftBound 0 (cInt ((-1 : ℤ) ^ (m + 1))) := ShiftBound.of_cInt _
  have h1 : ShiftBound 2 (zT (-(m + 1 : ℤ)) * (X : LP⟦X⟧) ^ ((m + 1) ^ 2)) :=
    ShiftBound.zT_mul_X_pow (-(m + 1 : ℤ)) ((m + 1) ^ 2) (C := 2) (by
      have hm : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
      have hsq : (((m + 1) ^ 2 : ℕ) : ℤ) = ((m : ℤ) + 1) ^ 2 := by push_cast; ring
      rw [hsq]; nlinarith [sq_nonneg ((m : ℤ) - 1)])
  have h2a : ShiftBound 2 (1 - zT (-1) * (X : LP⟦X⟧)) :=
    (ShiftBound.one.mono (by omega)).sub
      (by simpa using ShiftBound.zT_mul_X_pow (-1) 1 (C := 2) (by omega))
  have h2b : ShiftBound 0 (qPochhammer (zT (-1) * (X : LP⟦X⟧) ^ 3) (X ^ 2) m) :=
    ShiftBound.qPochhammer_zero (ShiftBound.zT_mul_X_pow (-1) 3 (C := 0) (by omega))
      (ShiftBound.X_pow 2) m
  have h3 : ShiftBound 0 (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) X) := by
    have ha : ShiftBound 0 (-zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) := by
      simpa [neg_mul] using (ShiftBound.zT_mul_X_pow (-1) (2 * m + 3) (C := 0) (by omega)).neg
    exact ShiftBound.qPochhammerInf_zero hX ha (by simpa using ShiftBound.X_pow 1)
  have h4 : ShiftBound 0 (qPochhammerInf (zT 1 * (X : LP⟦X⟧)) (X ^ 2)) :=
    ShiftBound.qPochhammerInf_zero hX2 (by simpa using ShiftBound.zT_mul_X_pow 1 1 (C := 0) (by omega))
      (ShiftBound.X_pow 2)
  unfold T_neg
  rw [hsplit]
  have htot := (((((h0.mul h1).mul h2a).mul h2b).mul h3).mul h4)
  have htot4 : ShiftBound 4 (cInt ((-1 : ℤ) ^ (m + 1)) * (zT (-(m + 1 : ℤ)) * (X : LP⟦X⟧) ^ ((m + 1) ^ 2)) *
      (1 - zT (-1) * X) * qPochhammer (zT (-1) * X ^ 3) (X ^ 2) m *
      qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) X *
      qPochhammerInf (zT 1 * X) (X ^ 2)) := htot.mono (by norm_num)
  simpa only [mul_assoc] using htot4

lemma ShiftBound_H_p006 : ShiftBound 4 H_p006 := by
  have hB : ShiftBound 4 B_p006 :=
    (ShiftBound.of_psSum T_pos_ord ShiftBound_T_pos).add (ShiftBound.of_psSum T_neg_ord ShiftBound_T_neg)
  unfold H_p006
  simpa only [zero_add] using (ShiftBound.map_C (eulerProdPow ℤ 2 ^ 2)).mul hB

lemma ShiftRel_T_pos (n : ℕ) : ShiftRel 2 2 (T_pos n) (T_pos (n + 1)) := by
  have hX : (X : LP⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hsplit : qPochhammerInf (-zT (-1) * (X : LP⟦X⟧)) X =
      (1 + zT (-1) * X) * (1 + zT (-1) * X ^ 2) *
        qPochhammerInf (-zT (-1) * X ^ 3) X := by
    rw [qPochhammerInf_split_one hX, qPochhammerInf_split_one hX]
    have h1 : 1 - -zT (-1) * (X : LP⟦X⟧) = 1 + zT (-1) * X := by ring
    have h2 : -zT (-1) * (X : LP⟦X⟧) * X = -zT (-1) * X ^ 2 := by ring
    have h3 : 1 - -zT (-1) * (X : LP⟦X⟧) ^ 2 = 1 + zT (-1) * X ^ 2 := by ring
    have h4 : -zT (-1) * (X : LP⟦X⟧) ^ 2 * X = -zT (-1) * X ^ 3 := by ring
    rw [h1, h2, h3, h4]; ring
  have h1 : ShiftRel 0 0 ((X : LP⟦X⟧) ^ n) ((X : LP⟦X⟧) ^ n) := ShiftRel.X_pow n
  have h2 : ShiftRel 0 0 (qPochhammer (-zT 1) X (2 * n))
      (qPochhammer (-zT 1 * (X : LP⟦X⟧) ^ 2) X (2 * n)) := by
    have h := ShiftRel.qPochhammer_zT_pos (-1) 0 1 (2 * n)
    have hL : cInt (-1) * zT 1 * (X : LP⟦X⟧) ^ 0 = -zT 1 := by
      simp [cInt, map_neg, map_one]
    have hR : cInt (-1) * zT 1 * (X : LP⟦X⟧) ^ 2 = -zT 1 * X ^ 2 := by
      simp [cInt, map_neg, map_one]
    rw [hL, hR, pow_one] at h; exact h
  have h3a : ShiftRel 1 1 (1 + zT (-1) * (X : LP⟦X⟧)) (1 + zT 1 * (X : LP⟦X⟧)) :=
    ShiftRel.one_add_zInv_X
  have h3b : ShiftRel 0 1 (1 + zT (-1) * (X : LP⟦X⟧) ^ 2) (1 + zT 1) :=
    ShiftRel.one_add_zInv_X2
  have h3c : ShiftRel 0 0 (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ 3) X)
      (qPochhammerInf (-zT (-1) * X) X) := by
    have h := ShiftRel.qPochhammerInf_zT_neg (-1) 1 1 (by decide)
    have hL : cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ 3 = -zT (-1) * X ^ 3 := by
      simp [cInt, map_neg, map_one]
    have hR : cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ 1 = -zT (-1) * X := by
      simp [cInt, map_neg, map_one]
    rw [hL, hR, pow_one] at h; exact h
  have h4 : ShiftRel 0 0 (qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ (2 * n + 1)) (X ^ 2))
      (qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ (2 * n + 3)) (X ^ 2)) := by
    have h := ShiftRel.qPochhammerInf_zT_pos 1 (2 * n + 1) 2 (by decide)
    have hc : cInt 1 = 1 := by simp [cInt]
    rw [hc, one_mul] at h; exact h
  have hprod := ((((h1.mul h2).mul (h3a.mul h3b)).mul h3c).mul h4).shift_X_pow_right (m := 1)
  have hpoch : (1 + zT 1) * (1 + zT 1 * (X : LP⟦X⟧)) * qPochhammer (-zT 1 * X ^ 2) X (2 * n) =
      qPochhammer (-zT 1) X (2 * (n + 1)) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, qPochhammer_succ', qPochhammer_succ']
    have h1' : 1 - -zT 1 = 1 + zT 1 := by ring
    have h2' : 1 - -zT 1 * (X : LP⟦X⟧) = 1 + zT 1 * X := by ring
    have h3' : -zT 1 * (X : LP⟦X⟧) * X = -zT 1 * X ^ 2 := by ring
    rw [h1', h2', h3']; ring
  have hL : (X : LP⟦X⟧) ^ n * qPochhammer (-zT 1) X (2 * n) *
      ((1 + zT (-1) * X) * (1 + zT (-1) * X ^ 2)) *
      qPochhammerInf (-zT (-1) * X ^ 3) X *
      qPochhammerInf (zT 1 * X ^ (2 * n + 1)) (X ^ 2) = T_pos n := by
    unfold T_pos; rw [hsplit]; ring
  have hR : (X : LP⟦X⟧) ^ 1 * ((X : LP⟦X⟧) ^ n * qPochhammer (-zT 1 * X ^ 2) X (2 * n) *
      ((1 + zT 1 * X) * (1 + zT 1)) *
      qPochhammerInf (-zT (-1) * X) X *
      qPochhammerInf (zT 1 * X ^ (2 * n + 3)) (X ^ 2)) = T_pos (n + 1) := by
    unfold T_pos
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega, ← hpoch, pow_succ]; ring
  simpa using (hprod.congr_left hL).congr_right hR

lemma ShiftRel_T_neg_zero : ShiftRel 2 2 (T_neg 0) (T_pos 0) := by
  have hX2 : ((X : LP⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h1 := ((ShiftRel.of_cInt (-1)).mul (ShiftRel.of_zT (-1))).mul (ShiftRel.X_pow 1)
  have h2 := ShiftRel.one_sub_zInv_X
  have h3 : ShiftRel 0 0 (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ 3) X)
      (qPochhammerInf (-zT (-1) * X) X) := by
    have h := ShiftRel.qPochhammerInf_zT_neg (-1) 1 1 (by decide)
    have hL : cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ 3 = -zT (-1) * X ^ 3 := by
      simp [cInt, map_neg, map_one]
    have hR : cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ 1 = -zT (-1) * X := by
      simp [cInt, map_neg, map_one]
    rw [hL, hR, pow_one] at h; exact h
  have h4 : ShiftRel 0 0 (qPochhammerInf (zT 1 * (X : LP⟦X⟧)) (X ^ 2))
      (qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ 3) (X ^ 2)) := by
    have h := ShiftRel.qPochhammerInf_zT_pos 1 1 2 (by decide)
    have hc : cInt 1 = 1 := by simp [cInt]
    rw [hc, one_mul, pow_one] at h; exact h
  have hprod := (((h1.mul h2).mul h3).mul h4)
  have hL : cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ 1 * (1 - zT (-1) * X) *
      qPochhammerInf (-zT (-1) * X ^ 3) X * qPochhammerInf (zT 1 * X) (X ^ 2) = T_neg 0 := by
    unfold T_neg
    simp only [Nat.cast_zero, pow_one, one_pow, mul_zero, zero_add, qPochhammer_one]
  have hR : cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ 1 * -(1 - zT 1 * X) *
      qPochhammerInf (-zT (-1) * X) X * qPochhammerInf (zT 1 * X ^ 3) (X ^ 2) =
      zT (-1) * (X : LP⟦X⟧) ^ 1 * T_pos 0 := by
    unfold T_pos
    rw [pow_zero, mul_zero, qPochhammer_zero, one_mul, one_mul, zero_add, pow_one]
    have hsplit : qPochhammerInf (zT 1 * (X : LP⟦X⟧)) (X ^ 2) =
        (1 - zT 1 * X) * qPochhammerInf (zT 1 * X ^ 3) (X ^ 2) := by
      rw [qPochhammerInf_split_one hX2, show zT 1 * (X : LP⟦X⟧) * X ^ 2 = zT 1 * X ^ 3 by ring]
    have hc1 : cInt (-1) = -1 := by simp [cInt, map_neg, map_one]
    rw [hc1, hsplit]; ring
  have hfin := ((hprod.congr_left hL).congr_right hR).shift_zT_X_pow
  simpa using hfin

lemma ShiftRel_T_neg_succ (m : ℕ) : ShiftRel 2 2 (T_neg (m + 1)) (T_neg m) := by
  have hX2 : ((X : LP⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h1 := ((ShiftRel.of_cInt ((-1 : ℤ) ^ (m + 2))).mul (ShiftRel.of_zT (-(m + 2 : ℤ)))).mul
    (ShiftRel.X_pow ((m + 2) ^ 2))
  have h2a := ShiftRel.one_sub_zInv_X
  have h2b : ShiftRel 0 0 (qPochhammer (zT (-1) * (X : LP⟦X⟧) ^ 3) (X ^ 2) (m + 1))
      (qPochhammer (zT (-1) * X) (X ^ 2) (m + 1)) := by
    have h := ShiftRel.qPochhammer_zT_neg 1 1 2 (m + 1)
    have hc : cInt 1 = 1 := by simp [cInt]
    rw [hc, one_mul, pow_one] at h; exact h
  have h3 : ShiftRel 0 0 (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 5)) X)
      (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) X) := by
    have h := ShiftRel.qPochhammerInf_zT_neg (-1) (2 * m + 3) 1 (by decide)
    have hL : cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3 + 2) = -zT (-1) * X ^ (2 * m + 5) := by
      simp [cInt, map_neg, map_one]
    have hR : cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3) = -zT (-1) * X ^ (2 * m + 3) := by
      simp [cInt, map_neg, map_one]
    rw [hL, hR, pow_one] at h; exact h
  have h4 : ShiftRel 0 0 (qPochhammerInf (zT 1 * (X : LP⟦X⟧)) (X ^ 2))
      (qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ 3) (X ^ 2)) := by
    have h := ShiftRel.qPochhammerInf_zT_pos 1 1 2 (by decide)
    have hc : cInt 1 = 1 := by simp [cInt]
    rw [hc, one_mul, pow_one] at h; exact h
  have hprod := ((((h1.mul h2a).mul h2b).mul h3).mul h4)
  have hL : cInt ((-1 : ℤ) ^ (m + 2)) * zT (-(m + 2 : ℤ)) * (X : LP⟦X⟧) ^ ((m + 2) ^ 2) *
      (1 - zT (-1) * X) * qPochhammer (zT (-1) * X ^ 3) (X ^ 2) (m + 1) *
      qPochhammerInf (-zT (-1) * X ^ (2 * m + 5)) X * qPochhammerInf (zT 1 * X) (X ^ 2) =
      T_neg (m + 1) := by
    unfold T_neg
    have hsplit : qPochhammer (zT (-1) * (X : LP⟦X⟧)) (X ^ 2) (m + 2) =
        (1 - zT (-1) * X) * qPochhammer (zT (-1) * X ^ 3) (X ^ 2) (m + 1) := by
      rw [qPochhammer_succ', show zT (-1) * (X : LP⟦X⟧) * X ^ 2 = zT (-1) * X ^ 3 by ring]
    rw [show 2 * (m + 1) + 3 = 2 * m + 5 by omega, hsplit]
    have hcast : -((m + 1 : ℕ) + 1 : ℤ) = -(m + 2 : ℤ) := by push_cast; ring
    rw [hcast]; ring
  have hR : cInt ((-1 : ℤ) ^ (m + 2)) * zT (-(m + 2 : ℤ)) * (X : LP⟦X⟧) ^ ((m + 2) ^ 2) *
      -(1 - zT 1 * X) * qPochhammer (zT (-1) * X) (X ^ 2) (m + 1) *
      qPochhammerInf (-zT (-1) * X ^ (2 * m + 3)) X * qPochhammerInf (zT 1 * X ^ 3) (X ^ 2) =
      zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3) * T_neg m := by
    unfold T_neg
    have hsplit : qPochhammerInf (zT 1 * (X : LP⟦X⟧)) (X ^ 2) =
        (1 - zT 1 * X) * qPochhammerInf (zT 1 * X ^ 3) (X ^ 2) := by
      rw [qPochhammerInf_split_one hX2, show zT 1 * (X : LP⟦X⟧) * X ^ 2 = zT 1 * X ^ 3 by ring]
    have hsign : cInt ((-1 : ℤ) ^ (m + 2)) = -cInt ((-1 : ℤ) ^ (m + 1)) := by
      simp only [cInt, pow_succ, mul_neg_one, map_neg]
    have hz : zT (-(m + 2 : ℤ)) = zT (-1) * zT (-(m + 1 : ℤ)) := by
      rw [← zT_add]; congr 1; ring
    have hx : (X : LP⟦X⟧) ^ ((m + 2) ^ 2) = (X : LP⟦X⟧) ^ (2 * m + 3) * (X : LP⟦X⟧) ^ ((m + 1) ^ 2) := by
      rw [← pow_add]; congr 1; ring
    rw [hsplit, hsign, hz, hx]; ring
  have hfin := ((hprod.congr_left hL).congr_right hR).shift_zT_X_pow
  have hs : (0 + -2 * -(m + 2 : ℤ) + 0 + 1 + 0 + 0 + 0 - ((2 * m + 3 : ℕ) : ℤ)) = 2 := by
    push_cast; ring
  have hr : (0 + 0 + 0 + 1 + 0 + 0 + 0 - (-1 : ℤ)) = 2 := by ring
  rw [hs, hr] at hfin
  exact hfin

lemma psSum_eq_head_add_tail {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧)
    (hord : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum f = f 0 + psSum (fun n ↦ f (n + 1)) := by
  ext d
  rw [map_add, coeff_psSum_eq_sum hord (N := d + 2) (by omega),
    coeff_psSum_eq_sum (fun n k hk ↦ hord (n + 1) k (by omega)) (N := d + 1) (by omega),
    map_sum, map_sum, Finset.sum_range_succ']
  rw [add_comm]

/-- **Degree-2 shift identity for `H_p006`**: `cH_p006 (k + 2) = zC 1 * qPow (2 + 2 * k) * cH_p006 k`. -/
theorem cH_p006_rec (k : ℤ) :
    cH_p006 (k + 2) = zC 1 * qPow (2 + 2 * k) * cH_p006 k := by
  have hpos : ShiftRel 2 2 (psSum T_pos) (psSum fun n ↦ T_pos (n + 1)) :=
    ShiftRel.of_psSum T_pos_ord (fun n d hd ↦ T_pos_ord (n + 1) d (by omega)) ShiftRel_T_pos
  have hneg_tail : ShiftRel 2 2 (psSum fun m ↦ T_neg (m + 1)) (psSum T_neg) :=
    ShiftRel.of_psSum (fun m d hd ↦ T_neg_ord (m + 1) d (by omega)) T_neg_ord ShiftRel_T_neg_succ
  have hneg : ShiftRel 2 2 (psSum T_neg) (T_pos 0 + psSum T_neg) :=
    (ShiftRel_T_neg_zero.add hneg_tail).congr_left (psSum_eq_head_add_tail T_neg T_neg_ord).symm
  have hB : ShiftRel 2 2 B_p006 B_p006 := by
    unfold B_p006
    refine (hpos.add hneg).congr_right ?_
    rw [psSum_eq_head_add_tail T_pos T_pos_ord]; ring
  have hH : ShiftRel 2 2 H_p006 H_p006 := by
    unfold H_p006
    have hm := (ShiftRel.map_C (eulerProdPow ℤ 2 ^ 2)).mul hB
    simpa only [zero_add] using hm
  have hk := hH k
  unfold cH_p006
  rw [zC_one, one_mul, show 2 + 2 * k = 2 * k + 2 by ring]
  exact hk.symm


end LostNotebook.MockTheta.SixthOrder
