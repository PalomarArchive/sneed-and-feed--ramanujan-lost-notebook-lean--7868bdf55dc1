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
  rw [Finsupp.single_apply]; by_cases h : k = 0 <;> simp [h, eq_comm]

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
    have hc : ∀ (x r s : ℤ), (LaurentPolynomial.C x * LaurentPolynomial.T r : LP).coeff s =
        if r = s then x else 0 := fun x r s ↦ by
      rw [← LaurentPolynomial.single_eq_C_mul_T]; exact Finsupp.single_apply
    rw [show LaurentPolynomial.T n * (LaurentPolynomial.C c * LaurentPolynomial.T a) =
        LaurentPolynomial.C c * LaurentPolynomial.T (a + n) by rw [LaurentPolynomial.T_add]; ring,
      hc, hc]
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
  ext k; rw [coeff_LP_sum]
  by_cases hk : k ∈ lpSupport p
  · rw [Finset.sum_eq_single k]
    · rw [← LaurentPolynomial.single_eq_C_mul_T]; exact Finsupp.single_eq_same.symm
    · intro i _ hne; rw [← LaurentPolynomial.single_eq_C_mul_T]; exact Finsupp.single_eq_of_ne (Ne.symm hne)
    · exact fun hnot ↦ absurd hk hnot
  · rw [notMem_lpSupport_iff.mp hk, Finset.sum_eq_zero]
    intro i hi; rw [← LaurentPolynomial.single_eq_C_mul_T]; exact Finsupp.single_eq_of_ne (fun h ↦ hk (h ▸ hi))

lemma coeff_LP_mul_eq_sum {p q : LP} {S : Finset ℤ} (hS : lpSupport p ⊆ S) (k : ℤ) :
    (p * q).coeff k = ∑ i ∈ S, p.coeff i * q.coeff (k - i) := by
  conv_lhs => rw [LP_eq_sum_support p]
  rw [Finset.sum_mul, coeff_LP_sum,
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, coeff_LP_C_mul, coeff_LP_T_mul]]
  exact Finset.sum_subset hS fun i _ hi ↦ by rw [notMem_lpSupport_iff.mp hi, zero_mul]

/-- Extract the coefficient of `z^k` in `F : LP⟦X⟧` as an element of `ℤ⟦X⟧` / `LSQ`. -/
noncomputable def coeffZPS (F : LP⟦X⟧) (k : ℤ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun d : ℕ ↦ (F.coeff d).coeff k

noncomputable def toZLSQ (F : LP⟦X⟧) (k : ℤ) : LSQ :=
  toLSQ (coeffZPS F k)

lemma coeff_toZLSQ_nat (F : LP⟦X⟧) (k : ℤ) (d : ℕ) :
    (toZLSQ F k).coeff (d : ℤ) = ((F.coeff d).coeff k : ℚ) := by
  unfold toZLSQ coeffZPS; rw [coeff_toLSQ_ofNat, PowerSeries.coeff_mk]

lemma coeff_toZLSQ_neg (F : LP⟦X⟧) (k : ℤ) {d : ℤ} (hd : d < 0) :
    (toZLSQ F k).coeff d = 0 := coeff_toLSQ_neg _ hd

lemma toZLSQ_zero (k : ℤ) : toZLSQ 0 k = 0 := by
  unfold toZLSQ coeffZPS; rw [show PowerSeries.mk (fun d : ℕ ↦ ((0 : LP⟦X⟧).coeff d).coeff k) = 0 by ext; simp, map_zero]

lemma toZLSQ_add (F G : LP⟦X⟧) (k : ℤ) : toZLSQ (F + G) k = toZLSQ F k + toZLSQ G k := by
  unfold toZLSQ coeffZPS; rw [← map_add]; congr 1

lemma toZLSQ_neg (F : LP⟦X⟧) (k : ℤ) : toZLSQ (-F) k = -toZLSQ F k := by
  unfold toZLSQ coeffZPS; rw [← map_neg]; congr 1

lemma toZLSQ_one (k : ℤ) : toZLSQ 1 k = if k = 0 then 1 else 0 := by
  ext e; rcases le_or_gt 0 e with he | he
  · lift e to ℕ using he; rw [coeff_toZLSQ_nat, PowerSeries.coeff_one]
    by_cases hk : k = 0 <;> by_cases he0 : e = 0 <;> simp [hk, he0, coeff_LP_one, HahnSeries.coeff_one]
  · rw [coeff_toZLSQ_neg _ _ he]; split_ifs <;> simp [HahnSeries.coeff_one, ne_of_lt he]

lemma toZLSQ_sub (F G : LP⟦X⟧) (k : ℤ) : toZLSQ (F - G) k = toZLSQ F k - toZLSQ G k := by
  rw [sub_eq_add_neg, toZLSQ_add, toZLSQ_neg, ← sub_eq_add_neg]

lemma toZLSQ_zT_mul (e : ℤ) (F : LP⟦X⟧) (k : ℤ) :
    toZLSQ (zT e * F) k = toZLSQ F (k - e) := by
  unfold toZLSQ coeffZPS; congr 1; ext d
  simp only [PowerSeries.coeff_mk, zT, PowerSeries.coeff_C_mul, coeff_LP_T_mul]

lemma toZLSQ_X_pow_mul (m : ℕ) (F : LP⟦X⟧) (k : ℤ) :
    toZLSQ ((X : LP⟦X⟧) ^ m * F) k = qPow (m : ℤ) * toZLSQ F k := by
  ext d; rw [coeff_qPow_mul]
  rcases le_or_gt 0 d with hd | hd
  · lift d to ℕ using hd; rw [coeff_toZLSQ_nat, PowerSeries.coeff_X_pow_mul']
    by_cases hle : m ≤ d
    · rw [ite_eq_left hle, show (d : ℤ) - (m : ℤ) = ((d - m : ℕ) : ℤ) by omega, coeff_toZLSQ_nat]
    · rw [ite_eq_right hle, coeff_LP_zero, Int.cast_zero, coeff_toZLSQ_neg _ _ (by omega)]
  · rw [coeff_toZLSQ_neg _ _ hd, coeff_toZLSQ_neg _ _ (by omega)]

/-- Linear negative-`z`-degree lower bound: every nonzero `(F.coeff a).coeff k` satisfies
`3 * (-k) ≤ a + C`. Uniformly holds with `C = 4` for the entire master series `H_p006`. -/
def ShiftBound (C : ℤ) (F : LP⟦X⟧) : Prop :=
  ∀ (a : ℕ) (k : ℤ), (F.coeff a).coeff k ≠ 0 → 3 * (-k) ≤ (a : ℤ) + C

lemma ShiftBound.mono {C₁ C₂ : ℤ} {F : LP⟦X⟧} (hC : C₁ ≤ C₂) (hF : ShiftBound C₁ F) :
    ShiftBound C₂ F := fun a k hk ↦ le_trans (hF a k hk) (by omega)

lemma ShiftBound.zero (C : ℤ) : ShiftBound C 0 := fun _ _ h ↦ by simp at h

lemma ShiftBound.map_C (f : ℤ⟦X⟧) : ShiftBound 0 (PowerSeries.map LaurentPolynomial.C f) :=
  fun a k h ↦ by rw [PowerSeries.coeff_map, coeff_LP_C] at h; split_ifs at h <;> omega

lemma ShiftBound.one : ShiftBound 0 1 := by
  simpa using ShiftBound.map_C 1

lemma ShiftBound.of_cInt (c : ℤ) : ShiftBound 0 (cInt c) := by
  simpa [cInt, PowerSeries.map_C] using ShiftBound.map_C (PowerSeries.C c)

lemma ShiftBound.add {C : ℤ} {F G : LP⟦X⟧} (hF : ShiftBound C F) (hG : ShiftBound C G) :
    ShiftBound C (F + G) := fun a k h ↦ by
  rw [map_add, coeff_LP_add] at h
  by_cases h1 : (F.coeff a).coeff k = 0
  · rw [h1, zero_add] at h; exact hG a k h
  · exact hF a k h1

lemma ShiftBound.neg {C : ℤ} {F : LP⟦X⟧} (hF : ShiftBound C F) : ShiftBound C (-F) := fun a k h ↦ by
  rw [map_neg, coeff_LP_neg, neg_ne_zero] at h; exact hF a k h

lemma ShiftBound.sub {C : ℤ} {F G : LP⟦X⟧} (hF : ShiftBound C F) (hG : ShiftBound C G) :
    ShiftBound C (F - G) := by rw [sub_eq_add_neg]; exact hF.add hG.neg

lemma ShiftBound.mul {C₁ C₂ : ℤ} {F G : LP⟦X⟧} (hF : ShiftBound C₁ F) (hG : ShiftBound C₂ G) :
    ShiftBound (C₁ + C₂) (F * G) := fun a k h ↦ by
  rw [PowerSeries.coeff_mul, coeff_LP_sum] at h
  obtain ⟨⟨a₁, a₂⟩, ha12, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [HasAntidiagonal.mem_antidiagonal] at ha12
  rw [coeff_LP_mul_eq_sum Subset.rfl] at hmul
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul
  have := hF a₁ i (left_ne_zero_of_mul hi); have := hG a₂ (k - i) (right_ne_zero_of_mul hi); omega

lemma ShiftBound.X_pow (m : ℕ) : ShiftBound 0 ((X : LP⟦X⟧) ^ m) := by
  simpa only [map_pow, PowerSeries.map_X] using ShiftBound.map_C ((X : ℤ⟦X⟧) ^ m)

lemma ShiftBound.zT_mul_X_pow (e : ℤ) (m : ℕ) {C : ℤ} (hC : 3 * (-e) ≤ (m : ℤ) + C) :
    ShiftBound C (zT e * (X : LP⟦X⟧) ^ m) := fun a k h ↦ by
  rw [zT, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at h
  split_ifs at h with ha
  · rw [mul_one, coeff_LP_T] at h; split_ifs at h <;> omega
  · simp at h

lemma ShiftBound.qPochhammer_zero {a q : LP⟦X⟧} (ha : ShiftBound 0 a) (hq : ShiftBound 0 q)
    (n : ℕ) : ShiftBound 0 (qPochhammer a q n) := by
  induction n with
  | zero => simpa [qPochhammer_zero] using ShiftBound.one
  | succ k ih =>
    rw [qPochhammer_succ]
    have hpow : ShiftBound 0 (q ^ k) := by
      clear ih; induction k with
      | zero => simpa using ShiftBound.one
      | succ j ihj => rw [pow_succ]; simpa using ihj.mul hq
    simpa using ih.mul (ShiftBound.one.sub (by simpa using ha.mul hpow))

lemma ShiftBound.qPochhammerInf_zero {a q : LP⟦X⟧} (hq0 : q.constantCoeff = 0)
    (ha : ShiftBound 0 a) (hq : ShiftBound 0 q) : ShiftBound 0 (qPochhammerInf a q) := fun d k h ↦ by
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf hq0 (Nat.lt_succ_self d)] at h
  exact ShiftBound.qPochhammer_zero ha hq (d + 1) d k h

lemma ShiftBound.of_psSum {C : ℤ} {f : ℕ → LP⟦X⟧} (hord : ∀ n d, d < n → (f n).coeff d = 0)
    (hf : ∀ n, ShiftBound C (f n)) : ShiftBound C (psSum f) := fun a k h ↦ by
  rw [coeff_psSum_eq_sum hord (N := a + 1) (by omega), map_sum, coeff_LP_sum] at h
  obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h; exact hf n a k hn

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
  have hq := congrArg (qPow (-(m : ℤ)) * ·) hk
  rw [← mul_assoc, qPow_mul_qPow, ← mul_assoc, qPow_mul_qPow, neg_add_cancel, qPow_zero, one_mul] at hq
  rw [show 2 * k + (s - (m : ℤ)) = -(m : ℤ) + (2 * k + s) by ring, show k + (r - e) = k + r - e by ring]
  exact hq

lemma ShiftRel.shift_X_pow_right {s r : ℤ} {m : ℕ} {F G : LP⟦X⟧}
    (h : ShiftRel s r F G) : ShiftRel (s + (m : ℤ)) r F ((X : LP⟦X⟧) ^ m * G) := fun k ↦ by
  rw [toZLSQ_X_pow_mul, ← h k, ← mul_assoc, qPow_mul_qPow]; congr 2; ring

private lemma shiftRel_coeff_iff {s r : ℤ} {F G : LP⟦X⟧} (h : ShiftRel s r F G)
    (k d : ℤ) :
    (toZLSQ F k).coeff (d - (2 * k + s)) = (toZLSQ G (k + r)).coeff d := by
  have hk := congrArg (HahnSeries.coeff · d) (h k); rwa [coeff_qPow_mul] at hk

private lemma coeff_mul_LP_sigma (F₁ F₂ : LP⟦X⟧) (n : ℕ) (k : ℤ) :
    ((F₁ * F₂).coeff n).coeff k =
      ∑ x ∈ (Finset.range (n + 1)).sigma (fun a ↦ lpSupport (F₁.coeff a)),
        (F₁.coeff x.1).coeff x.2 * (F₂.coeff (n - x.1)).coeff (k - x.2) := by
  rw [PowerSeries.coeff_mul, coeff_LP_sum, Finset.sum_sigma]
  refine Finset.sum_bij (fun ab _ ↦ ab.1)
    (fun ab hab ↦ Finset.mem_range.mpr (by rw [HasAntidiagonal.mem_antidiagonal] at hab; omega))
    (fun ab₁ h1 ab₂ h2 heq ↦ by
      rw [HasAntidiagonal.mem_antidiagonal] at h1 h2; exact Prod.ext heq (by omega))
    (fun a ha ↦ ⟨(a, n - a), HasAntidiagonal.mem_antidiagonal.mpr (by rw [Finset.mem_range] at ha; omega), rfl⟩)
    (fun ab hab ↦ by
      rw [HasAntidiagonal.mem_antidiagonal] at hab
      dsimp only; rw [coeff_LP_mul_eq_sum Subset.rfl, show n - ab.1 = ab.2 by omega])

lemma ShiftRel.mul {s₁ r₁ s₂ r₂ : ℤ} {F₁ G₁ F₂ G₂ : LP⟦X⟧}
    (h1 : ShiftRel s₁ r₁ F₁ G₁) (h2 : ShiftRel s₂ r₂ F₂ G₂) :
    ShiftRel (s₁ + s₂) (r₁ + r₂) (F₁ * F₂) (G₁ * G₂) := fun k ↦ by
  ext d; rw [coeff_qPow_mul]
  set nZ : ℤ := d - (2 * k + (s₁ + s₂))
  have hF_to_G : ∀ {F G : LP⟦X⟧} {s r : ℤ}, ShiftRel s r F G → ∀ (a : ℕ) (i : ℤ),
      ((F.coeff a).coeff i : ℚ) = (toZLSQ G (i + r)).coeff ((a : ℤ) + 2 * i + s) := fun h a i ↦ by
    rw [← coeff_toZLSQ_nat, ← shiftRel_coeff_iff h]; congr 1; ring
  have hG_to_F : ∀ {F G : LP⟦X⟧} {s r : ℤ}, ShiftRel s r F G → ∀ (p : ℕ) (u : ℤ),
      ((G.coeff p).coeff u : ℚ) = (toZLSQ F (u - r)).coeff ((p : ℤ) - 2 * (u - r) - s) := fun {F G s r} h p u ↦ by
    have hs := shiftRel_coeff_iff h (u - r) (p : ℤ)
    rw [show (u - r) + r = u by ring] at hs
    rw [← coeff_toZLSQ_nat, ← hs]; congr 1; ring
  by_cases hn0 : nZ < 0
  · rw [coeff_toZLSQ_neg _ _ hn0]
    by_cases hd0 : d < 0
    · rw [coeff_toZLSQ_neg _ _ hd0]
    · lift d to ℕ using (not_lt.mp hd0)
      rw [coeff_toZLSQ_nat, coeff_mul_LP_sigma, Int.cast_sum]
      exact (Finset.sum_eq_zero fun x hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        rw [Int.cast_mul, hG_to_F h1, hG_to_F h2]
        by_cases hneg : (x.1 : ℤ) - 2 * (x.2 - r₁) - s₁ < 0
        · rw [coeff_toZLSQ_neg _ _ hneg, zero_mul]
        · have hneg2 : ((d - x.1 : ℕ) : ℤ) - 2 * (k + (r₁ + r₂) - x.2 - r₂) - s₂ < 0 := by omega
          rw [coeff_toZLSQ_neg _ _ hneg2, mul_zero]).symm
  · by_cases hd0 : d < 0
    · rw [coeff_toZLSQ_neg _ _ hd0]
      lift nZ to ℕ using (not_lt.mp hn0) with n hn
      rw [coeff_toZLSQ_nat, coeff_mul_LP_sigma, Int.cast_sum]
      exact Finset.sum_eq_zero fun x hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        rw [Int.cast_mul, hF_to_G h1, hF_to_G h2]
        by_cases hneg : (x.1 : ℤ) + 2 * x.2 + s₁ < 0
        · rw [coeff_toZLSQ_neg _ _ hneg, zero_mul]
        · have hneg2 : ((n - x.1 : ℕ) : ℤ) + 2 * (k - x.2) + s₂ < 0 := by omega
          rw [coeff_toZLSQ_neg _ _ hneg2, mul_zero]
    · lift nZ to ℕ using (not_lt.mp hn0) with n hn
      lift d to ℕ using (not_lt.mp hd0) with m hm
      rw [coeff_toZLSQ_nat, coeff_toZLSQ_nat, coeff_mul_LP_sigma, coeff_mul_LP_sigma,
        Int.cast_sum, Int.cast_sum]
      simp_rw [Int.cast_mul]
      let SL := (Finset.range (n + 1)).sigma fun a ↦ lpSupport (F₁.coeff a)
      let SR := (Finset.range (m + 1)).sigma fun p ↦ lpSupport (G₁.coeff p)
      rw [← Finset.sum_filter_ne_zero (s := SL), ← Finset.sum_filter_ne_zero (s := SR)]
      have hposL : ∀ x ∈ SL.filter (fun x ↦ ((F₁.coeff x.1).coeff x.2 : ℚ) *
          ((F₂.coeff (n - x.1)).coeff (k - x.2) : ℚ) ≠ 0),
          0 ≤ (x.1 : ℤ) + 2 * x.2 + s₁ ∧ 0 ≤ ((n - x.1 : ℕ) : ℤ) + 2 * (k - x.2) + s₂ := fun x hx ↦ by
        simp only [Finset.mem_filter] at hx
        exact ⟨by by_contra hlt; exact left_ne_zero_of_mul hx.2 ((hF_to_G h1 _ _).trans (coeff_toZLSQ_neg _ _ (not_le.mp hlt))),
               by by_contra hlt; exact right_ne_zero_of_mul hx.2 ((hF_to_G h2 _ _).trans (coeff_toZLSQ_neg _ _ (not_le.mp hlt)))⟩
      have hposR : ∀ y ∈ SR.filter (fun y ↦ ((G₁.coeff y.1).coeff y.2 : ℚ) *
          ((G₂.coeff (m - y.1)).coeff (k + (r₁ + r₂) - y.2) : ℚ) ≠ 0),
          0 ≤ (y.1 : ℤ) - 2 * (y.2 - r₁) - s₁ ∧ 0 ≤ ((m - y.1 : ℕ) : ℤ) - 2 * (k - (y.2 - r₁)) - s₂ := fun y hy ↦ by
        simp only [Finset.mem_filter] at hy
        exact ⟨by by_contra hlt; exact left_ne_zero_of_mul hy.2 ((hG_to_F h1 _ _).trans (coeff_toZLSQ_neg _ _ (not_le.mp hlt))),
               by by_contra hlt
                  have h2' := hG_to_F h2 (m - y.1) (k + (r₁ + r₂) - y.2)
                  rw [show k + (r₁ + r₂) - y.2 - r₂ = k - (y.2 - r₁) by ring] at h2'
                  exact right_ne_zero_of_mul hy.2 (h2'.trans (coeff_toZLSQ_neg _ _ (not_le.mp hlt)))⟩
      refine Finset.sum_nbij'
        (fun x ↦ ⟨((x.1 : ℤ) + 2 * x.2 + s₁).toNat, x.2 + r₁⟩)
        (fun y ↦ ⟨((y.1 : ℤ) - 2 * (y.2 - r₁) - s₁).toNat, y.2 - r₁⟩) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hp1, hp2⟩ := hposL x hx
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, mem_lpSupport_iff, SL, SR] at hx ⊢
        set p1 := ((x.1 : ℤ) + 2 * x.2 + s₁).toNat
        have hp1c : (p1 : ℤ) = (x.1 : ℤ) + 2 * x.2 + s₁ := Int.toNat_of_nonneg hp1
        have hp2c : ((m - p1 : ℕ) : ℤ) = ((n - x.1 : ℕ) : ℤ) + 2 * (k - x.2) + s₂ := by omega
        have h1eq := hF_to_G h1 x.1 x.2; rw [← hp1c, coeff_toZLSQ_nat] at h1eq
        have h2eq := hF_to_G h2 (n - x.1) (k - x.2)
        rw [← hp2c, coeff_toZLSQ_nat, show (k - x.2) + r₂ = k + (r₁ + r₂) - (x.2 + r₁) by ring] at h2eq
        refine ⟨⟨by omega, fun h0 ↦ left_ne_zero_of_mul hx.2 (by rw [h1eq]; exact_mod_cast h0)⟩,
          by rw [← h1eq, ← h2eq]; exact hx.2⟩
      · intro y hy
        obtain ⟨ha1, ha2⟩ := hposR y hy
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, mem_lpSupport_iff, SL, SR] at hy ⊢
        set a1 := ((y.1 : ℤ) - 2 * (y.2 - r₁) - s₁).toNat
        have ha1c : (a1 : ℤ) = (y.1 : ℤ) - 2 * (y.2 - r₁) - s₁ := Int.toNat_of_nonneg ha1
        have ha2c : ((n - a1 : ℕ) : ℤ) = ((m - y.1 : ℕ) : ℤ) - 2 * (k - (y.2 - r₁)) - s₂ := by omega
        have h1eq := hG_to_F h1 y.1 y.2; rw [← ha1c, coeff_toZLSQ_nat] at h1eq
        have h2eq := hG_to_F h2 (m - y.1) (k + (r₁ + r₂) - y.2)
        rw [show k + (r₁ + r₂) - y.2 - r₂ = k - (y.2 - r₁) by ring, ← ha2c, coeff_toZLSQ_nat] at h2eq
        refine ⟨⟨by omega, fun h0 ↦ left_ne_zero_of_mul hy.2 (by rw [h1eq]; exact_mod_cast h0)⟩,
          by rw [← h1eq, ← h2eq]; exact hy.2⟩
      · intro x hx
        have hp1 := (hposL x hx).1
        cases x with | mk x1 x2 =>
          dsimp only at hp1 ⊢; congr 1
          · rw [Int.toNat_of_nonneg hp1]; omega
          · omega
      · intro y hy
        have ha1 := (hposR y hy).1
        cases y with | mk y1 y2 =>
          dsimp only at ha1 ⊢; congr 1
          · rw [Int.toNat_of_nonneg ha1]; omega
          · omega
      · intro x hx
        obtain ⟨hp1, hp2⟩ := hposL x hx
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, SL] at hx
        set p1 := ((x.1 : ℤ) + 2 * x.2 + s₁).toNat
        have hp1c : (p1 : ℤ) = (x.1 : ℤ) + 2 * x.2 + s₁ := Int.toNat_of_nonneg hp1
        have hp2c : ((m - p1 : ℕ) : ℤ) = ((n - x.1 : ℕ) : ℤ) + 2 * (k - x.2) + s₂ := by omega
        have h1eq := hF_to_G h1 x.1 x.2; rw [← hp1c, coeff_toZLSQ_nat] at h1eq
        have h2eq := hF_to_G h2 (n - x.1) (k - x.2)
        rw [← hp2c, coeff_toZLSQ_nat, show (k - x.2) + r₂ = k + (r₁ + r₂) - (x.2 + r₁) by ring] at h2eq
        dsimp only; rw [h1eq, h2eq]

/-! ### Section 2: Atomic `ShiftRel` Rules & `qPochhammer` / `qPochhammerInf` / `psSum` -/

lemma ShiftRel.map_C (f : ℤ⟦X⟧) :
    ShiftRel 0 0 (PowerSeries.map LaurentPolynomial.C f) (PowerSeries.map LaurentPolynomial.C f) := fun k ↦ by
  ext d; rw [coeff_qPow_mul, add_zero, add_zero]
  by_cases hk : k = 0
  · subst hk; simp
  · have hzero : toZLSQ (PowerSeries.map LaurentPolynomial.C f) k = 0 := by
      ext e; rcases le_or_gt 0 e with he | he
      · lift e to ℕ using he; rw [coeff_toZLSQ_nat, PowerSeries.coeff_map, coeff_LP_C, ite_eq_right hk]; simp
      · rw [coeff_toZLSQ_neg _ _ he]; simp
    simp [hzero]

lemma ShiftRel.one : ShiftRel 0 0 1 1 := by
  simpa using ShiftRel.map_C 1

lemma ShiftRel.of_cInt (c : ℤ) : ShiftRel 0 0 (cInt c) (cInt c) := by
  simpa [cInt, PowerSeries.map_C] using ShiftRel.map_C (PowerSeries.C c)

lemma ShiftRel.X_pow (m : ℕ) : ShiftRel 0 0 ((X : LP⟦X⟧) ^ m) ((X : LP⟦X⟧) ^ m) := by
  simpa only [map_pow, PowerSeries.map_X] using ShiftRel.map_C ((X : ℤ⟦X⟧) ^ m)

lemma ShiftRel.of_zT (e : ℤ) : ShiftRel (-2 * e) 0 (zT e) (zT e) := fun k ↦ by
  ext d; rw [coeff_qPow_mul, add_zero]
  by_cases hk : k = e
  · subst hk; congr 1; ring
  · have hzero : toZLSQ (zT e) k = 0 := by
      ext x; rcases le_or_gt 0 x with hx | hx
      · lift x to ℕ using hx; rw [coeff_toZLSQ_nat, zT, PowerSeries.coeff_C]
        split_ifs
        · rw [coeff_LP_T, ite_eq_right (Ne.symm hk)]; simp
        · simp
      · rw [coeff_toZLSQ_neg _ _ hx]; simp
    simp [hzero]

lemma ShiftRel.zT_pos_X_pow (c : ℤ) (m : ℕ) :
    ShiftRel 0 0 (cInt c * zT 1 * (X : LP⟦X⟧) ^ m) (cInt c * zT 1 * (X : LP⟦X⟧) ^ (m + 2)) := by
  have h := (((ShiftRel.of_cInt c).mul (ShiftRel.of_zT 1)).mul (ShiftRel.X_pow m)).shift_X_pow_right (m := 2)
  simpa using h.congr_right (by rw [pow_add]; ring)

lemma ShiftRel.zT_neg_X_pow (c : ℤ) (m : ℕ) :
    ShiftRel 0 0 (cInt c * zT (-1) * (X : LP⟦X⟧) ^ (m + 2)) (cInt c * zT (-1) * (X : LP⟦X⟧) ^ m) := by
  have h1 := ((ShiftRel.of_cInt c).mul (ShiftRel.of_zT (-1))).mul (ShiftRel.X_pow (m + 2))
  have h2 : ShiftRel 2 0 (cInt c * zT (-1) * (X : LP⟦X⟧) ^ (m + 2))
      (zT 0 * (X : LP⟦X⟧) ^ 2 * (cInt c * zT (-1) * (X : LP⟦X⟧) ^ m)) := by
    rw [zT_zero, one_mul]; exact (h1.congr_left (by ring)).congr_right (by rw [pow_add]; ring)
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
    ShiftRel 1 1 (1 + zT (-1) * (X : LP⟦X⟧)) (1 + zT 1 * (X : LP⟦X⟧)) := fun k ↦ by
  rw [toZLSQ_add, toZLSQ_add, toZLSQ_one, toZLSQ_one, toZLSQ_zT_mul, toZLSQ_zT_mul,
    show (X : LP⟦X⟧) = (X : LP⟦X⟧) ^ 1 * 1 by ring, toZLSQ_X_pow_mul, toZLSQ_X_pow_mul, toZLSQ_one, toZLSQ_one]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases hm1 : k = -1
    · subst hm1; simp [qPow_mul_qPow]
    · simp [h0, show k + 1 ≠ 0 by omega]

lemma ShiftRel.one_add_zInv_X2 :
    ShiftRel 0 1 (1 + zT (-1) * (X : LP⟦X⟧) ^ 2) (1 + zT 1) := fun k ↦ by
  rw [toZLSQ_add, toZLSQ_add, toZLSQ_one, toZLSQ_one, toZLSQ_zT_mul,
    show (zT 1 : LP⟦X⟧) = zT 1 * 1 by ring, toZLSQ_zT_mul,
    show (X : LP⟦X⟧) ^ 2 = (X : LP⟦X⟧) ^ 2 * 1 by ring, toZLSQ_X_pow_mul, toZLSQ_one, toZLSQ_one]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases hm1 : k = -1
    · subst hm1; simp [qPow_mul_qPow]
    · simp [h0, show k + 1 ≠ 0 by omega]

lemma ShiftRel.one_sub_zInv_X :
    ShiftRel 1 1 (1 - zT (-1) * (X : LP⟦X⟧)) (-(1 - zT 1 * (X : LP⟦X⟧))) := fun k ↦ by
  rw [toZLSQ_neg, toZLSQ_sub, toZLSQ_sub, toZLSQ_one, toZLSQ_one, toZLSQ_zT_mul, toZLSQ_zT_mul,
    show (X : LP⟦X⟧) = (X : LP⟦X⟧) ^ 1 * 1 by ring, toZLSQ_X_pow_mul, toZLSQ_X_pow_mul, toZLSQ_one, toZLSQ_one]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases hm1 : k = -1
    · subst hm1; simp [qPow_mul_qPow]
    · simp [h0, show k + 1 ≠ 0 by omega]

lemma ShiftRel.qPochhammer_zT_pos (c : ℤ) (a b n : ℕ) :
    ShiftRel 0 0 (qPochhammer (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b) n)
      (qPochhammer (cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + 2)) (X ^ b) n) := by
  induction n with
  | zero => simpa [qPochhammer_zero] using ShiftRel.one
  | succ k ih =>
    rw [qPochhammer_succ, qPochhammer_succ]
    have hfac : ShiftRel 0 0 (1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ a * ((X : LP⟦X⟧) ^ b) ^ k)
        (1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + 2) * ((X : LP⟦X⟧) ^ b) ^ k) :=
      ((ShiftRel.one_sub_zT_pos c (a + b * k)).congr_left
        (by rw [← pow_mul, mul_assoc (cInt c * zT 1), ← pow_add])).congr_right
        (by rw [← pow_mul, mul_assoc (cInt c * zT 1), ← pow_add, show a + b * k + 2 = a + 2 + b * k by omega])
    simpa using ih.mul hfac

lemma ShiftRel.qPochhammer_zT_neg (c : ℤ) (a b n : ℕ) :
    ShiftRel 0 0 (qPochhammer (cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + 2)) (X ^ b) n)
      (qPochhammer (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b) n) := by
  induction n with
  | zero => simpa [qPochhammer_zero] using ShiftRel.one
  | succ k ih =>
    rw [qPochhammer_succ, qPochhammer_succ]
    have hfac : ShiftRel 0 0 (1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + 2) * ((X : LP⟦X⟧) ^ b) ^ k)
        (1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ a * ((X : LP⟦X⟧) ^ b) ^ k) :=
      ((ShiftRel.one_sub_zT_neg c (a + b * k)).congr_left
        (by rw [← pow_mul, mul_assoc (cInt c * zT (-1)), ← pow_add, show a + b * k + 2 = a + 2 + b * k by omega])).congr_right
        (by rw [← pow_mul, mul_assoc (cInt c * zT (-1)), ← pow_add])
    simpa using ih.mul hfac

private lemma shiftRel_qPochhammerInf_of_fin {a₁ a₂ q : LP⟦X⟧} (hq : q.constantCoeff = 0)
    (hfin : ∀ N, ShiftRel 0 0 (qPochhammer a₁ q N) (qPochhammer a₂ q N)) :
    ShiftRel 0 0 (qPochhammerInf a₁ q) (qPochhammerInf a₂ q) := fun k ↦ by
  ext d; rw [coeff_qPow_mul, add_zero, add_zero]
  set N := d.natAbs + 2 * k.natAbs + 2
  have h := congrArg (HahnSeries.coeff · d) (hfin N k)
  rw [coeff_qPow_mul, add_zero, add_zero] at h
  have hEq : ∀ (a : LP⟦X⟧) (x : ℤ), x < N →
      (toZLSQ (qPochhammerInf a q) k).coeff x = (toZLSQ (qPochhammer a q N) k).coeff x := fun a x hx ↦ by
    rcases le_or_gt 0 x with h0 | h0
    · lift x to ℕ using h0; rw [coeff_toZLSQ_nat, coeff_toZLSQ_nat, coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)]
    · rw [coeff_toZLSQ_neg _ _ h0, coeff_toZLSQ_neg _ _ h0]
  rw [hEq a₁ (d - 2 * k) (by omega), hEq a₂ d (by omega), h]

lemma ShiftRel.qPochhammerInf_zT_pos (c : ℤ) (a b : ℕ) (hb : 0 < b) :
    ShiftRel 0 0 (qPochhammerInf (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b))
      (qPochhammerInf (cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + 2)) (X ^ b)) :=
  shiftRel_qPochhammerInf_of_fin (by simp [map_pow, zero_pow hb.ne']) (ShiftRel.qPochhammer_zT_pos c a b)

lemma ShiftRel.qPochhammerInf_zT_neg (c : ℤ) (a b : ℕ) (hb : 0 < b) :
    ShiftRel 0 0 (qPochhammerInf (cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + 2)) (X ^ b))
      (qPochhammerInf (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b)) :=
  shiftRel_qPochhammerInf_of_fin (by simp [map_pow, zero_pow hb.ne']) (ShiftRel.qPochhammer_zT_neg c a b)

lemma ShiftRel.of_psSum {s r : ℤ} {f g : ℕ → LP⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0)
    (hg : ∀ n d, d < n → (g n).coeff d = 0)
    (hrel : ∀ n, ShiftRel s r (f n) (g n)) :
    ShiftRel s r (psSum f) (psSum g) := fun k ↦ by
  ext d; rw [coeff_qPow_mul]
  set N := d.natAbs + 2 * k.natAbs + s.natAbs + 2
  have hfin : ShiftRel s r (∑ n ∈ Finset.range N, f n) (∑ n ∈ Finset.range N, g n) := by
    induction N with
    | zero => intro j; simp [toZLSQ_zero]
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; exact ih.add (hrel m)
  have hfin_d := congrArg (HahnSeries.coeff · d) (hfin k); rw [coeff_qPow_mul] at hfin_d
  have hEq : ∀ (u : ℕ → LP⟦X⟧), (∀ n d, d < n → (u n).coeff d = 0) → ∀ (j x : ℤ), x < N →
      (toZLSQ (psSum u) j).coeff x = (toZLSQ (∑ n ∈ Finset.range N, u n) j).coeff x := fun u hu j x hx ↦ by
    rcases le_or_gt 0 x with h0 | h0
    · lift x to ℕ using h0; rw [coeff_toZLSQ_nat, coeff_toZLSQ_nat, coeff_psSum_eq_sum hu (N := N) (by omega)]
    · rw [coeff_toZLSQ_neg _ _ h0, coeff_toZLSQ_neg _ _ h0]
  rw [hEq f hf k (d - (2 * k + s)) (by omega), hEq g hg (k + r) d (by omega), hfin_d]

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
  rw [show cInt ((-1 : ℤ) ^ (m + 1)) * zT (-(m + 1 : ℤ)) * (X : LP⟦X⟧) ^ ((m + 1) ^ 2) *
      qPochhammer (zT (-1) * X) (X ^ 2) (m + 1) *
      qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) X *
      qPochhammerInf (zT 1 * X) (X ^ 2) =
      (X : LP⟦X⟧) ^ ((m + 1) ^ 2) *
        (cInt ((-1 : ℤ) ^ (m + 1)) * zT (-(m + 1 : ℤ)) *
          qPochhammer (zT (-1) * X) (X ^ 2) (m + 1) *
          qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) X *
          qPochhammerInf (zT 1 * X) (X ^ 2)) by ring,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (by nlinarith))]

lemma qPochhammerInf_split_one {a q : LP⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q = (1 - a) * qPochhammerInf (a * q) q :=
  qPochhammerInf_shift hq

private lemma qPochhammerInf_neg_zT_split :
    qPochhammerInf (-zT (-1) * (X : LP⟦X⟧)) X =
      (1 + zT (-1) * X) * (1 + zT (-1) * X ^ 2) * qPochhammerInf (-zT (-1) * X ^ 3) X := by
  rw [qPochhammerInf_split_one PowerSeries.constantCoeff_X, qPochhammerInf_split_one PowerSeries.constantCoeff_X,
    show (1 : LP⟦X⟧) - -zT (-1) * X = 1 + zT (-1) * X by ring,
    show -zT (-1) * (X : LP⟦X⟧) * X = -zT (-1) * X ^ 2 by ring,
    show (1 : LP⟦X⟧) - -zT (-1) * X ^ 2 = 1 + zT (-1) * X ^ 2 by ring,
    show -zT (-1) * (X : LP⟦X⟧) ^ 2 * X = -zT (-1) * X ^ 3 by ring]; ring

lemma ShiftBound_T_pos (n : ℕ) : ShiftBound 4 (T_pos n) := by
  have h2 : ShiftBound 0 (qPochhammer (-zT 1) X (2 * n)) :=
    ShiftBound.qPochhammer_zero (by simpa using (ShiftBound.zT_mul_X_pow 1 0 (C := 0) (by omega)).neg)
      (by simpa using ShiftBound.X_pow 1) (2 * n)
  have h3a : ShiftBound 2 (1 + zT (-1) * (X : LP⟦X⟧)) :=
    (ShiftBound.one.mono (by omega)).add (by simpa using ShiftBound.zT_mul_X_pow (-1) 1 (C := 2) (by omega))
  have h3b : ShiftBound 1 (1 + zT (-1) * (X : LP⟦X⟧) ^ 2) :=
    (ShiftBound.one.mono (by omega)).add (ShiftBound.zT_mul_X_pow (-1) 2 (C := 1) (by omega))
  have h3c : ShiftBound 0 (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ 3) X) :=
    ShiftBound.qPochhammerInf_zero PowerSeries.constantCoeff_X
      (by simpa [neg_mul] using (ShiftBound.zT_mul_X_pow (-1) 3 (C := 0) (by omega)).neg)
      (by simpa using ShiftBound.X_pow 1)
  have h4 : ShiftBound 0 (qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ (2 * n + 1)) (X ^ 2)) :=
    ShiftBound.qPochhammerInf_zero (by simp) (ShiftBound.zT_mul_X_pow 1 (2 * n + 1) (C := 0) (by omega)) (ShiftBound.X_pow 2)
  unfold T_pos; rw [qPochhammerInf_neg_zT_split]
  simpa only [mul_assoc] using (((((ShiftBound.X_pow n).mul h2).mul (h3a.mul h3b)).mul h3c).mul h4).mono (by norm_num)

lemma ShiftBound_T_neg (m : ℕ) : ShiftBound 4 (T_neg m) := by
  have hsplit : qPochhammer (zT (-1) * (X : LP⟦X⟧)) (X ^ 2) (m + 1) =
      (1 - zT (-1) * X) * qPochhammer (zT (-1) * X ^ 3) (X ^ 2) m := by
    rw [qPochhammer_succ', show zT (-1) * (X : LP⟦X⟧) * X ^ 2 = zT (-1) * X ^ 3 by ring]
  have h1 : ShiftBound 2 (zT (-(m + 1 : ℤ)) * (X : LP⟦X⟧) ^ ((m + 1) ^ 2)) :=
    ShiftBound.zT_mul_X_pow (-(m + 1 : ℤ)) ((m + 1) ^ 2) (C := 2) (by
      have hsq : (((m + 1) ^ 2 : ℕ) : ℤ) = ((m : ℤ) + 1) ^ 2 := by push_cast; ring
      rw [hsq]; nlinarith [sq_nonneg ((m : ℤ) - 1)])
  have h2a : ShiftBound 2 (1 - zT (-1) * (X : LP⟦X⟧)) :=
    (ShiftBound.one.mono (by omega)).sub (by simpa using ShiftBound.zT_mul_X_pow (-1) 1 (C := 2) (by omega))
  have h2b : ShiftBound 0 (qPochhammer (zT (-1) * (X : LP⟦X⟧) ^ 3) (X ^ 2) m) :=
    ShiftBound.qPochhammer_zero (ShiftBound.zT_mul_X_pow (-1) 3 (C := 0) (by omega)) (ShiftBound.X_pow 2) m
  have h3 : ShiftBound 0 (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) X) :=
    ShiftBound.qPochhammerInf_zero PowerSeries.constantCoeff_X
      (by simpa [neg_mul] using (ShiftBound.zT_mul_X_pow (-1) (2 * m + 3) (C := 0) (by omega)).neg)
      (by simpa using ShiftBound.X_pow 1)
  have h4 : ShiftBound 0 (qPochhammerInf (zT 1 * (X : LP⟦X⟧)) (X ^ 2)) :=
    ShiftBound.qPochhammerInf_zero (by simp) (by simpa using ShiftBound.zT_mul_X_pow 1 1 (C := 0) (by omega)) (ShiftBound.X_pow 2)
  unfold T_neg; rw [hsplit]
  simpa only [mul_assoc] using ((((((ShiftBound.of_cInt _).mul h1).mul h2a).mul h2b).mul h3).mul h4).mono (by norm_num)

lemma ShiftBound_H_p006 : ShiftBound 4 H_p006 := by
  have hB : ShiftBound 4 B_p006 :=
    (ShiftBound.of_psSum T_pos_ord ShiftBound_T_pos).add (ShiftBound.of_psSum T_neg_ord ShiftBound_T_neg)
  unfold H_p006; simpa only [zero_add] using (ShiftBound.map_C (eulerProdPow ℤ 2 ^ 2)).mul hB

private lemma ShiftRel_neg_zT_pochInf (a : ℕ) :
    ShiftRel 0 0 (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ (a + 2)) X)
      (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ a) X) := by
  have h := ShiftRel.qPochhammerInf_zT_neg (-1) a 1 (by decide)
  rw [show cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ (a + 2) = -zT (-1) * X ^ (a + 2) by simp [cInt, map_neg, map_one],
    show cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ a = -zT (-1) * X ^ a by simp [cInt, map_neg, map_one], pow_one] at h
  exact h

private lemma ShiftRel_pos_zT_pochInf2 (a : ℕ) :
    ShiftRel 0 0 (qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ a) (X ^ 2))
      (qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ (a + 2)) (X ^ 2)) := by
  have h := ShiftRel.qPochhammerInf_zT_pos 1 a 2 (by decide)
  rw [show cInt 1 = 1 by simp [cInt], one_mul] at h; exact h

lemma ShiftRel_T_pos (n : ℕ) : ShiftRel 2 2 (T_pos n) (T_pos (n + 1)) := by
  have h2 : ShiftRel 0 0 (qPochhammer (-zT 1) X (2 * n)) (qPochhammer (-zT 1 * (X : LP⟦X⟧) ^ 2) X (2 * n)) := by
    have h := ShiftRel.qPochhammer_zT_pos (-1) 0 1 (2 * n)
    rw [show cInt (-1) * zT 1 * (X : LP⟦X⟧) ^ 0 = -zT 1 by simp [cInt, map_neg, map_one],
      show cInt (-1) * zT 1 * (X : LP⟦X⟧) ^ 2 = -zT 1 * X ^ 2 by simp [cInt, map_neg, map_one], pow_one] at h
    exact h
  have h3c : ShiftRel 0 0 (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ 3) X) (qPochhammerInf (-zT (-1) * X) X) := by
    simpa only [pow_one] using ShiftRel_neg_zT_pochInf 1
  have hprod := (((((ShiftRel.X_pow n).mul h2).mul (ShiftRel.one_add_zInv_X.mul ShiftRel.one_add_zInv_X2)).mul h3c).mul
    (ShiftRel_pos_zT_pochInf2 (2 * n + 1))).shift_X_pow_right (m := 1)
  have hpoch : (1 + zT 1) * (1 + zT 1 * (X : LP⟦X⟧)) * qPochhammer (-zT 1 * X ^ 2) X (2 * n) =
      qPochhammer (-zT 1) X (2 * (n + 1)) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, qPochhammer_succ', qPochhammer_succ',
      show (1 : LP⟦X⟧) - -zT 1 = 1 + zT 1 by ring, show (1 : LP⟦X⟧) - -zT 1 * X = 1 + zT 1 * X by ring,
      show -zT 1 * (X : LP⟦X⟧) * X = -zT 1 * X ^ 2 by ring]; ring
  simpa using (hprod.congr_left (by unfold T_pos; rw [qPochhammerInf_neg_zT_split]; ring)).congr_right
    (by unfold T_pos; rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega, ← hpoch, pow_succ]; ring)

lemma ShiftRel_T_neg_zero : ShiftRel 2 2 (T_neg 0) (T_pos 0) := by
  have h1 := ((ShiftRel.of_cInt (-1)).mul (ShiftRel.of_zT (-1))).mul (ShiftRel.X_pow 1)
  have h3 : ShiftRel 0 0 (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ 3) X) (qPochhammerInf (-zT (-1) * X) X) := by
    simpa only [pow_one] using ShiftRel_neg_zT_pochInf 1
  have h4 : ShiftRel 0 0 (qPochhammerInf (zT 1 * (X : LP⟦X⟧)) (X ^ 2)) (qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ 3) (X ^ 2)) := by
    simpa only [pow_one] using ShiftRel_pos_zT_pochInf2 1
  have hprod := (((h1.mul ShiftRel.one_sub_zInv_X).mul h3).mul h4)
  have hR : cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ 1 * -(1 - zT 1 * X) *
      qPochhammerInf (-zT (-1) * X) X * qPochhammerInf (zT 1 * X ^ 3) (X ^ 2) =
      zT (-1) * (X : LP⟦X⟧) ^ 1 * T_pos 0 := by
    unfold T_pos
    have hsplit : qPochhammerInf (zT 1 * (X : LP⟦X⟧)) (X ^ 2) =
        (1 - zT 1 * X) * qPochhammerInf (zT 1 * X ^ 3) (X ^ 2) := by
      rw [qPochhammerInf_split_one (by simp : ((X : LP⟦X⟧) ^ 2).constantCoeff = 0),
        show zT 1 * (X : LP⟦X⟧) * X ^ 2 = zT 1 * X ^ 3 by ring]
    rw [pow_zero, mul_zero, qPochhammer_zero, one_mul, one_mul, zero_add, pow_one,
      hsplit, show cInt (-1) = -1 by simp [cInt, map_neg, map_one]]; ring
  simpa using ((hprod.congr_left (by unfold T_neg; simp only [Nat.cast_zero, pow_one, one_pow, mul_zero, zero_add, qPochhammer_one])).congr_right hR).shift_zT_X_pow

lemma ShiftRel_T_neg_succ (m : ℕ) : ShiftRel 2 2 (T_neg (m + 1)) (T_neg m) := by
  have h1 := ((ShiftRel.of_cInt ((-1 : ℤ) ^ (m + 2))).mul (ShiftRel.of_zT (-(m + 2 : ℤ)))).mul (ShiftRel.X_pow ((m + 2) ^ 2))
  have h2b : ShiftRel 0 0 (qPochhammer (zT (-1) * (X : LP⟦X⟧) ^ 3) (X ^ 2) (m + 1))
      (qPochhammer (zT (-1) * X) (X ^ 2) (m + 1)) := by
    have h := ShiftRel.qPochhammer_zT_neg 1 1 2 (m + 1)
    rw [show cInt 1 = 1 by simp [cInt], one_mul, pow_one] at h; exact h
  have h4 : ShiftRel 0 0 (qPochhammerInf (zT 1 * (X : LP⟦X⟧)) (X ^ 2)) (qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ 3) (X ^ 2)) := by
    simpa only [pow_one] using ShiftRel_pos_zT_pochInf2 1
  have hprod := ((((h1.mul ShiftRel.one_sub_zInv_X).mul h2b).mul (ShiftRel_neg_zT_pochInf (2 * m + 3))).mul h4)
  have hL : cInt ((-1 : ℤ) ^ (m + 2)) * zT (-(m + 2 : ℤ)) * (X : LP⟦X⟧) ^ ((m + 2) ^ 2) *
      (1 - zT (-1) * X) * qPochhammer (zT (-1) * X ^ 3) (X ^ 2) (m + 1) *
      qPochhammerInf (-zT (-1) * X ^ (2 * m + 5)) X * qPochhammerInf (zT 1 * X) (X ^ 2) = T_neg (m + 1) := by
    unfold T_neg
    have hsplit : qPochhammer (zT (-1) * (X : LP⟦X⟧)) (X ^ 2) (m + 2) =
        (1 - zT (-1) * X) * qPochhammer (zT (-1) * X ^ 3) (X ^ 2) (m + 1) := by
      rw [qPochhammer_succ', show zT (-1) * (X : LP⟦X⟧) * X ^ 2 = zT (-1) * X ^ 3 by ring]
    rw [show 2 * (m + 1) + 3 = 2 * m + 5 by omega, hsplit,
      show -((m + 1 : ℕ) + 1 : ℤ) = -(m + 2 : ℤ) by push_cast; ring]; ring
  have hR : cInt ((-1 : ℤ) ^ (m + 2)) * zT (-(m + 2 : ℤ)) * (X : LP⟦X⟧) ^ ((m + 2) ^ 2) *
      -(1 - zT 1 * X) * qPochhammer (zT (-1) * X) (X ^ 2) (m + 1) *
      qPochhammerInf (-zT (-1) * X ^ (2 * m + 3)) X * qPochhammerInf (zT 1 * X ^ 3) (X ^ 2) =
      zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3) * T_neg m := by
    unfold T_neg
    have hsplit : qPochhammerInf (zT 1 * (X : LP⟦X⟧)) (X ^ 2) =
        (1 - zT 1 * X) * qPochhammerInf (zT 1 * X ^ 3) (X ^ 2) := by
      rw [qPochhammerInf_split_one (by simp : ((X : LP⟦X⟧) ^ 2).constantCoeff = 0),
        show zT 1 * (X : LP⟦X⟧) * X ^ 2 = zT 1 * X ^ 3 by ring]
    rw [hsplit,
      show cInt ((-1 : ℤ) ^ (m + 2)) = -cInt ((-1 : ℤ) ^ (m + 1)) by simp only [cInt, pow_succ, mul_neg_one, map_neg],
      show zT (-(m + 2 : ℤ)) = zT (-1) * zT (-(m + 1 : ℤ)) by rw [← zT_add]; congr 1; ring,
      show (X : LP⟦X⟧) ^ ((m + 2) ^ 2) = (X : LP⟦X⟧) ^ (2 * m + 3) * (X : LP⟦X⟧) ^ ((m + 1) ^ 2) by rw [← pow_add]; congr 1; ring]
    ring
  have hfin := ((hprod.congr_left hL).congr_right hR).shift_zT_X_pow
  rw [show (0 + -2 * -(m + 2 : ℤ) + 0 + 1 + 0 + 0 + 0 - ((2 * m + 3 : ℕ) : ℤ)) = 2 by push_cast; ring,
    show (0 + 0 + 0 + 1 + 0 + 0 + 0 - (-1 : ℤ)) = 2 by ring] at hfin
  exact hfin

lemma psSum_eq_head_add_tail {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧)
    (hord : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum f = f 0 + psSum (fun n ↦ f (n + 1)) :=
  psSum_succ hord

/-- **Degree-2 shift identity for `H_p006`**: `cH_p006 (k + 2) = zC 1 * qPow (2 + 2 * k) * cH_p006 k`. -/
theorem cH_p006_rec (k : ℤ) :
    cH_p006 (k + 2) = zC 1 * qPow (2 + 2 * k) * cH_p006 k := by
  have hpos := ShiftRel.of_psSum T_pos_ord (fun n d hd ↦ T_pos_ord (n + 1) d (by omega)) ShiftRel_T_pos
  have hneg := (ShiftRel_T_neg_zero.add
    (ShiftRel.of_psSum (fun m d hd ↦ T_neg_ord (m + 1) d (by omega)) T_neg_ord ShiftRel_T_neg_succ)).congr_left
    (psSum_eq_head_add_tail T_neg T_neg_ord).symm
  have hB : ShiftRel 2 2 B_p006 B_p006 :=
    (hpos.add hneg).congr_right (by unfold B_p006; rw [psSum_eq_head_add_tail T_pos T_pos_ord]; ring)
  have hH : ShiftRel 2 2 H_p006 H_p006 := by
    unfold H_p006; simpa only [zero_add] using (ShiftRel.map_C (eulerProdPow ℤ 2 ^ 2)).mul hB
  unfold cH_p006; rw [zC_one, one_mul, show 2 + 2 * k = 2 * k + 2 by ring]; exact (hH k).symm

end LostNotebook.MockTheta.SixthOrder
