/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.RamanujanTheta

/-!
# Bilateral `₁ψ₁` Summation and Heine–Eulerian Identities (Book pp. 8, 26, 27)

This module formalizes Ramanujan's Lost Notebook identities from Wave 3A Slice 8 over an
arbitrary commutative ring `R`:

* **`LN_p008_qs_01`** (`p008_qs_01`, Book p. 8): odd-denominator Heine/Eulerian transformation
  $$\sum_{n=0}^{\infty} \frac{(-q^2; q^2)_n}{(q; q^2)_{n+1}} q^{n+1}
    = \sum_{n=0}^{\infty} \frac{(-q; q^2)_n}{(q; q^2)_{n+1}^2} q^{(n+1)^2},$$
  proved via the 1-parameter $q$-difference equation $(1 - a)^2 F(a) = a + a(1 + a) F(a Q)$.
* **`LN_p026_qs_01`** (`p026_qs_01`, Book p. 26): product-to-alternating-series identity
  $$(x; x^2)_\infty \sum_{n=0}^{\infty} \frac{x^{2n^2 + n}}{(x^2; x^2)_n}
    = \sum_{n=0}^{\infty} \frac{(-1)^n x^{n(n+1)/2}}{(x^2; x^2)_n},$$
  proved via Euler's distinct-odd theorem `euler_odd_distinct`, Euler's $q$-exponential
  `euler_qBinom_alt`, and a direct 2-step recurrence for the alternating antidiagonal sum.
* **`LN_p027_qs_1psi1`** (`p027_qs_1psi1`, Book p. 27): **Ramanujan's bilateral `₁ψ₁` summation**
  $$\sum_{n=-\infty}^{\infty} \frac{(a; q^2)_n}{(b; q^2)_n} z^n
    = \frac{(q^2; q^2)_\infty (b/a; q^2)_\infty (a z; q^2)_\infty (q^2/(a z); q^2)_\infty}
           {(b; q^2)_\infty (q^2/a; q^2)_\infty (z; q^2)_\infty (b/(a z); q^2)_\infty},$$
  proved purely algebraically in formal power series over any `CommRing R` via a division-free
  first-order $q$-difference equation in $w = b/(a z)$ and the $q$-binomial theorem.
-/

@[expose] public section

open Finset PowerSeries LostNotebook

namespace LostNotebook.Wave3.Bilateral1Psi1

variable {R : Type*} [CommRing R]

/-! ### Shared Power-Series Stabilization & `invOfUnit` Helpers -/

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

private lemma two_mul_triPred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ m => simpa [mul_comm] using two_mul_tri m

private lemma mul_invOfUnit_mul_left {u v : R⟦X⟧} (hu : u.constantCoeff = 1)
    (hv : v.constantCoeff = 1) :
    u * PowerSeries.invOfUnit (u * v) 1 = PowerSeries.invOfUnit v 1 := by
  rw [← invOfUnit_mul_invOfUnit hu hv, ← mul_assoc, mul_invOfUnit_of_eq_one hu, one_mul]

private lemma mul_invOfUnit_mul_right {u v : R⟦X⟧} (hu : u.constantCoeff = 1)
    (hv : v.constantCoeff = 1) :
    v * PowerSeries.invOfUnit (u * v) 1 = PowerSeries.invOfUnit u 1 := by
  rw [mul_comm u v]; exact mul_invOfUnit_mul_left hv hu

private lemma invOfUnit_one_sub_mul_qPochhammer {a Q : R⟦X⟧} (ha : a.constantCoeff = 0)
    (n : ℕ) :
    (1 - a) * PowerSeries.invOfUnit (qPochhammer a Q (n + 1)) 1 =
      PowerSeries.invOfUnit (qPochhammer (a * Q) Q n) 1 := by
  rw [qPochhammer_succ']
  exact mul_invOfUnit_mul_left (by simp [ha]) (constantCoeff_qPochhammer_eq_one (by simp [ha]) n)

private lemma invOfUnit_qPochhammer_succ_right {a q : R⟦X⟧} (ha : a.constantCoeff = 0) (n : ℕ) :
    (1 - a * q ^ n) * PowerSeries.invOfUnit (qPochhammer a q (n + 1)) 1 =
      PowerSeries.invOfUnit (qPochhammer a q n) 1 := by
  rw [qPochhammer_succ]
  exact mul_invOfUnit_mul_right (constantCoeff_qPochhammer_eq_one ha n) (by simp [ha])

private lemma coeff_invOfUnit_eq_of_forall_coeff_eq {u v : R⟦X⟧}
    (hu : u.constantCoeff = 1) (hv : v.constantCoeff = 1) {d : ℕ}
    (h : ∀ j ≤ d, u.coeff j = v.coeff j) :
    ∀ j ≤ d, (PowerSeries.invOfUnit u 1).coeff j = (PowerSeries.invOfUnit v 1).coeff j := by
  have hdiff : PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1 =
      PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1 * (v - u) := by
    linear_combination PowerSeries.invOfUnit v 1 * mul_invOfUnit_of_eq_one hu -
      PowerSeries.invOfUnit u 1 * mul_invOfUnit_of_eq_one hv
  intro j hj
  rw [← sub_eq_zero, ← map_sub, hdiff]
  exact coeff_mul_eq_zero_of_right_forall_le fun k hk ↦ by
    rw [map_sub, sub_eq_zero]; exact (h k (hk.trans hj)).symm

private lemma coeff_qPochhammer_eq_of_forall_coeff_eq {a₁ a₂ q : R⟦X⟧} {n d : ℕ}
    (ha : ∀ j ≤ d, a₁.coeff j = a₂.coeff j) :
    ∀ j ≤ d, (qPochhammer a₁ q n).coeff j = (qPochhammer a₂ q n).coeff j := fun j hj ↦
  coeff_finset_prod_eq_of_forall_coeff_eq _ _ _ fun _ _ _ hm ↦ by
    rw [map_sub, map_sub]
    congr 1
    exact coeff_mul_eq_of_forall_coeff_eq
      (fun l hl ↦ ha l (hl.trans (hm.trans hj))) (fun _ _ ↦ rfl)

private lemma coeff_qPochhammerHom_eq_of_forall_coeff_eq {x₁ x₂ y q : R⟦X⟧} {n d : ℕ}
    (hx : ∀ j ≤ d, x₁.coeff j = x₂.coeff j) :
    ∀ j ≤ d, (qPochhammerHom x₁ y q n).coeff j = (qPochhammerHom x₂ y q n).coeff j := fun j hj ↦
  coeff_finset_prod_eq_of_forall_coeff_eq _ _ _ fun _ _ m hm ↦ by
    rw [map_sub, map_sub, hx m (hm.trans hj)]

private lemma coeff_qPochhammerInf_eq_of_forall_coeff_eq {a₁ a₂ q : R⟦X⟧} {d : ℕ}
    (ha : ∀ j ≤ d, a₁.coeff j = a₂.coeff j) :
    ∀ j ≤ d, (qPochhammerInf a₁ q).coeff j = (qPochhammerInf a₂ q).coeff j := fun j hj ↦ by
  rw [coeff_qPochhammerInf, coeff_qPochhammerInf]
  exact coeff_qPochhammer_eq_of_forall_coeff_eq ha j hj

private lemma coeff_qPochhammerHom_eq_zero_of_lt {x y q : R⟦X⟧}
    (hx : x.constantCoeff = 0) (hy : y.constantCoeff = 0) :
    ∀ n d, d < n → (qPochhammerHom x y q n).coeff d = 0 := by
  intro n
  induction n with
  | zero => intro _ hd; omega
  | succ n ih =>
    intro d hd
    rw [qPochhammerHom_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1 + p.2 = d := by simpa using hp
    by_cases hp2 : p.2 = 0
    · simp [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hx, hy]
    · rw [ih p.1 (by omega), zero_mul]

private lemma coeff_mul_qPochhammerHom_eq_zero_of_lt {c x y q : R⟦X⟧}
    (hx : x.constantCoeff = 0) (hy : y.constantCoeff = 0) {n d : ℕ} (hd : d < n) :
    (c * qPochhammerHom x y q n).coeff d = 0 :=
  coeff_mul_eq_zero_of_right_forall_le fun j hj ↦
    coeff_qPochhammerHom_eq_zero_of_lt hx hy n j (lt_of_le_of_lt hj hd)

/-! ### Section 1: Book p. 8 (`LN_p008_qs_01`) -/

section Page8

/-- General 1-parameter LHS term `(-Q; Q)_n / (a; Q)_{n+1} * a^{n+1}`. -/
noncomputable def p008LHSTerm (Q a : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer (-Q) Q n * PowerSeries.invOfUnit (qPochhammer a Q (n + 1)) 1 * a ^ (n + 1)

/-- General 1-parameter LHS series `L(Q, a) = ∑_{n ≥ 0} (-Q; Q)_n / (a; Q)_{n+1} * a^{n+1}`. -/
noncomputable def p008LHSGen (Q a : R⟦X⟧) : R⟦X⟧ :=
  psSum (p008LHSTerm Q a)

/-- General 1-parameter RHS term
`(-a; Q)_n / (a; Q)_{n+1}^2 * a^{n+1} * Q^{n(n+1)/2}`. -/
noncomputable def p008RHSTerm (Q a : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer (-a) Q n * PowerSeries.invOfUnit (qPochhammer a Q (n + 1) ^ 2) 1 *
    (a ^ (n + 1) * Q ^ (n * (n + 1) / 2))

/-- General 1-parameter RHS series `G(Q, a)`. -/
noncomputable def p008RHSGen (Q a : R⟦X⟧) : R⟦X⟧ :=
  psSum (p008RHSTerm Q a)

private lemma coeff_p008LHSTerm_eq_zero_of_lt (Q : R⟦X⟧) {a : R⟦X⟧} (ha : a.constantCoeff = 0)
    (n d : ℕ) (hd : d < n) : (p008LHSTerm Q a n).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt ha (by omega)

private lemma coeff_p008RHSTerm_eq_zero_of_lt (Q : R⟦X⟧) {a : R⟦X⟧} (ha : a.constantCoeff = 0)
    (n d : ℕ) (hd : d < n) : (p008RHSTerm Q a n).coeff d = 0 := by
  rw [show p008RHSTerm Q a n =
      (qPochhammer (-a) Q n * PowerSeries.invOfUnit (qPochhammer a Q (n + 1) ^ 2) 1 *
        Q ^ (n * (n + 1) / 2)) * a ^ (n + 1) by unfold p008RHSTerm; ring]
  exact coeff_mul_pow_eq_zero_of_lt ha (by omega)

private noncomputable def p008AuxTerm (Q a : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer (-Q) Q n * PowerSeries.invOfUnit (qPochhammer (a * Q) Q (n + 1)) 1 * a ^ (n + 1)

private noncomputable def p008Aux (Q a : R⟦X⟧) : R⟦X⟧ :=
  psSum (p008AuxTerm Q a)

private lemma coeff_p008AuxTerm_eq_zero_of_lt (Q : R⟦X⟧) {a : R⟦X⟧} (ha : a.constantCoeff = 0)
    (n d : ℕ) (hd : d < n) : (p008AuxTerm Q a n).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt ha (by omega)

/-- Functional equation for `p008LHSGen`:
`(1 - a)^2 * L(Q, a) = a + a * (1 + a) * L(Q, a * Q)`. -/
theorem p008LHSGen_functional_eq (Q : R⟦X⟧) {a : R⟦X⟧} (ha : a.constantCoeff = 0) :
    (1 - a) ^ 2 * p008LHSGen Q a = a + a * (1 + a) * p008LHSGen Q (a * Q) := by
  have haQ : (a * Q).constantCoeff = 0 := by simp [ha]
  have heq1 : (1 - a) * p008LHSGen Q a = a + a * p008Aux Q a + a * p008LHSGen Q (a * Q) := by
    rw [p008LHSGen, ← psSum_mul_left (1 - a) (coeff_p008LHSTerm_eq_zero_of_lt Q ha),
      psSum_succ (fun n d hd ↦ coeff_mul_eq_zero_of_right_forall_le fun j hj ↦
        coeff_p008LHSTerm_eq_zero_of_lt Q ha n j (by omega))]
    have h0 : (1 - a) * p008LHSTerm Q a 0 = a := by
      unfold p008LHSTerm
      simp only [qPochhammer_zero, zero_add, qPochhammer_one, pow_one, one_mul]
      rw [← mul_assoc, mul_invOfUnit_of_eq_one (by simp [ha]), one_mul]
    rw [h0, p008Aux, p008LHSGen,
      ← psSum_mul_left a (coeff_p008AuxTerm_eq_zero_of_lt Q ha),
      ← psSum_mul_left a (coeff_p008LHSTerm_eq_zero_of_lt Q haQ), add_assoc, ← psSum_add]
    congr 1
    refine psSum_congr fun m ↦ ?_
    unfold p008LHSTerm p008AuxTerm
    have hinv := invOfUnit_one_sub_mul_qPochhammer (Q := Q) ha (m + 1)
    rw [qPochhammer_succ, pow_succ' a (m + 1), mul_pow, pow_succ' Q m]
    linear_combination qPochhammer (-Q) Q m * (1 - -Q * Q ^ m) * (a * a ^ (m + 1)) * hinv
  have heq2 : (1 - a) * p008LHSGen Q a = p008Aux Q a - a * p008LHSGen Q (a * Q) := by
    rw [p008LHSGen, p008Aux, p008LHSGen,
      ← psSum_mul_left (1 - a) (coeff_p008LHSTerm_eq_zero_of_lt Q ha),
      ← psSum_mul_left a (coeff_p008LHSTerm_eq_zero_of_lt Q haQ), ← psSum_sub]
    refine psSum_congr fun n ↦ ?_
    unfold p008LHSTerm p008AuxTerm
    have hinv1 := invOfUnit_one_sub_mul_qPochhammer (Q := Q) ha n
    have hinv2 := invOfUnit_qPochhammer_succ_right (q := Q) haQ n
    rw [mul_pow, pow_succ' Q n]
    linear_combination qPochhammer (-Q) Q n * a ^ (n + 1) * (hinv1 - hinv2)
  linear_combination heq1 - a * heq2

/-- Functional equation for `p008RHSGen`:
`(1 - a)^2 * G(Q, a) = a + a * (1 + a) * G(Q, a * Q)`. -/
theorem p008RHSGen_functional_eq (Q : R⟦X⟧) {a : R⟦X⟧} (ha : a.constantCoeff = 0) :
    (1 - a) ^ 2 * p008RHSGen Q a = a + a * (1 + a) * p008RHSGen Q (a * Q) := by
  have haQ : (a * Q).constantCoeff = 0 := by simp [ha]
  rw [p008RHSGen, ← psSum_mul_left ((1 - a) ^ 2) (coeff_p008RHSTerm_eq_zero_of_lt Q ha),
    psSum_succ (fun n d hd ↦ coeff_mul_eq_zero_of_right_forall_le fun j hj ↦
      coeff_p008RHSTerm_eq_zero_of_lt Q ha n j (by omega))]
  have h0 : (1 - a) ^ 2 * p008RHSTerm Q a 0 = a := by
    unfold p008RHSTerm
    simp only [qPochhammer_zero, zero_add, qPochhammer_one, pow_one,
      Nat.zero_div, pow_zero, mul_one, one_mul]
    rw [← mul_assoc, mul_invOfUnit_of_eq_one (by simp [ha]), one_mul]
  rw [h0, p008RHSGen, ← psSum_mul_left (a * (1 + a)) (coeff_p008RHSTerm_eq_zero_of_lt Q haQ)]
  congr 1
  refine psSum_congr fun m ↦ ?_
  unfold p008RHSTerm
  have hinv : (1 - a) ^ 2 * PowerSeries.invOfUnit (qPochhammer a Q (m + 1 + 1) ^ 2) 1 =
      PowerSeries.invOfUnit (qPochhammer (a * Q) Q (m + 1) ^ 2) 1 := by
    rw [qPochhammer_succ', mul_pow]
    exact mul_invOfUnit_mul_left (by simp [ha])
      (by simp [constantCoeff_qPochhammer_eq_one haQ (m + 1)])
  have htri : (m + 1) * (m + 1 + 1) / 2 = (m + 1) + m * (m + 1) / 2 := by
    have := two_mul_tri (m + 1); have := two_mul_tri m; nlinarith
  rw [htri, pow_add Q, pow_succ' a (m + 1), qPochhammer_succ',
    show -a * Q = -(a * Q) by ring, mul_pow]
  linear_combination qPochhammer (-(a * Q)) Q m * (1 + a) *
    (a * a ^ (m + 1) * (Q ^ (m + 1) * Q ^ (m * (m + 1) / 2))) * hinv

/-- General 1-parameter Page 8 identity over any `CommRing R`. -/
theorem p008_gen (Q : R⟦X⟧) {a : R⟦X⟧} (ha : a.constantCoeff = 0) :
    p008LHSGen Q a = p008RHSGen Q a := by
  let D : R⟦X⟧ → R⟦X⟧ := fun t ↦ p008LHSGen Q t - p008RHSGen Q t
  have hstep : ∀ t : R⟦X⟧, t.constantCoeff = 0 →
      D t = PowerSeries.invOfUnit ((1 - t) ^ 2) 1 * (1 + t) * t * D (t * Q) := fun t ht ↦ by
    have h1t : ((1 - t) ^ 2).constantCoeff = 1 := by simp [ht]
    apply (isUnit_of_constantCoeff_eq_one h1t).mul_left_cancel
    dsimp only [D]
    rw [mul_sub, p008LHSGen_functional_eq Q ht, p008RHSGen_functional_eq Q ht]
    linear_combination -((1 + t) * t * (p008LHSGen Q (t * Q) - p008RHSGen Q (t * Q))) *
      mul_invOfUnit_of_eq_one h1t
  have hiter : ∀ N : ℕ, ∀ t : R⟦X⟧, t.constantCoeff = 0 → ∃ C : R⟦X⟧, D t = C * t ^ N := by
    intro N
    induction N with
    | zero => intro t _; exact ⟨D t, by simp⟩
    | succ N ih =>
      intro t ht
      obtain ⟨C, hC⟩ := ih (t * Q) (by simp [ht])
      exact ⟨PowerSeries.invOfUnit ((1 - t) ^ 2) 1 * (1 + t) * C * Q ^ N, by
        rw [hstep t ht, hC, mul_pow, pow_succ']; ring⟩
  rw [← sub_eq_zero]
  ext d
  obtain ⟨C, hC⟩ := hiter (d + 1) a ha
  change (D a).coeff d = 0
  rw [hC]
  exact coeff_mul_pow_eq_zero_of_lt ha (by omega)

/-- Left-hand side of `LN_p008_qs_01`:
`∑_{n ≥ 0} (-X^2; X^2)_n / (X; X^2)_{n+1} * X^{n+1}`. -/
noncomputable def p008SeriesLHS (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦
    qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 * X ^ (n + 1)

/-- Right-hand side of `LN_p008_qs_01`:
`∑_{n ≥ 0} (-X; X^2)_n / (X; X^2)_{n+1}^2 * X^{(n+1)^2}`. -/
noncomputable def p008SeriesRHS (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦
    qPochhammer (-(X : R⟦X⟧)) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) ^ 2) 1 *
      X ^ ((n + 1) * (n + 1))

/-- Catalog ID: LN_p008_qs_01 -/
theorem p008_qs_01 : p008SeriesLHS R = p008SeriesRHS R := by
  have hR : p008SeriesRHS R = p008RHSGen ((X : R⟦X⟧) ^ 2) X :=
    psSum_congr fun n ↦ by
      unfold p008RHSTerm
      rw [← pow_mul, ← pow_add]
      congr 2
      have := two_mul_tri n; nlinarith
  rw [hR]
  exact p008_gen ((X : R⟦X⟧) ^ 2) (by simp)

end Page8

/-! ### Section 2: Book p. 26 (`LN_p026_qs_01`) -/

section Page26

private lemma invOfUnit_qPochhammer_succ_mul {q : R⟦X⟧} (hq : q.constantCoeff = 0) (k : ℕ) :
    (1 - q ^ (k + 1)) * PowerSeries.invOfUnit (qPochhammer q q (k + 1)) 1 =
      PowerSeries.invOfUnit (qPochhammer q q k) 1 := by
  rw [pow_succ']
  exact invOfUnit_qPochhammer_succ_right hq k

/-- Alternating antidiagonal sum `A(q, N) = ∑_{k ≤ N} (-1)^k / ((q; q)_k (q; q)_{N - k})`. -/
private noncomputable def altAntidiag (q : R⟦X⟧) (N : ℕ) : R⟦X⟧ :=
  ∑ k ∈ Finset.range (N + 1),
    (-1 : R⟦X⟧) ^ k * PowerSeries.invOfUnit (qPochhammer q q k) 1 *
      PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1

/-- Two-step recurrence `(1 - q^{M+2}) * A(q, M + 2) = A(q, M)` over any `CommRing R`. -/
private lemma altAntidiag_step {q : R⟦X⟧} (hq : q.constantCoeff = 0) (M : ℕ) :
    (1 - q ^ (M + 2)) * altAntidiag q (M + 2) = altAntidiag q M := by
  let I : ℕ → R⟦X⟧ := fun k ↦ PowerSeries.invOfUnit (qPochhammer q q k) 1
  have hI : ∀ k, (1 - q ^ (k + 1)) * I (k + 1) = I k := invOfUnit_qPochhammer_succ_mul hq
  change (1 - q ^ (M + 2)) * ∑ k ∈ Finset.range (M + 2 + 1), (-1 : R⟦X⟧) ^ k * I k * I (M + 2 - k) =
    ∑ k ∈ Finset.range (M + 1), (-1 : R⟦X⟧) ^ k * I k * I (M - k)
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k hk ↦ (show
      (1 - q ^ (M + 2)) * ((-1 : R⟦X⟧) ^ k * I k * I (M + 2 - k)) =
      (-1 : R⟦X⟧) ^ k * ((1 - q ^ k) * I k) * I (M + 2 - k) +
      (-1 : R⟦X⟧) ^ k * q ^ k * I k * ((1 - q ^ (M + 2 - k)) * I (M + 2 - k)) by
    have hpow : q ^ k * q ^ (M + 2 - k) = q ^ (M + 2) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    linear_combination (-1 : R⟦X⟧) ^ k * I k * I (M + 2 - k) * hpow),
    Finset.sum_add_distrib]
  have hsum1 : ∑ k ∈ Finset.range (M + 2 + 1),
      (-1 : R⟦X⟧) ^ k * ((1 - q ^ k) * I k) * I (M + 2 - k) =
      ∑ j ∈ Finset.range (M + 1 + 1), (-1 : R⟦X⟧) ^ (j + 1) * I j * I (M + 1 - j) := by
    rw [Finset.sum_range_succ']; simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hI j, show M + 2 - (j + 1) = M + 1 - j by omega]
  have hsum2 : ∑ k ∈ Finset.range (M + 2 + 1),
      (-1 : R⟦X⟧) ^ k * q ^ k * I k * ((1 - q ^ (M + 2 - k)) * I (M + 2 - k)) =
      ∑ k ∈ Finset.range (M + 1 + 1), (-1 : R⟦X⟧) ^ k * q ^ k * I k * I (M + 1 - k) := by
    rw [Finset.sum_range_succ]; simp only [Nat.sub_self, pow_zero, sub_self, zero_mul, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hle : k ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show M + 2 - k = (M + 1 - k) + 1 by omega, hI (M + 1 - k)]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ ↦ show
      (-1 : R⟦X⟧) ^ (k + 1) * I k * I (M + 1 - k) + (-1 : R⟦X⟧) ^ k * q ^ k * I k * I (M + 1 - k) =
      (-1 : R⟦X⟧) ^ (k + 1) * ((1 - q ^ k) * I k) * I (M + 1 - k) by rw [pow_succ]; ring,
    Finset.sum_range_succ']
  simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hI j, show M + 1 - (j + 1) = M - j by omega,
    show (-1 : R⟦X⟧) ^ (j + 1 + 1) = (-1 : R⟦X⟧) ^ j by rw [pow_succ, pow_succ]; ring]

private lemma altAntidiag_even {q : R⟦X⟧} (hq : q.constantCoeff = 0) (m : ℕ) :
    altAntidiag q (2 * m) = PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) m) 1 := by
  induction m with
  | zero => simp [altAntidiag, invOfUnit_one_eq_one]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    apply (isUnit_of_constantCoeff_eq_one (u := 1 - q ^ (2 * m + 2)) (by simp [hq])).mul_left_cancel
    rw [altAntidiag_step hq (2 * m), ih,
      show q ^ (2 * m + 2) = (q ^ 2) ^ (m + 1) from pow_mul q 2 (m + 1)]
    exact (invOfUnit_qPochhammer_succ_mul (by simp [hq]) m).symm

private lemma altAntidiag_odd {q : R⟦X⟧} (hq : q.constantCoeff = 0) (m : ℕ) :
    altAntidiag q (2 * m + 1) = 0 := by
  induction m with
  | zero => simp [altAntidiag, Finset.sum_range_succ, invOfUnit_one_eq_one]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]
    apply (isUnit_of_constantCoeff_eq_one (u := 1 - q ^ (2 * m + 1 + 2)) (by simp [hq])).mul_left_cancel
    rw [altAntidiag_step hq (2 * m + 1), ih, mul_zero]

/-- Left-hand side series factor of `LN_p026_qs_01`:
`∑_{n ≥ 0} X^{2 n^2 + n} / (X^2; X^2)_n`. -/
noncomputable def p026SeriesLHS (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 * X ^ (2 * n * n + n)

/-- Right-hand side of `LN_p026_qs_01`:
`∑_{n ≥ 0} (-1)^n X^{n(n+1)/2} / (X^2; X^2)_n`. -/
noncomputable def p026SeriesRHS (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦
    (-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
      X ^ (n * (n + 1) / 2)

private lemma coeff_p026RHSTerm_eq_zero_of_lt (n d : ℕ) (hd : d < n) :
    ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
      X ^ (n * (n + 1) / 2)).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt (by simp) (by have := two_mul_tri n; nlinarith)

/-- Catalog ID: LN_p026_qs_01 -/
theorem p026_qs_01 :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) * p026SeriesLHS R = p026SeriesRHS R := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := by simp
  have hnegX : (-(X : R⟦X⟧)).constantCoeff = 0 := by simp
  apply (isUnit_qPochhammerInf hnegX).mul_left_cancel
  rw [← mul_assoc, mul_comm (qPochhammerInf (-X) X), euler_odd_distinct R, one_mul,
    p026SeriesRHS, ← psSum_mul_left (qPochhammerInf (-(X : R⟦X⟧)) X) coeff_p026RHSTerm_eq_zero_of_lt]
  have hterm : ∀ n : ℕ,
      qPochhammerInf (-(X : R⟦X⟧)) X *
        ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 *
          X ^ (n * (n + 1) / 2)) =
      psSum fun m ↦
        (-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
          X ^ ((n + m) * (n + m + 1) / 2) := fun n ↦ by
    have hcc1 : (qPochhammer (X : R⟦X⟧) X n).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hX n
    have hcc2 : (qPochhammer (-(X : R⟦X⟧)) X n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hnegX n
    have hcancel : qPochhammerInf (-(X : R⟦X⟧)) X *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 =
        qPochhammerInf (-(X : R⟦X⟧) * X ^ n) X *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 := by
      rw [qPochhammerInf_eq_qPochhammer_mul_shift hX n, ← qPochhammer_neg_mul,
        ← invOfUnit_mul_invOfUnit hcc1 hcc2]
      linear_combination qPochhammerInf (-X * X ^ n) X *
        PowerSeries.invOfUnit (qPochhammer X X n) 1 * mul_invOfUnit_of_eq_one hcc2
    have hz : (-(X : R⟦X⟧) * X ^ n).constantCoeff = 0 := by simp
    rw [show qPochhammerInf (-X) X * ((-1 : R⟦X⟧) ^ n *
          PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 * X ^ (n * (n + 1) / 2)) =
        ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer X X n) 1 * X ^ (n * (n + 1) / 2)) *
          qPochhammerInf (-X * X ^ n) X by
        linear_combination (-1 : R⟦X⟧) ^ n * X ^ (n * (n + 1) / 2) * hcancel,
      ← euler_qBinom_alt (R := R) hX hz,
      ← psSum_mul_left _ (fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun m ↦ ?_
    have hnegm : (-(X : R⟦X⟧) * X ^ n) ^ m = (-1 : R⟦X⟧) ^ m * X ^ (m * (n + 1)) := by
      rw [show -(X : R⟦X⟧) * X ^ n = (-1 : R⟦X⟧) * X ^ (n + 1) by rw [pow_succ']; ring,
        mul_pow, ← pow_mul, mul_comm (n + 1) m]
    have hsign : (-1 : R⟦X⟧) ^ m * (-1 : R⟦X⟧) ^ m = 1 := by rw [← mul_pow]; norm_num
    have hexp : n * (n + 1) / 2 + m * (m - 1) / 2 + m * (n + 1) =
        (n + m) * (n + m + 1) / 2 := by
      have h1 := two_mul_tri n; have h2 := two_mul_triPred m; have h3 := two_mul_tri (n + m)
      rcases m with _ | m
      · simp
      · simp only [Nat.add_sub_cancel] at h2 ⊢; nlinarith
    rw [hnegm, ← hexp, pow_add, pow_add]
    linear_combination (-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer X X n) 1 *
      PowerSeries.invOfUnit (qPochhammer X X m) 1 *
      (X ^ (n * (n + 1) / 2) * X ^ (m * (m - 1) / 2) * X ^ (m * (n + 1))) * hsign
  rw [psSum_congr hterm]
  ext d
  rw [p026SeriesLHS, coeff_psSum, coeff_psSum, map_sum, map_sum]
  simp_rw [coeff_psSum, map_sum]
  let F : ℕ → ℕ → R := fun n m ↦
    ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
      X ^ ((n + m) * (n + m + 1) / 2)).coeff d
  have hdiag : ∑ n ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1), F n m =
      ∑ N ∈ Finset.range (d + 1),
        (altAntidiag (X : R⟦X⟧) N * X ^ (N * (N + 1) / 2)).coeff d := by
    have hRHS_eq : ∀ N : ℕ, (altAntidiag (X : R⟦X⟧) N * X ^ (N * (N + 1) / 2)).coeff d =
        ∑ n ∈ Finset.range (N + 1), F n (N - n) := fun N ↦ by
      rw [altAntidiag, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun n hn ↦ by
        dsimp only [F]; rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    simp_rw [hRHS_eq]
    rw [← Finset.sum_product', Finset.sum_sigma',
      ← Finset.sum_subset (Finset.filter_subset (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ d) _) fun p hp hnot ↦
        coeff_mul_pow_eq_zero_of_lt hX (by
          simp only [Finset.mem_filter, not_and, not_le] at hnot
          have := two_mul_tri (p.1 + p.2); have := hnot hp; nlinarith)]
    symm
    refine Finset.sum_nbij' (fun s ↦ (s.2, s.1 - s.2)) (fun p ↦ ⟨p.1 + p.2, p.1⟩)
      (fun s hs ↦ by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_product] at hs ⊢; omega)
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_sigma] at hp ⊢; omega)
      (fun s hs ↦ by
        rcases s with ⟨N, n⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
      (fun p _ ↦ Prod.ext rfl (by dsimp; omega))
      (fun _ _ ↦ rfl)
  change _ = ∑ n ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1), F n m
  rw [hdiag]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1)) Even,
    Finset.sum_eq_zero (s := (Finset.range (d + 1)).filter (fun N ↦ ¬Even N)) fun N hN ↦ by
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hN).2
      rw [altAntidiag_odd hX m, zero_mul, map_zero], add_zero,
    ← Finset.sum_subset (Finset.filter_subset (fun k ↦ 2 * k ≤ d) (Finset.range (d + 1)))
      fun k hk hnot ↦ coeff_mul_pow_eq_zero_of_lt hX (by
        simp only [Finset.mem_filter, not_and, not_le] at hnot; have := hnot hk; nlinarith)]
  symm
  refine Finset.sum_nbij' (fun k ↦ 2 * k) (fun N ↦ N / 2)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨by omega, ⟨k, by omega⟩⟩)
    (fun N hN ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hN ⊢; omega)
    (fun k _ ↦ by omega)
    (fun N hN ↦ by obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hN).2; omega)
    (fun k _ ↦ by
      rw [altAntidiag_even hX k]
      congr 3
      have := two_mul_tri (2 * k); nlinarith)

end Page26

/-! ### Section 3: Book p. 27 — Ramanujan's Bilateral `₁ψ₁` Summation (`LN_p027_qs_1psi1`) -/

section Ramanujan1Psi1

/-- Nonnegative-index term `(a; q)_n / (b; q)_n * z^n` of Ramanujan's bilateral `₁ψ₁` series. -/
noncomputable def bilat1Psi1PosTerm (a b q z : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer b q n) 1 * z ^ n

/-- Shifted negative-index term (index `n = -(j + 1)`) of Ramanujan's bilateral `₁ψ₁` series:
`((a; q)_{-(j+1)} / (b; q)_{-(j+1)}) * z^{-(j+1)} = (∏_{k ≤ j} (w - r * q^k)) / (c; q)_{j+1}`,
where `q = a * z * r`, `b = a * z * w`, `c = q / a = z * r`, `w = b / (a * z)`, `r = q / (a * z)`. -/
noncomputable def bilat1Psi1NegTerm (r q c w : R⟦X⟧) (j : ℕ) : R⟦X⟧ :=
  qPochhammerHom w r q (j + 1) * PowerSeries.invOfUnit (qPochhammer c q (j + 1)) 1

/-- Ramanujan's bilateral `₁ψ₁` series in division-free parameters `(a, r, z, w)`
(with `q = a * z * r`, `b = a * z * w`, `q / a = z * r`, `b / (a * z) = w`, `q / (a * z) = r`). -/
noncomputable def bilat1Psi1 (a r z w : R⟦X⟧) : R⟦X⟧ :=
  psSum (bilat1Psi1PosTerm a (a * z * w) (a * z * r) z) +
    psSum (bilat1Psi1NegTerm r (a * z * r) (z * r) w)

private lemma coeff_bilat1Psi1PosTerm_eq_zero_of_lt (a b q : R⟦X⟧) {z : R⟦X⟧}
    (hz : z.constantCoeff = 0) (n d : ℕ) (hd : d < n) :
    (bilat1Psi1PosTerm a b q z n).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt hz hd

private lemma coeff_bilat1Psi1NegTerm_eq_zero_of_lt (r c : R⟦X⟧) {q w : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hw : w.constantCoeff = 0) (j d : ℕ) (hd : d < j) :
    (bilat1Psi1NegTerm r q c w j).coeff d = 0 := by
  rw [show bilat1Psi1NegTerm r q c w j =
      ((w - r) * PowerSeries.invOfUnit (qPochhammer c q (j + 1)) 1) *
        qPochhammerHom w (r * q) q j by unfold bilat1Psi1NegTerm; rw [qPochhammerHom_succ']; ring]
  exact coeff_mul_qPochhammerHom_eq_zero_of_lt hw (by simp [hq]) hd

private lemma qPochhammerHom_mul_left_shift (w r q : R⟦X⟧) (n : ℕ) :
    qPochhammerHom (w * q) r q (n + 1) = (w * q - r) * q ^ n * qPochhammerHom w r q n := by
  rw [qPochhammerHom_succ', mul_comm w q, mul_comm r q, qPochhammerHom_scale]; ring

/-- Auxiliary bilateral series `T̃(a, r, z, w)` used to prove the 1st-order `q`-difference
equation for `bilat1Psi1`. -/
private noncomputable def bilat1Psi1Aux (a r z w : R⟦X⟧) : R⟦X⟧ :=
  let q := a * z * r
  let b := a * z * w
  a * z * psSum (bilat1Psi1PosTerm a (b * q) q (q * z)) +
    ((b - 1) * PowerSeries.invOfUnit (1 - z * r) 1 +
      psSum fun j ↦ (b - 1) * qPochhammerHom w r q (j + 1) *
        PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1)

private lemma invOfUnit_qPochhammer_succ_left_cancel {b q : R⟦X⟧}
    (hb : b.constantCoeff = 0) (n : ℕ) :
    (1 - b) * PowerSeries.invOfUnit (qPochhammer b q n) 1 =
      (1 - b * q ^ n) * PowerSeries.invOfUnit (qPochhammer (b * q) q n) 1 := by
  rw [← invOfUnit_qPochhammer_succ_right hb n, ← invOfUnit_one_sub_mul_qPochhammer hb n]; ring

/-- First-order `q`-difference equation for `bilat1Psi1` in `w`:
`(1 - w) * (1 - a * z * w) * bilat1Psi1 a r z w = (1 - z * w) * bilat1Psi1 a r z (w * q)`. -/
theorem bilat1Psi1_functional_eq (a r : R⟦X⟧) {z w : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0) :
    let q := a * z * r
    (1 - w) * (1 - a * z * w) * bilat1Psi1 a r z w =
      (1 - z * w) * bilat1Psi1 a r z (w * q) := by
  intro q
  set b : R⟦X⟧ := a * z * w
  have hq : q.constantCoeff = 0 := by simp [q, hz]
  have hb : b.constantCoeff = 0 := by simp [b, hz]
  have hzr : (z * r).constantCoeff = 0 := by simp [hz]
  have hwq : (w * q).constantCoeff = 0 := by simp [hw]
  have hqz : (q * z).constantCoeff = 0 := by simp [hz]
  have hbwq : a * z * (w * q) = b * q := by simp only [b]; ring
  have hqr : b * r = w * q := by simp only [b, q]; ring
  have hbzr : b * (z * r) = z * w * q := by simp only [b, q]; ring
  have haux_ord : ∀ j d, d < j →
      ((b - 1) * qPochhammerHom w r q (j + 1) *
        PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1).coeff d = 0 := fun j d hd ↦ by
    rw [show (b - 1) * qPochhammerHom w r q (j + 1) *
          PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1 =
        ((b - 1) * (w - r) * PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1) *
          qPochhammerHom w (r * q) q j by rw [qPochhammerHom_succ']; ring]
    exact coeff_mul_qPochhammerHom_eq_zero_of_lt hw (by simp [hq]) hd
  -- Equation 1: (1 - b) * S(w) = S(w * q) - w * T̃(w)
  have heq1 : (1 - b) * bilat1Psi1 a r z w =
      bilat1Psi1 a r z (w * q) - w * bilat1Psi1Aux a r z w := by
    have hpos1 : (1 - b) * psSum (bilat1Psi1PosTerm a b q z) =
        psSum (bilat1Psi1PosTerm a (b * q) q z) -
          w * (a * z * psSum (bilat1Psi1PosTerm a (b * q) q (q * z))) := by
      rw [← psSum_mul_left (1 - b) (coeff_bilat1Psi1PosTerm_eq_zero_of_lt a b q hz),
        ← mul_assoc w (a * z),
        ← psSum_mul_left (w * (a * z)) (coeff_bilat1Psi1PosTerm_eq_zero_of_lt a (b * q) q hqz),
        ← psSum_sub]
      refine psSum_congr fun n ↦ ?_
      unfold bilat1Psi1PosTerm
      rw [mul_pow]
      have hcancel := invOfUnit_qPochhammer_succ_left_cancel (q := q) hb n
      have hbw : b = w * (a * z) := by simp only [b]; ring
      linear_combination qPochhammer a q n * z ^ n * hcancel -
        qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer (b * q) q n) 1 *
          q ^ n * z ^ n * hbw
    have hneg1 : (1 - b) * psSum (bilat1Psi1NegTerm r q (z * r) w) =
        psSum (bilat1Psi1NegTerm r q (z * r) (w * q)) -
          w * ((b - 1) * PowerSeries.invOfUnit (1 - z * r) 1 +
            psSum fun j ↦ (b - 1) * qPochhammerHom w r q (j + 1) *
              PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1) := by
      rw [psSum_succ (coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hw),
        psSum_succ (coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hwq), mul_add, mul_add]
      have h0 : (1 - b) * bilat1Psi1NegTerm r q (z * r) w 0 =
          bilat1Psi1NegTerm r q (z * r) (w * q) 0 -
            w * ((b - 1) * PowerSeries.invOfUnit (1 - z * r) 1) := by
        simp only [bilat1Psi1NegTerm, zero_add, qPochhammerHom, Finset.prod_range_one, pow_zero,
          mul_one, qPochhammer_one]
        linear_combination PowerSeries.invOfUnit (1 - z * r) 1 * hqr
      have hrest : (1 - b) * psSum (fun j ↦ bilat1Psi1NegTerm r q (z * r) w (j + 1)) =
          psSum (fun j ↦ bilat1Psi1NegTerm r q (z * r) (w * q) (j + 1)) -
            w * psSum (fun j ↦ (b - 1) * qPochhammerHom w r q (j + 1) *
              PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1) := by
        rw [← psSum_mul_left (1 - b) (fun j d hd ↦
              coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hw (j + 1) d (by omega)),
          ← psSum_mul_left w haux_ord, ← psSum_sub]
        refine psSum_congr fun j ↦ ?_
        unfold bilat1Psi1NegTerm
        rw [qPochhammerHom_succ, qPochhammerHom_mul_left_shift]
        linear_combination q ^ (j + 1) * qPochhammerHom w r q (j + 1) *
          PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1 * hqr
      linear_combination h0 + hrest
    dsimp only [bilat1Psi1, bilat1Psi1Aux]
    rw [hbwq]
    linear_combination hpos1 + hneg1
  -- Equation 2: (1 - b) * S(w) = z * S(w * q) - T̃(w)
  have heq2 : (1 - b) * bilat1Psi1 a r z w =
      z * bilat1Psi1 a r z (w * q) - bilat1Psi1Aux a r z w := by
    have hpos2 : (1 - b) * psSum (bilat1Psi1PosTerm a b q z) =
        (1 - b) + (z * psSum (bilat1Psi1PosTerm a (b * q) q z) -
          a * z * psSum (bilat1Psi1PosTerm a (b * q) q (q * z))) := by
      rw [psSum_succ (coeff_bilat1Psi1PosTerm_eq_zero_of_lt a b q hz), mul_add,
        show (1 - b) * bilat1Psi1PosTerm a b q z 0 = 1 - b by
          simp [bilat1Psi1PosTerm, invOfUnit_one_eq_one]]
      congr 1
      rw [← psSum_mul_left (1 - b) (fun n d hd ↦
            coeff_bilat1Psi1PosTerm_eq_zero_of_lt a b q hz (n + 1) d (by omega)),
        ← psSum_mul_left z (coeff_bilat1Psi1PosTerm_eq_zero_of_lt a (b * q) q hz),
        ← psSum_mul_left (a * z) (coeff_bilat1Psi1PosTerm_eq_zero_of_lt a (b * q) q hqz),
        ← psSum_sub]
      refine psSum_congr fun m ↦ ?_
      unfold bilat1Psi1PosTerm
      rw [qPochhammer_succ, pow_succ' z, mul_pow]
      linear_combination qPochhammer a q m * (1 - a * q ^ m) * (z * z ^ m) *
        invOfUnit_one_sub_mul_qPochhammer (Q := q) hb m
    have hneg2 : (1 - b) + (1 - b) * psSum (bilat1Psi1NegTerm r q (z * r) w) =
        z * psSum (bilat1Psi1NegTerm r q (z * r) (w * q)) -
          ((b - 1) * PowerSeries.invOfUnit (1 - z * r) 1 +
            psSum fun j ↦ (b - 1) * qPochhammerHom w r q (j + 1) *
              PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1) := by
      rw [psSum_succ (coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hwq), mul_add]
      have h0 : 1 - b = z * bilat1Psi1NegTerm r q (z * r) (w * q) 0 -
          (b - 1) * PowerSeries.invOfUnit (1 - z * r) 1 := by
        simp only [bilat1Psi1NegTerm, zero_add, qPochhammerHom, Finset.prod_range_one, pow_zero,
          mul_one, qPochhammer_one]
        linear_combination -(1 - b) * mul_invOfUnit_of_eq_one (u := 1 - z * r) (by simp [hz]) +
          PowerSeries.invOfUnit (1 - z * r) 1 * hbzr
      have hrest : (1 - b) * psSum (bilat1Psi1NegTerm r q (z * r) w) =
          z * psSum (fun j ↦ bilat1Psi1NegTerm r q (z * r) (w * q) (j + 1)) -
            psSum (fun j ↦ (b - 1) * qPochhammerHom w r q (j + 1) *
              PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1) := by
        rw [← psSum_mul_left (1 - b) (coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hw),
          ← psSum_mul_left z (fun j d hd ↦
            coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hwq (j + 1) d (by omega)),
          ← psSum_sub]
        refine psSum_congr fun j ↦ ?_
        unfold bilat1Psi1NegTerm
        rw [qPochhammerHom_mul_left_shift]
        have hinv := invOfUnit_qPochhammer_succ_right (q := q) hzr (j + 1)
        linear_combination -(1 - b) * qPochhammerHom w r q (j + 1) * hinv +
          q ^ (j + 1) * qPochhammerHom w r q (j + 1) *
            PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1 * hbzr
      linear_combination h0 + hrest
    dsimp only [bilat1Psi1, bilat1Psi1Aux]
    rw [hbwq]
    linear_combination hpos2 + hneg2
  linear_combination heq1 - w * heq2

/-- The cleared-denominator bilateral `₁ψ₁` product `F(a, r, z, w)`. -/
private noncomputable def bilat1Psi1Cleared (a r z w : R⟦X⟧) : R⟦X⟧ :=
  let q := a * z * r
  qPochhammerInf (a * z * w) q * qPochhammerInf (z * r) q *
    qPochhammerInf z q * qPochhammerInf w q * bilat1Psi1 a r z w

private lemma bilat1Psi1Cleared_step (a r : R⟦X⟧) {z w : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0) :
    bilat1Psi1Cleared a r z w = (1 - z * w) * bilat1Psi1Cleared a r z (w * (a * z * r)) := by
  set q := a * z * r
  have hq : q.constantCoeff = 0 := by simp [q, hz]
  dsimp only [bilat1Psi1Cleared]
  rw [qPochhammerInf_shift (a := a * z * w) hq, mul_assoc (a * z) w q,
    qPochhammerInf_shift (a := w) hq]
  linear_combination qPochhammerInf (a * z * (w * q)) q * qPochhammerInf (z * r) q *
    qPochhammerInf z q * qPochhammerInf (w * q) q * bilat1Psi1_functional_eq a r hz hw

private lemma bilat1Psi1Cleared_eq_mul_zero (a r : R⟦X⟧) {z w : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0) :
    bilat1Psi1Cleared a r z w =
      qPochhammerInf (z * w) (a * z * r) * bilat1Psi1Cleared a r z 0 := by
  set q := a * z * r
  have hq : q.constantCoeff = 0 := by simp [q, hz]
  have hiter : ∀ N : ℕ, ∀ w' : R⟦X⟧, w'.constantCoeff = 0 →
      bilat1Psi1Cleared a r z w' =
        qPochhammer (z * w') q N * bilat1Psi1Cleared a r z (w' * q ^ N) := by
    intro N
    induction N with
    | zero => intro _ _; simp
    | succ N ih =>
      intro w' hw'
      rw [bilat1Psi1Cleared_step a r hz hw', ih (w' * q) (by simp [hw']),
        show z * (w' * q) = z * w' * q by ring,
        show w' * q * q ^ N = w' * q ^ (N + 1) by rw [pow_succ']; ring,
        ← mul_assoc, ← qPochhammer_succ']
  ext d
  set N := d + 1
  rw [hiter N w hw]
  have hwN : ∀ j ≤ d, (w * q ^ N).coeff j = (0 : R⟦X⟧).coeff j := fun j hj ↦ by
    rw [map_zero]; exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
  have hazwN : ∀ j ≤ d, (a * z * (w * q ^ N)).coeff j = (0 : R⟦X⟧).coeff j := fun j hj ↦ by
    rw [map_zero, show a * z * (w * q ^ N) = (a * z * w) * q ^ N by ring]
    exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
  refine coeff_mul_eq_of_forall_coeff_eq
    (fun _ hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)) fun j hj ↦ ?_
  unfold bilat1Psi1Cleared
  refine coeff_mul_eq_of_forall_coeff_eq ?_ ?_
  · intro k hk
    refine coeff_mul_eq_of_forall_coeff_eq ?_
      (fun l hl ↦ coeff_qPochhammerInf_eq_of_forall_coeff_eq hwN l (hl.trans (hk.trans hj)))
    intro l hl
    refine coeff_mul_eq_of_forall_coeff_eq ?_ (fun _ _ ↦ rfl)
    intro m hm
    exact coeff_mul_eq_of_forall_coeff_eq
      (fun i hi ↦ by
        rw [mul_zero]
        exact coeff_qPochhammerInf_eq_of_forall_coeff_eq hazwN i
          (hi.trans (hm.trans (hl.trans (hk.trans hj)))))
      (fun _ _ ↦ rfl)
  · intro k hk
    unfold bilat1Psi1
    rw [map_add, map_add]
    congr 1 <;> rw [coeff_psSum, coeff_psSum, map_sum, map_sum] <;>
      refine Finset.sum_congr rfl fun n _ ↦ ?_
    · unfold bilat1Psi1PosTerm
      refine coeff_mul_eq_of_forall_coeff_eq (fun l hl ↦
        coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun m hm ↦ by
          rw [mul_zero]
          exact coeff_invOfUnit_eq_of_forall_coeff_eq
            (constantCoeff_qPochhammer_eq_one (by simp [hz]) n)
            (constantCoeff_qPochhammer_eq_one (by simp) n)
            (coeff_qPochhammer_eq_of_forall_coeff_eq hazwN)
            m (hm.trans (hl.trans (hk.trans hj))))
        (fun _ _ ↦ rfl)
    · unfold bilat1Psi1NegTerm
      exact coeff_mul_eq_of_forall_coeff_eq
        (fun l hl ↦ coeff_qPochhammerHom_eq_of_forall_coeff_eq hwN l (hl.trans (hk.trans hj)))
        (fun _ _ ↦ rfl)

/-- Evaluation of `bilat1Psi1Cleared` at `w = r * q` via the `q`-binomial theorem. -/
private lemma bilat1Psi1Cleared_at_r_mul_q (a r : R⟦X⟧) {z : R⟦X⟧} (hz : z.constantCoeff = 0) :
    let q := a * z * r
    bilat1Psi1Cleared a r z (r * q) =
      qPochhammerInf q q * qPochhammerInf (z * (r * q)) q *
        qPochhammerInf (a * z) q * qPochhammerInf r q := by
  intro q
  have hq : q.constantCoeff = 0 := by simp [q, hz]
  have hrq : (r * q).constantCoeff = 0 := by simp [hq]
  have hazrq : a * z * (r * q) = q ^ 2 := by simp only [q]; ring
  have hneg_rq : psSum (bilat1Psi1NegTerm r q (z * r) (r * q)) =
      -(r * (1 - q)) * PowerSeries.invOfUnit (1 - z * r) 1 := by
    rw [psSum_succ (coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hrq),
      psSum_congr (g := fun _ ↦ 0) fun j ↦ by
        simp [bilat1Psi1NegTerm, qPochhammerHom_succ'],
      show psSum (fun _ ↦ (0 : R⟦X⟧)) = 0 by ext d; simp [coeff_psSum], add_zero]
    simp only [bilat1Psi1NegTerm, zero_add, qPochhammerHom, Finset.prod_range_one, pow_zero,
      mul_one, qPochhammer_one]
    ring
  set S1 : R⟦X⟧ := psSum fun n ↦
    qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 * z ^ n
  have hS1_ord : ∀ n d, d < n →
      (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 * z ^ n).coeff d = 0 :=
    fun _ _ hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd
  have hkey : (1 - z * r) * S1 - r = (1 - r) * qBinomSeries a q z := by
    have hdiff : S1 - qBinomSeries a q z = z * r * S1 - r * (qBinomSeries a q z - 1) := by
      have hqb_succ : qBinomSeries a q z - 1 = psSum fun n ↦ qBinomTerm a q z (n + 1) := by
        rw [qBinomSeries, psSum_succ (coeff_qBinomTerm_eq_zero_of_lt a q hz),
          show qBinomTerm a q z 0 = 1 by simp [qBinomTerm, invOfUnit_one_eq_one]]; ring
      rw [hqb_succ, qBinomSeries, ← psSum_sub, ← psSum_mul_left (z * r) hS1_ord,
        ← psSum_mul_left r (fun n d hd ↦ coeff_qBinomTerm_eq_zero_of_lt a q hz (n + 1) d (by omega)),
        ← psSum_sub]
      refine psSum_congr fun n ↦ ?_
      unfold qBinomTerm
      rw [qPochhammer_succ a q n, pow_succ' z n]
      have hinv := invOfUnit_qPochhammer_succ_right (q := q) hq n
      have hq_def : q = a * z * r := rfl
      linear_combination qPochhammer a q n * z ^ n * hinv +
        qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 *
          q ^ n * z ^ n * hq_def
    linear_combination hdiff
  have hpos_rq : psSum (bilat1Psi1PosTerm a (q ^ 2) q z) = (1 - q) * S1 := by
    rw [← psSum_mul_left (1 - q) hS1_ord]
    refine psSum_congr fun n ↦ ?_
    unfold bilat1Psi1PosTerm
    have hinv := invOfUnit_one_sub_mul_qPochhammer (a := q) (Q := q) hq n
    rw [← sq] at hinv
    linear_combination -qPochhammer a q n * z ^ n * hinv
  have hS_comb : (1 - z * r) * bilat1Psi1 a r z (r * q) =
      (1 - q) * (1 - r) * qBinomSeries a q z := by
    unfold bilat1Psi1
    rw [hazrq, hpos_rq, hneg_rq]
    linear_combination (1 - q) * hkey -
      r * (1 - q) * mul_invOfUnit_of_eq_one (u := 1 - z * r) (by simp [hz])
  dsimp only [bilat1Psi1Cleared]
  rw [hazrq, qPochhammerInf_shift (a := z * r) hq, mul_assoc z r q]
  have hq_s : qPochhammerInf q q = (1 - q) * qPochhammerInf (q ^ 2) q := by
    rw [qPochhammerInf_shift hq, sq]
  have hr_s : qPochhammerInf r q = (1 - r) * qPochhammerInf (r * q) q := qPochhammerInf_shift hq
  linear_combination
    qPochhammerInf (q ^ 2) q * qPochhammerInf (z * (r * q)) q * qPochhammerInf z q *
        qPochhammerInf (r * q) q * hS_comb +
      ((1 - q) * qPochhammerInf (q ^ 2) q) * qPochhammerInf (z * (r * q)) q *
        ((1 - r) * qPochhammerInf (r * q) q) * qBinom_mul_qPochhammerInf a hq hz -
      qPochhammerInf (z * (r * q)) q * qPochhammerInf (a * z) q *
        ((1 - r) * qPochhammerInf (r * q) q) * hq_s -
      qPochhammerInf q q * qPochhammerInf (z * (r * q)) q * qPochhammerInf (a * z) q * hr_s

/-- **Ramanujan's Bilateral `₁ψ₁` Summation** (cleared-denominator master form over any
`CommRing R`, with `q = a * z * r` and `b = a * z * w`):
`(a z w; q)_∞ (z r; q)_∞ (z; q)_∞ (w; q)_∞ * ₁ψ₁(a; a z w; q, z)
  = (q; q)_∞ (z w; q)_∞ (a z; q)_∞ (r; q)_∞`. -/
theorem ramanujan_1psi1_cleared (a r : R⟦X⟧) {z w : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0) :
    let q := a * z * r
    qPochhammerInf (a * z * w) q * qPochhammerInf (z * r) q *
        qPochhammerInf z q * qPochhammerInf w q * bilat1Psi1 a r z w =
      qPochhammerInf q q * qPochhammerInf (z * w) q *
        qPochhammerInf (a * z) q * qPochhammerInf r q := by
  intro q
  have hF0 : bilat1Psi1Cleared a r z 0 =
      qPochhammerInf q q * qPochhammerInf (a * z) q * qPochhammerInf r q := by
    apply (isUnit_qPochhammerInf (a := z * (r * q)) (q := q) (by simp [hz])).mul_left_cancel
    rw [← bilat1Psi1Cleared_eq_mul_zero a r hz (by simp [q, hz]),
      bilat1Psi1Cleared_at_r_mul_q a r hz]
    ring
  change bilat1Psi1Cleared a r z w = _
  rw [bilat1Psi1Cleared_eq_mul_zero a r hz hw, hF0]
  ring

/-- **Ramanujan's Bilateral `₁ψ₁` Summation** (unit-inverse master form over any `CommRing R`). -/
theorem ramanujan_1psi1 (a r : R⟦X⟧) {z w : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0) :
    let q := a * z * r
    bilat1Psi1 a r z w =
      qPochhammerInf q q * qPochhammerInf (z * w) q *
        qPochhammerInf (a * z) q * qPochhammerInf r q *
        PowerSeries.invOfUnit
          (qPochhammerInf (a * z * w) q * qPochhammerInf (z * r) q *
            qPochhammerInf z q * qPochhammerInf w q) 1 := by
  intro q
  have hcc : (qPochhammerInf (a * z * w) q * qPochhammerInf (z * r) q *
      qPochhammerInf z q * qPochhammerInf w q).constantCoeff = 1 := by simp [hz, hw]
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  linear_combination ramanujan_1psi1_cleared a r hz hw -
    qPochhammerInf q q * qPochhammerInf (z * w) q * qPochhammerInf (a * z) q *
      qPochhammerInf r q * mul_invOfUnit_of_eq_one hcc

/-- Catalog ID: LN_p027_qs_1psi1 -/
theorem p027_qs_1psi1 {a b z r w : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0)
    (hqr : a * z * r = X ^ 2) (hb : a * z * w = b) :
    psSum (bilat1Psi1PosTerm a b (X ^ 2) z) +
        psSum (bilat1Psi1NegTerm r (X ^ 2) (z * r) w) =
      qPochhammerInf (X ^ 2) (X ^ 2) * qPochhammerInf (z * w) (X ^ 2) *
        qPochhammerInf (a * z) (X ^ 2) * qPochhammerInf r (X ^ 2) *
        PowerSeries.invOfUnit
          (qPochhammerInf b (X ^ 2) * qPochhammerInf (z * r) (X ^ 2) *
            qPochhammerInf z (X ^ 2) * qPochhammerInf w (X ^ 2)) 1 := by
  simpa [bilat1Psi1, hqr, hb] using ramanujan_1psi1 a r hz hw

/-- Explicit `ℚ`-rational specialization matching the catalog CAS check
`(a, b, q_base, z) = (q/2, q^3/3, q^2, q)` (so `r = 2`, `w = (2/3) q`). -/
theorem p027_qs_1psi1_rational_sample :
    psSum (bilat1Psi1PosTerm (C (1 / 2 : ℚ) * X) (C (1 / 3 : ℚ) * X ^ 3) (X ^ 2) X) +
        psSum (bilat1Psi1NegTerm (C (2 : ℚ)) (X ^ 2) (C (2 : ℚ) * X) (C (2 / 3 : ℚ) * X)) =
      qPochhammerInf (X ^ 2) (X ^ 2) * qPochhammerInf (C (2 / 3 : ℚ) * X ^ 2) (X ^ 2) *
        qPochhammerInf (C (1 / 2 : ℚ) * X ^ 2) (X ^ 2) * qPochhammerInf (C (2 : ℚ)) (X ^ 2) *
        PowerSeries.invOfUnit
          (qPochhammerInf (C (1 / 3 : ℚ) * X ^ 3) (X ^ 2) *
            qPochhammerInf (C (2 : ℚ) * X) (X ^ 2) *
            qPochhammerInf X (X ^ 2) * qPochhammerInf (C (2 / 3 : ℚ) * X) (X ^ 2)) 1 := by
  have h := p027_qs_1psi1 (a := C (1 / 2 : ℚ) * (X : ℚ⟦X⟧)) (b := C (1 / 3 : ℚ) * X ^ 3)
    (z := X) (r := C (2 : ℚ)) (w := C (2 / 3 : ℚ) * X) (by simp) (by simp)
    (by rw [show C (1 / 2 : ℚ) * (X : ℚ⟦X⟧) * X * C (2 : ℚ) =
        C ((1 / 2 : ℚ) * 2) * X ^ 2 by rw [map_mul]; ring]; norm_num)
    (by rw [show C (1 / 2 : ℚ) * (X : ℚ⟦X⟧) * X * (C (2 / 3 : ℚ) * X) =
        C ((1 / 2 : ℚ) * (2 / 3 : ℚ)) * X ^ 3 by rw [map_mul]; ring]; norm_num)
  rw [mul_comm (X : ℚ⟦X⟧) (C (2 : ℚ)),
    show (X : ℚ⟦X⟧) * (C (2 / 3 : ℚ) * X) = C (2 / 3 : ℚ) * X ^ 2 by ring,
    show C (1 / 2 : ℚ) * (X : ℚ⟦X⟧) * X = C (1 / 2 : ℚ) * X ^ 2 by ring] at h
  exact h

end Ramanujan1Psi1

end LostNotebook.Wave3.Bilateral1Psi1
