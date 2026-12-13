/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Theta34Core

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.BilateralTheta

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 4: Cubic Norms of `j(q; 5)` and `j(q²; 5)` via Eisenstein Integers `ℤ[ω]` -/

/-- Minimal Eisenstein integers `ℤ[ω]` (`ω² + ω + 1 = 0`) for exact cubic-norm identities. -/
private structure EInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

private instance : Zero EInt := ⟨⟨0, 0⟩⟩
private instance : One EInt := ⟨⟨1, 0⟩⟩
private instance : Add EInt := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg EInt := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
private instance : Sub EInt := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul EInt := ⟨fun x y ↦ ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

private lemma EInt.ext_iff (x y : EInt) : x = y ↔ x.re = y.re ∧ x.im = y.im := by
  cases x; cases y; simp
private lemma EInt.zero_re : (0 : EInt).re = 0 := rfl
private lemma EInt.zero_im : (0 : EInt).im = 0 := rfl
private lemma EInt.one_re : (1 : EInt).re = 1 := rfl
private lemma EInt.one_im : (1 : EInt).im = 0 := rfl
private lemma EInt.add_re (x y : EInt) : (x + y).re = x.re + y.re := rfl
private lemma EInt.add_im (x y : EInt) : (x + y).im = x.im + y.im := rfl
private lemma EInt.neg_re (x : EInt) : (-x).re = -x.re := rfl
private lemma EInt.neg_im (x : EInt) : (-x).im = -x.im := rfl
private lemma EInt.sub_re (x y : EInt) : (x - y).re = x.re - y.re := rfl
private lemma EInt.sub_im (x y : EInt) : (x - y).im = x.im - y.im := rfl
private lemma EInt.mul_re (x y : EInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
private lemma EInt.mul_im (x y : EInt) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

private instance : CommRing EInt where
  add_assoc a b c := by rw [EInt.ext_iff]; simp only [EInt.add_re, EInt.add_im]; constructor <;> ring
  zero_add a := by rw [EInt.ext_iff]; simp only [EInt.add_re, EInt.add_im, EInt.zero_re, EInt.zero_im]; constructor <;> ring
  add_zero a := by rw [EInt.ext_iff]; simp only [EInt.add_re, EInt.add_im, EInt.zero_re, EInt.zero_im]; constructor <;> ring
  add_comm a b := by rw [EInt.ext_iff]; simp only [EInt.add_re, EInt.add_im]; constructor <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by rw [EInt.ext_iff]; simp only [EInt.add_re, EInt.add_im, EInt.neg_re, EInt.neg_im, EInt.zero_re, EInt.zero_im]; constructor <;> ring
  sub_eq_add_neg a b := by rw [EInt.ext_iff]; simp only [EInt.sub_re, EInt.sub_im, EInt.add_re, EInt.add_im, EInt.neg_re, EInt.neg_im]; constructor <;> ring
  mul_assoc a b c := by rw [EInt.ext_iff]; simp only [EInt.mul_re, EInt.mul_im]; constructor <;> ring
  one_mul a := by rw [EInt.ext_iff]; simp only [EInt.mul_re, EInt.mul_im, EInt.one_re, EInt.one_im]; constructor <;> ring
  mul_one a := by rw [EInt.ext_iff]; simp only [EInt.mul_re, EInt.mul_im, EInt.one_re, EInt.one_im]; constructor <;> ring
  left_distrib a b c := by rw [EInt.ext_iff]; simp only [EInt.mul_re, EInt.mul_im, EInt.add_re, EInt.add_im]; constructor <;> ring
  right_distrib a b c := by rw [EInt.ext_iff]; simp only [EInt.mul_re, EInt.mul_im, EInt.add_re, EInt.add_im]; constructor <;> ring
  zero_mul a := by rw [EInt.ext_iff]; simp only [EInt.mul_re, EInt.mul_im, EInt.zero_re, EInt.zero_im]; constructor <;> ring
  mul_zero a := by rw [EInt.ext_iff]; simp only [EInt.mul_re, EInt.mul_im, EInt.zero_re, EInt.zero_im]; constructor <;> ring
  mul_comm a b := by rw [EInt.ext_iff]; simp only [EInt.mul_re, EInt.mul_im]; constructor <;> ring

private def eOmega : EInt := ⟨0, 1⟩

private lemma eOmega_sq_add : eOmega ^ 2 + eOmega + 1 = 0 := by
  rw [sq, EInt.ext_iff]; constructor <;> decide

private lemma eOmega_cube : eOmega ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]
  linear_combination (eOmega - 1) * eOmega_sq_add

private lemma intCast_EInt_inj : Function.Injective (Int.castRingHom EInt) := by
  intro a b h
  have hcast : ∀ z : ℤ, (Int.castRingHom EInt z).re = z := by
    intro z
    induction z using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      simp only [map_add, map_one]; change (Int.castRingHom EInt n).re + 1 = _; rw [ih]
    | pred n ih =>
      simp only [map_sub, map_one]; change (Int.castRingHom EInt (-n)).re - 1 = _; rw [ih]
  have hr := congrArg EInt.re h
  rw [hcast a, hcast b] at hr
  exact hr

/-- Substitutes `X ↦ c * X` in `EInt⟦X⟧`. -/
private noncomputable def scaleX (c : EInt) (f : EInt⟦X⟧) : EInt⟦X⟧ :=
  PowerSeries.mk fun n ↦ c ^ n * f.coeff n

private lemma scaleX_add (c : EInt) (f g : EInt⟦X⟧) :
    scaleX c (f + g) = scaleX c f + scaleX c g := by
  ext n; simp [scaleX, mul_add]

private lemma scaleX_sub (c : EInt) (f g : EInt⟦X⟧) :
    scaleX c (f - g) = scaleX c f - scaleX c g := by
  ext n; simp [scaleX, mul_sub]

private lemma scaleX_mul (c : EInt) (f g : EInt⟦X⟧) :
    scaleX c (f * g) = scaleX c f * scaleX c g := by
  ext n; simp only [scaleX, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsum : p.1 + p.2 = n := by simpa using hp
  rw [← hsum, pow_add]; ring

private lemma scaleX_one (c : EInt) : scaleX c 1 = 1 := by
  ext n; cases n <;> simp [scaleX]

private lemma scaleX_X_pow (c : EInt) (k : ℕ) :
    scaleX c ((X : EInt⟦X⟧) ^ k) = PowerSeries.C (c ^ k) * X ^ k := by
  ext n
  simp only [scaleX, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with h
  · subst h; ring
  · ring

private lemma scaleX_expand3 (c : EInt) (hc : c ^ 3 = 1) (f : EInt⟦X⟧) :
    scaleX c (f.expand 3 (by decide)) = f.expand 3 (by decide) := by
  ext n; simp only [scaleX, PowerSeries.coeff_mk]
  by_cases hd : 3 ∣ n
  · obtain ⟨m, rfl⟩ := hd; rw [pow_mul, hc, one_pow, one_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd, mul_zero]

/-- Cubic norm of `(X^r; X^5)_∞` for `r ∈ {1, 2, 3, 4, 5}`:
`(X^r; X^5)_∞ * (ω^r X^r; ω^5 X^5)_∞ * (ω^{2r} X^r; ω^{10} X^5)_∞ * (X^{3*(5*j+r)}; X^{45})_∞ =
 (X^{3r}; X^{15})_∞ * (X^{5*j+r}; X^{15})_∞^3`, where `3 ∣ (5*j + r)` with `j < 3`! -/
private lemma norm_step_reorg {α : Type*} [CommRing α]
    (P0 P1 P2 P45 a0 a1 a2 b0 b1 b2 c0 c1 c2 d : α) :
    (P0 * a0 * a1 * a2) * (P1 * b0 * b1 * b2) * (P2 * c0 * c1 * c2) * (P45 * d) =
      (P0 * P1 * P2 * P45) * (a0 * b0 * c0) * (a1 * b1 * c1) * (a2 * b2 * c2) * d := by ring

private lemma norm_step_j0 {α : Type*} [CommRing α] (A B u0 u1 u2 w0 : α) :
    (A * B ^ 3) * u0 ^ 3 * u1 * u2 * w0 = (A * w0 * u1 * u2) * (B * u0) ^ 3 := by ring

private lemma norm_step_j1 {α : Type*} [CommRing α] (A B u0 u1 u2 w1 : α) :
    (A * B ^ 3) * u0 * u1 ^ 3 * u2 * w1 = (A * u0 * w1 * u2) * (B * u1) ^ 3 := by ring

private lemma norm_step_j2 {α : Type*} [CommRing α] (A B u0 u1 u2 w2 : α) :
    (A * B ^ 3) * u0 * u1 * u2 ^ 3 * w2 = (A * u0 * u1 * w2) * (B * u2) ^ 3 := by ring

private lemma qPochhammerInf_cubic_norm_mod5 (r j : ℕ) (hj : j < 3)
    (hdvd : 3 ∣ 5 * j + r) :
    let ω := eOmega
    let p : EInt⟦X⟧ := qPochhammerInf ((X : EInt⟦X⟧) ^ r) (X ^ 5)
    p * scaleX ω p * scaleX (ω ^ 2) p * qPochhammerInf ((X : EInt⟦X⟧) ^ (3 * (5 * j + r))) (X ^ 45) =
      qPochhammerInf ((X : EInt⟦X⟧) ^ (3 * r)) (X ^ 15) *
        qPochhammerInf ((X : EInt⟦X⟧) ^ (5 * j + r)) (X ^ 15) ^ 3 := by
  intro ω p
  have hω3 : ω ^ 3 = 1 := eOmega_cube
  have hωsq : ω ^ 2 + ω + 1 = 0 := eOmega_sq_add
  have hfac : ∀ (m : ℕ) (t : EInt⟦X⟧),
      (1 - t) * (1 - PowerSeries.C (ω ^ m) * t) * (1 - PowerSeries.C ((ω ^ 2) ^ m) * t) =
        if 3 ∣ m then (1 - t) ^ 3 else 1 - t ^ 3 := by
    intro m t
    by_cases h3 : 3 ∣ m
    · obtain ⟨k, rfl⟩ := h3
      rw [ite_eq_left (dvd_mul_right 3 k), pow_mul, hω3, one_pow,
        ← pow_mul, show 2 * (3 * k) = 3 * (2 * k) by ring, pow_mul, hω3, one_pow, map_one]
      ring
    · rw [ite_eq_right h3]
      have hmod : m % 3 = 1 ∨ m % 3 = 2 := by omega
      have hpow : ∀ k : ℕ, ω ^ k = ω ^ (k % 3) := fun k ↦ by
        conv_lhs => rw [← Nat.div_add_mod k 3]
        rw [pow_add, pow_mul, hω3, one_pow, one_mul]
      have hC_sq : PowerSeries.C ω ^ 2 + PowerSeries.C ω + 1 = 0 := by
        rw [← map_pow, ← map_add, ← map_one PowerSeries.C, ← map_add, hωsq, map_zero]
      have hC_cube : PowerSeries.C ω ^ 3 = 1 := by rw [← map_pow, hω3, map_one]
      rcases hmod with h1 | h2
      · rw [hpow m, h1, pow_one, ← pow_mul, hpow (2 * m), show (2 * m) % 3 = 2 by omega, map_pow]
        linear_combination (t ^ 2 - t) * hC_sq + (t ^ 2 - t ^ 3) * hC_cube
      · rw [hpow m, h2, ← pow_mul, hpow (2 * m), show (2 * m) % 3 = 1 by omega, pow_one, map_pow]
        linear_combination (t ^ 2 - t) * hC_sq + (t ^ 2 - t ^ 3) * hC_cube
  -- Verify finite product identity at `3 * N` terms!
  have hfin : ∀ N : ℕ,
      qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N) *
      scaleX ω (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N)) *
      scaleX (ω ^ 2) (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N)) *
      qPochhammer ((X : EInt⟦X⟧) ^ (3 * (5 * j + r))) (X ^ 45) N =
      qPochhammer ((X : EInt⟦X⟧) ^ (3 * r)) (X ^ 15) (3 * N) *
      qPochhammer ((X : EInt⟦X⟧) ^ (5 * j + r)) (X ^ 15) N ^ 3 := by
    intro N
    induction N with
    | zero => simp [qPochhammer, scaleX_one]
    | succ N ih =>
      have hstep_p : ∀ (c : EInt) (k : ℕ),
          scaleX c (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (k + 1)) =
            scaleX c (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) k) *
              (1 - PowerSeries.C (c ^ (5 * k + r)) * X ^ (5 * k + r)) := fun c k ↦ by
        have hxp : (X : EInt⟦X⟧) ^ r * (X ^ 5) ^ k = X ^ (5 * k + r) := by
          rw [← pow_mul, ← pow_add, add_comm]
        rw [qPochhammer_succ, hxp, scaleX_mul, scaleX_sub, scaleX_one, scaleX_X_pow]
      rw [show 3 * (N + 1) = (3 * N + 2) + 1 by ring]
      have h1_s : ∀ k, (X : EInt⟦X⟧) ^ r * (X ^ 5) ^ k = X ^ (5 * k + r) := fun k ↦ by
        rw [← pow_mul, ← pow_add, add_comm]
      have h15_s : ∀ k, (X : EInt⟦X⟧) ^ (3 * r) * (X ^ 15) ^ k = X ^ (3 * (5 * k + r)) := fun k ↦ by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have h45_s : (X : EInt⟦X⟧) ^ (3 * (5 * j + r)) * (X ^ 45) ^ N = X ^ (3 * (5 * (3 * N + j) + r)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have h15j_s : (X : EInt⟦X⟧) ^ (5 * j + r) * (X ^ 15) ^ N = X ^ (5 * (3 * N + j) + r) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have h3f : ∀ k : ℕ,
          (1 - (X : EInt⟦X⟧) ^ (5 * k + r)) *
          (1 - PowerSeries.C (ω ^ (5 * k + r)) * X ^ (5 * k + r)) *
          (1 - PowerSeries.C ((ω ^ 2) ^ (5 * k + r)) * X ^ (5 * k + r)) =
            if 3 ∣ (5 * k + r) then (1 - (X : EInt⟦X⟧) ^ (5 * k + r)) ^ 3
            else 1 - (X : EInt⟦X⟧) ^ (3 * (5 * k + r)) := fun k ↦ by
        rw [hfac (5 * k + r) (X ^ (5 * k + r)), ← pow_mul, mul_comm (5 * k + r) 3]
      have hstep3 : ∀ (a q : EInt⟦X⟧) (m : ℕ),
          qPochhammer a q (m + 3) =
            qPochhammer a q m * (1 - a * q ^ m) * (1 - a * q ^ (m + 1)) * (1 - a * q ^ (m + 2)) :=
        fun a q m ↦ by rw [show m + 3 = (m + 2) + 1 by ring, qPochhammer_succ,
          show m + 2 = (m + 1) + 1 by ring, qPochhammer_succ, qPochhammer_succ]
      have hsc3 : ∀ (c : EInt),
          scaleX c (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N + 3)) =
            scaleX c (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N)) *
              (1 - PowerSeries.C (c ^ (5 * (3 * N) + r)) * X ^ (5 * (3 * N) + r)) *
              (1 - PowerSeries.C (c ^ (5 * (3 * N + 1) + r)) * X ^ (5 * (3 * N + 1) + r)) *
              (1 - PowerSeries.C (c ^ (5 * (3 * N + 2) + r)) * X ^ (5 * (3 * N + 2) + r)) := fun c ↦ by
        rw [show 3 * N + 3 = (3 * N + 2) + 1 by ring, hstep_p,
          show 3 * N + 2 = (3 * N + 1) + 1 by ring, hstep_p, hstep_p]
      rw [show 3 * N + 2 + 1 = 3 * N + 3 by ring, hsc3 ω, hsc3 (ω ^ 2), hstep3, hstep3,
        qPochhammer_succ, qPochhammer_succ, h1_s, h1_s, h1_s, h15_s, h15_s, h15_s, h45_s, h15j_s]
      set P0 := qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N)
      set P1 := scaleX ω P0; set P2 := scaleX (ω ^ 2) P0
      set P45 := qPochhammer ((X : EInt⟦X⟧) ^ (3 * (5 * j + r))) (X ^ 45) N
      have ht0 := h3f (3 * N); have ht1 := h3f (3 * N + 1); have ht2 := h3f (3 * N + 2)
      set a0 : EInt⟦X⟧ := 1 - X ^ (5 * (3 * N) + r)
      set b0 : EInt⟦X⟧ := 1 - PowerSeries.C (ω ^ (5 * (3 * N) + r)) * X ^ (5 * (3 * N) + r)
      set c0 : EInt⟦X⟧ := 1 - PowerSeries.C ((ω ^ 2) ^ (5 * (3 * N) + r)) * X ^ (5 * (3 * N) + r)
      set a1 : EInt⟦X⟧ := 1 - X ^ (5 * (3 * N + 1) + r)
      set b1 : EInt⟦X⟧ := 1 - PowerSeries.C (ω ^ (5 * (3 * N + 1) + r)) * X ^ (5 * (3 * N + 1) + r)
      set c1 : EInt⟦X⟧ := 1 - PowerSeries.C ((ω ^ 2) ^ (5 * (3 * N + 1) + r)) * X ^ (5 * (3 * N + 1) + r)
      set a2 : EInt⟦X⟧ := 1 - X ^ (5 * (3 * N + 2) + r)
      set b2 : EInt⟦X⟧ := 1 - PowerSeries.C (ω ^ (5 * (3 * N + 2) + r)) * X ^ (5 * (3 * N + 2) + r)
      set c2 : EInt⟦X⟧ := 1 - PowerSeries.C ((ω ^ 2) ^ (5 * (3 * N + 2) + r)) * X ^ (5 * (3 * N + 2) + r)
      change a0 * b0 * c0 = _ at ht0; change a1 * b1 * c1 = _ at ht1; change a2 * b2 * c2 = _ at ht2
      have hreorg := norm_step_reorg P0 P1 P2 P45 a0 a1 a2 b0 b1 b2 c0 c1 c2
        (1 - (X : EInt⟦X⟧) ^ (3 * (5 * (3 * N + j) + r)))
      rw [hreorg, ih]
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · rw [ite_eq_left (by omega : 3 ∣ 5 * (3 * N) + r)] at ht0
        rw [ite_eq_right (by omega : ¬ 3 ∣ 5 * (3 * N + 1) + r)] at ht1
        rw [ite_eq_right (by omega : ¬ 3 ∣ 5 * (3 * N + 2) + r)] at ht2
        rw [ht0, ht1, ht2, add_zero]
        exact norm_step_j0 _ _ _ _ _ _
      · rw [ite_eq_right (by omega : ¬ 3 ∣ 5 * (3 * N) + r)] at ht0
        rw [ite_eq_left (by omega : 3 ∣ 5 * (3 * N + 1) + r)] at ht1
        rw [ite_eq_right (by omega : ¬ 3 ∣ 5 * (3 * N + 2) + r)] at ht2
        rw [ht0, ht1, ht2]
        exact norm_step_j1 _ _ _ _ _ _
      · rw [ite_eq_right (by omega : ¬ 3 ∣ 5 * (3 * N) + r)] at ht0
        rw [ite_eq_right (by omega : ¬ 3 ∣ 5 * (3 * N + 1) + r)] at ht1
        rw [ite_eq_left (by omega : 3 ∣ 5 * (3 * N + 2) + r)] at ht2
        rw [ht0, ht1, ht2]
        exact norm_step_j2 _ _ _ _ _ _
  have hcc : ∀ m : ℕ, 0 < m → ((X : EInt⟦X⟧) ^ m).constantCoeff = 0 := fun m hm ↦ by
    simp [zero_pow (Nat.ne_of_gt hm)]
  have hmatch_inf : ∀ (a q : EInt⟦X⟧), q.constantCoeff = 0 →
      ∀ (N d : ℕ), d < N → (qPochhammer a q N).coeff d = (qPochhammerInf a q).coeff d :=
    fun _ _ hq _ _ hd ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq hd
  have hmatch_mul : ∀ (f1 g1 f2 g2 : EInt⟦X⟧) (d : ℕ),
      (∀ i ≤ d, f1.coeff i = g1.coeff i) → (∀ i ≤ d, f2.coeff i = g2.coeff i) →
      ∀ i ≤ d, (f1 * f2).coeff i = (g1 * g2).coeff i := fun _ _ _ _ _ h1 h2 _ hi ↦
    coeff_mul_eq_of_forall_coeff_eq (fun j hj ↦ h1 j (by omega)) (fun j hj ↦ h2 j (by omega))
  ext d; set N := d + 1
  set A1 := qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N)
  set A2 := scaleX ω A1; set A3 := scaleX (ω ^ 2) A1
  set A4 := qPochhammer ((X : EInt⟦X⟧) ^ (3 * (5 * j + r))) (X ^ 45) N
  set B1 := qPochhammer ((X : EInt⟦X⟧) ^ (3 * r)) (X ^ 15) (3 * N)
  set B2 := qPochhammer ((X : EInt⟦X⟧) ^ (5 * j + r)) (X ^ 15) N
  set G4 := qPochhammerInf ((X : EInt⟦X⟧) ^ (3 * (5 * j + r))) (X ^ 45)
  set H1 := qPochhammerInf ((X : EInt⟦X⟧) ^ (3 * r)) (X ^ 15)
  set H2 := qPochhammerInf ((X : EInt⟦X⟧) ^ (5 * j + r)) (X ^ 15)
  have hL1 : ∀ i ≤ d, A1.coeff i = p.coeff i :=
    fun i hi ↦ hmatch_inf _ _ (hcc 5 (by decide)) (3 * N) i (by omega)
  have hL2 : ∀ i ≤ d, A2.coeff i = (scaleX ω p).coeff i :=
    fun i hi ↦ by simp only [A2, scaleX, PowerSeries.coeff_mk, hL1 i hi]
  have hL3 : ∀ i ≤ d, A3.coeff i = (scaleX (ω ^ 2) p).coeff i :=
    fun i hi ↦ by simp only [A3, scaleX, PowerSeries.coeff_mk, hL1 i hi]
  have hL4 : ∀ i ≤ d, A4.coeff i = G4.coeff i :=
    fun i hi ↦ hmatch_inf _ _ (hcc 45 (by decide)) N i (by omega)
  have hR1 : ∀ i ≤ d, B1.coeff i = H1.coeff i :=
    fun i hi ↦ hmatch_inf _ _ (hcc 15 (by decide)) (3 * N) i (by omega)
  have hR2 : ∀ i ≤ d, B2.coeff i = H2.coeff i :=
    fun i hi ↦ hmatch_inf _ _ (hcc 15 (by decide)) N i (by omega)
  have hR2_3 : ∀ i ≤ d, (B2 ^ 3).coeff i = (H2 ^ 3).coeff i := by
    rw [pow_three, pow_three]
    exact hmatch_mul B2 H2 (B2 * B2) (H2 * H2) d hR2 (hmatch_mul B2 H2 B2 H2 d hR2 hR2)
  have hLHS := hmatch_mul (A1 * A2 * A3) (p * scaleX ω p * scaleX (ω ^ 2) p) A4 G4 d
    (hmatch_mul (A1 * A2) (p * scaleX ω p) A3 (scaleX (ω ^ 2) p) d
      (hmatch_mul A1 p A2 (scaleX ω p) d hL1 hL2) hL3) hL4 d le_rfl
  have hRHS := hmatch_mul B1 H1 (B2 ^ 3) (H2 ^ 3) d hR1 hR2_3 d le_rfl
  rw [← hLHS, ← hRHS, hfin N]

/-- **Cubic Norm of `j(q; 5) = u₀(q³) - q u₁(q³)`**:
`(u₀³ - q u₁³) * u₀ = f(-q, -q⁴) * f(-q², -q³)³`. -/
theorem u0_cube_sub_X_u1_cube :
    (u0_15 ^ 3 - X * u1_15 ^ 3) * u0_15 =
      fTheta (-X : ℤ⟦X⟧) (-(X ^ 4)) * fTheta (-(X ^ 2)) (-(X ^ 3)) ^ 3 := by
  refine expand_injective (k := 3) (by decide) ?_
  refine PowerSeries.map_injective (Int.castRingHom EInt) intCast_EInt_inj ?_
  set φ := PowerSeries.map (Int.castRingHom EInt)
  have hmap_exp : ∀ f : ℤ⟦X⟧, φ (f.expand 3 (by decide)) = (φ f).expand 3 (by decide) := fun f ↦ by
    ext n; rw [PowerSeries.coeff_map]
    by_cases hd : 3 ∣ n
    · obtain ⟨m, rfl⟩ := hd
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd,
        PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd, map_zero]
  set f15 : EInt⟦X⟧ := fTheta (-X : EInt⟦X⟧) (-(X ^ 4))
  set U0 : EInt⟦X⟧ := (φ u0_15).expand 3 (by decide)
  set U1 : EInt⟦X⟧ := (φ u1_15).expand 3 (by decide)
  have hj15 : f15 = U0 - X * U1 := by
    have h := congrArg φ fTheta_1_5_dissect3
    rw [map_fTheta, map_neg, map_neg, map_pow, PowerSeries.map_X, map_sub, map_mul,
      PowerSeries.map_X, hmap_exp, hmap_exp] at h
    exact h
  have hω3 : eOmega ^ 3 = 1 := eOmega_cube
  have hω2_3 : (eOmega ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]
  have hC_sq : PowerSeries.C eOmega ^ 2 + PowerSeries.C eOmega + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one PowerSeries.C, ← map_add, eOmega_sq_add, map_zero]
  have hC_cube : PowerSeries.C eOmega ^ 3 = 1 := by rw [← map_pow, hω3, map_one]
  have hsc1 : scaleX eOmega f15 = U0 - PowerSeries.C eOmega * X * U1 := by
    rw [hj15, scaleX_sub, scaleX_mul, scaleX_expand3 eOmega hω3,
      scaleX_expand3 eOmega hω3, show (X : EInt⟦X⟧) = X ^ 1 from (pow_one X).symm, scaleX_X_pow,
      pow_one, pow_one]
  have hsc2 : scaleX (eOmega ^ 2) f15 = U0 - PowerSeries.C eOmega ^ 2 * X * U1 := by
    rw [hj15, scaleX_sub, scaleX_mul, scaleX_expand3 _ hω2_3,
      scaleX_expand3 _ hω2_3, show (X : EInt⟦X⟧) = X ^ 1 from (pow_one X).symm, scaleX_X_pow,
      pow_one, pow_one, map_pow]
  have hnorm_alg : f15 * scaleX eOmega f15 * scaleX (eOmega ^ 2) f15 = U0 ^ 3 - X ^ 3 * U1 ^ 3 := by
    rw [hsc1, hsc2, hj15]
    linear_combination (-U0 ^ 2 * X * U1 + U0 * X ^ 2 * U1 ^ 2 * PowerSeries.C eOmega) * hC_sq -
      X ^ 3 * U1 ^ 3 * hC_cube
  have hn1 : qPochhammerInf (X : EInt⟦X⟧) (X ^ 5) *
      scaleX eOmega (qPochhammerInf (X : EInt⟦X⟧) (X ^ 5)) *
      scaleX (eOmega ^ 2) (qPochhammerInf (X : EInt⟦X⟧) (X ^ 5)) *
      qPochhammerInf ((X : EInt⟦X⟧) ^ 18) (X ^ 45) =
      qPochhammerInf ((X : EInt⟦X⟧) ^ 3) (X ^ 15) *
        qPochhammerInf ((X : EInt⟦X⟧) ^ 6) (X ^ 15) ^ 3 := by
    simpa only [pow_one] using qPochhammerInf_cubic_norm_mod5 1 1 (by decide) (by decide)
  have hn4 : qPochhammerInf ((X : EInt⟦X⟧) ^ 4) (X ^ 5) *
      scaleX eOmega (qPochhammerInf ((X : EInt⟦X⟧) ^ 4) (X ^ 5)) *
      scaleX (eOmega ^ 2) (qPochhammerInf ((X : EInt⟦X⟧) ^ 4) (X ^ 5)) *
      qPochhammerInf ((X : EInt⟦X⟧) ^ 27) (X ^ 45) =
      qPochhammerInf ((X : EInt⟦X⟧) ^ 12) (X ^ 15) *
        qPochhammerInf ((X : EInt⟦X⟧) ^ 9) (X ^ 15) ^ 3 :=
    qPochhammerInf_cubic_norm_mod5 4 1 (by decide) (by decide)
  have hn5 : qPochhammerInf ((X : EInt⟦X⟧) ^ 5) (X ^ 5) *
      scaleX eOmega (qPochhammerInf ((X : EInt⟦X⟧) ^ 5) (X ^ 5)) *
      scaleX (eOmega ^ 2) (qPochhammerInf ((X : EInt⟦X⟧) ^ 5) (X ^ 5)) *
      qPochhammerInf ((X : EInt⟦X⟧) ^ 45) (X ^ 45) =
      qPochhammerInf ((X : EInt⟦X⟧) ^ 15) (X ^ 15) *
        qPochhammerInf ((X : EInt⟦X⟧) ^ 15) (X ^ 15) ^ 3 :=
    qPochhammerInf_cubic_norm_mod5 5 2 (by decide) (by decide)
  have hprod_norm :
      f15 * scaleX eOmega f15 * scaleX (eOmega ^ 2) f15 *
        fTheta (-(X : EInt⟦X⟧) ^ 18) (-(X ^ 27)) =
      fTheta (-(X : EInt⟦X⟧) ^ 3) (-(X ^ 12)) * fTheta (-(X : EInt⟦X⟧) ^ 6) (-(X ^ 9)) ^ 3 := by
    dsimp only [f15]; unfold fTheta
    have he5 : (-X : EInt⟦X⟧) * -(X ^ 4) = X ^ 5 := by ring
    have he45 : (-(X : EInt⟦X⟧) ^ 18) * -(X ^ 27) = X ^ 45 := by ring
    have he15a : (-(X : EInt⟦X⟧) ^ 3) * -(X ^ 12) = X ^ 15 := by ring
    have he15b : (-(X : EInt⟦X⟧) ^ 6) * -(X ^ 9) = X ^ 15 := by ring
    rw [he5, he45, he15a, he15b]; simp only [neg_neg, scaleX_mul]
    set q1 := qPochhammerInf (X : EInt⟦X⟧) (X ^ 5)
    set q4 := qPochhammerInf ((X : EInt⟦X⟧) ^ 4) (X ^ 5)
    set q5 := qPochhammerInf ((X : EInt⟦X⟧) ^ 5) (X ^ 5)
    set q18 := qPochhammerInf ((X : EInt⟦X⟧) ^ 18) (X ^ 45)
    set q27 := qPochhammerInf ((X : EInt⟦X⟧) ^ 27) (X ^ 45)
    set q45 := qPochhammerInf ((X : EInt⟦X⟧) ^ 45) (X ^ 45)
    calc (q1 * q4 * q5) * (scaleX eOmega q1 * scaleX eOmega q4 * scaleX eOmega q5) *
          (scaleX (eOmega ^ 2) q1 * scaleX (eOmega ^ 2) q4 * scaleX (eOmega ^ 2) q5) *
          (q18 * q27 * q45)
        = (q1 * scaleX eOmega q1 * scaleX (eOmega ^ 2) q1 * q18) *
          (q4 * scaleX eOmega q4 * scaleX (eOmega ^ 2) q4 * q27) *
          (q5 * scaleX eOmega q5 * scaleX (eOmega ^ 2) q5 * q45) := by ring
      _ = _ := by rw [hn1, hn4, hn5]; ring
  rw [hnorm_alg] at hprod_norm
  have h18 : (φ u0_15).expand 3 (by decide) = fTheta (-(X : EInt⟦X⟧) ^ 18) (-(X ^ 27)) := by
    unfold u0_15; rw [map_fTheta, map_neg, map_neg, map_pow, map_pow, PowerSeries.map_X,
      expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, map_pow, PowerSeries.expand_X,
      ← pow_mul, ← pow_mul]
  have h3_12 : (φ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4)))).expand 3 (by decide) =
      fTheta (-(X : EInt⟦X⟧) ^ 3) (-(X ^ 12)) := by
    rw [map_fTheta, map_neg, map_neg, map_pow, PowerSeries.map_X,
      expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, PowerSeries.expand_X, ← pow_mul]
  have h6_9 : (φ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3)))).expand 3 (by decide) =
      fTheta (-(X : EInt⟦X⟧) ^ 6) (-(X ^ 9)) := by
    rw [map_fTheta, map_neg, map_neg, map_pow, map_pow, PowerSeries.map_X,
      expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, map_pow, PowerSeries.expand_X,
      ← pow_mul, ← pow_mul]
  simp only [map_mul, map_sub, map_pow, PowerSeries.expand_X, hmap_exp, h18, h3_12, h6_9]
  rw [show φ X = X from PowerSeries.map_X _]
  simpa only [U0, U1, h18] using hprod_norm

/-- **Cubic Norm of `j(q²; 5) = v₀(q³) - q² v₂(q³)`**:
`(v₀³ - q² v₂³) * v₂ = f(-q², -q³) * f(-q, -q⁴)³`. -/
theorem v0_cube_sub_X2_v2_cube :
    (v0_15 ^ 3 - X ^ 2 * v2_15 ^ 3) * v2_15 =
      fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3)) * fTheta (-X) (-(X ^ 4)) ^ 3 := by
  refine expand_injective (k := 3) (by decide) ?_
  refine PowerSeries.map_injective (Int.castRingHom EInt) intCast_EInt_inj ?_
  set φ := PowerSeries.map (Int.castRingHom EInt)
  have hmap_exp : ∀ f : ℤ⟦X⟧, φ (f.expand 3 (by decide)) = (φ f).expand 3 (by decide) := fun f ↦ by
    ext n; rw [PowerSeries.coeff_map]
    by_cases hd : 3 ∣ n
    · obtain ⟨m, rfl⟩ := hd
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd,
        PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd, map_zero]
  set f25 : EInt⟦X⟧ := fTheta (-(X : EInt⟦X⟧) ^ 2) (-(X ^ 3))
  set V0 : EInt⟦X⟧ := (φ v0_15).expand 3 (by decide)
  set V2 : EInt⟦X⟧ := (φ v2_15).expand 3 (by decide)
  have hj25 : f25 = V0 - X ^ 2 * V2 := by
    have h := congrArg φ fTheta_2_5_dissect3
    rw [map_fTheta, map_neg, map_neg, map_pow, map_pow, PowerSeries.map_X, map_sub, map_mul,
      map_pow, PowerSeries.map_X, hmap_exp, hmap_exp] at h
    exact h
  have hω3 : eOmega ^ 3 = 1 := eOmega_cube
  have hω2_3 : (eOmega ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]
  have hC_sq : PowerSeries.C eOmega ^ 2 + PowerSeries.C eOmega + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one PowerSeries.C, ← map_add, eOmega_sq_add, map_zero]
  have hC_cube : PowerSeries.C eOmega ^ 3 = 1 := by rw [← map_pow, hω3, map_one]
  have hsc1 : scaleX eOmega f25 = V0 - PowerSeries.C eOmega ^ 2 * X ^ 2 * V2 := by
    rw [hj25, scaleX_sub, scaleX_mul, scaleX_expand3 eOmega hω3,
      scaleX_expand3 eOmega hω3, scaleX_X_pow, map_pow]
  have hsc2 : scaleX (eOmega ^ 2) f25 = V0 - PowerSeries.C eOmega * X ^ 2 * V2 := by
    rw [hj25, scaleX_sub, scaleX_mul, scaleX_expand3 _ hω2_3,
      scaleX_expand3 _ hω2_3, scaleX_X_pow, ← pow_mul, show 2 * 2 = 3 + 1 by decide,
      pow_add, hω3, one_mul, pow_one]
  have hnorm_alg : f25 * scaleX eOmega f25 * scaleX (eOmega ^ 2) f25 = V0 ^ 3 - X ^ 6 * V2 ^ 3 := by
    rw [hsc1, hsc2, hj25]
    linear_combination (-V0 ^ 2 * X ^ 2 * V2 + V0 * X ^ 4 * V2 ^ 2 * PowerSeries.C eOmega) * hC_sq -
      X ^ 6 * V2 ^ 3 * hC_cube
  have hn2 : qPochhammerInf ((X : EInt⟦X⟧) ^ 2) (X ^ 5) *
      scaleX eOmega (qPochhammerInf ((X : EInt⟦X⟧) ^ 2) (X ^ 5)) *
      scaleX (eOmega ^ 2) (qPochhammerInf ((X : EInt⟦X⟧) ^ 2) (X ^ 5)) *
      qPochhammerInf ((X : EInt⟦X⟧) ^ 36) (X ^ 45) =
      qPochhammerInf ((X : EInt⟦X⟧) ^ 6) (X ^ 15) *
        qPochhammerInf ((X : EInt⟦X⟧) ^ 12) (X ^ 15) ^ 3 :=
    qPochhammerInf_cubic_norm_mod5 2 2 (by decide) (by decide)
  have hn3 : qPochhammerInf ((X : EInt⟦X⟧) ^ 3) (X ^ 5) *
      scaleX eOmega (qPochhammerInf ((X : EInt⟦X⟧) ^ 3) (X ^ 5)) *
      scaleX (eOmega ^ 2) (qPochhammerInf ((X : EInt⟦X⟧) ^ 3) (X ^ 5)) *
      qPochhammerInf ((X : EInt⟦X⟧) ^ 9) (X ^ 45) =
      qPochhammerInf ((X : EInt⟦X⟧) ^ 9) (X ^ 15) *
        qPochhammerInf ((X : EInt⟦X⟧) ^ 3) (X ^ 15) ^ 3 :=
    qPochhammerInf_cubic_norm_mod5 3 0 (by decide) (by decide)
  have hn5 : qPochhammerInf ((X : EInt⟦X⟧) ^ 5) (X ^ 5) *
      scaleX eOmega (qPochhammerInf ((X : EInt⟦X⟧) ^ 5) (X ^ 5)) *
      scaleX (eOmega ^ 2) (qPochhammerInf ((X : EInt⟦X⟧) ^ 5) (X ^ 5)) *
      qPochhammerInf ((X : EInt⟦X⟧) ^ 45) (X ^ 45) =
      qPochhammerInf ((X : EInt⟦X⟧) ^ 15) (X ^ 15) *
        qPochhammerInf ((X : EInt⟦X⟧) ^ 15) (X ^ 15) ^ 3 :=
    qPochhammerInf_cubic_norm_mod5 5 2 (by decide) (by decide)
  have hprod_norm :
      f25 * scaleX eOmega f25 * scaleX (eOmega ^ 2) f25 *
        fTheta (-(X : EInt⟦X⟧) ^ 9) (-(X ^ 36)) =
      fTheta (-(X : EInt⟦X⟧) ^ 6) (-(X ^ 9)) * fTheta (-(X : EInt⟦X⟧) ^ 3) (-(X ^ 12)) ^ 3 := by
    dsimp only [f25]; unfold fTheta
    have he5 : (-(X : EInt⟦X⟧) ^ 2) * -(X ^ 3) = X ^ 5 := by ring
    have he45 : (-(X : EInt⟦X⟧) ^ 9) * -(X ^ 36) = X ^ 45 := by ring
    have he15a : (-(X : EInt⟦X⟧) ^ 6) * -(X ^ 9) = X ^ 15 := by ring
    have he15b : (-(X : EInt⟦X⟧) ^ 3) * -(X ^ 12) = X ^ 15 := by ring
    rw [he5, he45, he15a, he15b]; simp only [neg_neg, scaleX_mul]
    set q2 := qPochhammerInf ((X : EInt⟦X⟧) ^ 2) (X ^ 5)
    set q3 := qPochhammerInf ((X : EInt⟦X⟧) ^ 3) (X ^ 5)
    set q5 := qPochhammerInf ((X : EInt⟦X⟧) ^ 5) (X ^ 5)
    set q9 := qPochhammerInf ((X : EInt⟦X⟧) ^ 9) (X ^ 45)
    set q36 := qPochhammerInf ((X : EInt⟦X⟧) ^ 36) (X ^ 45)
    set q45 := qPochhammerInf ((X : EInt⟦X⟧) ^ 45) (X ^ 45)
    calc (q2 * q3 * q5) * (scaleX eOmega q2 * scaleX eOmega q3 * scaleX eOmega q5) *
          (scaleX (eOmega ^ 2) q2 * scaleX (eOmega ^ 2) q3 * scaleX (eOmega ^ 2) q5) *
          (q9 * q36 * q45)
        = (q2 * scaleX eOmega q2 * scaleX (eOmega ^ 2) q2 * q36) *
          (q3 * scaleX eOmega q3 * scaleX (eOmega ^ 2) q3 * q9) *
          (q5 * scaleX eOmega q5 * scaleX (eOmega ^ 2) q5 * q45) := by ring
      _ = _ := by rw [hn2, hn3, hn5]; ring
  rw [hnorm_alg] at hprod_norm
  have h9 : (φ v2_15).expand 3 (by decide) = fTheta (-(X : EInt⟦X⟧) ^ 9) (-(X ^ 36)) := by
    unfold v2_15; rw [map_fTheta, map_neg, map_neg, map_pow, map_pow, PowerSeries.map_X,
      expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, map_pow, PowerSeries.expand_X,
      ← pow_mul, ← pow_mul]
  have h3_12 : (φ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4)))).expand 3 (by decide) =
      fTheta (-(X : EInt⟦X⟧) ^ 3) (-(X ^ 12)) := by
    rw [map_fTheta, map_neg, map_neg, map_pow, PowerSeries.map_X,
      expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, PowerSeries.expand_X, ← pow_mul]
  have h6_9 : (φ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3)))).expand 3 (by decide) =
      fTheta (-(X : EInt⟦X⟧) ^ 6) (-(X ^ 9)) := by
    rw [map_fTheta, map_neg, map_neg, map_pow, map_pow, PowerSeries.map_X,
      expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, map_pow, PowerSeries.expand_X,
      ← pow_mul, ← pow_mul]
  simp only [map_mul, map_sub, map_pow, PowerSeries.expand_X, hmap_exp, h9, h3_12, h6_9]
  rw [show φ X = X from PowerSeries.map_X _, show ((X : EInt⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring]
  simpa only [V0, V2, h9] using hprod_norm

end LostNotebook.MockTheta.TenthOrder


