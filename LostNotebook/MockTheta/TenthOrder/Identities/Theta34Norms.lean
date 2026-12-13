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

private lemma eOmega_sq_add : eOmega ^ 2 + eOmega + 1 = 0 := by rw [sq]; decide
private lemma eOmega_cube : eOmega ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]
  linear_combination (eOmega - 1) * eOmega_sq_add

private lemma intCast_EInt_inj : Function.Injective (Int.castRingHom EInt) := by
  have hcast : ∀ z : ℤ, (Int.castRingHom EInt z).re = z := fun z ↦ by
    induction z using Int.induction_on with
    | zero => rfl
    | succ n ih => simp only [map_add, map_one]; change (Int.castRingHom EInt n).re + 1 = _; rw [ih]
    | pred n ih => simp only [map_sub, map_one]; change (Int.castRingHom EInt (-n)).re - 1 = _; rw [ih]
  intro a b h; have hr := congrArg EInt.re h; rwa [hcast a, hcast b] at hr

/-- Substitutes `X ↦ c * X` in `EInt⟦X⟧`. -/
private noncomputable def scaleX (c : EInt) (f : EInt⟦X⟧) : EInt⟦X⟧ :=
  PowerSeries.mk fun n ↦ c ^ n * f.coeff n

private lemma scaleX_add (c : EInt) (f g : EInt⟦X⟧) :
    scaleX c (f + g) = scaleX c f + scaleX c g := by ext n; simp [scaleX, mul_add]
private lemma scaleX_sub (c : EInt) (f g : EInt⟦X⟧) :
    scaleX c (f - g) = scaleX c f - scaleX c g := by ext n; simp [scaleX, mul_sub]
private lemma scaleX_one (c : EInt) : scaleX c 1 = 1 := by ext n; cases n <;> simp [scaleX]

private lemma scaleX_mul (c : EInt) (f g : EInt⟦X⟧) :
    scaleX c (f * g) = scaleX c f * scaleX c g := by
  ext n; simp only [scaleX, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← (by simpa using hp : p.1 + p.2 = n), pow_add]; ring

private lemma scaleX_X_pow (c : EInt) (k : ℕ) :
    scaleX c ((X : EInt⟦X⟧) ^ k) = PowerSeries.C (c ^ k) * X ^ k := by
  ext n; simp only [scaleX, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with h <;> [subst h; skip] <;> ring

private lemma scaleX_expand3 (c : EInt) (hc : c ^ 3 = 1) (f : EInt⟦X⟧) :
    scaleX c (f.expand 3 (by decide)) = f.expand 3 (by decide) := by
  ext n; simp only [scaleX, PowerSeries.coeff_mk]
  by_cases hd : 3 ∣ n
  · obtain ⟨m, rfl⟩ := hd; rw [pow_mul, hc, one_pow, one_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd, mul_zero]

private lemma qPochhammerInf_cubic_norm_mod5 (r j : ℕ) (hj : j < 3) (hdvd : 3 ∣ 5 * j + r) :
    let ω := eOmega
    let p : EInt⟦X⟧ := qPochhammerInf ((X : EInt⟦X⟧) ^ r) (X ^ 5)
    p * scaleX ω p * scaleX (ω ^ 2) p * qPochhammerInf ((X : EInt⟦X⟧) ^ (3 * (5 * j + r))) (X ^ 45) =
      qPochhammerInf ((X : EInt⟦X⟧) ^ (3 * r)) (X ^ 15) *
        qPochhammerInf ((X : EInt⟦X⟧) ^ (5 * j + r)) (X ^ 15) ^ 3 := by
  intro ω p
  have hω3 : ω ^ 3 = 1 := eOmega_cube
  have hC_sq : PowerSeries.C ω ^ 2 + PowerSeries.C ω + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one PowerSeries.C, ← map_add, eOmega_sq_add, map_zero]
  have hC_cube : PowerSeries.C ω ^ 3 = 1 := by rw [← map_pow, hω3, map_one]
  have hpow : ∀ k : ℕ, ω ^ k = ω ^ (k % 3) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 3]
    rw [pow_add, pow_mul, hω3, one_pow, one_mul]
  have hfac : ∀ (m : ℕ) (t : EInt⟦X⟧),
      (1 - t) * (1 - PowerSeries.C (ω ^ m) * t) * (1 - PowerSeries.C ((ω ^ 2) ^ m) * t) =
        if 3 ∣ m then (1 - t) ^ 3 else 1 - t ^ 3 := fun m t ↦ by
    by_cases h3 : 3 ∣ m
    · obtain ⟨k, rfl⟩ := h3
      rw [ite_eq_left (dvd_mul_right 3 k), pow_mul, hω3, one_pow,
        ← pow_mul, show 2 * (3 * k) = 3 * (2 * k) by ring, pow_mul, hω3, one_pow, map_one]; ring
    · rw [ite_eq_right h3]
      rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with h1 | h2
      · rw [hpow m, h1, pow_one, ← pow_mul, hpow (2 * m), show (2 * m) % 3 = 2 by omega, map_pow]
        linear_combination (t ^ 2 - t) * hC_sq + (t ^ 2 - t ^ 3) * hC_cube
      · rw [hpow m, h2, ← pow_mul, hpow (2 * m), show (2 * m) % 3 = 1 by omega, pow_one, map_pow]
        linear_combination (t ^ 2 - t) * hC_sq + (t ^ 2 - t ^ 3) * hC_cube
  have hfin : ∀ N : ℕ,
      qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N) *
      scaleX ω (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N)) *
      scaleX (ω ^ 2) (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N)) *
      qPochhammer ((X : EInt⟦X⟧) ^ (3 * (5 * j + r))) (X ^ 45) N =
      qPochhammer ((X : EInt⟦X⟧) ^ (3 * r)) (X ^ 15) (3 * N) *
      qPochhammer ((X : EInt⟦X⟧) ^ (5 * j + r)) (X ^ 15) N ^ 3 := fun N ↦ by
    induction N with
    | zero => simp [qPochhammer, scaleX_one]
    | succ N ih =>
      have h1_s : ∀ k, (X : EInt⟦X⟧) ^ r * (X ^ 5) ^ k = X ^ (5 * k + r) := fun k ↦ by
        rw [← pow_mul, ← pow_add, add_comm]
      have hstep_p : ∀ (c : EInt) (k : ℕ),
          scaleX c (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (k + 1)) =
            scaleX c (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) k) *
              (1 - PowerSeries.C (c ^ (5 * k + r)) * X ^ (5 * k + r)) := fun c k ↦ by
        rw [qPochhammer_succ, h1_s, scaleX_mul, scaleX_sub, scaleX_one, scaleX_X_pow]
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
        fun a q m ↦ by simp only [qPochhammer_succ]
      have hsc3 : ∀ (c : EInt),
          scaleX c (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N + 3)) =
            scaleX c (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N)) *
              (1 - PowerSeries.C (c ^ (5 * (3 * N) + r)) * X ^ (5 * (3 * N) + r)) *
              (1 - PowerSeries.C (c ^ (5 * (3 * N + 1) + r)) * X ^ (5 * (3 * N + 1) + r)) *
              (1 - PowerSeries.C (c ^ (5 * (3 * N + 2) + r)) * X ^ (5 * (3 * N + 2) + r)) := fun c ↦ by
        simp only [hstep_p]
      rw [show 3 * (N + 1) = 3 * N + 3 by ring, hsc3 ω, hsc3 (ω ^ 2), hstep3, hstep3,
        qPochhammer_succ, qPochhammer_succ, h1_s, h1_s, h1_s, h15_s, h15_s, h15_s, h45_s, h15j_s]
      have ht0 := h3f (3 * N); have ht1 := h3f (3 * N + 1); have ht2 := h3f (3 * N + 2)
      have hreorg : ∀ (P0 P1 P2 P45 a0 a1 a2 b0 b1 b2 c0 c1 c2 d : EInt⟦X⟧),
          (P0 * a0 * a1 * a2) * (P1 * b0 * b1 * b2) * (P2 * c0 * c1 * c2) * (P45 * d) =
            (P0 * P1 * P2 * P45) * (a0 * b0 * c0) * (a1 * b1 * c1) * (a2 * b2 * c2) * d := by intros; ring
      rw [hreorg, ih]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · rw [ite_eq_left (by omega : 3 ∣ 5 * (3 * N) + r)] at ht0
        rw [ite_eq_right (by omega : ¬ 3 ∣ 5 * (3 * N + 1) + r)] at ht1
        rw [ite_eq_right (by omega : ¬ 3 ∣ 5 * (3 * N + 2) + r)] at ht2
        rw [ht0, ht1, ht2, add_zero]; ring
      · rw [ite_eq_right (by omega : ¬ 3 ∣ 5 * (3 * N) + r)] at ht0
        rw [ite_eq_left (by omega : 3 ∣ 5 * (3 * N + 1) + r)] at ht1
        rw [ite_eq_right (by omega : ¬ 3 ∣ 5 * (3 * N + 2) + r)] at ht2
        rw [ht0, ht1, ht2]; ring
      · rw [ite_eq_right (by omega : ¬ 3 ∣ 5 * (3 * N) + r)] at ht0
        rw [ite_eq_right (by omega : ¬ 3 ∣ 5 * (3 * N + 1) + r)] at ht1
        rw [ite_eq_left (by omega : 3 ∣ 5 * (3 * N + 2) + r)] at ht2
        rw [ht0, ht1, ht2]; ring
  have hcc : ∀ m : ℕ, 0 < m → ((X : EInt⟦X⟧) ^ m).constantCoeff = 0 := fun m hm ↦ by
    simp [zero_pow (Nat.ne_of_gt hm)]
  have hmatch_mul : ∀ (f1 g1 f2 g2 : EInt⟦X⟧) (d : ℕ),
      (∀ i ≤ d, f1.coeff i = g1.coeff i) → (∀ i ≤ d, f2.coeff i = g2.coeff i) →
      ∀ i ≤ d, (f1 * f2).coeff i = (g1 * g2).coeff i := fun _ _ _ _ _ h1 h2 _ hi ↦
    coeff_mul_eq_of_forall_coeff_eq (fun k hk ↦ h1 k (by omega)) (fun k hk ↦ h2 k (by omega))
  ext d; set N := d + 1
  have hL1 : ∀ i ≤ d, (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N)).coeff i = p.coeff i :=
    fun i hi ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf (hcc 5 (by decide)) (by omega)
  have hL2 : ∀ i ≤ d, (scaleX ω (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N))).coeff i = (scaleX ω p).coeff i :=
    fun i hi ↦ by simp only [scaleX, PowerSeries.coeff_mk, hL1 i hi]
  have hL3 : ∀ i ≤ d, (scaleX (ω ^ 2) (qPochhammer ((X : EInt⟦X⟧) ^ r) (X ^ 5) (3 * N))).coeff i = (scaleX (ω ^ 2) p).coeff i :=
    fun i hi ↦ by simp only [scaleX, PowerSeries.coeff_mk, hL1 i hi]
  have hL4 : ∀ i ≤ d, (qPochhammer ((X : EInt⟦X⟧) ^ (3 * (5 * j + r))) (X ^ 45) N).coeff i =
      (qPochhammerInf ((X : EInt⟦X⟧) ^ (3 * (5 * j + r))) (X ^ 45)).coeff i :=
    fun i hi ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf (hcc 45 (by decide)) (by omega)
  have hR1 : ∀ i ≤ d, (qPochhammer ((X : EInt⟦X⟧) ^ (3 * r)) (X ^ 15) (3 * N)).coeff i =
      (qPochhammerInf ((X : EInt⟦X⟧) ^ (3 * r)) (X ^ 15)).coeff i :=
    fun i hi ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf (hcc 15 (by decide)) (by omega)
  have hR2 : ∀ i ≤ d, (qPochhammer ((X : EInt⟦X⟧) ^ (5 * j + r)) (X ^ 15) N).coeff i =
      (qPochhammerInf ((X : EInt⟦X⟧) ^ (5 * j + r)) (X ^ 15)).coeff i :=
    fun i hi ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf (hcc 15 (by decide)) (by omega)
  have hR2_3 : ∀ i ≤ d, (qPochhammer ((X : EInt⟦X⟧) ^ (5 * j + r)) (X ^ 15) N ^ 3).coeff i =
      (qPochhammerInf ((X : EInt⟦X⟧) ^ (5 * j + r)) (X ^ 15) ^ 3).coeff i := by
    rw [pow_three, pow_three]
    exact hmatch_mul _ _ _ _ d hR2 (hmatch_mul _ _ _ _ d hR2 hR2)
  have hLHS := hmatch_mul _ _ _ _ d
    (hmatch_mul _ _ _ _ d (hmatch_mul _ _ _ _ d hL1 hL2) hL3) hL4 d le_rfl
  have hRHS := hmatch_mul _ _ _ _ d hR1 hR2_3 d le_rfl
  rw [← hLHS, ← hRHS, hfin N]

private lemma map_expand3_EInt (f : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom EInt) (f.expand 3 (by decide)) =
      (PowerSeries.map (Int.castRingHom EInt) f).expand 3 (by decide) := by
  ext n; rw [PowerSeries.coeff_map]
  by_cases hd : 3 ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd,
      PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd, map_zero]

private lemma map_expand3_fTheta_neg (a b : ℕ) (ha : 0 < a) :
    (PowerSeries.map (Int.castRingHom EInt)
      (fTheta (-(X : ℤ⟦X⟧) ^ a) (-(X ^ b)))).expand 3 (by decide) =
      fTheta (-(X : EInt⟦X⟧) ^ (3 * a)) (-(X ^ (3 * b))) := by
  have hcc : ((-(X : EInt⟦X⟧) ^ a) * -(X ^ b)).constantCoeff = 0 := by simp [zero_pow (Nat.ne_of_gt ha)]
  rw [map_fTheta, map_neg, map_neg, map_pow, map_pow, PowerSeries.map_X,
    expand_fTheta (by decide) hcc, map_neg, map_neg, map_pow, map_pow, PowerSeries.expand_X,
    ← pow_mul, ← pow_mul]

private lemma fTheta_mod5_cubic_norm {a b a' b' c ja jb : ℕ} {A B C : ℤ⟦X⟧}
    (ha : 0 < a) (ha' : 0 < a') (hab : a + b = 5) (hc : c = 1 ∨ c = 2)
    (hja : ja < 3) (hjb : jb < 3)
    (hda : 3 * a' = 5 * ja + a) (hdb : 3 * b' = 5 * jb + b)
    (hdis : fTheta (-(X : ℤ⟦X⟧) ^ a) (-(X ^ b)) = A.expand 3 (by decide) - X ^ c * B.expand 3 (by decide))
    (hC : C = fTheta (-(X : ℤ⟦X⟧) ^ (3 * a')) (-(X ^ (3 * b')))) :
    (A ^ 3 - X ^ c * B ^ 3) * C =
      fTheta (-(X : ℤ⟦X⟧) ^ a) (-(X ^ b)) *
        fTheta (-(X : ℤ⟦X⟧) ^ a') (-(X ^ b')) ^ 3 := by
  refine PowerSeries.map_injective (Int.castRingHom EInt) intCast_EInt_inj ?_
  refine expand_injective (k := 3) (by decide) ?_
  set φ := PowerSeries.map (Int.castRingHom EInt)
  set fab : EInt⟦X⟧ := fTheta (-(X : EInt⟦X⟧) ^ a) (-(X ^ b))
  set U0 : EInt⟦X⟧ := (φ A).expand 3 (by decide)
  set U1 : EInt⟦X⟧ := (φ B).expand 3 (by decide)
  have hj : fab = U0 - X ^ c * U1 := by
    have h := congrArg φ hdis
    rw [map_fTheta, map_neg, map_neg, map_pow, map_pow, PowerSeries.map_X, map_sub, map_mul,
      map_pow, PowerSeries.map_X, map_expand3_EInt, map_expand3_EInt] at h
    exact h
  have hω3 : eOmega ^ 3 = 1 := eOmega_cube
  have hω2_3 : (eOmega ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]
  have hC_sq : PowerSeries.C eOmega ^ 2 + PowerSeries.C eOmega + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one PowerSeries.C, ← map_add, eOmega_sq_add, map_zero]
  have hC_cube : PowerSeries.C eOmega ^ 3 = 1 := by rw [← map_pow, hω3, map_one]
  have hnorm_alg : fab * scaleX eOmega fab * scaleX (eOmega ^ 2) fab = U0 ^ 3 - X ^ (3 * c) * U1 ^ 3 := by
    rcases hc with rfl | rfl
    · have hsc1 : scaleX eOmega fab = U0 - PowerSeries.C eOmega * X * U1 := by
        rw [hj, scaleX_sub, scaleX_mul, scaleX_expand3 eOmega hω3, scaleX_expand3 eOmega hω3,
          scaleX_X_pow, pow_one, pow_one]
      have hsc2 : scaleX (eOmega ^ 2) fab = U0 - PowerSeries.C eOmega ^ 2 * X * U1 := by
        rw [hj, scaleX_sub, scaleX_mul, scaleX_expand3 _ hω2_3, scaleX_expand3 _ hω2_3,
          scaleX_X_pow, pow_one, pow_one, map_pow]
      rw [hsc1, hsc2, hj, pow_one]
      linear_combination (-U0 ^ 2 * X * U1 + U0 * X ^ 2 * U1 ^ 2 * PowerSeries.C eOmega) * hC_sq -
        X ^ 3 * U1 ^ 3 * hC_cube
    · have hsc1 : scaleX eOmega fab = U0 - PowerSeries.C eOmega ^ 2 * X ^ 2 * U1 := by
        rw [hj, scaleX_sub, scaleX_mul, scaleX_expand3 eOmega hω3, scaleX_expand3 eOmega hω3,
          scaleX_X_pow, map_pow]
      have hsc2 : scaleX (eOmega ^ 2) fab = U0 - PowerSeries.C eOmega * X ^ 2 * U1 := by
        rw [hj, scaleX_sub, scaleX_mul, scaleX_expand3 _ hω2_3, scaleX_expand3 _ hω2_3,
          scaleX_X_pow, ← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_add, hω3, one_mul, pow_one]
      rw [hsc1, hsc2, hj]
      linear_combination (-U0 ^ 2 * X ^ 2 * U1 + U0 * X ^ 4 * U1 ^ 2 * PowerSeries.C eOmega) * hC_sq -
        X ^ 6 * U1 ^ 3 * hC_cube
  have hna := qPochhammerInf_cubic_norm_mod5 a ja hja ⟨a', by omega⟩
  have hnb := qPochhammerInf_cubic_norm_mod5 b jb hjb ⟨b', by omega⟩
  have hn5 := qPochhammerInf_cubic_norm_mod5 5 2 (by decide) (by decide)
  rw [← hda] at hna; rw [← hdb] at hnb
  have hprod_norm :
      fab * scaleX eOmega fab * scaleX (eOmega ^ 2) fab *
        fTheta (-(X : EInt⟦X⟧) ^ (3 * (3 * a'))) (-(X ^ (3 * (3 * b')))) =
      fTheta (-(X : EInt⟦X⟧) ^ (3 * a)) (-(X ^ (3 * b))) *
        fTheta (-(X : EInt⟦X⟧) ^ (3 * a')) (-(X ^ (3 * b'))) ^ 3 := by
    dsimp only [fab]; unfold fTheta
    have he5 : (-(X : EInt⟦X⟧) ^ a) * -(X ^ b) = X ^ 5 := by rw [neg_mul_neg, ← pow_add, hab]
    have he45 : (-(X : EInt⟦X⟧) ^ (3 * (3 * a'))) * -(X ^ (3 * (3 * b'))) = X ^ 45 := by
      rw [neg_mul_neg, ← pow_add, show 3 * (3 * a') + 3 * (3 * b') = 45 by omega]
    have he15a : (-(X : EInt⟦X⟧) ^ (3 * a)) * -(X ^ (3 * b)) = X ^ 15 := by
      rw [neg_mul_neg, ← pow_add, show 3 * a + 3 * b = 15 by omega]
    have he15b : (-(X : EInt⟦X⟧) ^ (3 * a')) * -(X ^ (3 * b')) = X ^ 15 := by
      rw [neg_mul_neg, ← pow_add, show 3 * a' + 3 * b' = 15 by omega]
    rw [he5, he45, he15a, he15b]; simp only [neg_neg, scaleX_mul]
    set qa := qPochhammerInf ((X : EInt⟦X⟧) ^ a) (X ^ 5)
    set qb := qPochhammerInf ((X : EInt⟦X⟧) ^ b) (X ^ 5)
    set q5 := qPochhammerInf ((X : EInt⟦X⟧) ^ 5) (X ^ 5)
    set qa' := qPochhammerInf ((X : EInt⟦X⟧) ^ (3 * (3 * a'))) (X ^ 45)
    set qb' := qPochhammerInf ((X : EInt⟦X⟧) ^ (3 * (3 * b'))) (X ^ 45)
    set q45 := qPochhammerInf ((X : EInt⟦X⟧) ^ 45) (X ^ 45)
    calc (qa * qb * q5) * (scaleX eOmega qa * scaleX eOmega qb * scaleX eOmega q5) *
          (scaleX (eOmega ^ 2) qa * scaleX (eOmega ^ 2) qb * scaleX (eOmega ^ 2) q5) *
          (qa' * qb' * q45)
        = (qa * scaleX eOmega qa * scaleX (eOmega ^ 2) qa * qa') *
          (qb * scaleX eOmega qb * scaleX (eOmega ^ 2) qb * qb') *
          (q5 * scaleX eOmega q5 * scaleX (eOmega ^ 2) q5 * q45) := by ring
      _ = _ := by rw [hna, hnb, hn5]; ring
  rw [hnorm_alg] at hprod_norm
  have hC3 : (PowerSeries.map (Int.castRingHom EInt) C).expand 3 (by decide) =
      fTheta (-(X : EInt⟦X⟧) ^ (3 * (3 * a'))) (-(X ^ (3 * (3 * b')))) := by
    rw [hC]; exact map_expand3_fTheta_neg (3 * a') (3 * b') (by omega)
  simp only [map_mul, map_sub, map_pow]
  dsimp only [φ]
  rw [PowerSeries.map_X, PowerSeries.expand_X, ← pow_mul, hC3,
    map_expand3_fTheta_neg a b ha, map_expand3_fTheta_neg a' b' ha']
  exact hprod_norm

/-- **Cubic Norm of `j(q; 5) = u₀(q³) - q u₁(q³)`**:
`(u₀³ - q u₁³) * u₀ = f(-q, -q⁴) * f(-q², -q³)³`. -/
theorem u0_cube_sub_X_u1_cube :
    (u0_15 ^ 3 - X * u1_15 ^ 3) * u0_15 =
      fTheta (-X : ℤ⟦X⟧) (-(X ^ 4)) * fTheta (-(X ^ 2)) (-(X ^ 3)) ^ 3 := by
  simpa only [pow_one] using
    fTheta_mod5_cubic_norm (a := 1) (b := 4) (a' := 2) (b' := 3) (c := 1) (ja := 1) (jb := 1)
      (A := u0_15) (B := u1_15) (C := u0_15)
      (by decide) (by decide) rfl (Or.inl rfl) (by decide) (by decide) rfl rfl
      (by simpa only [pow_one] using fTheta_1_5_dissect3) rfl

/-- **Cubic Norm of `j(q²; 5) = v₀(q³) - q² v₂(q³)`**:
`(v₀³ - q² v₂³) * v₂ = f(-q², -q³) * f(-q, -q⁴)³`. -/
theorem v0_cube_sub_X2_v2_cube :
    (v0_15 ^ 3 - X ^ 2 * v2_15 ^ 3) * v2_15 =
      fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3)) * fTheta (-X) (-(X ^ 4)) ^ 3 := by
  have h := fTheta_mod5_cubic_norm (a := 2) (b := 3) (a' := 4) (b' := 1) (c := 2) (ja := 2) (jb := 0)
    (A := v0_15) (B := v2_15) (C := v2_15)
    (by decide) (by decide) rfl (Or.inr rfl) (by decide) (by decide) rfl rfl
    fTheta_2_5_dissect3 (by rw [v2_15, fTheta_comm])
  simpa only [pow_one, fTheta_comm (-(X : ℤ⟦X⟧) ^ 4)] using h

end LostNotebook.MockTheta.TenthOrder
