/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.RogersRamanujan
public import LostNotebook.Core.ModularSturm.SturmBound

/-!
# Book p. 48 Level-30 Cubic Theta Identities (`LN_p048_mod_cub1`, `LN_p048_mod_cub2`)

Proves the final two entries of `catalog/pages/lost_notebook_modular_eqs.json`
(closing the modular-equations catalog at 30/30 = 100%):

* `LN_p048_mod_cub1`:
  `f(-q¹³, -q¹⁷)³ + q³ f(-q⁷, -q²³)³ = G(q³) f(-q⁶) f(-q¹⁰)³ / f(-q³⁰)`.
* `LN_p048_mod_cub2`:
  `f(-q¹¹, -q¹⁹)³ + q⁹ f(-q, -q²⁹)³ = H(q³) f(-q⁶) f(-q¹⁰)³ / f(-q³⁰)`.

## Proof Method
1. Prove the universal quintuple product identity directly in `(LaurentPolynomial ℤ)⟦X⟧`:
   `J(T², X) * f(-X) = J(T, X) * (Q(-3) + T⁻¹ Q(3))`
   via three explicit 2D lattice involutions/bijections on `ℤ × ℤ` (using `jacobi_triple_product`
   and Euler's pentagonal number theorem).
2. Map into `(LaurentPolynomial ℂ)⟦X⟧`, apply cube-root scaling `T ↦ ωʲ T` (`j = 0, 1, 2`,
   `ω = exp(2πi/3)`), multiply the three equations, and cancel the unit `f(-X)³` to obtain:
   `(T⁶ X³; X³)_∞ (T⁻⁶; X³)_∞ f(-X)³ = (T³ X³; X³)_∞ (T⁻³; X³)_∞ (Q(-3)³ + T⁻³ Q(3)³)`.
3. Specialize `(X, T⁻¹) ↦ (q¹⁰, qʳ)` for `r ∈ {1, 3}` via slope-3 `HahnSeries` evaluation,
   pull back to `ℤ⟦X⟧`, and split `f(-q⁶)`, `G(q³)`, `H(q³)` modulo 30 via
   `qPochhammerInf_multisection`.
-/

@[expose] public section

open Finset Function PowerSeries LaurentPolynomial
open LostNotebook LostNotebook.Core.BilateralTheta LostNotebook.Core.ModularSturm

namespace LostNotebook.Wave3.SturmModular

/-! ### Section 1: Laurent-Polynomial Endomorphisms & Pentagonal Series -/

section QuintupleLaurent

private lemma lp_coeff_add {A : Type*} [CommRing A] (p q : LaurentPolynomial A) (m : ℤ) :
    (p + q).coeff m = p.coeff m + q.coeff m := rfl
private lemma lp_coeff_sub {A : Type*} [CommRing A] (p q : LaurentPolynomial A) (m : ℤ) :
    (p - q).coeff m = p.coeff m - q.coeff m := rfl
private lemma lp_coeff_zero {A : Type*} [CommRing A] (m : ℤ) :
    (0 : LaurentPolynomial A).coeff m = 0 := rfl
private lemma lp_coeff_sum {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial A) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma lp_coeff_C_mul_T {A : Type*} [CommRing A] (a : A) (n m : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T n).coeff m = if n = m then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]; exact Finsupp.single_apply
private lemma lp_coeff_C {A : Type*} [CommRing A] (a : A) (m : ℤ) :
    (LaurentPolynomial.C a).coeff m = if 0 = m then a else 0 := by simpa using lp_coeff_C_mul_T a 0 m

private lemma lp_coeff_T_mul {A : Type*} [CommRing A] (n : ℤ) (p : LaurentPolynomial A) (m : ℤ) :
    (LaurentPolynomial.T n * p).coeff m = p.coeff (m - n) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q ihp ihq => rw [mul_add, lp_coeff_add, lp_coeff_add, ihp, ihq]
  | C_mul_T a k =>
    rw [show LaurentPolynomial.T n * (LaurentPolynomial.C k * LaurentPolynomial.T a) =
        LaurentPolynomial.C k * LaurentPolynomial.T (a + n) by rw [LaurentPolynomial.T_add]; ring,
      lp_coeff_C_mul_T, lp_coeff_C_mul_T]
    by_cases h : a + n = m
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

private noncomputable def lpUnitT (A : Type*) [CommRing A] (k : ℤ) : (LaurentPolynomial A)ˣ where
  val := LaurentPolynomial.T k
  inv := LaurentPolynomial.T (-k)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private lemma lpUnitT_zpow {A : Type*} [CommRing A] (k m : ℤ) :
    (((lpUnitT A k) ^ m : (LaurentPolynomial A)ˣ) : LaurentPolynomial A) = LaurentPolynomial.T (k * m) := by
  rcases Int.eq_nat_or_neg m with ⟨t, rfl | rfl⟩
  · simp [lpUnitT, LaurentPolynomial.T_pow, mul_comm]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change (LaurentPolynomial.T (-k) : LaurentPolynomial A) ^ t = LaurentPolynomial.T (k * -(t : ℤ))
    rw [LaurentPolynomial.T_pow]; congr 1; ring

private noncomputable def lpMap {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    LaurentPolynomial A →+* LaurentPolynomial B :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp φ) (lpUnitT B 1)

private lemma lpMap_T {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (n : ℤ) :
    lpMap φ (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  simp only [lpMap, LaurentPolynomial.eval₂_T, lpUnitT_zpow, one_mul]
private lemma lpMap_C {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    lpMap φ (LaurentPolynomial.C a) = LaurentPolynomial.C (φ a) := by simp [lpMap]

private lemma lpMap_coeff {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (p : LaurentPolynomial A) (m : ℤ) : (lpMap φ p).coeff m = φ (p.coeff m) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, lp_coeff_add, lp_coeff_add, map_add, ihp, ihq]
  | C_mul_T n a => rw [map_mul, lpMap_C, lpMap_T, lp_coeff_C_mul_T, lp_coeff_C_mul_T]; split_ifs <;> simp

/-- Ring endomorphism `T m ↦ T (k * m)` on `LaurentPolynomial R` (`k : ℤ`). -/
private noncomputable def laurentPow (R : Type*) [CommRing R] (k : ℤ) :
    LaurentPolynomial R →+* LaurentPolynomial R :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C (lpUnitT R k)

private lemma laurentPow_T {R : Type*} [CommRing R] (k m : ℤ) :
    laurentPow R k (LaurentPolynomial.T m) = LaurentPolynomial.T (k * m) := by
  simp only [laurentPow, LaurentPolynomial.eval₂_T, lpUnitT_zpow]
private lemma laurentPow_C {R : Type*} [CommRing R] (k : ℤ) (a : R) :
    laurentPow R k (LaurentPolynomial.C a) = LaurentPolynomial.C a := by simp [laurentPow]

private lemma coeff_laurentPow_two {R : Type*} [CommRing R] (p : LaurentPolynomial R) (m : ℤ) :
    (laurentPow R 2 p).coeff m = if (2 : ℤ) ∣ m then p.coeff (m / 2) else 0 := by
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T n a =>
    rw [map_mul, laurentPow_C, laurentPow_T, lp_coeff_C_mul_T, lp_coeff_C_mul_T]
    by_cases h : (2 : ℤ) ∣ m
    · rw [ite_eq_left h]
      by_cases hm : 2 * n = m
      · rw [ite_eq_left hm, ← hm, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0), ite_eq_left rfl]
      · rw [ite_eq_right hm, ite_eq_right (fun hnd ↦ hm (by rw [hnd, Int.mul_ediv_cancel' h]))]
    · rw [ite_eq_right h, ite_eq_right (fun hm ↦ h ⟨n, hm.symm⟩)]
  | add p q ihp ihq => rw [map_add, lp_coeff_add, lp_coeff_add, ihp, ihq]; split_ifs <;> simp

/-- Ring endomorphism `T m ↦ u^m • T m` on `LaurentPolynomial ℂ` for `u : ℂˣ`. -/
private noncomputable def scaleT (u : ℂˣ) : LaurentPolynomial ℂ →+* LaurentPolynomial ℂ :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    (Units.map (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ).toMonoidHom u * lpUnitT ℂ 1)

private lemma scaleT_T (u : ℂˣ) (m : ℤ) :
    scaleT u (LaurentPolynomial.T m) = LaurentPolynomial.C ((u : ℂ) ^ m) * LaurentPolynomial.T m := by
  simp only [scaleT, LaurentPolynomial.eval₂_T, mul_zpow, Units.val_mul, lpUnitT_zpow, one_mul,
    ← map_zpow, Units.coe_map]
  rw [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_zpow_eq_zpow_val]
private lemma scaleT_C (u : ℂˣ) (a : ℂ) : scaleT u (LaurentPolynomial.C a) = LaurentPolynomial.C a := by simp [scaleT]

private lemma coeff_scaleT (u : ℂˣ) (p : LaurentPolynomial ℂ) (m : ℤ) :
    (scaleT u p).coeff m = (u : ℂ) ^ m * p.coeff m := by
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T n a =>
    rw [map_mul, scaleT_C, scaleT_T, ← mul_assoc, ← map_mul LaurentPolynomial.C, lp_coeff_C_mul_T, lp_coeff_C_mul_T]
    split_ifs with h <;> [subst h; skip] <;> ring
  | add p q ihp ihq => rw [map_add, lp_coeff_add, lp_coeff_add, ihp, ihq]; ring

/-- Pentagonal series `Q_s(T, X) = ∑_{d ∈ ℤ} (-1)^d T^{s d} X^{d(3d-1)/2}` in `(LaurentPolynomial R)⟦X⟧`. -/
private noncomputable def pentLaurent (R : Type*) [CommRing R] (s : ℤ) : (LaurentPolynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ d ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ),
      if qPent d = n then LaurentPolynomial.C (sAlt d : R) * LaurentPolynomial.T (s * d) else 0

private lemma coeff_pentLaurent_coeff {R : Type*} [CommRing R] (s : ℤ) (n : ℕ) (m : ℤ) :
    ((pentLaurent R s).coeff n).coeff m =
      ∑ d ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ),
        if qPent d = n ∧ s * d = m then (sAlt d : R) else 0 := by
  rw [pentLaurent, PowerSeries.coeff_mk, lp_coeff_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases h1 : qPent d = n
  · rw [ite_eq_left h1, lp_coeff_C_mul_T]; by_cases h2 : s * d = m <;> simp [h1, h2]
  · simp [h1]

private lemma map_pentLaurent {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (s : ℤ) :
    PowerSeries.map (lpMap φ) (pentLaurent R s) = pentLaurent S s := by
  ext n m
  rw [PowerSeries.coeff_map, lpMap_coeff, coeff_pentLaurent_coeff, coeff_pentLaurent_coeff, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma pentLaurent_zero_eq_eulerProd (R : Type*) [CommRing R] :
    pentLaurent R 0 = eulerProd (LaurentPolynomial R) := by
  have heulZ : eulerProd ℤ = theta1D qPent sAlt := by
    rw [← fTheta_neg_X_X_sq ℤ, fTheta_comm,
      show fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-X) = fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ (3 - 2))) by simp,
      fTheta_neg_eq_theta1D (k := 3) (r := 2) (by decide) (by decide)]
    ext n; simp only [theta1D, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have h1 := jtpPowExp_cast (k := 3) (r := 2) (by decide) (by decide) d
    have := two_mul_triInt d; have := two_mul_qPent d
    rw [show jtpPowExp 3 2 d = qPent d by
      have : (2 : ℤ) * (jtpPowExp 3 2 d : ℤ) = (2 : ℤ) * (qPent d : ℤ) := by norm_num at h1; linarith
      omega]
  have hmap := congrArg (PowerSeries.map (LaurentPolynomial.C.comp (Int.castRingHom R))) heulZ
  rw [map_eulerProd] at hmap; rw [hmap]
  ext n m
  rw [coeff_pentLaurent_coeff, PowerSeries.coeff_map, RingHom.comp_apply, lp_coeff_C, theta1D, PowerSeries.coeff_mk]
  by_cases hm0 : m = 0
  · subst hm0; rw [ite_eq_left rfl, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · rw [ite_eq_right (Ne.symm hm0)]
    exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hm0 (by simpa using h.2.symm)

/-! ### Section 2: Universal Quintuple Product Identity in `(LaurentPolynomial ℤ)⟦X⟧` -/

private lemma coeff_laurent_mul_eq_finsum {f g : (LaurentPolynomial ℤ)⟦X⟧}
    {Q₁ Q₂ : ℤ → ℕ} {L₁ L₂ : ℤ → ℤ} {s₁ s₂ : ℤ → ℤ}
    (hQ₁ : ∀ a : ℤ, a.natAbs ≤ Q₁ a + 1) (hQ₂ : ∀ b : ℤ, b.natAbs ≤ Q₂ b + 1)
    (hf : ∀ i j, (f.coeff i).coeff j = ∑ᶠ a : ℤ, if Q₁ a = i ∧ L₁ a = j then s₁ a else 0)
    (hg : ∀ i j, (g.coeff i).coeff j = ∑ᶠ b : ℤ, if Q₂ b = i ∧ L₂ b = j then s₂ b else 0)
    (n : ℕ) (m : ℤ) :
    ((f * g).coeff n).coeff m =
      ∑ᶠ p : ℤ × ℤ, if Q₁ p.1 + Q₂ p.2 = n ∧ L₁ p.1 + L₂ p.2 = m then s₁ p.1 * s₂ p.2 else 0 := by
  set box := Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)
  have hcoeff_eq : ∀ {h : (LaurentPolynomial ℤ)⟦X⟧} {Q : ℤ → ℕ} {L s : ℤ → ℤ},
      (∀ a : ℤ, a.natAbs ≤ Q a + 1) →
      (∀ i j, (h.coeff i).coeff j = ∑ᶠ a : ℤ, if Q a = i ∧ L a = j then s a else 0) →
      ∀ {k : ℕ}, k ≤ n → h.coeff k = ∑ a ∈ box,
        if Q a = k then LaurentPolynomial.C (s a) * LaurentPolynomial.T (L a) else 0 := by
    intro h Q L s hQ hh k hk; ext j
    rw [hh, lp_coeff_sum, finsum_eq_sum_of_support_subset _ (s := box) (fun a ha ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at ha
      have := hQ a; simp only [Finset.mem_coe, box, Finset.mem_Icc]; omega)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h1 : Q a = k
    · rw [ite_eq_left h1, lp_coeff_C_mul_T]; by_cases h2 : L a = j <;> simp [h1, h2]
    · simp [h1]
  have hRHS_box : (∑ᶠ p : ℤ × ℤ,
      if Q₁ p.1 + Q₂ p.2 = n ∧ L₁ p.1 + L₂ p.2 = m then s₁ p.1 * s₂ p.2 else 0) =
      ∑ a ∈ box, ∑ b ∈ box, if Q₁ a + Q₂ b = n ∧ L₁ a + L₂ b = m then s₁ a * s₂ b else 0 := by
    rw [finsum_eq_sum_of_support_subset _ (s := box ×ˢ box) (fun p hp ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
      have := hQ₁ p.1; have := hQ₂ p.2
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, box, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩), Finset.sum_product]
  rw [hRHS_box, PowerSeries.coeff_mul, lp_coeff_sum]
  have hterm : ∀ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (f.coeff kl.1 * g.coeff kl.2).coeff m =
      ∑ a ∈ box, ∑ b ∈ box, if Q₁ a = kl.1 ∧ Q₂ b = kl.2 ∧ L₁ a + L₂ b = m then s₁ a * s₂ b else 0 := by
    intro kl hkl; have hadd : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [hcoeff_eq hQ₁ hf (by omega), hcoeff_eq hQ₂ hg (by omega), Finset.sum_mul, lp_coeff_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, lp_coeff_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h1 : Q₁ a = kl.1
    · by_cases h2 : Q₂ b = kl.2
      · rw [ite_eq_left h1, ite_eq_left h2,
          show LaurentPolynomial.C (s₁ a) * LaurentPolynomial.T (L₁ a) *
              (LaurentPolynomial.C (s₂ b) * LaurentPolynomial.T (L₂ b)) =
              LaurentPolynomial.C (s₁ a * s₂ b) * LaurentPolynomial.T (L₁ a + L₂ b) by
            rw [map_mul LaurentPolynomial.C, LaurentPolynomial.T_add]; ring, lp_coeff_C_mul_T]
        by_cases h3 : L₁ a + L₂ b = m <;> simp [h1, h2, h3]
      · simp [h2]
    · simp [h1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hcond : Q₁ a + Q₂ b = n ∧ L₁ a + L₂ b = m
  · rw [ite_eq_left hcond, Finset.sum_eq_single (Q₁ a, Q₂ b)
      (fun _ _ hne ↦ ite_eq_right fun ⟨h1, h2, _⟩ ↦ hne (Prod.ext h1.symm h2.symm))
      (fun hnot ↦ absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hcond.1) hnot)]
    simp [hcond.2]
  · rw [ite_eq_right hcond]
    exact Finset.sum_eq_zero fun kl hkl ↦ ite_eq_right fun ⟨h1, h2, h3⟩ ↦
      hcond ⟨by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl; omega, h3⟩

private lemma triInt_add_qPent_eq {a b x y : ℤ}
    (h : (2 * a) ^ 2 + 2 * (2 * a) + 3 * (2 * b) ^ 2 - 2 * (2 * b) =
         (2 * x) ^ 2 + 2 * (2 * x) + 3 * (2 * y) ^ 2 - 2 * (2 * y)) :
    triInt a + qPent b = triInt x + qPent y := by
  have h1 : (2 : ℤ) * ((triInt a + qPent b : ℕ) : ℤ) = a * (a + 1) + b * (3 * b - 1) := by
    push_cast; linarith [two_mul_triInt a, two_mul_qPent b]
  have h2 : (2 : ℤ) * ((triInt x + qPent y : ℕ) : ℤ) = x * (x + 1) + y * (3 * y - 1) := by
    push_cast; linarith [two_mul_triInt x, two_mul_qPent y]
  have : (4 : ℤ) * (a * (a + 1) + b * (3 * b - 1)) = (4 : ℤ) * (x * (x + 1) + y * (3 * y - 1)) := by
    linear_combination h
  omega

/-- **Universal Quintuple Product Identity** in `(LaurentPolynomial ℤ)⟦X⟧`:
`J(T², X) * f(-X) = J(T, X) * (Q_{-3}(T, X) + T⁻¹ Q_3(T, X))`. -/
private theorem quintuple_laurent_int :
    PowerSeries.map (laurentPow ℤ 2) (jtpSeries ℤ) * pentLaurent ℤ 0 =
      jtpSeries ℤ *
        (pentLaurent ℤ (-3) + PowerSeries.C (LaurentPolynomial.T (-1)) * pentLaurent ℤ 3) := by
  have hjtp : ∀ i j, ((jtpSeries ℤ).coeff i).coeff j =
      ∑ᶠ a : ℤ, if triInt a = i ∧ a = j then sAlt a else 0 := fun i j ↦ by
    rw [coeff_jtpSeries_coeff, finsum_eq_single (f := fun a : ℤ ↦ if triInt a = i ∧ a = j then sAlt a else 0) j
      (fun _ ha ↦ ite_eq_right fun h ↦ ha h.2)]
    by_cases h : triInt j = i
    · rw [ite_eq_left h, ite_eq_left ⟨h, rfl⟩]
      rcases Int.eq_nat_or_neg j with ⟨t, rfl | rfl⟩ <;> simp [sAlt, Int.negOnePow_neg, Int.coe_negOnePow_natCast]
    · simp [h]
  have hjtp2 : ∀ i j, ((PowerSeries.map (laurentPow ℤ 2) (jtpSeries ℤ)).coeff i).coeff j =
      ∑ᶠ a : ℤ, if triInt a = i ∧ 2 * a = j then sAlt a else 0 := fun i j ↦ by
    rw [PowerSeries.coeff_map, coeff_laurentPow_two]
    by_cases h2 : (2 : ℤ) ∣ j
    · rw [ite_eq_left h2, hjtp i (j / 2)]
      exact finsum_congr fun a ↦ by
        simp only [show (a = j / 2) ↔ (2 * a = j) from ⟨fun h ↦ by rw [h, Int.mul_ediv_cancel' h2], fun h ↦ by omega⟩]
    · rw [ite_eq_right h2]
      exact (finsum_eq_zero_of_forall_eq_zero fun a ↦ ite_eq_right fun h ↦ h2 ⟨a, h.2.symm⟩).symm
  have hpentC : ∀ (s : ℤ) (i : ℕ) (j : ℤ), ((pentLaurent ℤ s).coeff i).coeff j =
      ∑ᶠ b : ℤ, if qPent b = i ∧ s * b = j then sAlt b else 0 := fun s i j ↦ by
    rw [coeff_pentLaurent_coeff,
      finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-(i + 1 : ℤ)) (i + 1 : ℤ)) (fun b hb ↦ by
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hb
        have := bound_qPent b; simp only [Finset.mem_coe, Finset.mem_Icc]; omega)]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hpent3_shift : ∀ (i : ℕ) (j : ℤ),
      ((PowerSeries.C (LaurentPolynomial.T (-1 : ℤ)) * pentLaurent ℤ 3).coeff i).coeff j =
      ∑ᶠ b : ℤ, if qPent b = i ∧ 3 * b - 1 = j then sAlt b else 0 := fun i j ↦ by
    rw [PowerSeries.coeff_C_mul, lp_coeff_T_mul, hpentC 3 i (j - (-1))]
    exact finsum_congr fun b ↦ by simp only [show (3 * b = j - -1) ↔ (3 * b - 1 = j) by omega]
  have hbTri : ∀ a : ℤ, a.natAbs ≤ triInt a + 1 := fun a ↦ by simpa [qTri] using bound_qTri a
  ext n m
  rw [mul_add, map_add, lp_coeff_add,
    coeff_laurent_mul_eq_finsum hbTri bound_qPent hjtp2 (hpentC 0),
    coeff_laurent_mul_eq_finsum hbTri bound_qPent hjtp (hpentC (-3)),
    coeff_laurent_mul_eq_finsum hbTri bound_qPent hjtp hpent3_shift]
  simp only [zero_mul, add_zero, neg_mul, ← sub_eq_add_neg, ← sAlt_add,
    show ∀ a b : ℤ, a + (3 * b - 1) = a + 3 * b - 1 by intros; ring]
  set fL : ℤ × ℤ → ℤ := fun p ↦ if triInt p.1 + qPent p.2 = n ∧ 2 * p.1 = m then sAlt (p.1 + p.2) else 0
  set fR1 : ℤ × ℤ → ℤ := fun p ↦ if triInt p.1 + qPent p.2 = n ∧ p.1 - 3 * p.2 = m then sAlt (p.1 + p.2) else 0
  set fR2 : ℤ × ℤ → ℤ := fun p ↦ if triInt p.1 + qPent p.2 = n ∧ p.1 + 3 * p.2 - 1 = m then sAlt (p.1 + p.2) else 0
  have hfin_box : ∀ (g : ℤ × ℤ → ℤ),
      (∀ p, g p ≠ 0 → triInt p.1 + qPent p.2 = n) → (Function.support g).Finite := fun g hg ↦
    ((Set.finite_Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).prod (Set.finite_Icc (-(n + 1 : ℤ)) (n + 1 : ℤ))).subset
      fun p hp ↦ by
        have := hg p (Function.mem_support.mp hp); have := hbTri p.1; have := bound_qPent p.2
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  set Pev : ℤ × ℤ → Prop := fun p ↦ (p.1 + p.2) % 2 = 0
  have hspL := finsum_split_pred Pev (hfin_box fL fun p hp ↦ by simp only [fL, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp; exact hp.1.1)
  have hspR1 := finsum_split_pred Pev (hfin_box fR1 fun p hp ↦ by simp only [fR1, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp; exact hp.1.1)
  have hspR2 := finsum_split_pred Pev (hfin_box fR2 fun p hp ↦ by simp only [fR2, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp; exact hp.1.1)
  have hBij1 : (∑ᶠ p : ℤ × ℤ, if Pev p then fL p else 0) = ∑ᶠ p : ℤ × ℤ, if Pev p then fR1 p else 0 := by
    let φ : ℤ × ℤ → ℤ × ℤ := fun p ↦ ((p.1 - 3 * p.2) / 2, -(p.1 + p.2) / 2)
    refine finsum_pred_eq_finsum_pred (P := Pev) (R := Pev) φ φ
      (fun p hp ↦ by simp only [Pev, φ] at hp ⊢; omega) (fun p hp ↦ by simp only [Pev, φ] at hp ⊢; omega)
      (fun p hp ↦ by simp only [Pev, φ] at hp ⊢; ext <;> dsimp <;> omega)
      (fun p hp ↦ by simp only [Pev, φ] at hp ⊢; ext <;> dsimp <;> omega) fL fR1 fun p hp ↦ ?_
    simp only [Pev, φ, fL, fR1] at hp ⊢
    set a := (p.1 - 3 * p.2) / 2; set b := -(p.1 + p.2) / 2
    have ha2 : 2 * a = p.1 - 3 * p.2 := by omega
    have hb2 : 2 * b = -(p.1 + p.2) := by omega
    rw [triInt_add_qPent_eq (a := a) (b := b) (x := p.1) (y := p.2) (by rw [ha2, hb2]; ring),
      show a - 3 * b = 2 * p.1 by omega, sAlt_eq_of_mod_two (by omega : (a + b) % 2 = (p.1 + p.2) % 2)]
  have hBij2 : (∑ᶠ p : ℤ × ℤ, if ¬ Pev p then fL p else 0) = ∑ᶠ p : ℤ × ℤ, if ¬ Pev p then fR2 p else 0 := by
    let φ : ℤ × ℤ → ℤ × ℤ := fun p ↦ ((p.1 + 3 * p.2 - 1) / 2, (p.1 - p.2 + 1) / 2)
    refine finsum_pred_eq_finsum_pred (P := fun p ↦ ¬ Pev p) (R := fun p ↦ ¬ Pev p) φ φ
      (fun p hp ↦ by simp only [Pev, φ] at hp ⊢; omega) (fun p hp ↦ by simp only [Pev, φ] at hp ⊢; omega)
      (fun p hp ↦ by simp only [Pev, φ] at hp ⊢; ext <;> dsimp <;> omega)
      (fun p hp ↦ by simp only [Pev, φ] at hp ⊢; ext <;> dsimp <;> omega) fL fR2 fun p hp ↦ ?_
    simp only [Pev, φ, fL, fR2] at hp ⊢
    set a := (p.1 + 3 * p.2 - 1) / 2; set b := (p.1 - p.2 + 1) / 2
    have ha2 : 2 * a = p.1 + 3 * p.2 - 1 := by omega
    have hb2 : 2 * b = p.1 - p.2 + 1 := by omega
    rw [triInt_add_qPent_eq (a := a) (b := b) (x := p.1) (y := p.2) (by rw [ha2, hb2]; ring),
      show a + 3 * b - 1 = 2 * p.1 by omega, sAlt_eq_of_mod_two (by omega : (a + b) % 2 = (p.1 + p.2) % 2)]
  have hBij3 : (∑ᶠ p : ℤ × ℤ, if ¬ Pev p then fR1 p else 0) = -(∑ᶠ p : ℤ × ℤ, if Pev p then fR2 p else 0) := by
    rw [← finsum_neg_distrib, show (fun p : ℤ × ℤ ↦ -(if Pev p then fR2 p else 0)) =
        fun p : ℤ × ℤ ↦ if Pev p then -fR2 p else 0 by ext p; split_ifs <;> ring]
    let φ : ℤ × ℤ → ℤ × ℤ := fun p ↦ ((-p.1 - 3 * p.2 - 1) / 2, (p.1 - p.2 + 1) / 2)
    let ψ : ℤ × ℤ → ℤ × ℤ := fun p ↦ ((-p.1 + 3 * p.2 - 2) / 2, (-p.1 - p.2) / 2)
    refine finsum_pred_eq_finsum_pred (P := fun p ↦ ¬ Pev p) (R := Pev) φ ψ
      (fun p hp ↦ by simp only [Pev, φ] at hp ⊢; omega) (fun p hp ↦ by simp only [Pev, ψ] at hp ⊢; omega)
      (fun p hp ↦ by simp only [Pev, φ, ψ] at hp ⊢; ext <;> dsimp <;> omega)
      (fun p hp ↦ by simp only [Pev, φ, ψ] at hp ⊢; ext <;> dsimp <;> omega) fR1 (fun p ↦ -fR2 p) fun p hp ↦ ?_
    simp only [Pev, φ, fR1, fR2] at hp ⊢
    set c' := (-p.1 - 3 * p.2 - 1) / 2; set d' := (p.1 - p.2 + 1) / 2
    have hc2 : 2 * c' = -p.1 - 3 * p.2 - 1 := by omega
    have hd2 : 2 * d' = p.1 - p.2 + 1 := by omega
    rw [triInt_add_qPent_eq (a := c') (b := d') (x := p.1) (y := p.2) (by rw [hc2, hd2]; ring),
      show c' + 3 * d' - 1 = p.1 - 3 * p.2 by omega,
      sAlt_eq_neg_of_mod_two (a := c' + d') (b := p.1 + p.2) (by omega)]; split_ifs <;> ring
  linarith

/-! ### Section 3: Cube-Root Product Collapse in `(LaurentPolynomial ℂ)⟦X⟧` -/

private lemma qPochhammerInf_mul_cube_root {R : Type*} [CommRing R] {ω : R}
    (hω3 : ω ^ 3 = 1) (hωc : 1 + ω + ω ^ 2 = 0) {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q * qPochhammerInf (PowerSeries.C ω * a) q * qPochhammerInf (PowerSeries.C (ω ^ 2) * a) q =
    qPochhammerInf (a ^ 3) (q ^ 3) := by
  have hfin : ∀ N : ℕ, qPochhammer a q N * qPochhammer (PowerSeries.C ω * a) q N *
      qPochhammer (PowerSeries.C (ω ^ 2) * a) q N = qPochhammer (a ^ 3) (q ^ 3) N := fun N ↦ by
    induction N with
    | zero => simp [qPochhammer]
    | succ N ih =>
      rw [qPochhammer_succ, qPochhammer_succ, qPochhammer_succ, qPochhammer_succ]
      have h3 : (1 - a * q ^ N) * (1 - PowerSeries.C ω * a * q ^ N) *
          (1 - PowerSeries.C (ω ^ 2) * a * q ^ N) = 1 - a ^ 3 * (q ^ 3) ^ N := by
        have hC3 : PowerSeries.C ω ^ 3 = 1 := by rw [← map_pow, hω3, map_one]
        have hCc : 1 + PowerSeries.C ω + PowerSeries.C ω ^ 2 = 0 := by
          rw [← map_pow, ← map_one PowerSeries.C, ← map_add, ← map_add, hωc, map_zero]
        rw [map_pow, show (q ^ 3) ^ N = (q ^ N) ^ 3 by rw [← pow_mul, ← pow_mul, mul_comm]]
        linear_combination -(a * q ^ N) * (1 - a * q ^ N * PowerSeries.C ω) * hCc - (a ^ 3 * (q ^ N) ^ 3) * hC3
      calc _ = (qPochhammer a q N * qPochhammer (PowerSeries.C ω * a) q N *
              qPochhammer (PowerSeries.C (ω ^ 2) * a) q N) *
            ((1 - a * q ^ N) * (1 - PowerSeries.C ω * a * q ^ N) * (1 - PowerSeries.C (ω ^ 2) * a * q ^ N)) := by ring
        _ = _ := by rw [ih, h3]
  ext d
  have hq3 : (q ^ 3).constantCoeff = 0 := by simp [hq]
  have h1 := coeff_mul_eq_of_forall_coeff_eq
    (f₁ := qPochhammer a q (d + 1) * qPochhammer (PowerSeries.C ω * a) q (d + 1))
    (f₂ := qPochhammerInf a q * qPochhammerInf (PowerSeries.C ω * a) q)
    (g₁ := qPochhammer (PowerSeries.C (ω ^ 2) * a) q (d + 1))
    (g₂ := qPochhammerInf (PowerSeries.C (ω ^ 2) * a) q) (n := d)
    (fun _ hj ↦ coeff_mul_eq_of_forall_coeff_eq
      (fun _ hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega))
      (fun _ hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)))
    (fun _ hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega))
  rw [← h1, hfin (d + 1), coeff_qPochhammer_eq_coeff_qPochhammerInf hq3 (by omega)]

/-- Universal cubic product identity in `(LaurentPolynomial ℂ)⟦X⟧`. -/
private theorem cubic_laurent_complex :
    qPochhammerInf (PowerSeries.C (LaurentPolynomial.T 6) * (X : (LaurentPolynomial ℂ)⟦X⟧) ^ 3) (X ^ 3) *
      qPochhammerInf (PowerSeries.C (LaurentPolynomial.T (-6))) (X ^ 3) *
      (eulerProd (LaurentPolynomial ℂ)) ^ 3 =
    qPochhammerInf (PowerSeries.C (LaurentPolynomial.T 3) * (X : (LaurentPolynomial ℂ)⟦X⟧) ^ 3) (X ^ 3) *
      qPochhammerInf (PowerSeries.C (LaurentPolynomial.T (-3))) (X ^ 3) *
      (pentLaurent ℂ (-3) ^ 3 + PowerSeries.C (LaurentPolynomial.T (-3)) * pentLaurent ℂ 3 ^ 3) := by
  have hqC := congrArg (PowerSeries.map (lpMap (Int.castRingHom ℂ))) quintuple_laurent_int
  have hcomm2 : PowerSeries.map (lpMap (Int.castRingHom ℂ)) (PowerSeries.map (laurentPow ℤ 2) (jtpSeries ℤ)) =
      PowerSeries.map (laurentPow ℂ 2) (jtpSeries ℂ) := by
    ext d m; rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, lpMap_coeff,
      coeff_laurentPow_two, coeff_laurentPow_two]
    split_ifs with h2
    · rw [coeff_jtpSeries_coeff, coeff_jtpSeries_coeff]; split_ifs <;> simp
    · simp
  have hjtpC : PowerSeries.map (lpMap (Int.castRingHom ℂ)) (jtpSeries ℤ) = jtpSeries ℂ := by
    ext d m; rw [PowerSeries.coeff_map, lpMap_coeff, coeff_jtpSeries_coeff, coeff_jtpSeries_coeff]; split_ifs <;> simp
  simp only [map_mul, map_add, PowerSeries.map_C, lpMap_T, map_pentLaurent, map_eulerProd,
    hcomm2, hjtpC, pentLaurent_zero_eq_eulerProd] at hqC
  have hjtp2 : PowerSeries.map (laurentPow ℂ 2) (jtpSeries ℂ) =
      eulerProd (LaurentPolynomial ℂ) * qPochhammerInf (PowerSeries.C (LaurentPolynomial.T 2) * X) X *
        qPochhammerInf (PowerSeries.C (LaurentPolynomial.T (-2))) X := by
    rw [← jacobi_triple_product ℂ]
    simp only [map_mul, map_eulerProd, map_qPochhammerInf, PowerSeries.map_C, PowerSeries.map_X, laurentPow_T]
    norm_num
  rw [hjtp2, ← jacobi_triple_product ℂ] at hqC
  have hbase : qPochhammerInf (PowerSeries.C (LaurentPolynomial.T 2) * X) X *
      qPochhammerInf (PowerSeries.C (LaurentPolynomial.T (-2))) X * eulerProd (LaurentPolynomial ℂ) =
      qPochhammerInf (PowerSeries.C (LaurentPolynomial.T 1) * X) X *
      qPochhammerInf (PowerSeries.C (LaurentPolynomial.T (-1))) X *
      (pentLaurent ℂ (-3) + PowerSeries.C (LaurentPolynomial.T (-1)) * pentLaurent ℂ 3) :=
    (isUnit_eulerProd (LaurentPolynomial ℂ)).mul_left_cancel (by linear_combination hqC)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1
    rw [← Complex.exp_nat_mul]; push_cast
    rw [show (3 : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  have hω_ne1 : ω ≠ 1 := fun h ↦ by
    have him := congrArg Complex.im h
    rw [show ω = Complex.exp (↑(2 * Real.pi / 3) * Complex.I) by simp only [ω]; congr 1; push_cast; ring,
      Complex.exp_mul_I] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, mul_one, zero_add, add_zero] at him
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne' him
  have hωc : 1 + ω + ω ^ 2 = 0 :=
    (mul_eq_zero.mp (show (ω - 1) * (1 + ω + ω ^ 2) = 0 by linear_combination hω3)).resolve_left (sub_ne_zero.mpr hω_ne1)
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  let uω : ℂˣ := Units.mk0 ω hω0
  let uω2 : ℂˣ := uω ^ 2
  have hu1 : (uω : ℂ) = ω := rfl
  have hu2 : (uω2 : ℂ) = ω ^ 2 := by simp [uω2, hu1]
  have hfix : ∀ (u : ℂˣ) (hu3 : (u : ℂ) ^ 3 = 1) (s : ℤ), (3 : ℤ) ∣ s →
      PowerSeries.map (scaleT u) (pentLaurent ℂ s) = pentLaurent ℂ s := by
    rintro u hu3 _ ⟨k, rfl⟩; ext n m
    rw [PowerSeries.coeff_map, coeff_scaleT, coeff_pentLaurent_coeff]
    by_cases h3 : (3 : ℤ) ∣ m
    · obtain ⟨t, rfl⟩ := h3
      rw [_root_.zpow_mul, show (u : ℂ) ^ (3 : ℤ) = 1 from by exact_mod_cast hu3, _root_.one_zpow, one_mul]
    · rw [Finset.sum_eq_zero fun d _ ↦ ite_eq_right fun hc ↦ h3 ⟨k * d, by linarith [hc.2]⟩, mul_zero]
  have hu2_3 : (uω2 : ℂ) ^ 3 = 1 := by rw [hu2, ← pow_mul, mul_comm, pow_mul, hω3, one_pow]
  have hbase1 := congrArg (PowerSeries.map (scaleT uω)) hbase
  have hbase2 := congrArg (PowerSeries.map (scaleT uω2)) hbase
  simp only [map_mul, map_add, map_eulerProd, map_qPochhammerInf, PowerSeries.map_C, PowerSeries.map_X, scaleT_T,
    hfix uω hω3 (-3) ⟨-1, by decide⟩, hfix uω hω3 3 ⟨1, by decide⟩,
    hfix uω2 hu2_3 (-3) ⟨-1, by decide⟩, hfix uω2 hu2_3 3 ⟨1, by decide⟩] at hbase1 hbase2
  have hω_inv : ω⁻¹ = ω ^ 2 := by field_simp [hω0]; exact hω3.symm
  rw [show (uω : ℂ) ^ (2 : ℤ) = ω ^ 2 by rw [hu1]; norm_cast,
    show (uω : ℂ) ^ (-1 : ℤ) = ω ^ 2 by rw [zpow_neg_one, hu1, hω_inv],
    show (uω : ℂ) ^ (-2 : ℤ) = ω by rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, hu1]; field_simp [hω0]; exact hω3.symm,
    zpow_one, hu1] at hbase1
  rw [show (uω2 : ℂ) ^ (1 : ℤ) = ω ^ 2 by rw [zpow_one, hu2],
    show (uω2 : ℂ) ^ (2 : ℤ) = ω by rw [hu2]; norm_cast; linear_combination ω * hω3,
    show (uω2 : ℂ) ^ (-1 : ℤ) = ω by rw [zpow_neg_one, hu2]; field_simp [hω0]; exact hω3.symm,
    show (uω2 : ℂ) ^ (-2 : ℤ) = ω ^ 2 by rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, hu2]; field_simp [hω0]; linear_combination -(ω ^ 3 + 1) * hω3] at hbase2
  simp only [← map_mul PowerSeries.C] at hbase1 hbase2
  have hLω3 : (LaurentPolynomial.C ω : LaurentPolynomial ℂ) ^ 3 = 1 := by rw [← map_pow, hω3, map_one]
  have hLωc : 1 + (LaurentPolynomial.C ω : LaurentPolynomial ℂ) + (LaurentPolynomial.C ω) ^ 2 = 0 := by
    rw [← map_pow, ← map_one LaurentPolynomial.C, ← map_add, ← map_add, hωc, map_zero]
  have hCol : ∀ (k : ℤ) (s : ℕ),
      qPochhammerInf (PowerSeries.C (LaurentPolynomial.T k) * (X : (LaurentPolynomial ℂ)⟦X⟧) ^ s) X *
      qPochhammerInf (PowerSeries.C (LaurentPolynomial.C ω * LaurentPolynomial.T k) * X ^ s) X *
      qPochhammerInf (PowerSeries.C (LaurentPolynomial.C (ω ^ 2) * LaurentPolynomial.T k) * X ^ s) X =
      qPochhammerInf (PowerSeries.C (LaurentPolynomial.T (3 * k)) * X ^ (3 * s)) (X ^ 3) := fun k s ↦ by
    have h := qPochhammerInf_mul_cube_root (R := LaurentPolynomial ℂ) hLω3 hLωc
      (a := PowerSeries.C (LaurentPolynomial.T k) * (X : (LaurentPolynomial ℂ)⟦X⟧) ^ s) PowerSeries.constantCoeff_X
    rw [show PowerSeries.C (LaurentPolynomial.C ω) * (PowerSeries.C (LaurentPolynomial.T k) * X ^ s) =
          PowerSeries.C (LaurentPolynomial.C ω * LaurentPolynomial.T k) * X ^ s by rw [← mul_assoc, ← map_mul],
      show PowerSeries.C ((LaurentPolynomial.C ω) ^ 2) * (PowerSeries.C (LaurentPolynomial.T k) * X ^ s) =
          PowerSeries.C (LaurentPolynomial.C (ω ^ 2) * LaurentPolynomial.T k) * X ^ s by
          rw [← mul_assoc, ← map_pow LaurentPolynomial.C, ← map_mul],
      show (PowerSeries.C (LaurentPolynomial.T k) * (X : (LaurentPolynomial ℂ)⟦X⟧) ^ s) ^ 3 =
          PowerSeries.C (LaurentPolynomial.T (3 * k)) * X ^ (3 * s) by
          rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, ← pow_mul, mul_comm s 3, Nat.cast_ofNat]] at h
    exact h
  have hP2 := hCol 2 1; norm_num only [pow_one] at hP2
  have hPm2 := hCol (-2) 0; norm_num only [pow_zero, mul_one] at hPm2
  have hP1 := hCol 1 1; norm_num only [pow_one] at hP1
  have hPm1 := hCol (-1) 0; norm_num only [pow_zero, mul_one] at hPm1
  have hCube :
      (pentLaurent ℂ (-3) + PowerSeries.C (LaurentPolynomial.T (-1)) * pentLaurent ℂ 3) *
      (pentLaurent ℂ (-3) + PowerSeries.C (LaurentPolynomial.C (ω ^ 2) * LaurentPolynomial.T (-1)) * pentLaurent ℂ 3) *
      (pentLaurent ℂ (-3) + PowerSeries.C (LaurentPolynomial.C ω * LaurentPolynomial.T (-1)) * pentLaurent ℂ 3) =
      pentLaurent ℂ (-3) ^ 3 + PowerSeries.C (LaurentPolynomial.T (-3)) * pentLaurent ℂ 3 ^ 3 := by
    set W : (LaurentPolynomial ℂ)⟦X⟧ := PowerSeries.C (LaurentPolynomial.C ω)
    set A : (LaurentPolynomial ℂ)⟦X⟧ := pentLaurent ℂ (-3)
    set B : (LaurentPolynomial ℂ)⟦X⟧ := PowerSeries.C (LaurentPolynomial.T (-1)) * pentLaurent ℂ 3
    have hW3 : W ^ 3 = 1 := by simp only [W, ← map_pow, hLω3, map_one]
    have hWc : 1 + W + W ^ 2 = 0 := by
      dsimp only [W]
      rw [show (1 : (LaurentPolynomial ℂ)⟦X⟧) = PowerSeries.C 1 from (map_one PowerSeries.C).symm,
        ← map_pow, ← map_add, ← map_add, hLωc, map_zero]
    rw [show PowerSeries.C (LaurentPolynomial.C (ω ^ 2) * LaurentPolynomial.T (-1)) * pentLaurent ℂ 3 = W ^ 2 * B by
          simp only [W, B, map_mul, map_pow]; ring,
      show PowerSeries.C (LaurentPolynomial.C ω * LaurentPolynomial.T (-1)) * pentLaurent ℂ 3 = W * B by
          simp only [W, B, map_mul]; ring,
      show PowerSeries.C (LaurentPolynomial.T (-3)) * pentLaurent ℂ 3 ^ 3 = B ^ 3 by
          dsimp only [B]; rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow]; norm_num]
    linear_combination A * B * (A + B * W) * hWc + B ^ 3 * hW3
  have hmul3 := congrArg₂ (· * ·) (congrArg₂ (· * ·) hbase hbase1) hbase2
  rw [← hP2, ← hPm2, ← hP1, ← hPm1, ← hCube]
  linear_combination hmul3

/-! ### Section 4: Slope-3 Specialization `(X, T⁻¹) ↦ (q¹⁰, qʳ)` into `ℤ⟦X⟧` -/

/-- Slope-3 bound on `Polynomial (LaurentPolynomial ℂ)`: every monomial `T^m X^a` satisfies `m ≤ 3 a`. -/
private def IsSlope3 (P : Polynomial (LaurentPolynomial ℂ)) : Prop :=
  ∀ (a : ℕ) (m : ℤ), (P.coeff a).coeff m ≠ 0 → m ≤ 3 * (a : ℤ)

private lemma isSlope3_zero : IsSlope3 0 := fun _ _ h ↦ absurd rfl h
private lemma isSlope3_one : IsSlope3 1 := fun a m h ↦ by
  rw [Polynomial.coeff_one] at h; split_ifs at h with ha
  · subst ha; rw [show (1 : LaurentPolynomial ℂ) = LaurentPolynomial.C 1 * LaurentPolynomial.T 0 by simp,
      lp_coeff_C_mul_T] at h; split_ifs at h <;> first | omega | exact absurd rfl h
  · exact absurd (by simp) h
private lemma isSlope3_add {P Q : Polynomial (LaurentPolynomial ℂ)}
    (hP : IsSlope3 P) (hQ : IsSlope3 Q) : IsSlope3 (P + Q) := fun a m h ↦ by
  rw [Polynomial.coeff_add, lp_coeff_add] at h; by_contra hlt
  exact h (by rw [by_contra fun hn ↦ hlt (hP a m hn), by_contra fun hn ↦ hlt (hQ a m hn), add_zero])
private lemma isSlope3_sub {P Q : Polynomial (LaurentPolynomial ℂ)}
    (hP : IsSlope3 P) (hQ : IsSlope3 Q) : IsSlope3 (P - Q) := fun a m h ↦ by
  rw [Polynomial.coeff_sub, lp_coeff_sub] at h; by_contra hlt
  exact h (by rw [by_contra fun hn ↦ hlt (hP a m hn), by_contra fun hn ↦ hlt (hQ a m hn), sub_zero])

private lemma lp_exists_finset_rep (r : LaurentPolynomial ℂ) :
    ∃ s : Finset ℤ, r = ∑ k ∈ s, LaurentPolynomial.C (r.coeff k) * LaurentPolynomial.T k := by
  classical
  induction r using LaurentPolynomial.induction_on' with
  | C_mul_T n a => exact ⟨{n}, by ext k; simp [lp_coeff_C_mul_T]⟩
  | add p q ihp ihq =>
    obtain ⟨sp, hp⟩ := ihp; obtain ⟨sq, hq⟩ := ihq
    refine ⟨sp ∪ sq, ?_⟩; ext k
    rw [lp_coeff_add, lp_coeff_sum]; simp only [lp_coeff_C_mul_T, Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · have h1 : p.coeff k = 0 := by
        rw [hp, lp_coeff_sum]; simp [lp_coeff_C_mul_T, Finset.sum_ite_eq', show k ∉ sp from fun h ↦ hk (Finset.mem_union_left _ h)]
      have h2 : q.coeff k = 0 := by
        rw [hq, lp_coeff_sum]; simp [lp_coeff_C_mul_T, Finset.sum_ite_eq', show k ∉ sq from fun h ↦ hk (Finset.mem_union_right _ h)]
      rw [h1, h2, add_zero]

private lemma isSlope3_mul {P Q : Polynomial (LaurentPolynomial ℂ)}
    (hP : IsSlope3 P) (hQ : IsSlope3 Q) : IsSlope3 (P * Q) := fun a m h ↦ by
  rw [Polynomial.coeff_mul, lp_coeff_sum] at h
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hij_eq : i + j = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  obtain ⟨sp, hp⟩ := lp_exists_finset_rep (P.coeff i)
  obtain ⟨sq, hq⟩ := lp_exists_finset_rep (Q.coeff j)
  have hmul : P.coeff i * Q.coeff j = ∑ m₁ ∈ sp, ∑ m₂ ∈ sq,
      LaurentPolynomial.C ((P.coeff i).coeff m₁ * (Q.coeff j).coeff m₂) * LaurentPolynomial.T (m₁ + m₂) := by
    conv_lhs => rw [hp, hq]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, LaurentPolynomial.T_add]; ring
  rw [hmul, lp_coeff_sum] at hne
  obtain ⟨m₁, _, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [lp_coeff_sum] at hne1
  obtain ⟨m₂, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  rw [lp_coeff_C_mul_T] at hne2; split_ifs at hne2 with hsum
  · have := hP i m₁ (left_ne_zero_of_mul hne2); have := hQ j m₂ (right_ne_zero_of_mul hne2); omega
  · exact absurd rfl hne2

private lemma isSlope3_pow {P : Polynomial (LaurentPolynomial ℂ)} (hP : IsSlope3 P) (e : ℕ) : IsSlope3 (P ^ e) := by
  induction e with | zero => simpa using isSlope3_one | succ e ih => rw [pow_succ]; exact isSlope3_mul ih hP
private lemma isSlope3_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (LaurentPolynomial ℂ)) (hf : ∀ i ∈ s, IsSlope3 (f i)) : IsSlope3 (∏ i ∈ s, f i) :=
  Finset.prod_induction _ IsSlope3 (fun _ _ ↦ isSlope3_mul) isSlope3_one hf
private lemma isSlope3_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (LaurentPolynomial ℂ)) (hf : ∀ i ∈ s, IsSlope3 (f i)) : IsSlope3 (∑ i ∈ s, f i) :=
  Finset.sum_induction _ IsSlope3 (fun _ _ ↦ isSlope3_add) isSlope3_zero hf
private lemma isSlope3_monomial (c : ℂ) (m : ℤ) (k : ℕ) (hmk : m ≤ 3 * (k : ℤ)) :
    IsSlope3 (Polynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T m) * Polynomial.X ^ k) := fun a j hj ↦ by
  rw [Polynomial.coeff_C_mul_X_pow] at hj; split_ifs at hj with ha
  · subst ha; rw [lp_coeff_C_mul_T] at hj; split_ifs at hj <;> first | omega | exact absurd rfl hj
  · exact absurd (by simp) hj

/-- Truncated polynomial version of `pentLaurent ℂ s` through `X`-degree `≤ d`. -/
private noncomputable def pentPoly (s : ℤ) (d : ℕ) : Polynomial (LaurentPolynomial ℂ) :=
  ∑ k ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ),
    Polynomial.C (LaurentPolynomial.C (sAlt k : ℂ) * LaurentPolynomial.T (s * k)) * Polynomial.X ^ (qPent k)

private lemma coeff_pentPoly (s : ℤ) (d : ℕ) {a : ℕ} (ha : a ≤ d) :
    (pentPoly s d).coeff a = (pentLaurent ℂ s).coeff a := by
  ext m
  rw [pentPoly, ← Polynomial.lcoeff_apply, map_sum, lp_coeff_sum, coeff_pentLaurent_coeff]
  simp only [Polynomial.lcoeff_apply]
  have hsub : Finset.Icc (-(a + 1 : ℤ)) (a + 1 : ℤ) ⊆ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ) :=
    Finset.Icc_subset_Icc (by omega) (by omega)
  symm
  rw [Finset.sum_subset hsub (fun k _ hnot ↦ ite_eq_right fun hc ↦ hnot (by
    have := bound_qPent k; simp only [Finset.mem_Icc]; omega))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h1 : qPent k = a
  · rw [ite_eq_left h1.symm, lp_coeff_C_mul_T]; by_cases h2 : s * k = m <;> simp [h1, h2]
  · rw [ite_eq_right (Ne.symm h1), lp_coeff_zero, ite_eq_right (fun h ↦ h1 h.1)]

private lemma isSlope3_pentPoly {s : ℤ} (hs : s ≤ 3) (hsn : -3 ≤ s) (d : ℕ) : IsSlope3 (pentPoly s d) := by
  refine isSlope3_finset_sum _ _ fun k _ ↦ isSlope3_monomial _ _ _ ?_
  have := two_mul_qPent k
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk1 : k ≤ -1 := by omega
    nlinarith
  · simp
  · have hk1 : 1 ≤ k := by omega
    nlinarith

private noncomputable def hahnUnitSingle (e : ℤ) : (HahnSeries ℤ ℂ)ˣ where
  val := HahnSeries.single e 1
  inv := HahnSeries.single (-e) 1
  val_inv := by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl
  inv_val := by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl

private lemma hahnSingle_pow (a : ℤ) (k : ℕ) :
    (HahnSeries.single a (1 : ℂ)) ^ k = HahnSeries.single (a * (k : ℤ)) 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]; exact congrArg (HahnSeries.single · 1) (by push_cast; ring)

private lemma hahnSingle_zpow (e m : ℤ) :
    (((hahnUnitSingle e) ^ m : (HahnSeries ℤ ℂ)ˣ) : HahnSeries ℤ ℂ) = HahnSeries.single (e * m) 1 := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact hahnSingle_pow e k
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change (HahnSeries.single (-e) (1 : ℂ)) ^ k = _
    rw [hahnSingle_pow (-e) k]; exact congrArg (HahnSeries.single · 1) (by ring)

private noncomputable def evalLaurentHahn (r : ℕ) : LaurentPolynomial ℂ →+* HahnSeries ℤ ℂ :=
  LaurentPolynomial.eval₂ (HahnSeries.C : ℂ →+* HahnSeries ℤ ℂ) (hahnUnitSingle (-(r : ℤ)))

/-- Specialization ring hom `Φ_r : Polynomial (LaurentPolynomial ℂ) →+* HahnSeries ℤ ℂ`
sending `T m ↦ single (-r * m) 1` and `X ↦ single 10 1`. -/
private noncomputable def evalSpec (r : ℕ) : Polynomial (LaurentPolynomial ℂ) →+* HahnSeries ℤ ℂ :=
  Polynomial.eval₂RingHom (evalLaurentHahn r) (HahnSeries.single (10 : ℤ) (1 : ℂ))

private lemma evalSpec_C_C (r : ℕ) (c : ℂ) :
    evalSpec r (Polynomial.C (LaurentPolynomial.C c)) = HahnSeries.single 0 c := by
  simp [evalSpec, evalLaurentHahn, HahnSeries.C_apply]
private lemma evalSpec_C_T (r : ℕ) (m : ℤ) :
    evalSpec r (Polynomial.C (LaurentPolynomial.T m)) = HahnSeries.single (-(r : ℤ) * m) 1 := by
  simp [evalSpec, evalLaurentHahn, hahnSingle_zpow]
private lemma evalSpec_X_pow (r k : ℕ) :
    evalSpec r (Polynomial.X ^ k) = HahnSeries.single (10 * (k : ℤ)) 1 := by
  rw [map_pow, evalSpec, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, hahnSingle_pow]

private lemma hahn_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℤ ℂ) (d : ℤ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, HahnSeries.coeff_add, ih]

private lemma evalSpec_coeff_eq_sum {r : ℕ} (hr0 : 0 < r) (P : Polynomial (LaurentPolynomial ℂ)) (d : ℤ) :
    (evalSpec r P).coeff d =
      ∑ a ∈ Finset.range (P.natDegree + 1),
        (if (r : ℤ) ∣ (d - 10 * (a : ℤ)) then (P.coeff a).coeff (-((d - 10 * (a : ℤ)) / (r : ℤ))) else 0) := by
  have hr_spec : ∀ (p : LaurentPolynomial ℂ) (t : ℤ),
      (evalSpec r (Polynomial.C p)).coeff t = if (r : ℤ) ∣ t then p.coeff (-(t / (r : ℤ))) else 0 := by
    intro p t; induction p using LaurentPolynomial.induction_on' with
    | C_mul_T m c =>
      rw [Polynomial.C_mul, map_mul, evalSpec_C_C, evalSpec_C_T, HahnSeries.single_mul_single,
        zero_add, mul_one, HahnSeries.coeff_single, lp_coeff_C_mul_T]
      by_cases h : t = -(r : ℤ) * m
      · rw [ite_eq_left h, ite_eq_left ⟨-m, by linarith⟩,
          ite_eq_left (by have : t = (r : ℤ) * (-m) := by linarith
                          rw [this, Int.mul_ediv_cancel_left _ (by omega : (r : ℤ) ≠ 0)]; ring)]
      · rw [ite_eq_right h]; by_cases hdvd : (r : ℤ) ∣ t
        · rw [ite_eq_left hdvd, ite_eq_right fun hm ↦ h (by rw [hm]; linarith [Int.mul_ediv_cancel' hdvd])]
        · rw [ite_eq_right hdvd]
    | add p q ihp ihq => rw [map_add, map_add, HahnSeries.coeff_add, lp_coeff_add, ihp, ihq]; split_ifs <;> simp
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum, hahn_coeff_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, evalSpec_X_pow]
  have hsh : (evalSpec r (Polynomial.C (P.coeff a)) * HahnSeries.single (10 * (a : ℤ)) 1).coeff d =
      (evalSpec r (Polynomial.C (P.coeff a))).coeff (d - 10 * (a : ℤ)) := by
    conv_lhs => rw [← sub_add_cancel d (10 * (a : ℤ))]
    rw [HahnSeries.coeff_mul_single_add, mul_one]
  rw [hsh, hr_spec]

private lemma ofPowerSeries_C_mul_X_pow (c : ℂ) (k : ℕ) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c * (X : ℂ⟦X⟧) ^ k) = HahnSeries.single (k : ℤ) c := by
  ext z; rw [HahnSeries.coeff_single]
  rcases le_or_gt 0 z with hz | hz
  · lift z to ℕ using hz
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hzk : z = k
    · subst hzk; simp
    · simp [hzk]
  · rw [ite_eq_right (by omega : z ≠ (k : ℤ))]
    exact HahnSeries.embDomain_of_notMem_range fun ⟨t, ht⟩ ↦ by have : (t : ℤ) = z := ht; omega
private lemma ofPowerSeries_X_pow (k : ℕ) :
    HahnSeries.ofPowerSeries ℤ ℂ ((X : ℂ⟦X⟧) ^ k) = HahnSeries.single (k : ℤ) 1 := by
  simpa only [map_one, one_mul] using ofPowerSeries_C_mul_X_pow 1 k
private lemma ofPowerSeries_C (c : ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) = HahnSeries.single 0 c := by
  simpa only [pow_zero, mul_one, Nat.cast_zero] using ofPowerSeries_C_mul_X_pow c 0

private lemma evalSpec_qPoch (r : ℕ) (m : ℤ) (shift step a N : ℕ)
    (ha : (a : ℤ) = 10 * (shift : ℤ) - (r : ℤ) * m) :
    evalSpec r (qPochhammer (Polynomial.C (LaurentPolynomial.T m) * Polynomial.X ^ shift)
      (Polynomial.X ^ step) N) =
    HahnSeries.ofPowerSeries ℤ ℂ (qPochhammer ((X : ℂ⟦X⟧) ^ a) (X ^ (10 * step)) N) := by
  rw [map_qPochhammer, map_qPochhammer]; unfold qPochhammer
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_mul, evalSpec_C_T, evalSpec_X_pow, evalSpec_X_pow, hahnSingle_pow,
    HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, one_mul,
    ofPowerSeries_X_pow, ofPowerSeries_X_pow, hahnSingle_pow, HahnSeries.single_mul_single, one_mul]
  exact congrArg (fun e ↦ (1 : HahnSeries ℤ ℂ) - HahnSeries.single e 1) (by push_cast; linarith)

private lemma evalSpec_pentPoly_eq (r d : ℕ) (s : ℤ) (a : ℕ) (ha0 : 0 < a) (ha30 : a < 30)
    (ha_eq : (a : ℤ) = 10 - (r : ℤ) * s) :
    ∃ Q : ℂ⟦X⟧, evalSpec r (pentPoly s d) = HahnSeries.ofPowerSeries ℤ ℂ Q ∧
      ∀ j ≤ d, Q.coeff j = (fTheta (-((X : ℂ⟦X⟧) ^ a)) (-((X : ℂ⟦X⟧) ^ (30 - a)))).coeff j := by
  refine ⟨∑ k ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ),
      PowerSeries.C (sAlt k : ℂ) * (X : ℂ⟦X⟧) ^ (jtpPowExp 30 (30 - a) k), ?_, ?_⟩
  · rw [pentPoly, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : -(r : ℤ) * (s * k) + 10 * (qPent k : ℤ) = (jtpPowExp 30 (30 - a) k : ℤ) := by
      have h1 := jtpPowExp_cast (k := 30) (r := 30 - a) (by omega) (by omega) k
      have h2 := two_mul_triInt k; have h3 := two_mul_qPent k
      rw [show ((30 - a : ℕ) : ℤ) = 30 - (a : ℤ) by omega] at h1
      have : (2 : ℤ) * (-(r : ℤ) * (s * k) + 10 * (qPent k : ℤ)) =
          (2 : ℤ) * (jtpPowExp 30 (30 - a) k : ℤ) := by linear_combination 10 * h3 - 30 * h2 - 2 * k * ha_eq - 2 * h1
      omega
    rw [map_mul, Polynomial.C_mul, map_mul, evalSpec_C_C, evalSpec_C_T, evalSpec_X_pow,
      HahnSeries.single_mul_single, HahnSeries.single_mul_single, zero_add, mul_one, mul_one, hexp,
      map_mul, ofPowerSeries_C, ofPowerSeries_X_pow, HahnSeries.single_mul_single, zero_add, mul_one]
  · intro j hj
    have hjtp := jacobi_triple_product_neg_pow ℂ (k := 30) (r := 30 - a) (by omega) (by omega)
    rw [show 30 - (30 - a) = a by omega] at hjtp
    rw [fTheta_comm, hjtp, map_sum, jtpPowSeries, PowerSeries.coeff_mk]
    have hsub : Finset.Icc (-(j + 1 : ℤ)) (j + 1 : ℤ) ⊆ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    symm
    rw [Finset.sum_subset hsub (fun k _ hnot ↦ ite_eq_right fun hk ↦ hnot (by
      have := natAbs_le_jtpPowExp (k := 30) (r := 30 - a) (by omega) (by omega) k
      simp only [Finset.mem_Icc]; omega))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hk : jtpPowExp 30 (30 - a) k = j
    · rw [ite_eq_left hk, ite_eq_left hk.symm, mul_one]
      rcases Int.eq_nat_or_neg k with ⟨t, rfl | rfl⟩ <;> simp [sAlt, Int.negOnePow_neg, Int.coe_negOnePow_natCast]
    · rw [ite_eq_right hk, ite_eq_right (Ne.symm hk), mul_zero]

private lemma evalSpec_coeff_eq_of_isSlope3 {r d : ℕ} (hr0 : 0 < r) (hr10 : 3 * r < 10)
    {P : Polynomial (LaurentPolynomial ℂ)} (hSP : IsSlope3 P) :
    (evalSpec r P).coeff (d : ℤ) =
      ∑ a ∈ Finset.range (d + 1),
        if (r : ℤ) ∣ ((d : ℤ) - 10 * (a : ℤ)) then
          (P.coeff a).coeff (-(((d : ℤ) - 10 * (a : ℤ)) / (r : ℤ))) else 0 := by
  rw [evalSpec_coeff_eq_sum hr0]
  set M := max (P.natDegree + 1) (d + 1)
  set g : ℕ → ℂ := fun a ↦ if (r : ℤ) ∣ ((d : ℤ) - 10 * (a : ℤ)) then
    (P.coeff a).coeff (-(((d : ℤ) - 10 * (a : ℤ)) / (r : ℤ))) else 0
  have h1 : ∑ a ∈ Finset.range (P.natDegree + 1), g a = ∑ a ∈ Finset.range M, g a :=
    Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun a _ hnot ↦ by
      rw [Finset.mem_range, not_lt] at hnot; dsimp only [g]; rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have h2 : ∑ a ∈ Finset.range (d + 1), g a = ∑ a ∈ Finset.range M, g a :=
    Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun a _ hnot ↦ by
      dsimp only [g]; rw [Finset.mem_range, not_lt] at hnot
      split_ifs with hdvd
      · by_contra hne
        have hle := hSP a _ hne
        have hmul : (r : ℤ) * (-(((d : ℤ) - 10 * (a : ℤ)) / (r : ℤ))) = 10 * (a : ℤ) - (d : ℤ) := by
          rw [mul_neg, Int.mul_ediv_cancel' hdvd]; ring
        have : 10 * (a : ℤ) - (d : ℤ) ≤ 3 * (r : ℤ) * (a : ℤ) := by nlinarith
        have : (1 : ℤ) ≤ 10 - 3 * (r : ℤ) := by omega
        nlinarith
      · rfl
  rw [h1, h2]

private lemma coeff_pow_three_eq {A : Type*} [CommRing A] {f g : A⟦X⟧} {k : ℕ}
    (hfg : ∀ j ≤ k, f.coeff j = g.coeff j) : (f ^ 3).coeff k = (g ^ 3).coeff k := by
  rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
  exact coeff_mul_eq_of_forall_coeff_eq
    (fun _ hj ↦ coeff_mul_eq_of_forall_coeff_eq (fun s hs ↦ hfg s (by omega)) (fun s hs ↦ hfg s (by omega))) hfg

private noncomputable def cubicPolyL (d : ℕ) : Polynomial (LaurentPolynomial ℂ) :=
  qPochhammer (Polynomial.C (LaurentPolynomial.T 6 : LaurentPolynomial ℂ) * Polynomial.X ^ 3) (Polynomial.X ^ 3) (d + 1) *
    qPochhammer (Polynomial.C (LaurentPolynomial.T (-6) : LaurentPolynomial ℂ)) (Polynomial.X ^ 3) (d + 1) *
    (qPochhammer (Polynomial.X : Polynomial (LaurentPolynomial ℂ)) Polynomial.X (d + 1)) ^ 3

private noncomputable def cubicPolyR (d : ℕ) : Polynomial (LaurentPolynomial ℂ) :=
  qPochhammer (Polynomial.C (LaurentPolynomial.T 3 : LaurentPolynomial ℂ) * Polynomial.X ^ 3) (Polynomial.X ^ 3) (d + 1) *
    qPochhammer (Polynomial.C (LaurentPolynomial.T (-3) : LaurentPolynomial ℂ)) (Polynomial.X ^ 3) (d + 1) *
    (pentPoly (-3) d ^ 3 + Polynomial.C (LaurentPolynomial.T (-3) : LaurentPolynomial ℂ) * pentPoly 3 d ^ 3)

private lemma isSlope3_cubicPolyL (d : ℕ) : IsSlope3 (cubicPolyL d) := by
  refine isSlope3_mul (isSlope3_mul ?_ ?_) (isSlope3_pow ?_ 3)
  · refine isSlope3_finset_prod _ _ fun j _ ↦ isSlope3_sub isSlope3_one ?_
    rw [mul_assoc, ← pow_succ', ← pow_mul]; simpa using isSlope3_monomial 1 6 (3 * (j + 1)) (by omega)
  · refine isSlope3_finset_prod _ _ fun j _ ↦ isSlope3_sub isSlope3_one ?_
    rw [← pow_mul]; simpa using isSlope3_monomial 1 (-6) (3 * j) (by omega)
  · refine isSlope3_finset_prod _ _ fun j _ ↦ isSlope3_sub isSlope3_one ?_
    rw [← pow_succ']; simpa using isSlope3_monomial 1 0 (j + 1) (by omega)

private lemma isSlope3_cubicPolyR (d : ℕ) : IsSlope3 (cubicPolyR d) := by
  refine isSlope3_mul (isSlope3_mul ?_ ?_) (isSlope3_add
    (isSlope3_pow (isSlope3_pentPoly (by decide) (by decide) d) 3)
    (isSlope3_mul (by simpa using isSlope3_monomial 1 (-3) 0 (by omega))
      (isSlope3_pow (isSlope3_pentPoly (by decide) (by decide) d) 3)))
  · refine isSlope3_finset_prod _ _ fun j _ ↦ isSlope3_sub isSlope3_one ?_
    rw [mul_assoc, ← pow_succ', ← pow_mul]; simpa using isSlope3_monomial 1 3 (3 * (j + 1)) (by omega)
  · refine isSlope3_finset_prod _ _ fun j _ ↦ isSlope3_sub isSlope3_one ?_
    rw [← pow_mul]; simpa using isSlope3_monomial 1 (-3) (3 * j) (by omega)

private lemma coe_qPochhammer_poly {A : Type*} [CommRing A] (a q : Polynomial A) (n : ℕ) :
    ((qPochhammer a q n : Polynomial A) : A⟦X⟧) = qPochhammer (a : A⟦X⟧) (q : A⟦X⟧) n :=
  map_qPochhammer Polynomial.coeToPowerSeries.ringHom a q n

private lemma cubicPolyL_coeff (d a : ℕ) (ha : a ≤ d) :
    (cubicPolyL d).coeff a =
      (qPochhammerInf (PowerSeries.C (LaurentPolynomial.T 6) * X ^ 3) (X ^ 3) *
        qPochhammerInf (PowerSeries.C (LaurentPolynomial.T (-6))) (X ^ 3) *
        (eulerProd (LaurentPolynomial ℂ)) ^ 3).coeff a := by
  have hqX : (X : (LaurentPolynomial ℂ)⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hqX3 : ((X : (LaurentPolynomial ℂ)⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  rw [← Polynomial.coeff_coe (cubicPolyL d) a, cubicPolyL, Polynomial.coe_mul, Polynomial.coe_mul,
    Polynomial.coe_pow, coe_qPochhammer_poly, coe_qPochhammer_poly, coe_qPochhammer_poly,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X]
  exact coeff_mul_eq_of_forall_coeff_eq
    (fun _ hj ↦ coeff_mul_eq_of_forall_coeff_eq
      (fun _ hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX3 (by omega))
      (fun _ hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX3 (by omega)))
    (fun _ hj ↦ coeff_pow_three_eq fun _ hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega))

private lemma cubicPolyR_coeff (d a : ℕ) (ha : a ≤ d) :
    (cubicPolyR d).coeff a =
      (qPochhammerInf (PowerSeries.C (LaurentPolynomial.T 3) * X ^ 3) (X ^ 3) *
        qPochhammerInf (PowerSeries.C (LaurentPolynomial.T (-3))) (X ^ 3) *
        (pentLaurent ℂ (-3) ^ 3 + PowerSeries.C (LaurentPolynomial.T (-3)) * pentLaurent ℂ 3 ^ 3)).coeff a := by
  have hqX3 : ((X : (LaurentPolynomial ℂ)⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  rw [← Polynomial.coeff_coe, cubicPolyR, Polynomial.coe_mul]
  refine coeff_mul_eq_of_forall_coeff_eq (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rw [Polynomial.coe_mul, coe_qPochhammer_poly, coe_qPochhammer_poly,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X]
    exact coeff_mul_eq_of_forall_coeff_eq
      (fun _ hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX3 (by omega))
      (fun _ hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX3 (by omega))
  · rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_C_mul, map_add, PowerSeries.coeff_C_mul]
    have hp3 : ∀ s : ℤ, (pentPoly s d ^ 3).coeff j = (pentLaurent ℂ s ^ 3).coeff j := fun s ↦ by
      rw [← Polynomial.coeff_coe, Polynomial.coe_pow]
      exact coeff_pow_three_eq fun t ht ↦ by rw [Polynomial.coeff_coe]; exact coeff_pentPoly s d (by omega)
    rw [hp3 (-3), hp3 3]

/-- **Unified Specialization Theorem** over `ℤ⟦X⟧` for any `r ∈ ℕ` with `0 < r` and `3 * r < 10`:
`(q^{30-6r}; q^{30})_∞ (q^{6r}; q^{30})_∞ f(-q^{10})³ =
 (q^{30-3r}; q^{30})_∞ (q^{3r}; q^{30})_∞ (f(-q^{10+3r}, -q^{20-3r})³ + q^{3r} f(-q^{10-3r}, -q^{20+3r})³)`. -/
private theorem cubic_spec_int {r : ℕ} (hr0 : 0 < r) (hr10 : 3 * r < 10) :
    qPochhammerInf ((X : ℤ⟦X⟧) ^ (30 - 6 * r)) (X ^ 30) *
      qPochhammerInf ((X : ℤ⟦X⟧) ^ (6 * r)) (X ^ 30) * (eulerProdPow ℤ 10) ^ 3 =
    qPochhammerInf ((X : ℤ⟦X⟧) ^ (30 - 3 * r)) (X ^ 30) *
      qPochhammerInf ((X : ℤ⟦X⟧) ^ (3 * r)) (X ^ 30) *
      (fTheta (-((X : ℤ⟦X⟧) ^ (10 + 3 * r))) (-((X : ℤ⟦X⟧) ^ (20 - 3 * r))) ^ 3 +
       (X : ℤ⟦X⟧) ^ (3 * r) * fTheta (-((X : ℤ⟦X⟧) ^ (10 - 3 * r))) (-((X : ℤ⟦X⟧) ^ (20 + 3 * r))) ^ 3) := by
  apply powerSeries_eq_of_map_intCast_complex
  simp only [map_mul, map_add, map_pow, map_neg, PowerSeries.map_X, map_qPochhammerInf, map_eulerProdPow, map_fTheta]
  ext d; set N := d + 1
  have hspec_eq : (evalSpec r (cubicPolyL d)).coeff (d : ℤ) = (evalSpec r (cubicPolyR d)).coeff (d : ℤ) := by
    rw [evalSpec_coeff_eq_of_isSlope3 hr0 hr10 (isSlope3_cubicPolyL d),
      evalSpec_coeff_eq_of_isSlope3 hr0 hr10 (isSlope3_cubicPolyR d)]
    exact Finset.sum_congr rfl fun a ha ↦ by
      rw [cubicPolyL_coeff d a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)),
        cubicPolyR_coeff d a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)), cubic_laurent_complex]
  obtain ⟨Qm3, hQm3_ev, hQm3_c⟩ := evalSpec_pentPoly_eq r d (-3) (10 + 3 * r) (by omega) (by omega) (by omega)
  obtain ⟨Qp3, hQp3_ev, hQp3_c⟩ := evalSpec_pentPoly_eq r d 3 (10 - 3 * r) (by omega) (by omega) (by omega)
  have hPL_ev : evalSpec r (cubicPolyL d) = HahnSeries.ofPowerSeries ℤ ℂ
      (qPochhammer ((X : ℂ⟦X⟧) ^ (30 - 6 * r)) (X ^ 30) N *
       qPochhammer ((X : ℂ⟦X⟧) ^ (6 * r)) (X ^ 30) N * (qPochhammer ((X : ℂ⟦X⟧) ^ 10) (X ^ 10) N) ^ 3) := by
    have heul := evalSpec_qPoch r 0 1 1 10 N (by omega)
    simp only [LaurentPolynomial.T_zero, map_one, one_mul, pow_one, mul_one] at heul
    simp only [cubicPolyL, map_mul, map_pow]
    rw [evalSpec_qPoch r 6 3 3 (30 - 6 * r) N (by omega),
      show Polynomial.C (LaurentPolynomial.T (-6)) = Polynomial.C (LaurentPolynomial.T (-6)) * Polynomial.X ^ 0 by simp,
      evalSpec_qPoch r (-6) 0 3 (6 * r) N (by omega), heul]
  have hPR_ev : evalSpec r (cubicPolyR d) = HahnSeries.ofPowerSeries ℤ ℂ
      (qPochhammer ((X : ℂ⟦X⟧) ^ (30 - 3 * r)) (X ^ 30) N *
       qPochhammer ((X : ℂ⟦X⟧) ^ (3 * r)) (X ^ 30) N * (Qm3 ^ 3 + (X : ℂ⟦X⟧) ^ (3 * r) * Qp3 ^ 3)) := by
    have hX3r : evalSpec r (Polynomial.C (LaurentPolynomial.T (-3) : LaurentPolynomial ℂ)) =
        HahnSeries.ofPowerSeries ℤ ℂ ((X : ℂ⟦X⟧) ^ (3 * r)) := by
      rw [evalSpec_C_T, ofPowerSeries_X_pow]; exact congrArg (HahnSeries.single · 1) (by push_cast; ring)
    have hq2 := evalSpec_qPoch r (-3) 0 3 (3 * r) N (by omega); simp only [pow_zero, mul_one] at hq2
    rw [cubicPolyR, map_mul, map_mul, map_add, map_mul, map_pow, map_pow,
      evalSpec_qPoch r 3 3 3 (30 - 3 * r) N (by omega), hq2, hQm3_ev, hQp3_ev, hX3r]
    simp only [← map_pow, ← map_mul, ← map_add]
  rw [hPL_ev, hPR_ev, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff] at hspec_eq
  have hq30 : ((X : ℂ⟦X⟧) ^ 30).constantCoeff = 0 := by simp
  have hq10 : ((X : ℂ⟦X⟧) ^ 10).constantCoeff = 0 := by simp
  have hL_stab :
      (qPochhammer ((X : ℂ⟦X⟧) ^ (30 - 6 * r)) (X ^ 30) N *
        qPochhammer ((X : ℂ⟦X⟧) ^ (6 * r)) (X ^ 30) N * (qPochhammer ((X : ℂ⟦X⟧) ^ 10) (X ^ 10) N) ^ 3).coeff d =
      (qPochhammerInf ((X : ℂ⟦X⟧) ^ (30 - 6 * r)) (X ^ 30) *
        qPochhammerInf ((X : ℂ⟦X⟧) ^ (6 * r)) (X ^ 30) * (eulerProdPow ℂ 10) ^ 3).coeff d :=
    coeff_mul_eq_of_forall_coeff_eq
      (fun _ hj ↦ coeff_mul_eq_of_forall_coeff_eq
        (fun _ hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq30 (by omega))
        (fun _ hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq30 (by omega)))
      (fun _ hj ↦ coeff_pow_three_eq fun _ hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq10 (by omega))
  have hR_stab :
      (qPochhammer ((X : ℂ⟦X⟧) ^ (30 - 3 * r)) (X ^ 30) N *
        qPochhammer ((X : ℂ⟦X⟧) ^ (3 * r)) (X ^ 30) N * (Qm3 ^ 3 + (X : ℂ⟦X⟧) ^ (3 * r) * Qp3 ^ 3)).coeff d =
      (qPochhammerInf ((X : ℂ⟦X⟧) ^ (30 - 3 * r)) (X ^ 30) *
        qPochhammerInf ((X : ℂ⟦X⟧) ^ (3 * r)) (X ^ 30) *
        (fTheta (-((X : ℂ⟦X⟧) ^ (10 + 3 * r))) (-((X : ℂ⟦X⟧) ^ (20 - 3 * r))) ^ 3 +
          (X : ℂ⟦X⟧) ^ (3 * r) * fTheta (-((X : ℂ⟦X⟧) ^ (10 - 3 * r))) (-((X : ℂ⟦X⟧) ^ (20 + 3 * r))) ^ 3)).coeff d := by
    refine coeff_mul_eq_of_forall_coeff_eq
      (fun _ hj ↦ coeff_mul_eq_of_forall_coeff_eq
        (fun _ hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq30 (by omega))
        (fun _ hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq30 (by omega))) fun j hj ↦ ?_
    rw [map_add, map_add]; congr 1
    · rw [show 30 - (10 + 3 * r) = 20 - 3 * r by omega] at hQm3_c
      exact coeff_pow_three_eq fun s hs ↦ hQm3_c s (by omega)
    · rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      split_ifs with hge
      · rw [show 30 - (10 - 3 * r) = 20 + 3 * r by omega] at hQp3_c
        exact coeff_pow_three_eq fun s hs ↦ hQp3_c s (by omega)
      · rfl
  rw [← hL_stab, ← hR_stab, hspec_eq]

end QuintupleLaurent

/-! ### Section 5: Book p. 48 Level-30 Cubic Theta Identities (`LN_p048_mod_cub1`, `LN_p048_mod_cub2`) -/

section CubicModP48Main

private lemma eulerProdPow_six_split30 (R : Type*) [CommRing R] :
    eulerProdPow R 6 =
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 30) * qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 30) *
      qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 30) * qPochhammerInf ((X : R⟦X⟧) ^ 24) (X ^ 30) *
      eulerProdPow R 30 := by
  rw [show eulerProdPow R 6 = qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 6) from rfl,
    qPochhammerInf_multisection (a := (X : R⟦X⟧) ^ 6) (q := (X : R⟦X⟧) ^ 6) (by simp) (m := 5) (by decide)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
  rw [show ((X : R⟦X⟧) ^ 6) ^ 5 = X ^ 30 by ring, show (X : R⟦X⟧) ^ 6 * X ^ 6 = X ^ 12 by ring,
    show (X : R⟦X⟧) ^ 6 * ((X : R⟦X⟧) ^ 6) ^ 2 = X ^ 18 by ring,
    show (X : R⟦X⟧) ^ 6 * ((X : R⟦X⟧) ^ 6) ^ 3 = X ^ 24 by ring,
    show (X : R⟦X⟧) ^ 6 * ((X : R⟦X⟧) ^ 6) ^ 4 = X ^ 30 by ring]; rfl

private lemma qPochhammerInf_mod15_split30 (R : Type*) [CommRing R] (r : ℕ) :
    qPochhammerInf ((X : R⟦X⟧) ^ r) (X ^ 15) =
      qPochhammerInf ((X : R⟦X⟧) ^ r) (X ^ 30) * qPochhammerInf ((X : R⟦X⟧) ^ (r + 15)) (X ^ 30) := by
  rw [qPochhammerInf_multisection (a := (X : R⟦X⟧) ^ r) (q := (X : R⟦X⟧) ^ 15) (by simp) (m := 2) (by decide)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
  rw [show ((X : R⟦X⟧) ^ 15) ^ 2 = X ^ 30 by ring, ← pow_add]

private lemma div_eulerProdPow30 {K : Type*} [Field K] {A B : K⟦X⟧}
    (h : eulerProdPow K 30 * A = B) : A = B * (eulerProdPow K 30)⁻¹ := by
  have h30 : (eulerProdPow K 30).constantCoeff ≠ 0 := by simp [constantCoeff_eulerProdPow K (k := 30) (by decide)]
  rw [← h, mul_comm (eulerProdPow K 30), mul_assoc, PowerSeries.mul_inv_cancel _ h30, mul_one]

/-- Catalog ID: LN_p048_mod_cub1
Book p. 48, penultimate entry (cleared-denominator form over any `CommRing R`):
`f(-q³⁰) * (f(-q¹³, -q¹⁷)³ + q³ f(-q⁷, -q²³)³) = G(q³) * f(-q⁶) * f(-q¹⁰)³`. -/
theorem LN_p048_mod_cub1_cleared (R : Type*) [CommRing R] :
    eulerProdPow R 30 *
        (fTheta (-((X : R⟦X⟧) ^ 13)) (-((X : R⟦X⟧) ^ 17)) ^ 3 +
          (X : R⟦X⟧) ^ 3 * fTheta (-((X : R⟦X⟧) ^ 7)) (-((X : R⟦X⟧) ^ 23)) ^ 3) =
      (rogersG R).expand 3 (by decide) * eulerProdPow R 6 * (eulerProdPow R 10) ^ 3 := by
  have hspec := congrArg (PowerSeries.map (Int.castRingHom R)) (cubic_spec_int (r := 1) (by decide) (by decide))
  simp only [map_mul, map_add, map_pow, map_neg, PowerSeries.map_X, map_qPochhammerInf, map_eulerProdPow, map_fTheta] at hspec
  norm_num only at hspec
  have hG3 : (rogersG R).expand 3 (by decide) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 15) * qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 15)) = 1 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (rogersG_mul_denom R)
    simp only [rogersGDenom, map_mul, map_one, expand_qPochhammerInf (by decide : 3 ≠ 0)
      (by simp : ((X : R⟦X⟧) ^ 5).constantCoeff = 0), map_pow, PowerSeries.expand_X] at h
    simpa only [← pow_mul] using h
  rw [qPochhammerInf_mod15_split30 R 3, qPochhammerInf_mod15_split30 R 12] at hG3
  norm_num only at hG3; rw [eulerProdPow_six_split30 R]
  linear_combination -(eulerProdPow R 30 * (fTheta (-((X : R⟦X⟧) ^ 13)) (-((X : R⟦X⟧) ^ 17)) ^ 3 +
      (X : R⟦X⟧) ^ 3 * fTheta (-((X : R⟦X⟧) ^ 7)) (-((X : R⟦X⟧) ^ 23)) ^ 3)) * hG3 -
    ((rogersG R).expand 3 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 30) *
      qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 30) * eulerProdPow R 30) * hspec

/-- Catalog ID: LN_p048_mod_cub1
Book p. 48, penultimate entry over any field `K`:
`f(-q¹³, -q¹⁷)³ + q³ f(-q⁷, -q²³)³ = G(q³) * f(-q⁶) * f(-q¹⁰)³ / f(-q³⁰)`. -/
theorem LN_p048_mod_cub1 {K : Type*} [Field K] :
    fTheta (-((X : K⟦X⟧) ^ 13)) (-((X : K⟦X⟧) ^ 17)) ^ 3 +
        (X : K⟦X⟧) ^ 3 * fTheta (-((X : K⟦X⟧) ^ 7)) (-((X : K⟦X⟧) ^ 23)) ^ 3 =
      (rogersG K).expand 3 (by decide) * eulerProdPow K 6 * (eulerProdPow K 10) ^ 3 *
        (eulerProdPow K 30)⁻¹ :=
  div_eulerProdPow30 (LN_p048_mod_cub1_cleared K)

/-- Catalog ID: LN_p048_mod_cub2
Book p. 48, bottom entry (cleared-denominator form over any `CommRing R`):
`f(-q³⁰) * (f(-q¹¹, -q¹⁹)³ + q⁹ f(-q, -q²⁹)³) = H(q³) * f(-q⁶) * f(-q¹⁰)³`. -/
theorem LN_p048_mod_cub2_cleared (R : Type*) [CommRing R] :
    eulerProdPow R 30 *
        (fTheta (-((X : R⟦X⟧) ^ 11)) (-((X : R⟦X⟧) ^ 19)) ^ 3 +
          (X : R⟦X⟧) ^ 9 * fTheta (-(X : R⟦X⟧)) (-((X : R⟦X⟧) ^ 29)) ^ 3) =
      (rogersH R).expand 3 (by decide) * eulerProdPow R 6 * (eulerProdPow R 10) ^ 3 := by
  have hspec := congrArg (PowerSeries.map (Int.castRingHom R)) (cubic_spec_int (r := 3) (by decide) (by decide))
  simp only [map_mul, map_add, map_pow, map_neg, PowerSeries.map_X, map_qPochhammerInf, map_eulerProdPow, map_fTheta] at hspec
  norm_num only at hspec
  rw [fTheta_comm (-((X : R⟦X⟧) ^ 19)) (-((X : R⟦X⟧) ^ 11)), pow_one] at hspec
  have hH3 : (rogersH R).expand 3 (by decide) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 15) * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 15)) = 1 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (rogersH_mul_denom R)
    simp only [rogersHDenom, map_mul, map_one, expand_qPochhammerInf (by decide : 3 ≠ 0)
      (by simp : ((X : R⟦X⟧) ^ 5).constantCoeff = 0), map_pow, PowerSeries.expand_X] at h
    simpa only [← pow_mul] using h
  rw [qPochhammerInf_mod15_split30 R 6, qPochhammerInf_mod15_split30 R 9] at hH3
  norm_num only at hH3; rw [eulerProdPow_six_split30 R]
  linear_combination -(eulerProdPow R 30 * (fTheta (-((X : R⟦X⟧) ^ 11)) (-((X : R⟦X⟧) ^ 19)) ^ 3 +
      (X : R⟦X⟧) ^ 9 * fTheta (-(X : R⟦X⟧)) (-((X : R⟦X⟧) ^ 29)) ^ 3)) * hH3 -
    ((rogersH R).expand 3 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 30) *
      qPochhammerInf ((X : R⟦X⟧) ^ 24) (X ^ 30) * eulerProdPow R 30) * hspec

/-- Catalog ID: LN_p048_mod_cub2
Book p. 48, bottom entry over any field `K`:
`f(-q¹¹, -q¹⁹)³ + q⁹ f(-q, -q²⁹)³ = H(q³) * f(-q⁶) * f(-q¹⁰)³ / f(-q³⁰)`. -/
theorem LN_p048_mod_cub2 {K : Type*} [Field K] :
    fTheta (-((X : K⟦X⟧) ^ 11)) (-((X : K⟦X⟧) ^ 19)) ^ 3 +
        (X : K⟦X⟧) ^ 9 * fTheta (-(X : K⟦X⟧)) (-((X : K⟦X⟧) ^ 29)) ^ 3 =
      (rogersH K).expand 3 (by decide) * eulerProdPow K 6 * (eulerProdPow K 10) ^ 3 *
        (eulerProdPow K 30)⁻¹ :=
  div_eulerProdPow30 (LN_p048_mod_cub2_cleared K)

end CubicModP48Main

end LostNotebook.Wave3.SturmModular
