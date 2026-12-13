/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.AppellLerch

/-!
# Master Kronecker–Lambert Theta Identity and Book p. 47 Level-3/5 Lambert Identities

Formalizes all five Book p. 47 cubic and level-5 Rogers–Ramanujan Lambert identities
(`LN_p047_qs_00`..`LN_p047_qs_04`) over any commutative ring `R` (with `[Field K]` division
forms where applicable), unified from a single master Kronecker–Lambert theta identity proved
via quadratic linearization, involution cancellation, and Jacobi's cube identity.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook LostNotebook.Core.BilateralTheta

namespace LostNotebook.Wave3.UchimuraLambert

section KroneckerBook47

/-- Arithmetic-progression Lambert series `∑_{n ≥ 0} q^{a n + b} / (1 - q^{c n + d})`. -/
noncomputable def lambertProg {R : Type*} [CommRing R] (a b c d : ℕ) : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (a * n + b) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (c * n + d)) 1

private def triM (m : ℤ) : ℕ := triInt (m - 1)
private def quadSgn (p : ℤ × ℤ) : ℤ := if 0 ≤ p.1 ∧ 0 ≤ p.2 then 1 else if p.1 < 0 ∧ p.2 < 0 then -1 else 0
private def quadExp (k r s : ℕ) (p : ℤ × ℤ) : ℕ := ((k : ℤ) * p.1 * p.2 + (r : ℤ) * p.1 + (s : ℤ) * p.2).toNat
private def jtpNegExp (k s : ℕ) (m : ℤ) : ℕ := jtpPowExp k s (-m)

private lemma two_mul_triM (m : ℤ) : (2 : ℤ) * (triM m : ℤ) = m * (m - 1) := by
  have := two_mul_triInt (m - 1); unfold triM; linarith

private lemma sAlt_mul_self (z : ℤ) : sAlt z * sAlt z = 1 := by
  rw [← sAlt_add, ← two_mul, sAlt_two_mul]

private lemma sAlt_ne_zero (z : ℤ) : sAlt z ≠ 0 := fun h ↦ by
  have := sAlt_mul_self z; simp [h] at this

private lemma triInt_neg_sub_one (x : ℤ) : triInt (-1 - x) = triInt x := by
  have h1 := two_mul_triInt (-1 - x); have h2 := two_mul_triInt x
  have : (-1 - x) * (-1 - x + 1) = x * (x + 1) := by ring
  omega

private lemma triInt_bound {x : ℤ} {N : ℕ} (h : (triInt x : ℤ) ≤ N) : -((N : ℤ) + 2) ≤ x ∧ x ≤ (N : ℤ) + 2 := by
  have := two_mul_triInt x; constructor <;> (by_contra; nlinarith)

private lemma triM_bound {x : ℤ} {N : ℕ} (h : (triM x : ℤ) ≤ N) : -((N : ℤ) + 2) ≤ x ∧ x ≤ (N : ℤ) + 2 := by
  have := two_mul_triM x; constructor <;> (by_contra; nlinarith)

private lemma quadSgn_mul_nonneg {p : ℤ × ℤ} (hS : quadSgn p ≠ 0) : 0 ≤ p.1 * p.2 := by
  unfold quadSgn at hS; split_ifs at hS with hpos hneg
  · exact mul_nonneg hpos.1 hpos.2
  · exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hneg.1) (le_of_lt hneg.2)
  · exact absurd rfl hS

private lemma jtpNegExp_cast {k s : ℕ} (hs0 : 0 < s) (hsk : s < k) (m : ℤ) :
    (jtpNegExp k s m : ℤ) = (k : ℤ) * (triM m : ℤ) + (s : ℤ) * m := by
  have h1 := jtpPowExp_cast hs0 hsk (-m); have := two_mul_triInt (-m); have := two_mul_triM m
  have htr : (triInt (-m) : ℤ) = (triM m : ℤ) := by nlinarith
  unfold jtpNegExp; rw [htr] at h1; linarith

private lemma bound_jtpNegExp {k s : ℕ} (hs0 : 0 < s) (hsk : s < k) (m : ℤ) :
    m.natAbs ≤ jtpNegExp k s m + 1 := by simpa [jtpNegExp] using bound_jtpPowExp hs0 hsk (-m)

private lemma fTheta_neg_eq_theta1D_negExp {k s : ℕ} (hs0 : 0 < s) (hsk : s < k) :
    fTheta (-((X : ℤ⟦X⟧) ^ s)) (-((X : ℤ⟦X⟧) ^ (k - s))) = theta1D (jtpNegExp k s) sAlt := by
  rw [fTheta_neg_eq_theta1D hs0 hsk]
  exact theta1D_eq_theta1D_of_equiv (bound_jtpPowExp hs0 hsk) (bound_jtpNegExp hs0 hsk) (Equiv.neg ℤ) (fun _ ↦ rfl) sAlt_neg

private lemma quadExp_cast {k r s : ℕ} (_hr0 : 0 < r) (_hs0 : 0 < s) (hrs : r + s < k)
    {p : ℤ × ℤ} (hp : quadSgn p ≠ 0) :
    (quadExp k r s p : ℤ) = (k : ℤ) * p.1 * p.2 + (r : ℤ) * p.1 + (s : ℤ) * p.2 := by
  unfold quadExp; refine Int.toNat_of_nonneg ?_; unfold quadSgn at hp
  split_ifs at hp with hpos hneg
  · have := mul_nonneg hpos.1 hpos.2; nlinarith
  · have := mul_nonneg_of_nonpos_of_nonpos (show p.1 + 1 ≤ 0 by omega) (show p.2 + 1 ≤ 0 by omega); nlinarith
  · exact absurd rfl hp

private lemma quadExp_bound {k r s : ℕ} (hr0 : 0 < r) (hs0 : 0 < s) (hrs : r + s < k)
    {p : ℤ × ℤ} (hp : quadSgn p ≠ 0) : p.1.natAbs + p.2.natAbs ≤ quadExp k r s p + 1 := by
  have hc := quadExp_cast hr0 hs0 hrs hp; unfold quadSgn at hp
  split_ifs at hp with hpos hneg
  · have := mul_nonneg hpos.1 hpos.2
    zify; rw [hc, abs_of_nonneg hpos.1, abs_of_nonneg hpos.2]; nlinarith
  · have := mul_nonneg_of_nonpos_of_nonpos (show p.1 + 1 ≤ 0 by omega) (show p.2 + 1 ≤ 0 by omega)
    zify; rw [hc, abs_of_neg hneg.1, abs_of_neg hneg.2]; nlinarith
  · exact absurd rfl hp

private lemma sum_quadSgn_Icc (c R : ℤ) (hc : -R ≤ c ∧ c ≤ R) (g : ℤ → ℤ) :
    (∑ r' ∈ Finset.Icc (-R) R, quadSgn (r', c - r') * g r') =
      if 0 ≤ c then ∑ r' ∈ Finset.Icc 0 c, g r'
      else if c = -1 then 0
      else -∑ r' ∈ Finset.Icc (c + 1) (-1), g r' := by
  split_ifs with hc0 hcm1
  · rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega : -R ≤ 0) hc.2)]
    · exact Finset.sum_congr rfl fun r' hr' ↦ by
        simp only [Finset.mem_Icc] at hr'; simp only [quadSgn]; split_ifs <;> omega
    · intro r' _ hnot; simp only [Finset.mem_Icc] at hnot; simp only [quadSgn]; split_ifs <;> omega
  · exact Finset.sum_eq_zero fun r' _ ↦ by simp only [quadSgn]; split_ifs <;> omega
  · rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega : -R ≤ c + 1) (by omega : (-1 : ℤ) ≤ R)),
      ← Finset.sum_neg_distrib]
    · exact Finset.sum_congr rfl fun r' hr' ↦ by
        simp only [Finset.mem_Icc] at hr'; simp only [quadSgn]; split_ifs <;> omega
    · intro r' _ hnot; simp only [Finset.mem_Icc] at hnot; simp only [quadSgn]; split_ifs <;> omega

private lemma coeff_lambertProg_sum {a b c d : ℕ} (ha : 0 < a) (hd : 0 < d) (n : ℕ) :
    (lambertProg (R := ℤ) a b c d).coeff n =
      ∑ p ∈ (Finset.Icc (0 : ℤ) n) ×ˢ (Finset.Icc (0 : ℤ) n),
        if (c : ℤ) * p.1 * p.2 + (a : ℤ) * p.1 + (d : ℤ) * p.2 + (b : ℤ) = (n : ℤ) then (1 : ℤ) else 0 := by
  have hgeom : ∀ k : ℕ, ((X : ℤ⟦X⟧) ^ (a * k + b) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (c * k + d)) 1).coeff n =
      if a * k + b ≤ n ∧ (c * k + d) ∣ (n - (a * k + b)) then 1 else 0 := fun k ↦ by
    have hcc : (1 - (X : ℤ⟦X⟧) ^ (c * k + d)).constantCoeff = 1 := by simp [zero_pow (by omega : c * k + d ≠ 0)]
    have hinv : PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (c * k + d)) 1 =
        PowerSeries.mk fun m ↦ if (c * k + d) ∣ m then (1 : ℤ) else 0 := by
      apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
      rw [mul_invOfUnit_of_eq_one hcc]; ext m
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_one]
      by_cases hle : c * k + d ≤ m
      · have hdvd : (c * k + d) ∣ (m - (c * k + d)) ↔ (c * k + d) ∣ m :=
          ⟨fun ⟨t, ht⟩ ↦ ⟨t + 1, by rw [Nat.mul_succ]; omega⟩,
           fun ⟨t, ht⟩ ↦ match t with
             | 0 => by omega
             | t + 1 => ⟨t, by rw [Nat.mul_succ] at ht; omega⟩⟩
        simp [hle, hdvd, show m ≠ 0 by omega]
      · by_cases hm0 : m = 0
        · simp [hm0, show ¬ c * k + d ≤ 0 by omega]
        · simp [hle, hm0, show ¬ (c * k + d) ∣ m from fun h ↦ hle (Nat.le_of_dvd (by omega) h)]
    rw [hinv, PowerSeries.coeff_X_pow_mul']
    by_cases hle : a * k + b ≤ n <;> by_cases hdiv : (c * k + d) ∣ (n - (a * k + b)) <;> simp [hle, hdiv]
  unfold lambertProg
  rw [coeff_psSum_eq_sum (fun k m hm ↦ by rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith))
    (N := n + 1) (by omega), map_sum, Finset.sum_product]
  simp_rw [hgeom]
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ))
    (fun k hk ↦ by rw [Finset.mem_range] at hk; simp [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; exact ⟨x.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hx.1⟩)
    fun k _ ↦ ?_
  by_cases hc : a * k + b ≤ n ∧ (c * k + d) ∣ (n - (a * k + b))
  · rw [ite_eq_left hc]; obtain ⟨j, hj⟩ := hc.2
    have hN : (c * k + d) * j + (a * k + b) = n := by omega
    have h1 : 1 ≤ c * k + d := by omega
    have hjle : j ≤ n := by nlinarith
    symm; rw [Finset.sum_eq_single (j : ℤ)]
    · exact ite_eq_left (by zify at hN; linarith)
    · intro y _ hne; exact ite_eq_right fun heq ↦ hne (by
        have hpos : (0 : ℤ) < (c : ℤ) * (k : ℤ) + (d : ℤ) := by positivity
        zify at hN; nlinarith)
    · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  · rw [ite_eq_right hc]; symm
    refine Finset.sum_eq_zero fun y hy ↦ ite_eq_right fun heq ↦ hc ?_
    simp only [Finset.mem_Icc] at hy
    have hmul : 0 ≤ ((c : ℤ) * (k : ℤ) + (d : ℤ)) * y := mul_nonneg (by positivity) hy.1
    refine ⟨by zify; linarith, ⟨y.toNat, ?_⟩⟩
    have hN : (c * k + d) * y.toNat + (a * k + b) = n := by zify; rw [Int.toNat_of_nonneg hy.1]; linarith
    omega

private lemma coeff_kronecker_lambertDiff_sum {k r s : ℕ}
    (hr0 : 0 < r) (hs0 : 0 < s) (hrs : r + s < k) {t d : ℕ} (ht : t ≤ d) :
    (lambertProg (R := ℤ) r 0 k s - lambertProg (R := ℤ) (k - r) (k - r - s) k (k - s)).coeff t =
      ∑ p ∈ (Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)) ×ˢ (Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)),
        if quadExp k r s p = t then quadSgn p else 0 := by
  set I := Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)
  rw [map_sub, coeff_lambertProg_sum hr0 hs0, coeff_lambertProg_sum (by omega) (by omega)]
  have h1 : (∑ p ∈ (Finset.Icc (0 : ℤ) t) ×ˢ (Finset.Icc (0 : ℤ) t),
      if (k : ℤ) * p.1 * p.2 + (r : ℤ) * p.1 + (s : ℤ) * p.2 + (0 : ℕ) = (t : ℤ) then (1 : ℤ) else 0) =
      ∑ p ∈ I ×ˢ I, if (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ quadExp k r s p = t then (1 : ℤ) else 0 := by
    trans (∑ p ∈ (Finset.Icc (0 : ℤ) t) ×ˢ (Finset.Icc (0 : ℤ) t),
      if (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ quadExp k r s p = t then (1 : ℤ) else 0)
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      have hpos : 0 ≤ p.1 ∧ 0 ≤ p.2 := ⟨hp.1.1, hp.2.1⟩
      have hC := quadExp_cast hr0 hs0 hrs (p := p) (by simp [quadSgn, hpos])
      by_cases hE : quadExp k r s p = t
      · rw [ite_eq_left (by omega), ite_eq_left ⟨hpos, hE⟩]
      · rw [ite_eq_right (by omega), ite_eq_right (fun hc ↦ hE hc.2)]
    · refine Finset.sum_subset (Finset.product_subset_product (Finset.Icc_subset_Icc (by omega) (by omega))
        (Finset.Icc_subset_Icc (by omega) (by omega))) fun p _ hnot ↦ ?_
      simp only [Finset.mem_product, Finset.mem_Icc] at hnot
      refine ite_eq_right fun ⟨hpos, hE⟩ ↦ hnot ?_
      have hC := quadExp_cast hr0 hs0 hrs (p := p) (by simp [quadSgn, hpos])
      have := mul_nonneg hpos.1 hpos.2
      exact ⟨⟨hpos.1, by nlinarith⟩, ⟨hpos.2, by nlinarith⟩⟩
  have h2 : (∑ p ∈ (Finset.Icc (0 : ℤ) t) ×ˢ (Finset.Icc (0 : ℤ) t),
      if (k : ℤ) * p.1 * p.2 + ((k - r : ℕ) : ℤ) * p.1 + ((k - s : ℕ) : ℤ) * p.2 + ((k - r - s : ℕ) : ℤ) = (t : ℤ)
      then (1 : ℤ) else 0) =
      ∑ p ∈ I ×ˢ I, if (p.1 < 0 ∧ p.2 < 0) ∧ quadExp k r s p = t then (1 : ℤ) else 0 := by
    have hkr : ((k - r : ℕ) : ℤ) = (k : ℤ) - r := by omega
    have hks : ((k - s : ℕ) : ℤ) = (k : ℤ) - s := by omega
    have hkrs : ((k - r - s : ℕ) : ℤ) = (k : ℤ) - r - s := by omega
    refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (-(p.1 + 1), -(p.2 + 1)))
      (fun p hp _ ↦ by simp only [Finset.mem_product, Finset.mem_Icc, I] at hp ⊢; omega)
      (fun _ _ _ _ _ _ h ↦ Prod.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
        (by have := congrArg Prod.snd h; dsimp at this; omega)) ?_ ?_
    · intro q _ hne
      have hc : (q.1 < 0 ∧ q.2 < 0) ∧ quadExp k r s q = t := by by_contra h; exact hne (ite_eq_right h)
      have hS : quadSgn q ≠ 0 := by unfold quadSgn; split_ifs <;> omega
      have hC := quadExp_cast hr0 hs0 hrs hS; have hb := quadExp_bound hr0 hs0 hrs hS
      refine ⟨(-q.1 - 1, -q.2 - 1), by simp only [Finset.mem_product, Finset.mem_Icc]; omega,
        by rw [ite_eq_left (by rw [hkr, hks, hkrs]; linarith)]; decide, Prod.ext (by omega) (by omega)⟩
    · intro p hp hne; simp only [Finset.mem_product, Finset.mem_Icc] at hp
      have hE : (k : ℤ) * p.1 * p.2 + ((k - r : ℕ) : ℤ) * p.1 + ((k - s : ℕ) : ℤ) * p.2 + ((k - r - s : ℕ) : ℤ) = (t : ℤ) := by
        by_contra h; exact hne (ite_eq_right h)
      have hneg : -(p.1 + 1) < 0 ∧ -(p.2 + 1) < 0 := ⟨by omega, by omega⟩
      have hC := quadExp_cast hr0 hs0 hrs (p := (-(p.1 + 1), -(p.2 + 1))) (by unfold quadSgn; split_ifs <;> omega)
      have hEq : quadExp k r s (-(p.1 + 1), -(p.2 + 1)) = t := by zify; rw [hC]; rw [hkr, hks, hkrs] at hE; linarith
      rw [ite_eq_left hE, ite_eq_left ⟨hneg, hEq⟩]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold quadSgn; by_cases hE : quadExp k r s p = t <;> by_cases hpos : 0 ≤ p.1 ∧ 0 ≤ p.2 <;>
    by_cases hneg : p.1 < 0 ∧ p.2 < 0 <;> simp [hE, hpos, hneg]; omega

private noncomputable def kronInner (u v : ℤ) (N : ℕ) : ℤ :=
  ∑ p ∈ (Finset.Icc (-(u.natAbs + v.natAbs + N + 3 : ℤ)) (u.natAbs + v.natAbs + N + 3 : ℤ)) ×ˢ
    (Finset.Icc (-(u.natAbs + v.natAbs + N + 3 : ℤ)) (u.natAbs + v.natAbs + N + 3 : ℤ)),
    if (triM (u - p.2) : ℤ) + (triM (v - p.1) : ℤ) + p.1 * p.2 = (N : ℤ) then sAlt (p.1 + p.2) * quadSgn p else 0

private lemma kron_linearize (u v c r' : ℤ) :
    (triM (u - (c - r')) : ℤ) + (triM (v - r') : ℤ) + r' * (c - r') =
      (triM (u - c) : ℤ) + (triM v : ℤ) + (u - v) * r' := by
  have := two_mul_triM (u - (c - r')); have := two_mul_triM (v - r')
  have := two_mul_triM (u - c); have := two_mul_triM v; linarith

private lemma kron_upper_exp (u v c : ℤ) :
    (triM (u - c) : ℤ) + (triM v : ℤ) + (u - v) * (c + 1) =
      (triInt (c - v) : ℤ) + (triM u : ℤ) + (u - v) := by
  have := two_mul_triM (u - c); have := two_mul_triM v
  have := two_mul_triInt (c - v); have := two_mul_triM u; linarith

private lemma kronInner_eq_sum_box (u v : ℤ) (N : ℕ) {R : ℤ}
    (hR : u.natAbs + v.natAbs + N + 3 ≤ R) :
    kronInner u v N = ∑ p ∈ (Finset.Icc (-R) R) ×ˢ (Finset.Icc (-R) R),
      if (triM (u - p.2) : ℤ) + (triM (v - p.1) : ℤ) + p.1 * p.2 = (N : ℤ) then
        sAlt (p.1 + p.2) * quadSgn p else 0 := by
  unfold kronInner
  refine Finset.sum_subset (Finset.product_subset_product (Finset.Icc_subset_Icc (by omega) (by omega))
    (Finset.Icc_subset_Icc (by omega) (by omega))) fun p _ hnot ↦ ?_
  by_cases hS : quadSgn p = 0
  · simp [hS]
  · refine ite_eq_right fun hE ↦ hnot ?_
    have := quadSgn_mul_nonneg hS
    have := triM_bound (x := u - p.2) (N := N) (by omega)
    have := triM_bound (x := v - p.1) (N := N) (by omega)
    simp only [Finset.mem_product, Finset.mem_Icc]; omega

private lemma kronInner_symm (u v : ℤ) (N : ℕ) : kronInner v u N = kronInner u v N := by
  rw [kronInner_eq_sum_box v u N (R := u.natAbs + v.natAbs + N + 3) (by omega),
    kronInner_eq_sum_box u v N (R := u.natAbs + v.natAbs + N + 3) (by omega)]
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢; exact ⟨hp.2, hp.1⟩)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq ↦ ⟨(q.2, q.1), by simp only [Finset.mem_product, Finset.mem_Icc] at hq ⊢; exact ⟨hq.2, hq.1⟩, rfl⟩)
    fun p _ ↦ ?_
  have hS : quadSgn (p.2, p.1) = quadSgn p := by unfold quadSgn; split_ifs <;> first | rfl | omega
  rw [show (triM (v - p.2) : ℤ) + (triM (u - p.1) : ℤ) + p.1 * p.2 =
    (triM (u - p.1) : ℤ) + (triM (v - p.2) : ℤ) + p.2 * p.1 by ring, ← hS, add_comm p.1 p.2]

private lemma kronInner_cr_sum (u v : ℤ) (N : ℕ) {R0 : ℤ} (hR0 : u.natAbs + v.natAbs + N + 3 ≤ R0) :
    kronInner u v N = ∑ c ∈ Finset.Icc (-2 * R0) (2 * R0), ∑ r' ∈ Finset.Icc (-2 * R0) (2 * R0),
      if (triM (u - c) : ℤ) + (triM v : ℤ) + (u - v) * r' = (N : ℤ) then
        sAlt c * quadSgn (r', c - r') else 0 := by
  have hprod := Finset.sum_product (Finset.Icc (-2 * R0) (2 * R0)) (Finset.Icc (-2 * R0) (2 * R0))
    (fun cr : ℤ × ℤ ↦ if (triM (u - cr.1) : ℤ) + (triM v : ℤ) + (u - v) * cr.2 = (N : ℤ) then
      sAlt cr.1 * quadSgn (cr.2, cr.1 - cr.2) else 0)
  rw [kronInner_eq_sum_box u v N hR0, ← hprod]
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (p.1 + p.2, p.1))
    (fun p hp _ ↦ by simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega)
    (fun _ _ _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h)
      (by have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp at *; omega)) ?_ ?_
  · intro cr _ hne
    have hS : quadSgn (cr.2, cr.1 - cr.2) ≠ 0 := fun h ↦ hne (by simp [h])
    have hE : (triM (u - cr.1) : ℤ) + (triM v : ℤ) + (u - v) * cr.2 = (N : ℤ) := by by_contra h; exact hne (ite_eq_right h)
    have hlin := kron_linearize u v cr.1 cr.2; have hp12 := quadSgn_mul_nonneg hS; dsimp only at hp12
    have := triM_bound (x := u - (cr.1 - cr.2)) (N := N) (by linarith)
    have := triM_bound (x := v - cr.2) (N := N) (by linarith)
    refine ⟨(cr.2, cr.1 - cr.2), by simp only [Finset.mem_product, Finset.mem_Icc]; omega,
      by rw [ite_eq_left (by linarith), show cr.2 + (cr.1 - cr.2) = cr.1 by ring]
         exact fun hz ↦ hne (by rw [ite_eq_left hE, hz]), Prod.ext (by ring) rfl⟩
  · intro p _ hne
    have hE : (triM (u - p.2) : ℤ) + (triM (v - p.1) : ℤ) + p.1 * p.2 = (N : ℤ) := by by_contra h; exact hne (ite_eq_right h)
    have hlin := kron_linearize u v (p.1 + p.2) p.1
    rw [add_sub_cancel_left] at hlin ⊢; rw [ite_eq_left hE, ite_eq_left (by linarith)]

private lemma kronInner_eq_zero_of_ne {u v : ℤ} (huv : u ≠ v) (N : ℕ) : kronInner u v N = 0 := by
  suffices hgt : ∀ a b : ℤ, b < a → ∀ M : ℕ, kronInner a b M = 0 by
    rcases lt_or_gt_of_ne huv with h | h
    · rw [← kronInner_symm]; exact hgt v u h N
    · exact hgt u v h N
  intro a b hba; set δ : ℕ := (a - b).toNat
  have hS0 : (1 - (X : ℤ⟦X⟧) ^ δ) * PowerSeries.mk (kronInner a b) = 0 := by
    ext M
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, map_zero]
    set R0 : ℤ := a.natAbs + b.natAbs + M + 3
    rw [kronInner_cr_sum a b M (le_refl R0)]
    have hshift : (if δ ≤ M then (PowerSeries.mk (kronInner a b)).coeff (M - δ) else 0) =
        ∑ c ∈ Finset.Icc (-2 * R0) (2 * R0), ∑ r' ∈ Finset.Icc (-2 * R0) (2 * R0),
          if (triM (a - c) : ℤ) + (triM b : ℤ) + (a - b) * (r' + 1) = (M : ℤ) then sAlt c * quadSgn (r', c - r') else 0 := by
      split_ifs with hle
      · rw [PowerSeries.coeff_mk, kronInner_cr_sum a b (M - δ) (R0 := R0) (by dsimp only [R0]; omega)]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
        have : ((M - δ : ℕ) : ℤ) = (M : ℤ) - (a - b) := by omega
        rw [this]; congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · symm; refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun r' _ ↦ ?_
        by_cases hS : quadSgn (r', c - r') = 0
        · simp [hS]
        · refine ite_eq_right fun hE ↦ ?_
          have := kron_linearize a b c r'; have := quadSgn_mul_nonneg hS; dsimp only at this
          have : (a - b) * (r' + 1) = (a - b) * r' + (a - b) := by ring
          omega
    rw [hshift, ← Finset.sum_sub_distrib]
    have htel : ∀ c ∈ Finset.Icc (-2 * R0) (2 * R0),
        ((∑ r' ∈ Finset.Icc (-2 * R0) (2 * R0),
            if (triM (a - c) : ℤ) + (triM b : ℤ) + (a - b) * r' = (M : ℤ) then sAlt c * quadSgn (r', c - r') else 0) -
         (∑ r' ∈ Finset.Icc (-2 * R0) (2 * R0),
            if (triM (a - c) : ℤ) + (triM b : ℤ) + (a - b) * (r' + 1) = (M : ℤ) then sAlt c * quadSgn (r', c - r') else 0)) =
        sAlt c * ((if (triM (a - c) : ℤ) + (triM b : ℤ) = (M : ℤ) then (1 : ℤ) else 0) -
          (if (triInt (c - b) : ℤ) + (triM a : ℤ) + (a - b) = (M : ℤ) then (1 : ℤ) else 0)) := by
      intro c hc; simp only [Finset.mem_Icc] at hc
      set f : ℤ → ℤ := fun r' ↦ if (triM (a - c) : ℤ) + (triM b : ℤ) + (a - b) * r' = (M : ℤ) then (1 : ℤ) else 0
      rw [← Finset.sum_sub_distrib, show (if (triM (a - c) : ℤ) + (triM b : ℤ) = (M : ℤ) then (1 : ℤ) else 0) = f 0 by simp [f],
        show (if (triInt (c - b) : ℤ) + (triM a : ℤ) + (a - b) = (M : ℤ) then (1 : ℤ) else 0) = f (c + 1) by
          dsimp only [f]; rw [kron_upper_exp a b c],
        Finset.sum_congr rfl fun r' _ ↦ (by dsimp [f]; split_ifs <;> ring :
          _ - _ = sAlt c * (quadSgn (r', c - r') * (f r' - f (r' + 1)))), ← Finset.mul_sum]
      congr 1
      have htel_Icc : ∀ lo hi : ℤ, lo ≤ hi → (∑ r' ∈ Finset.Icc lo hi, (f r' - f (r' + 1))) = f lo - f (hi + 1) := by
        intro lo hi hle; obtain ⟨k, rfl⟩ : ∃ k : ℕ, hi = lo + k := ⟨(hi - lo).toNat, by omega⟩
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show Finset.Icc lo (lo + ((k + 1 : ℕ) : ℤ)) = insert (lo + ((k + 1 : ℕ) : ℤ)) (Finset.Icc lo (lo + (k : ℤ))) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega),
              show lo + ((k + 1 : ℕ) : ℤ) = lo + (k : ℤ) + 1 by push_cast; ring]; ring
      rw [show -2 * R0 = -(2 * R0) by ring, sum_quadSgn_Icc c (2 * R0) (by omega) (fun r' ↦ f r' - f (r' + 1))]
      split_ifs with hc0 hcm1
      · exact htel_Icc 0 c hc0
      · subst hcm1; simp
      · rw [htel_Icc (c + 1) (-1) (by omega)]; simp
    rw [Finset.sum_congr rfl htel]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
    have hinv_zero : ∀ (F : ℤ → ℤ) (ι : ℤ → ℤ), Function.Involutive ι → (∀ c, F (ι c) = -F c) →
        (∀ c, F c ≠ 0 → -2 * R0 ≤ c ∧ c ≤ 2 * R0) → (∑ c ∈ Finset.Icc (-2 * R0) (2 * R0), F c) = 0 := fun F ι hinv hneg hbd ↦ by
      rw [← finsum_eq_sum_of_support_subset _ fun c hc ↦ by simp only [Finset.coe_Icc, Set.mem_Icc]; exact hbd c (Function.mem_support.mp hc)]
      exact finsum_eq_zero_of_involutive hinv hneg
    rw [hinv_zero _ (fun c ↦ 2 * a - 1 - c) (fun c ↦ by ring) (fun c ↦ by
        rw [show triM (a - (2 * a - 1 - c)) = triM (a - c) by
            unfold triM; rw [show a - (2 * a - 1 - c) - 1 = -1 - (a - c - 1) by ring, triInt_neg_sub_one],
          sAlt_eq_neg_of_mod_two (a := 2 * a - 1 - c) (b := c) (by omega), neg_mul]) (fun c hc ↦ by
        have hE : (triM (a - c) : ℤ) + (triM b : ℤ) = (M : ℤ) := by by_contra h; exact hc (by simp [h])
        have := triM_bound (x := a - c) (N := M) (by omega); dsimp only [R0]; omega),
      hinv_zero _ (fun c ↦ 2 * b - 1 - c) (fun c ↦ by ring) (fun c ↦ by
        rw [show triInt ((2 * b - 1 - c) - b) = triInt (c - b) by
            rw [show (2 * b - 1 - c) - b = -1 - (c - b) by ring, triInt_neg_sub_one],
          sAlt_eq_neg_of_mod_two (a := 2 * b - 1 - c) (b := c) (by omega), neg_mul]) (fun c hc ↦ by
        have hE : (triInt (c - b) : ℤ) + (triM a : ℤ) + (a - b) = (M : ℤ) := by by_contra h; exact hc (by simp [h])
        have := triInt_bound (x := c - b) (N := M) (by omega); dsimp only [R0]; omega), sub_self]
  have hunit : IsUnit (1 - (X : ℤ⟦X⟧) ^ δ) := isUnit_of_constantCoeff_eq_one (by simp [zero_pow (by omega : δ ≠ 0)])
  have hzero : PowerSeries.mk (kronInner a b) = 0 := hunit.mul_left_cancel (by rw [hS0, mul_zero])
  intro M; simpa using congrArg (PowerSeries.coeff M) hzero

private lemma kronInner_diag (u : ℤ) (N : ℕ) :
    kronInner u u N = if triM u ≤ N then sAlt u * (jacobiCubeSeries ℤ).coeff (N - triM u) else 0 := by
  set R0 : ℤ := u.natAbs + u.natAbs + N + 3
  rw [kronInner_cr_sum u u N (le_refl R0)]
  have hinner : ∀ c ∈ Finset.Icc (-2 * R0) (2 * R0),
      (∑ r' ∈ Finset.Icc (-2 * R0) (2 * R0),
        if (triM (u - c) : ℤ) + (triM u : ℤ) + (u - u) * r' = (N : ℤ) then sAlt c * quadSgn (r', c - r') else 0) =
      if (triM (u - c) : ℤ) + (triM u : ℤ) = (N : ℤ) then sAlt c * (c + 1) else 0 := by
    intro c hc; simp only [Finset.mem_Icc] at hc; simp only [sub_self, zero_mul, add_zero]
    split_ifs with hE
    · rw [← Finset.mul_sum]; congr 1
      have h1 : (∑ r' ∈ Finset.Icc (-(2 * R0)) (2 * R0), quadSgn (r', c - r') * (1 : ℤ)) = c + 1 := by
        rw [sum_quadSgn_Icc c (2 * R0) (by omega)]
        split_ifs <;> first | omega | (simp [Finset.sum_const, Int.card_Icc]; omega)
      simpa [show -2 * R0 = -(2 * R0) by ring] using h1
    · simp
  rw [Finset.sum_congr rfl hinner]
  by_cases hle : triM u ≤ N
  · rw [ite_eq_left hle]; set M : ℕ := N - triM u
    classical rw [jacobiCubeSeries, PowerSeries.coeff_mk]
    split_ifs with hex
    · set k := hex.choose; have hk : triNat k = M := hex.choose_spec
      have h2k : (2 : ℤ) * (M : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by rw [← hk]; exact_mod_cast two_mul_triNat k
      have hsub : ({u - 1 - (k : ℤ), u + (k : ℤ)} : Finset ℤ) ⊆ Finset.Icc (-2 * R0) (2 * R0) := fun c hc ↦ by
        have hkm : (k : ℤ) ≤ M + 2 := by nlinarith
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc, R0] at hc ⊢; rcases hc with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · have hs1 : sAlt (u - 1 - (k : ℤ)) = -sAlt u * (-1 : ℤ) ^ k := by
          rw [show u - 1 - (k : ℤ) = u + (-1) + (-(k : ℤ)) by ring, sAlt_add, sAlt_add, sAlt_neg, sAlt_one,
            sAlt_neg, show sAlt (k : ℤ) = (-1 : ℤ) ^ k by simp [sAlt, Int.coe_negOnePow_natCast]]; ring
        have hs2 : sAlt (u + (k : ℤ)) = sAlt u * (-1 : ℤ) ^ k := by
          rw [sAlt_add, show sAlt (k : ℤ) = (-1 : ℤ) ^ k by simp [sAlt, Int.coe_negOnePow_natCast]]
        have ht1 : triM (u - (u - 1 - (k : ℤ))) = M := by
          unfold triM; rw [show u - (u - 1 - (k : ℤ)) - 1 = (k : ℤ) by ring, triInt_ofNat, hk]
        have ht2 : triM (u - (u + (k : ℤ))) = M := by
          unfold triM; rw [show u - (u + (k : ℤ)) - 1 = -((k : ℤ) + 1) by ring, triInt_neg_succ, hk]
        rw [Finset.sum_pair (by omega : u - 1 - (k : ℤ) ≠ u + (k : ℤ)), ht1, ht2,
          ite_eq_left (by omega), ite_eq_left (by omega), hs1, hs2]; ring
      · intro c _ hnot; refine ite_eq_right fun hE ↦ hnot ?_
        have h1 := two_mul_triM (u - c)
        have hfac : (u - c - 1 - (k : ℤ)) * (u - c + (k : ℤ)) = 0 := by linarith [show (triM (u - c) : ℤ) = M by omega]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> omega
    · rw [mul_zero]; refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun hE ↦ hex ?_
      have hM : triInt (u - c - 1) = M := by change triM (u - c) = M; omega
      rcases le_or_gt 0 (u - c - 1) with hm | hm
      · exact ⟨(u - c - 1).toNat, by rw [← triInt_ofNat, Int.toNat_of_nonneg hm, hM]⟩
      · exact ⟨(-(u - c - 1) - 1).toNat, by rw [← triInt_neg_succ, show -(((-(u - c - 1) - 1).toNat : ℤ) + 1) = u - c - 1 by omega, hM]⟩
  · rw [ite_eq_right hle]; exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right (by omega)

/-- **Master Kronecker–Lambert Theta Identity over `ℤ⟦X⟧`**. -/
theorem kronecker_lambert_theta_int {k r s : ℕ}
    (hr0 : 0 < r) (hs0 : 0 < s) (hrs : r + s < k) :
    fTheta (-((X : ℤ⟦X⟧) ^ s)) (-((X : ℤ⟦X⟧) ^ (k - s))) *
      fTheta (-((X : ℤ⟦X⟧) ^ r)) (-((X : ℤ⟦X⟧) ^ (k - r))) *
      (lambertProg r 0 k s - lambertProg (k - r) (k - r - s) k (k - s)) =
      (eulerProdPow ℤ k) ^ 3 * fTheta (-((X : ℤ⟦X⟧) ^ (r + s))) (-((X : ℤ⟦X⟧) ^ (k - (r + s)))) := by
  have hk0 : k ≠ 0 := by omega
  have hrk : r < k := by omega
  have hsk : s < k := by omega
  rw [fTheta_neg_eq_theta1D_negExp hs0 hsk, fTheta_neg_eq_theta1D_negExp hr0 hrk,
    fTheta_neg_eq_theta1D_negExp (by omega) hrs, eulerProdPow_eq_expand ℤ hk0, ← map_pow, jacobi_cube_identity ℤ]
  ext d
  set L : ℤ⟦X⟧ := lambertProg r 0 k s - lambertProg (k - r) (k - r - s) k (k - s)
  set I := Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)
  set B := Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2)
  have hLHS1 : ((theta1D (jtpNegExp k s) sAlt * theta1D (jtpNegExp k r) sAlt) * L).coeff d =
      ∑ p ∈ (I ×ˢ I) ×ˢ (I ×ˢ I), if jtpNegExp k s p.1.1 + jtpNegExp k r p.1.2 + quadExp k r s p.2 = d then
        sAlt p.1.1 * sAlt p.1.2 * quadSgn p.2 else 0 := by
    rw [PowerSeries.coeff_mul]
    have hT : ∀ t ≤ d, (theta1D (jtpNegExp k s) sAlt * theta1D (jtpNegExp k r) sAlt).coeff t =
        ∑ p ∈ I ×ˢ I, if jtpNegExp k s p.1 + jtpNegExp k r p.2 = t then sAlt p.1 * sAlt p.2 else 0 := fun t ht ↦ by
      rw [coeff_theta1D_mul_eq_finsum (bound_jtpNegExp hs0 hsk) (bound_jtpNegExp hr0 hrk)]
      exact finsum_eq_sum_of_support_subset _ ((theta2D_support_subset (bound_jtpNegExp hs0 hsk)
        (bound_jtpNegExp hr0 hrk) (fun p ↦ sAlt p.1 * sAlt p.2) 0 t).trans fun p hp ↦ by
        simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc, I] at hp ⊢; omega)
    trans (∑ pq ∈ (I ×ˢ I) ×ˢ (I ×ˢ I), ∑ kl ∈ HasAntidiagonal.antidiagonal d,
        if jtpNegExp k s pq.1.1 + jtpNegExp k r pq.1.2 = kl.1 ∧ quadExp k r s pq.2 = kl.2 then
          sAlt pq.1.1 * sAlt pq.1.2 * quadSgn pq.2 else 0)
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hkl
      have hP := Finset.sum_product (I ×ˢ I) (I ×ˢ I) (fun pq : (ℤ × ℤ) × (ℤ × ℤ) ↦
        if jtpNegExp k s pq.1.1 + jtpNegExp k r pq.1.2 = kl.1 ∧ quadExp k r s pq.2 = kl.2 then
          sAlt pq.1.1 * sAlt pq.1.2 * quadSgn pq.2 else 0)
      rw [hT kl.1 (by omega), coeff_kronecker_lambertDiff_sum hr0 hs0 hrs (by omega : kl.2 ≤ d),
        Finset.sum_mul_sum, hP]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp_all
    · refine Finset.sum_congr rfl fun pq _ ↦ ?_
      by_cases hsum : jtpNegExp k s pq.1.1 + jtpNegExp k r pq.1.2 + quadExp k r s pq.2 = d
      · rw [ite_eq_left hsum, Finset.sum_eq_single (jtpNegExp k s pq.1.1 + jtpNegExp k r pq.1.2, quadExp k r s pq.2)]
        · simp
        · intro _ _ hne; exact ite_eq_right fun h ↦ hne (Prod.ext h.1.symm h.2.symm)
        · exact fun hnot ↦ absurd (HasAntidiagonal.mem_antidiagonal.mpr hsum) hnot
      · rw [ite_eq_right hsum]
        exact Finset.sum_eq_zero fun kl hkl ↦ by rw [HasAntidiagonal.mem_antidiagonal] at hkl; exact ite_eq_right fun h ↦ hsum (by omega)
  have hLHS2 : ((theta1D (jtpNegExp k s) sAlt * theta1D (jtpNegExp k r) sAlt) * L).coeff d =
      ∑ uv ∈ B ×ˢ B, ∑ q ∈ I ×ˢ I,
        if (k : ℤ) * ((triM (uv.1 - q.2) : ℤ) + (triM (uv.2 - q.1) : ℤ) + q.1 * q.2) +
            (s : ℤ) * uv.1 + (r : ℤ) * uv.2 = (d : ℤ) then
          sAlt uv.1 * sAlt uv.2 * (sAlt (q.1 + q.2) * quadSgn q) else 0 := by
    have hP := Finset.sum_product (B ×ˢ B) (I ×ˢ I) (fun uvq : (ℤ × ℤ) × (ℤ × ℤ) ↦
      if (k : ℤ) * ((triM (uvq.1.1 - uvq.2.2) : ℤ) + (triM (uvq.1.2 - uvq.2.1) : ℤ) + uvq.2.1 * uvq.2.2) +
          (s : ℤ) * uvq.1.1 + (r : ℤ) * uvq.1.2 = (d : ℤ) then
        sAlt uvq.1.1 * sAlt uvq.1.2 * (sAlt (uvq.2.1 + uvq.2.2) * quadSgn uvq.2) else 0)
    rw [hLHS1, ← hP]
    refine Finset.sum_bij_ne_zero (fun pq _ _ ↦ ((pq.1.1 + pq.2.2, pq.1.2 + pq.2.1), pq.2))
      (fun pq hpq _ ↦ by simp only [Finset.mem_product, Finset.mem_Icc, I, B] at hpq ⊢; omega)
      (fun _ _ _ _ _ _ heq ↦ by
        have h1 := congrArg (fun x : (ℤ × ℤ) × (ℤ × ℤ) ↦ x.1.1) heq
        have h2 := congrArg (fun x : (ℤ × ℤ) × (ℤ × ℤ) ↦ x.1.2) heq
        have h3 := congrArg Prod.snd heq; dsimp only at h1 h2 h3
        exact Prod.ext (Prod.ext (by rw [h3] at h1; omega) (by rw [h3] at h2; omega)) h3) ?_ ?_
    · intro uvq huvq hne
      have hS : quadSgn uvq.2 ≠ 0 := fun h ↦ hne (by simp [h])
      have hE : (k : ℤ) * ((triM (uvq.1.1 - uvq.2.2) : ℤ) + (triM (uvq.1.2 - uvq.2.1) : ℤ) +
          uvq.2.1 * uvq.2.2) + (s : ℤ) * uvq.1.1 + (r : ℤ) * uvq.1.2 = (d : ℤ) := by by_contra h; exact hne (ite_eq_right h)
      have := jtpNegExp_cast hs0 hsk (uvq.1.1 - uvq.2.2); have := jtpNegExp_cast hr0 hrk (uvq.1.2 - uvq.2.1)
      have := quadExp_cast hr0 hs0 hrs hS
      have hsumN : jtpNegExp k s (uvq.1.1 - uvq.2.2) + jtpNegExp k r (uvq.1.2 - uvq.2.1) + quadExp k r s uvq.2 = d := by zify; linarith
      have := bound_jtpNegExp hs0 hsk (uvq.1.1 - uvq.2.2); have := bound_jtpNegExp hr0 hrk (uvq.1.2 - uvq.2.1)
      refine ⟨((uvq.1.1 - uvq.2.2, uvq.1.2 - uvq.2.1), uvq.2),
        by simp only [Finset.mem_product, Finset.mem_Icc, I] at huvq ⊢; exact ⟨⟨by omega, by omega⟩, huvq.2⟩,
        by rw [ite_eq_left hsumN]; exact mul_ne_zero (mul_ne_zero (sAlt_ne_zero _) (sAlt_ne_zero _)) hS,
        Prod.ext (Prod.ext (by ring) (by ring)) rfl⟩
    · intro pq _ hne
      have hS : quadSgn pq.2 ≠ 0 := fun h ↦ hne (by simp [h])
      have hE : jtpNegExp k s pq.1.1 + jtpNegExp k r pq.1.2 + quadExp k r s pq.2 = d := by by_contra h; exact hne (ite_eq_right h)
      have := jtpNegExp_cast hs0 hsk pq.1.1; have := jtpNegExp_cast hr0 hrk pq.1.2; have := quadExp_cast hr0 hs0 hrs hS
      rw [ite_eq_left hE, ite_eq_left (by rw [add_sub_cancel_right, add_sub_cancel_right]; linarith), sAlt_add, sAlt_add, sAlt_add]
      linear_combination -(sAlt pq.1.1 * sAlt pq.1.2 * quadSgn pq.2 * (sAlt pq.2.2 * sAlt pq.2.2)) * sAlt_mul_self pq.2.1 -
        (sAlt pq.1.1 * sAlt pq.1.2 * quadSgn pq.2) * sAlt_mul_self pq.2.2
  have hinner : ∀ uv ∈ B ×ˢ B,
      (∑ q ∈ I ×ˢ I, if (k : ℤ) * ((triM (uv.1 - q.2) : ℤ) + (triM (uv.2 - q.1) : ℤ) + q.1 * q.2) +
            (s : ℤ) * uv.1 + (r : ℤ) * uv.2 = (d : ℤ) then
          sAlt uv.1 * sAlt uv.2 * (sAlt (q.1 + q.2) * quadSgn q) else 0) =
      if uv.1 = uv.2 ∧ jtpNegExp k (r + s) uv.1 ≤ d ∧ k ∣ (d - jtpNegExp k (r + s) uv.1) then
        sAlt uv.1 * (jacobiCubeSeries ℤ).coeff ((d - jtpNegExp k (r + s) uv.1) / k) else 0 := by
    intro uv _
    by_cases hdiv : ∃ N : ℕ, (k : ℤ) * (N : ℤ) + (s : ℤ) * uv.1 + (r : ℤ) * uv.2 = (d : ℤ)
    · obtain ⟨N, hN⟩ := hdiv
      have hsum_eq : (∑ q ∈ I ×ˢ I, if (k : ℤ) * ((triM (uv.1 - q.2) : ℤ) + (triM (uv.2 - q.1) : ℤ) + q.1 * q.2) +
            (s : ℤ) * uv.1 + (r : ℤ) * uv.2 = (d : ℤ) then
            sAlt uv.1 * sAlt uv.2 * (sAlt (q.1 + q.2) * quadSgn q) else 0) =
          sAlt uv.1 * sAlt uv.2 * kronInner uv.1 uv.2 N := by
        set R1 : ℤ := uv.1.natAbs + uv.2.natAbs + N + d + 4
        rw [kronInner_eq_sum_box uv.1 uv.2 N (by omega : uv.1.natAbs + uv.2.natAbs + N + 3 ≤ R1), Finset.mul_sum]
        trans (∑ q ∈ I ×ˢ I, sAlt uv.1 * sAlt uv.2 *
          (if (triM (uv.1 - q.2) : ℤ) + (triM (uv.2 - q.1) : ℤ) + q.1 * q.2 = (N : ℤ) then sAlt (q.1 + q.2) * quadSgn q else 0))
        · refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hiff : (k : ℤ) * ((triM (uv.1 - q.2) : ℤ) + (triM (uv.2 - q.1) : ℤ) + q.1 * q.2) +
              (s : ℤ) * uv.1 + (r : ℤ) * uv.2 = (d : ℤ) ↔
              (triM (uv.1 - q.2) : ℤ) + (triM (uv.2 - q.1) : ℤ) + q.1 * q.2 = (N : ℤ) :=
            ⟨fun h ↦ by rcases mul_eq_zero.mp (show (k : ℤ) * ((triM (uv.1 - q.2) : ℤ) + (triM (uv.2 - q.1) : ℤ) + q.1 * q.2 - N) = 0 by linarith) with _ | _ <;> omega,
             fun h ↦ by rw [h]; exact hN⟩
          by_cases h : (triM (uv.1 - q.2) : ℤ) + (triM (uv.2 - q.1) : ℤ) + q.1 * q.2 = (N : ℤ)
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun hc ↦ h (hiff.mp hc)), ite_eq_right h, mul_zero]
        · refine Finset.sum_subset (Finset.product_subset_product (Finset.Icc_subset_Icc (by omega) (by omega))
            (Finset.Icc_subset_Icc (by omega) (by omega))) fun q _ hnot ↦ ?_
          by_cases hS : quadSgn q = 0
          · simp [hS]
          · refine mul_eq_zero_of_right _ (ite_eq_right fun hE ↦ hnot ?_)
            have h1 := jtpNegExp_cast hs0 hsk (uv.1 - q.2); have h2 := jtpNegExp_cast hr0 hrk (uv.2 - q.1)
            have h3 := quadExp_cast hr0 hs0 hrs hS; have := quadExp_bound hr0 hs0 hrs hS
            have hsumN : jtpNegExp k s (uv.1 - q.2) + jtpNegExp k r (uv.2 - q.1) + quadExp k r s q = d := by
              zify; rw [h1, h2, h3]; linear_combination (k : ℤ) * hE + hN
            simp only [Finset.mem_product, Finset.mem_Icc, I]; omega
      rw [hsum_eq]
      by_cases huv : uv.1 = uv.2
      · rw [huv, kronInner_diag uv.2 N, sAlt_mul_self, one_mul]
        have hQ := jtpNegExp_cast (k := k) (s := r + s) (by omega) hrs uv.2
        by_cases hle : triM uv.2 ≤ N
        · rw [ite_eq_left hle]
          have hsub : (d : ℤ) - (jtpNegExp k (r + s) uv.2 : ℤ) = (k : ℤ) * ((N - triM uv.2 : ℕ) : ℤ) := by
            rw [huv] at hN; rw [hQ]; push_cast [hle]; linear_combination -hN
          have hQle : jtpNegExp k (r + s) uv.2 ≤ d := by
            have : (0 : ℤ) ≤ (k : ℤ) * ((N - triM uv.2 : ℕ) : ℤ) := by positivity
            omega
          rw [ite_eq_left ⟨rfl, hQle, ⟨N - triM uv.2, by omega⟩⟩,
            show (d - jtpNegExp k (r + s) uv.2) / k = N - triM uv.2 by
              rw [show d - jtpNegExp k (r + s) uv.2 = k * (N - triM uv.2) by omega, Nat.mul_div_cancel_left _ (by omega)]]
        · rw [ite_eq_right hle, ite_eq_right]; rintro ⟨_, hQle, _⟩; rw [huv] at hN; push_cast at hQ; nlinarith
      · rw [kronInner_eq_zero_of_ne huv N, mul_zero, ite_eq_right (fun hc ↦ huv hc.1)]
    · rw [Finset.sum_eq_zero fun q _ ↦ by
        by_cases hS : quadSgn q = 0
        · simp [hS]
        · refine ite_eq_right fun hE ↦ hdiv ?_
          have := quadSgn_mul_nonneg hS
          exact ⟨((triM (uv.1 - q.2) : ℤ) + (triM (uv.2 - q.1) : ℤ) + q.1 * q.2).toNat, by rw [Int.toNat_of_nonneg (by omega)]; exact hE⟩]
      symm; refine ite_eq_right fun ⟨huv, hQle, ⟨M, hM⟩⟩ ↦ hdiv ⟨M + triM uv.1, ?_⟩
      have hQ := jtpNegExp_cast (k := k) (s := r + s) (by omega) hrs uv.1
      have hM' : (d : ℤ) - (jtpNegExp k (r + s) uv.1 : ℤ) = (k : ℤ) * (M : ℤ) := by zify [hQle] at hM; exact hM
      rw [← huv]; push_cast at hQ ⊢; linear_combination -hM' - hQ
  have hLHS3 : ((theta1D (jtpNegExp k s) sAlt * theta1D (jtpNegExp k r) sAlt) * L).coeff d =
      ∑ u ∈ B, if jtpNegExp k (r + s) u ≤ d ∧ k ∣ (d - jtpNegExp k (r + s) u) then
        sAlt u * (jacobiCubeSeries ℤ).coeff ((d - jtpNegExp k (r + s) u) / k) else 0 := by
    rw [hLHS2, Finset.sum_congr rfl hinner, Finset.sum_product]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.sum_eq_single u (fun _ _ hne ↦ ite_eq_right fun h ↦ hne h.1.symm) (fun h ↦ absurd hu h)]
    simp
  rw [hLHS3, PowerSeries.coeff_mul]
  have hT : ∀ t ≤ d, (theta1D (jtpNegExp k (r + s)) sAlt).coeff t =
      ∑ u ∈ B, if jtpNegExp k (r + s) u = t then sAlt u else 0 := fun t ht ↦ by
    rw [coeff_theta1D_eq_finsum (bound_jtpNegExp (by omega) hrs)]
    exact finsum_eq_sum_of_support_subset _ ((theta1D_support_subset (bound_jtpNegExp (by omega) hrs) sAlt t).trans
      fun u hu ↦ by simp only [Finset.coe_Icc, Set.mem_Icc, B] at hu ⊢; omega)
  symm
  trans (∑ u ∈ B, ∑ kl ∈ HasAntidiagonal.antidiagonal d,
      if jtpNegExp k (r + s) u = kl.2 then sAlt u * ((jacobiCubeSeries ℤ).expand k hk0).coeff kl.1 else 0)
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hkl
    rw [hT kl.2 (by omega), Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hle : jtpNegExp k (r + s) u ≤ d
    · rw [Finset.sum_eq_single (d - jtpNegExp k (r + s) u, jtpNegExp k (r + s) u)
        (fun kl hkl hne ↦ by rw [HasAntidiagonal.mem_antidiagonal] at hkl; exact ite_eq_right fun h ↦ hne (Prod.ext (by omega) h.symm))
        (fun hnot ↦ absurd (HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot)]
      simp only [↓reduceIte]
      by_cases hdiv : k ∣ (d - jtpNegExp k (r + s) u)
      · obtain ⟨m, hm⟩ := hdiv
        rw [ite_eq_left ⟨hle, ⟨m, hm⟩⟩, hm, PowerSeries.coeff_expand_mul, Nat.mul_div_cancel_left m (by omega)]
      · rw [ite_eq_right (fun hc ↦ hdiv hc.2), PowerSeries.coeff_expand_of_not_dvd k hk0 _ hdiv, mul_zero]
    · rw [ite_eq_right (fun hc ↦ hle hc.1)]
      exact Finset.sum_eq_zero fun kl hkl ↦ by rw [HasAntidiagonal.mem_antidiagonal] at hkl; exact ite_eq_right (by omega)

/-- **Master Kronecker–Lambert Theta Identity over any `CommRing R`**. -/
theorem kronecker_lambert_theta (R : Type*) [CommRing R] {k r s : ℕ}
    (hr0 : 0 < r) (hs0 : 0 < s) (hrs : r + s < k) :
    fTheta (-((X : R⟦X⟧) ^ s)) (-((X : R⟦X⟧) ^ (k - s))) *
      fTheta (-((X : R⟦X⟧) ^ r)) (-((X : R⟦X⟧) ^ (k - r))) *
      (lambertProg r 0 k s - lambertProg (k - r) (k - r - s) k (k - s)) =
      (eulerProdPow R k) ^ 3 * fTheta (-((X : R⟦X⟧) ^ (r + s))) (-((X : R⟦X⟧) ^ (k - (r + s)))) := by
  have hmap_lam : ∀ {a b c d : ℕ}, 0 < d →
      PowerSeries.map (Int.castRingHom R) (lambertProg (R := ℤ) a b c d) = lambertProg (R := R) a b c d := by
    intro a b c d hd; unfold lambertProg; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
    have hcc : (1 - (X : ℤ⟦X⟧) ^ (c * n + d)).constantCoeff = 1 := by simp [zero_pow (by omega : c * n + d ≠ 0)]
    rw [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one (Int.castRingHom R) hcc,
      map_sub, map_one, map_pow, PowerSeries.map_X]
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) (kronecker_lambert_theta_int hr0 hs0 hrs)
  simp only [map_mul, map_sub, map_pow, map_neg, map_fTheta, map_eulerProdPow,
    PowerSeries.map_X, hmap_lam hs0, hmap_lam (by omega : 0 < k - s)] at h; exact h

/-- Catalog ID: LN_p047_qs_00
Book p. 47, equation (0): cubic level-3 Lambert identity:
`f(-q) * (∑_{n ≥ 0} q^n/(1-q^{3n+1}) - ∑_{n ≥ 0} q^{2n+1}/(1-q^{3n+2})) = f(-q³)³`. -/
theorem lambert_p047_qs_00 (R : Type*) [CommRing R] :
    eulerProd R * (lambertProg 1 0 3 1 - lambertProg 2 1 3 2) = (eulerProdPow R 3) ^ 3 := by
  have h := kronecker_lambert_theta R (k := 3) (r := 1) (s := 1) (by decide) (by decide) (by decide)
  norm_num at h; rw [fTheta_comm (-((X : R⟦X⟧) ^ 2)), fTheta_neg_X_X_sq R] at h
  exact (isUnit_eulerProd R).mul_left_cancel (by linear_combination h)

/-- Field division form of `LN_p047_qs_00`. -/
theorem lambert_p047_qs_00_div (K : Type*) [Field K] :
    (eulerProdPow K 3) ^ 3 * (eulerProd K)⁻¹ = lambertProg 1 0 3 1 - lambertProg 2 1 3 2 := by
  rw [← lambert_p047_qs_00 K, mul_comm (eulerProd K), mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]

/-- Catalog ID: LN_p047_qs_01
Book p. 47, equation (1): level-5 Lambert identity for `f(-q⁵)² * G(q)`. -/
theorem lambert_p047_qs_01 (R : Type*) [CommRing R] :
    (eulerProdPow R 5) ^ 2 * rogersG R = lambertProg 1 0 5 2 - lambertProg 4 2 5 3 := by
  have h := kronecker_lambert_theta R (k := 5) (r := 1) (s := 2) (by decide) (by decide) (by decide)
  norm_num at h; rw [fTheta_comm (-((X : R⟦X⟧) ^ 3)), fTheta_neg_two_three R, fTheta_neg_one_four R] at h
  have h1 : eulerProd R * rogersH R * (lambertProg 1 0 5 2 - lambertProg 4 2 5 3) = (eulerProdPow R 5) ^ 3 :=
    ((isUnit_eulerProd R).mul (isUnit_rogersG R)).mul_left_cancel (by linear_combination h)
  apply (isUnit_eulerProdPow R (k := 5) (by decide)).mul_left_cancel
  linear_combination -rogersG R * h1 + (lambertProg 1 0 5 2 - lambertProg 4 2 5 3) * rogersG_mul_rogersH_mul_eulerProd R

/-- Catalog ID: LN_p047_qs_02
Book p. 47, equation (2): level-5 Lambert identity for `f(-q⁵)² * H(q)`. -/
theorem lambert_p047_qs_02 (R : Type*) [CommRing R] :
    (eulerProdPow R 5) ^ 2 * rogersH R = lambertProg 3 0 5 1 - lambertProg 2 1 5 4 := by
  have h := kronecker_lambert_theta R (k := 5) (r := 3) (s := 1) (by decide) (by decide) (by decide)
  norm_num at h
  rw [fTheta_comm (-((X : R⟦X⟧) ^ 4)), fTheta_comm (-((X : R⟦X⟧) ^ 3)), fTheta_neg_one_four R, fTheta_neg_two_three R] at h
  have h1 : eulerProd R * rogersG R * (lambertProg 3 0 5 1 - lambertProg 2 1 5 4) = (eulerProdPow R 5) ^ 3 :=
    ((isUnit_eulerProd R).mul (isUnit_rogersH R)).mul_left_cancel (by linear_combination h)
  apply (isUnit_eulerProdPow R (k := 5) (by decide)).mul_left_cancel
  linear_combination -rogersH R * h1 + (lambertProg 3 0 5 1 - lambertProg 2 1 5 4) * rogersG_mul_rogersH_mul_eulerProd R

/-- Catalog ID: LN_p047_qs_03
Book p. 47, equation (3): level-5 Lambert identity for `f(-q⁵)² * G(q)² / H(q)` (cleared-denominator form). -/
theorem lambert_p047_qs_03 (R : Type*) [CommRing R] :
    rogersH R * (lambertProg 1 0 5 1 - lambertProg 4 3 5 4) = (eulerProdPow R 5) ^ 2 * (rogersG R) ^ 2 := by
  have h := kronecker_lambert_theta R (k := 5) (r := 1) (s := 1) (by decide) (by decide) (by decide)
  norm_num at h; rw [fTheta_neg_one_four R, fTheta_neg_two_three R] at h
  apply ((isUnit_eulerProd R).mul (isUnit_eulerProdPow R (k := 5) (by decide))).mul_left_cancel
  linear_combination rogersG R * h - (eulerProd R * rogersH R * (lambertProg 1 0 5 1 - lambertProg 4 3 5 4)) *
    rogersG_mul_rogersH_mul_eulerProd R

/-- Field division form of `LN_p047_qs_03`. -/
theorem lambert_p047_qs_03_div (K : Type*) [Field K] :
    (eulerProdPow K 5) ^ 2 * (rogersG K) ^ 2 * (rogersH K)⁻¹ = lambertProg 1 0 5 1 - lambertProg 4 3 5 4 := by
  rw [← lambert_p047_qs_03 K, mul_comm (rogersH K), mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]

/-- Catalog ID: LN_p047_qs_04
Book p. 47, equation (4): level-5 Lambert identity for `f(-q⁵)² * H(q)² / G(q)` (cleared-denominator form). -/
theorem lambert_p047_qs_04 (R : Type*) [CommRing R] :
    rogersG R * (lambertProg 2 0 5 2 - lambertProg 3 1 5 3) = (eulerProdPow R 5) ^ 2 * (rogersH R) ^ 2 := by
  have h := kronecker_lambert_theta R (k := 5) (r := 2) (s := 2) (by decide) (by decide) (by decide)
  norm_num at h; rw [fTheta_comm (-((X : R⟦X⟧) ^ 4)), fTheta_neg_two_three R, fTheta_neg_one_four R] at h
  apply ((isUnit_eulerProd R).mul (isUnit_eulerProdPow R (k := 5) (by decide))).mul_left_cancel
  linear_combination rogersH R * h - (eulerProd R * rogersG R * (lambertProg 2 0 5 2 - lambertProg 3 1 5 3)) *
    rogersG_mul_rogersH_mul_eulerProd R

/-- Field division form of `LN_p047_qs_04`. -/
theorem lambert_p047_qs_04_div (K : Type*) [Field K] :
    (eulerProdPow K 5) ^ 2 * (rogersH K) ^ 2 * (rogersG K)⁻¹ = lambertProg 2 0 5 2 - lambertProg 3 1 5 3 := by
  rw [← lambert_p047_qs_04 K, mul_comm (rogersG K), mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]

end KroneckerBook47

end LostNotebook.Wave3.UchimuraLambert
