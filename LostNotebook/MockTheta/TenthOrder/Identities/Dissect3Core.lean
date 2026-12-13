/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Dissections3
public import LostNotebook.MockTheta.TenthOrder.Identities.AppellForms

/-!
# Tenth-Order 3-Dissection Operator (`lsDissect3`) and Reductions via `Dissections3`

1. **Section 1**: Formal Laurent-series 3-dissection operator `lsDissect3` on `LSQ = HahnSeries ℤ ℚ`
   and bridge lemmas to `PowerSeries.dissect 3` and `lsExpand 3`.
2. **Section 2**: Exact reduction of the four p. 9 cubic mock theta identities
   (`LN_p009_mt10_01`, `_02`, `_04`, `_03_corrected`) over any commutative ring `R`
   to single `LSQ` 3-dissection identities for `ψ₁₀`, `φ₁₀`, `X₁₀`, `χ₁₀` via `Dissections3`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.HickersonG
open LostNotebook.MockTheta.SixthOrder

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: Formal Laurent-Series 3-Dissection (`lsDissect3`) -/

/-- Extract the `3k + r` arithmetic progression of a formal Laurent series `f : LSQ`:
`(lsDissect3 r f).coeff k = f.coeff (3 * k + r)`. -/
noncomputable def lsDissect3 (r : ℤ) (f : LSQ) : LSQ where
  coeff k := f.coeff (3 * k + r)
  isPWO_support' := by
    obtain ⟨B, hB⟩ := exists_bddBelow_ls f
    refine (isPWO_Ici_int ((B - r) / 3 - 1)).mono fun k hk ↦ ?_
    change (B - r) / 3 - 1 ≤ k
    by_contra hlt
    exact hk (hB (3 * k + r) (by omega))

@[simp]
lemma coeff_lsDissect3 (r : ℤ) (f : LSQ) (k : ℤ) :
    (lsDissect3 r f).coeff k = f.coeff (3 * k + r) := rfl

lemma lsDissect3_add (r : ℤ) (f g : LSQ) :
    lsDissect3 r (f + g) = lsDissect3 r f + lsDissect3 r g := by
  ext k; simp

lemma lsDissect3_sub (r : ℤ) (f g : LSQ) :
    lsDissect3 r (f - g) = lsDissect3 r f - lsDissect3 r g := by
  ext k; simp

lemma lsDissect3_neg (r : ℤ) (f : LSQ) :
    lsDissect3 r (-f) = -lsDissect3 r f := by
  ext k; simp

lemma lsDissect3_zero (r : ℤ) : lsDissect3 r 0 = 0 := by
  ext k; simp

lemma lsDissect3_qPow_mul (r s : ℤ) (f : LSQ) :
    lsDissect3 r (qPow s * f) = lsDissect3 (r - s) f := by
  ext k
  simp only [coeff_lsDissect3, coeff_qPow_mul]
  congr 1; ring

lemma lsDissect3_shift (r m : ℤ) (f : LSQ) :
    lsDissect3 (r + 3 * m) f = qPow (-m) * lsDissect3 r f := by
  ext k
  simp only [coeff_lsDissect3, coeff_qPow_mul]
  congr 1; ring

lemma lsDissect3_smul_rat (r : ℤ) (c : ℚ) (f : LSQ) :
    lsDissect3 r (HahnSeries.C c * f) = HahnSeries.C c * lsDissect3 r f := by
  ext k
  simp only [coeff_lsDissect3, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

lemma lsDissect3_ofNat_mul (r : ℤ) (c : ℕ) (f : LSQ) :
    lsDissect3 r ((c : LSQ) * f) = (c : LSQ) * lsDissect3 r f := by
  simpa using lsDissect3_smul_rat r (c : ℚ) f

lemma lsDissect3_expand3_mul (r : ℤ) (g f : LSQ) :
    lsDissect3 r (lsExpand 3 (by decide) g * f) = g * lsDissect3 r f := by
  obtain ⟨Bg, hBg⟩ := exists_bddBelow_ls g
  obtain ⟨Bf, hBf⟩ := exists_bddBelow_ls f
  have hBge : ∀ d < 3 * Bg, (lsExpand 3 (by decide) g).coeff d = 0 := by
    intro d hd
    rw [coeff_lsExpand 3 (by decide)]
    split_ifs with h3
    · exact hBg _ (by omega)
    · rfl
  have hBfd : ∀ d < (Bf - r) / 3 - 1, (lsDissect3 r f).coeff d = 0 := by
    intro d hd
    rw [coeff_lsDissect3]
    exact hBf _ (by omega)
  ext k
  rw [coeff_lsDissect3, coeff_mul_eq_sum_Icc _ _ hBge hBf, coeff_mul_eq_sum_Icc _ _ hBg hBfd]
  have hfilt : ∑ j ∈ Finset.Icc (3 * Bg) (3 * k + r - Bf),
      (lsExpand 3 (by decide) g).coeff j * f.coeff (3 * k + r - j) =
      ∑ j ∈ (Finset.Icc (3 * Bg) (3 * k + r - Bf)).filter (fun j : ℤ ↦ (3 : ℤ) ∣ j),
        (lsExpand 3 (by decide) g).coeff j * f.coeff (3 * k + r - j) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    have hnd : ¬ ((3 : ℤ) ∣ j) := fun hd ↦ hnot (Finset.mem_filter.mpr ⟨hj, hd⟩)
    rw [coeff_lsExpand 3 (by decide)]
    simp only [Nat.cast_ofNat, ite_eq_right hnd, zero_mul]
  rw [hfilt]
  -- Pad upper bound of RHS sum if needed so `u ↦ 3 * u` is a bijection onto the filtered `Icc`.
  set M := max (k - ((Bf - r) / 3 - 1)) ((3 * k + r - Bf) / 3)
  have hpadR : ∑ u ∈ Finset.Icc Bg (k - ((Bf - r) / 3 - 1)), g.coeff u * (lsDissect3 r f).coeff (k - u) =
      ∑ u ∈ Finset.Icc Bg M, g.coeff u * (lsDissect3 r f).coeff (k - u) := by
    refine Finset.sum_subset (fun u hu ↦ by simp only [Finset.mem_Icc] at hu ⊢; omega) fun u hu hnot ↦ ?_
    simp only [Finset.mem_Icc] at hu hnot
    rw [hBfd (k - u) (by omega), mul_zero]
  have hpadL : ∑ j ∈ (Finset.Icc (3 * Bg) (3 * k + r - Bf)).filter (fun j : ℤ ↦ (3 : ℤ) ∣ j),
      (lsExpand 3 (by decide) g).coeff j * f.coeff (3 * k + r - j) =
      ∑ j ∈ (Finset.Icc (3 * Bg) (3 * M)).filter (fun j : ℤ ↦ (3 : ℤ) ∣ j),
        (lsExpand 3 (by decide) g).coeff j * f.coeff (3 * k + r - j) := by
    refine Finset.sum_subset (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega) fun j hj hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj hnot
    have hgt : 3 * k + r - Bf < j := by omega
    rw [hBf (3 * k + r - j) (by omega), mul_zero]
  rw [hpadL, hpadR]
  refine Finset.sum_nbij' (fun j ↦ j / 3) (fun u ↦ 3 * u) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    omega
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    exact ⟨⟨by omega, by omega⟩, dvd_mul_right 3 u⟩
  · intro j hj
    simp only [Finset.mem_filter] at hj
    omega
  · intro u _
    omega
  · intro j hj
    simp only [Finset.mem_filter] at hj
    obtain ⟨u, rfl⟩ := hj.2
    rw [coeff_lsExpand 3 (by decide)]
    simp only [Nat.cast_ofNat, ite_eq_left (dvd_mul_right (3 : ℤ) u)]
    rw [show (3 * u) / 3 = u by omega, coeff_lsDissect3, show 3 * (k - u) + r = 3 * k + r - 3 * u by ring]

lemma lsDissect3_expand3_eq_zero {r : ℤ} (hr : ¬ ((3 : ℤ) ∣ r)) (g : LSQ) :
    lsDissect3 r (lsExpand 3 (by decide) g) = 0 := by
  ext k
  rw [coeff_lsDissect3, coeff_lsExpand 3 (by decide), HahnSeries.coeff_zero]
  simp only [Nat.cast_ofNat]
  refine ite_eq_right fun hd ↦ hr ?_
  obtain ⟨m, hm⟩ := hd
  exact ⟨m - k, by linarith⟩

lemma lsDissect3_toLSQ_lt (r : ℕ) (hr : r < 3) (f : ℤ⟦X⟧) :
    lsDissect3 (r : ℤ) (toLSQ f) = toLSQ (dissect 3 r f) := by
  ext k
  cases k with
  | ofNat n =>
    change (toLSQ f).coeff (3 * (n : ℤ) + (r : ℤ)) = (toLSQ (dissect 3 r f)).coeff (n : ℤ)
    rw [show (3 : ℤ) * (n : ℤ) + (r : ℤ) = ((3 * n + r : ℕ) : ℤ) by push_cast; ring,
      coeff_toLSQ_ofNat, coeff_toLSQ_ofNat, coeff_dissect]
  | negSucc n =>
    rw [coeff_lsDissect3, coeff_toLSQ_neg _ (Int.negSucc_lt_zero n)]
    have hneg : 3 * Int.negSucc n + (r : ℤ) < 0 := by rw [Int.negSucc_eq]; omega
    exact coeff_toLSQ_neg f hneg

lemma lsDissect3_reconstruct (f : LSQ) :
    f = lsExpand 3 (by decide) (lsDissect3 0 f) +
        qPow 1 * lsExpand 3 (by decide) (lsDissect3 1 f) +
        qPow 2 * lsExpand 3 (by decide) (lsDissect3 2 f) := by
  ext n
  simp only [HahnSeries.coeff_add, coeff_qPow_mul, coeff_lsExpand 3 (by decide), Nat.cast_ofNat]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · rw [ite_eq_left (Int.dvd_of_emod_eq_zero h0), ite_eq_right (by omega), ite_eq_right (by omega),
      add_zero, add_zero, coeff_lsDissect3]
    congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      zero_add, add_zero, coeff_lsDissect3]
    congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      zero_add, zero_add, coeff_lsDissect3]
    congr 1; omega

/-! ### Section 2: Reduction of `LN_p009_mt10_01`, `_02`, `_04`, `_03_corrected` via `Dissections3` -/

private lemma omegaDiff_zero_eq {R : Type*} [CommRing R] (f : R⟦X⟧) :
    omegaDiff 0 f =
      X * (dissect 3 1 f).expand 3 (by decide) -
      X ^ 2 * (dissect 3 2 f).expand 3 (by decide) := by
  ext n
  rw [coeff_omegaDiff, add_zero, map_sub]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · rw [cubicSign, ite_eq_right (by omega), ite_eq_right (by omega), Int.cast_zero, zero_mul]
    have h1' : (X * (dissect 3 1 f).expand 3 (by decide)).coeff n = 0 := by
      cases n with
      | zero => simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]
    have h2' : (X ^ 2 * (dissect 3 2 f).expand 3 (by decide)).coeff n = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hge
      · exact PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)
      · rfl
    rw [h1', h2', sub_self]
  · rw [cubicSign, ite_eq_left h1, Int.cast_one, one_mul]
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul, coeff_dissect]
    have h2' : (X ^ 2 * (dissect 3 2 f).expand 3 (by decide)).coeff (3 * k + 1) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hge
      · exact PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)
      · rfl
    rw [h2', sub_zero]
  · rw [cubicSign, ite_eq_right (by omega), ite_eq_left h2, Int.cast_neg, Int.cast_one, neg_one_mul]
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    have h1' : (X * (dissect 3 1 f).expand 3 (by decide)).coeff (3 * k + 2) = 0 := by
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]
    have h2' : (X ^ 2 * (dissect 3 2 f).expand 3 (by decide)).coeff (3 * k + 2) = f.coeff (3 * k + 2) := by
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
        show 3 * k + 2 - 2 = 3 * k by omega, PowerSeries.coeff_expand_mul, coeff_dissect]
    rw [h1', h2', zero_sub]

private lemma omegaDiff_one_eq {R : Type*} [CommRing R] (f : R⟦X⟧) :
    omegaDiff 1 f =
      (dissect 3 0 f).expand 3 (by decide) -
      X * (dissect 3 1 f).expand 3 (by decide) := by
  ext n
  rw [coeff_omegaDiff, map_sub]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · rw [cubicSign, ite_eq_left (by omega), Int.cast_one, one_mul]
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_expand_mul, coeff_dissect, add_zero]
    have h1' : (X * (dissect 3 1 f).expand 3 (by decide)).coeff (3 * k) = 0 := by
      cases k with
      | zero => simp
      | succ m =>
        rw [show 3 * (m + 1) = (3 * m + 2) + 1 by ring, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]
    rw [h1', sub_zero]
  · rw [cubicSign, ite_eq_right (by omega), ite_eq_left (by omega), Int.cast_neg, Int.cast_one, neg_one_mul]
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul, coeff_dissect, zero_sub]
  · rw [cubicSign, ite_eq_right (by omega), ite_eq_right (by omega), Int.cast_zero, zero_mul]
    rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
      sub_self]

private lemma dissect_three_zero_phiNeg (R : Type*) [CommRing R] :
    dissect 3 0 (negSubst R (ramanujanPhi R)) = (negSubst R (ramanujanPhi R)).expand 3 (by decide) := by
  ext n
  rw [coeff_dissect, coeff_negSubst, coeff_ramanujanPhi]
  by_cases h3 : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h3
    rw [PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_ramanujanPhi]
    by_cases hk : IsSquare k
    · obtain ⟨m, rfl⟩ := hk
      have hsq : IsSquare (3 * (3 * (m * m)) + 0) := ⟨3 * m, by ring⟩
      have hm_sq : IsSquare (m * m) := ⟨m, rfl⟩
      by_cases hm : m = 0
      · subst hm; simp
      · have hne1 : 3 * (3 * (m * m)) + 0 ≠ 0 := by positivity
        have hne2 : m * m ≠ 0 := by positivity
        rw [ite_eq_right hne1, ite_eq_left hsq, ite_eq_right hne2, ite_eq_left hm_sq]
        have hs : (-1 : R) ^ (3 * (3 * (m * m)) + 0) = (-1 : R) ^ (m * m) := by
          rw [show 3 * (3 * (m * m)) + 0 = m * m + 2 * (4 * (m * m)) by ring, pow_add,
            pow_mul (-1 : R) 2, show (-1 : R) ^ 2 = 1 by ring, one_pow, mul_one]
        rw [hs]
    · have hnsq : ¬ IsSquare (3 * (3 * k) + 0) := by
        rintro ⟨t, ht⟩
        have ht3 : 3 ∣ t := by
          have h9 : 3 ∣ t ^ 2 := ⟨3 * k, by rw [sq]; linarith⟩
          exact Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h9
        obtain ⟨m, rfl⟩ := ht3
        exact hk ⟨m, by nlinarith⟩
      by_cases hk0 : k = 0
      · subst hk0; exfalso; exact hk ⟨0, rfl⟩
      · rw [ite_eq_right (by omega : 3 * (3 * k) + 0 ≠ 0), ite_eq_right hnsq,
          ite_eq_right hk0, ite_eq_right hk, mul_zero, mul_zero]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
    have hnsq : ¬ IsSquare (3 * n + 0) := by
      rintro ⟨t, ht⟩
      have ht3 : 3 ∣ t :=
        Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) (by rw [sq, ← ht]; exact ⟨n, by omega⟩)
      obtain ⟨m, rfl⟩ := ht3
      exact h3 ⟨m * m, by nlinarith⟩
    have hn0 : 3 * n + 0 ≠ 0 := by
      intro h0; exact h3 ⟨0, by omega⟩
    rw [ite_eq_right hn0, ite_eq_right hnsq, mul_zero]

private lemma dissect_three_two_phiNeg (R : Type*) [CommRing R] :
    dissect 3 2 (negSubst R (ramanujanPhi R)) = 0 := by
  ext n
  rw [coeff_dissect, coeff_negSubst, coeff_ramanujanPhi, map_zero]
  have hnsq : ¬ IsSquare (3 * n + 2) := by
    rintro ⟨t, ht⟩
    have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    have hsq : (t * t) % 3 = (t % 3 * (t % 3)) % 3 := Nat.mul_mod t t 3
    rw [← ht] at hsq
    rcases hm with h | h | h
    · rw [h] at hsq; omega
    · rw [h] at hsq; omega
    · rw [h] at hsq; omega
  rw [ite_eq_right (by omega : 3 * n + 2 ≠ 0), ite_eq_right hnsq, mul_zero]

private lemma dissect_three_one_psi (R : Type*) [CommRing R] :
    dissect 3 1 (ramanujanPsi R) = (ramanujanPsi R).expand 3 (by decide) := by
  ext n
  rw [coeff_dissect, coeff_ramanujanPsi]
  by_cases h3 : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h3
    rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
    have hiff : (∃ m : ℕ, triNat m = 3 * (3 * k) + 1) ↔ (∃ j : ℕ, triNat j = k) := by
      simp only [triNat]
      constructor
      · rintro ⟨m, hm⟩
        have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
        have hmul : m * (m + 1) = 18 * k + 2 := by omega
        have hm1 : m % 3 = 1 := by
          have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          have hpr : (m * (m + 1)) % 3 = ((m % 3) * ((m + 1) % 3)) % 3 := Nat.mul_mod m (m + 1) 3
          rw [hmul] at hpr
          rcases hmod with h | h | h
          · rw [h, show (m + 1) % 3 = 1 by omega] at hpr; omega
          · exact h
          · rw [h, show (m + 1) % 3 = 0 by omega] at hpr; omega
        refine ⟨m / 3, ?_⟩
        have h2' := Nat.div_mul_cancel (Nat.even_mul_succ_self (m / 3)).two_dvd
        have hm_eq : m = 3 * (m / 3) + 1 := by omega
        rw [hm_eq] at hmul
        have : (m / 3) * (m / 3 + 1) = 2 * k := by nlinarith
        omega
      · rintro ⟨j, hj⟩
        refine ⟨3 * j + 1, ?_⟩
        have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd
        have h2' := Nat.div_mul_cancel (Nat.even_mul_succ_self (3 * j + 1)).two_dvd
        have : (3 * j + 1) * (3 * j + 1 + 1) = 9 * (j * (j + 1)) + 2 := by ring
        omega
    by_cases h : ∃ j : ℕ, triNat j = k
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hc ↦ h (hiff.mp hc)), ite_eq_right h]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
    have hne : ¬ ∃ m : ℕ, triNat m = 3 * n + 1 := by
      simp only [triNat]
      rintro ⟨m, hm⟩
      have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
      have hmul : m * (m + 1) = 6 * n + 2 := by omega
      have hm1 : m % 3 = 1 := by
        have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        have hpr : (m * (m + 1)) % 3 = ((m % 3) * ((m + 1) % 3)) % 3 := Nat.mul_mod m (m + 1) 3
        rw [hmul] at hpr
        rcases hmod with h | h | h
        · rw [h, show (m + 1) % 3 = 1 by omega] at hpr; omega
        · exact h
        · rw [h, show (m + 1) % 3 = 0 by omega] at hpr; omega
      obtain ⟨j, rfl⟩ : ∃ j, m = 3 * j + 1 := ⟨m / 3, by omega⟩
      have h2' := Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd
      have : 9 * (j * (j + 1)) + 2 = 6 * n + 2 := by nlinarith
      exact h3 ⟨j * (j + 1) / 2, by omega⟩
    rw [ite_eq_right hne]

private lemma dissect_three_two_psi (R : Type*) [CommRing R] :
    dissect 3 2 (ramanujanPsi R) = 0 := by
  ext n
  rw [coeff_dissect, coeff_ramanujanPsi, map_zero]
  have hne : ¬ ∃ m : ℕ, triNat m = 3 * n + 2 := by
    simp only [triNat]
    rintro ⟨m, hm⟩
    have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
    have hmul : m * (m + 1) = 6 * n + 4 := by omega
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    have hpr : (m * (m + 1)) % 3 = ((m % 3) * ((m + 1) % 3)) % 3 := Nat.mul_mod m (m + 1) 3
    rw [hmul] at hpr
    rcases hmod with h | h | h
    · rw [h, show (m + 1) % 3 = 1 by omega] at hpr; omega
    · rw [h, show (m + 1) % 3 = 2 by omega] at hpr; omega
    · rw [h, show (m + 1) % 3 = 0 by omega] at hpr; omega
  rw [ite_eq_right hne]

private lemma dissect_three_reconstruct {R : Type*} [CommRing R] (f : R⟦X⟧) :
    f = (dissect 3 0 f).expand 3 (by decide) +
        X * (dissect 3 1 f).expand 3 (by decide) +
        X ^ 2 * (dissect 3 2 f).expand 3 (by decide) := by
  ext n
  simp only [map_add]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_expand_mul, coeff_dissect, add_zero]
    have h1' : (X * (dissect 3 1 f).expand 3 (by decide)).coeff (3 * k) = 0 := by
      cases k with
      | zero => simp
      | succ m =>
        rw [show 3 * (m + 1) = (3 * m + 2) + 1 by ring, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]
    have h2' : (X ^ 2 * (dissect 3 2 f).expand 3 (by decide)).coeff (3 * k) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hge
      · exact PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)
      · rfl
    rw [h1', h2', add_zero, add_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul, coeff_dissect, zero_add]
    have h2' : (X ^ 2 * (dissect 3 2 f).expand 3 (by decide)).coeff (3 * k + 1) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hge
      · exact PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)
      · rfl
    rw [h2', add_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), show 3 * k + 2 - 2 = 3 * k by omega,
      PowerSeries.coeff_expand_mul, coeff_dissect, zero_add, zero_add]

private lemma dissect_three_mul_two_term {R : Type*} [CommRing R] (f g : R⟦X⟧)
    (hf2 : dissect 3 2 f = 0) :
    dissect 3 1 (f * g) = dissect 3 0 f * dissect 3 1 g + dissect 3 1 f * dissect 3 0 g ∧
    dissect 3 2 (f * g) = dissect 3 0 f * dissect 3 2 g + dissect 3 1 f * dissect 3 1 g := by
  have hfeq : f = (dissect 3 0 f).expand 3 (by decide) + X * (dissect 3 1 f).expand 3 (by decide) := by
    have := dissect_three_reconstruct f
    rw [hf2, map_zero, mul_zero, add_zero] at this
    exact this
  have hgeq := dissect_three_reconstruct g
  have hmul : f * g =
      (dissect 3 0 f * dissect 3 0 g + X * (dissect 3 1 f * dissect 3 2 g)).expand 3 (by decide) +
      X * (dissect 3 0 f * dissect 3 1 g + dissect 3 1 f * dissect 3 0 g).expand 3 (by decide) +
      X ^ 2 * (dissect 3 0 f * dissect 3 2 g + dissect 3 1 f * dissect 3 1 g).expand 3 (by decide) := by
    conv_lhs => rw [hfeq, hgeq]
    simp only [map_add, map_mul, PowerSeries.expand_X]
    ring
  have hextract : ∀ (A B C : R⟦X⟧),
      dissect 3 1 (A.expand 3 (by decide) + X * B.expand 3 (by decide) + X ^ 2 * C.expand 3 (by decide)) = B ∧
      dissect 3 2 (A.expand 3 (by decide) + X * B.expand 3 (by decide) + X ^ 2 * C.expand 3 (by decide)) = C := by
    intro A B C
    constructor <;> ext n
    · rw [coeff_dissect, map_add, map_add,
        PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul,
        PowerSeries.coeff_X_pow_mul']
      split_ifs with hge
      · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]; ring
      · ring
    · rw [coeff_dissect, map_add, map_add,
        PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
        PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), show 3 * n + 2 - 2 = 3 * n by omega,
        PowerSeries.coeff_expand_mul]; ring
  rw [hmul]
  exact hextract _ _ _

private lemma expand_expand_three {R : Type*} [CommRing R] (f : R⟦X⟧) :
    (f.expand 3 (by decide)).expand 3 (by decide) = f.expand 9 (by decide) := by
  ext n
  by_cases h9 : 9 ∣ n
  · obtain ⟨k, rfl⟩ := h9
    rw [show 9 * k = 3 * (3 * k) by ring, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
      show 3 * (3 * k) = 9 * k by ring, PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ h9]
    by_cases h3 : 3 ∣ n
    · obtain ⟨m, rfl⟩ := h3
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]

private lemma map_int_phi10 (R : Type*) [CommRing R] :
    PowerSeries.map (Int.castRingHom R) (phi10 ℤ) = phi10 R := by
  unfold phi10; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) _
  rw [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc,
    map_qPochhammer, PowerSeries.map_X, map_pow, PowerSeries.map_X]

private lemma map_int_psi10 (R : Type*) [CommRing R] :
    PowerSeries.map (Int.castRingHom R) (psi10 ℤ) = psi10 R := by
  unfold psi10; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) _
  rw [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc,
    map_qPochhammer, PowerSeries.map_X, map_pow, PowerSeries.map_X]

private lemma map_int_X10 (R : Type*) [CommRing R] :
    PowerSeries.map (Int.castRingHom R) (X10 ℤ) = X10 R := by
  unfold X10; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) _
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.map_X,
    map_invOfUnit_of_eq_one _ hcc, map_qPochhammer, map_neg, PowerSeries.map_X]

private lemma map_int_chi10 (R : Type*) [CommRing R] :
    PowerSeries.map (Int.castRingHom R) (chi10 ℤ) = chi10 R := by
  unfold chi10; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (-X : ℤ⟦X⟧) X (2 * n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) _
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.map_X,
    map_invOfUnit_of_eq_one _ hcc, map_qPochhammer, map_neg, PowerSeries.map_X]

private lemma map_int_expand (R : Type*) [CommRing R] {p : ℕ} (hp : p ≠ 0) (f : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom R) (f.expand p hp) =
      (PowerSeries.map (Int.castRingHom R) f).expand p hp := by
  ext n; by_cases h : p ∣ n
  · obtain ⟨k, rfl⟩ := h; simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd p hp _ h]

private lemma map_int_omegaDiff (R : Type*) [CommRing R] (s : ℕ) (f : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom R) (omegaDiff s f) =
      omegaDiff s (PowerSeries.map (Int.castRingHom R) f) := by
  ext n; simp [PowerSeries.coeff_map, coeff_omegaDiff]

private lemma map_int_negSubst (R : Type*) [CommRing R] (f : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom R) (negSubst ℤ f) =
      negSubst R (PowerSeries.map (Int.castRingHom R) f) := by
  ext n; simp [PowerSeries.coeff_map, coeff_negSubst]

private lemma map_int_fTheta (R : Type*) [CommRing R] (a b : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom R) (fTheta a b) =
      fTheta (PowerSeries.map (Int.castRingHom R) a) (PowerSeries.map (Int.castRingHom R) b) := by
  unfold fTheta
  rw [map_mul, map_mul, map_qPochhammerInf, map_qPochhammerInf, map_qPochhammerInf,
    map_neg, map_neg, map_mul]

private lemma map_int_ramanujanPhi (R : Type*) [CommRing R] :
    PowerSeries.map (Int.castRingHom R) (ramanujanPhi ℤ) = ramanujanPhi R := by
  ext n; rw [PowerSeries.coeff_map, coeff_ramanujanPhi, coeff_ramanujanPhi]
  split_ifs <;> simp

private lemma map_int_ramanujanPsi (R : Type*) [CommRing R] :
    PowerSeries.map (Int.castRingHom R) (ramanujanPsi ℤ) = ramanujanPsi R := by
  ext n; rw [PowerSeries.coeff_map, coeff_ramanujanPsi, coeff_ramanujanPsi]
  split_ifs <;> simp

private lemma qPochhammerInf_X_X2_mul_euler :
    toLSQ (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2)) * toLSQ (eulerProdPow ℤ 2) =
      toLSQ (eulerProdPow ℤ 1) := by
  rw [← map_mul]; congr 1
  have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧)) (q := X) (by simp)
  simpa [eulerProdPow, sq] using h.symm

private lemma qPochhammerInf_negX_X_mul_euler :
    toLSQ (qPochhammerInf (-X : ℤ⟦X⟧) X) * toLSQ (eulerProdPow ℤ 1) =
      toLSQ (eulerProdPow ℤ 2) := by
  rw [← map_mul]; congr 1
  have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧)) (q := X) (by simp)
  simpa [eulerProdPow, mul_comm, sq] using h

private lemma two_ne_zero_lsq : (2 : LSQ) ≠ 0 := by
  intro hc
  have h0 := congrArg (fun f : LSQ ↦ f.coeff 0) hc
  have h2 : ((2 : LSQ)).coeff 0 = (2 : ℚ) := by
    rw [show (2 : LSQ) = (1 : LSQ) + 1 by norm_num, HahnSeries.coeff_add, HahnSeries.coeff_one]
    norm_num
  rw [h2, HahnSeries.coeff_zero] at h0
  norm_num at h0

/-- **Reduction of `LN_p009_mt10_01`** (over any commutative ring `R`) to a single `LSQ`
3-dissection identity for `ψ₁₀`:
$$\phi(-q)\, J_1 \cdot \operatorname{lsDissect}_3(1, \psi_{10}) = \phi(-q^3)\, J_2\, j(q; q^5).$$ -/
theorem LN_p009_mt10_01_of_lsDissect3 (R : Type*) [CommRing R]
    (h : jTheta 1 1 2 (by omega) * toLSQ (eulerProdPow ℤ 1) * lsDissect3 1 (toLSQ (psi10 ℤ)) =
      jTheta 1 3 6 (by omega) * toLSQ (eulerProdPow ℤ 2) * jTheta 1 1 5 (by omega)) :
    LN_p009_mt10_01_statement R := by
  suffices hZ : LN_p009_mt10_01_statement ℤ by
    unfold LN_p009_mt10_01_statement at hZ ⊢
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hcc1 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)).constantCoeff = 1 := by
      rw [PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanPhi]
    have hcc2 : (qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6)).constantCoeff = 1 :=
      constantCoeff_qPochhammerInf_eq_one (by simp)
    simp only [map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_int_expand, map_int_phi10,
      map_int_psi10, map_int_omegaDiff, map_int_negSubst, map_int_ramanujanPhi,
      map_invOfUnit_of_eq_one _ hcc1, map_invOfUnit_of_eq_one _ hcc2,
      map_int_fTheta, map_qPochhammerInf] at hm
    exact hm
  unfold LN_p009_mt10_01_statement
  set φm := negSubst ℤ (ramanujanPhi ℤ)
  set φm3 := φm.expand 3 (by decide)
  set φm9 := φm.expand 9 (by decide)
  have hcc_φm3 : φm3.constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanPhi]
  have hcc_φm9 : φm9.constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanPhi]
  have hcc_qp : (qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6)).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one (by simp)
  apply (isUnit_of_constantCoeff_eq_one hcc_φm9).mul_left_cancel
  apply (isUnit_of_constantCoeff_eq_one hcc_φm3).mul_left_cancel
  apply (isUnit_of_constantCoeff_eq_one hcc_qp).mul_left_cancel
  have hd3 := dissect_three_two_phiNeg_mul_psi10 ℤ
  have hmul := (dissect_three_mul_two_term φm (psi10 ℤ) (dissect_three_two_phiNeg ℤ)).2
  rw [dissect_three_zero_phiNeg] at hmul
  rw [hmul] at hd3
  have hd3_exp := congrArg (fun f : ℤ⟦X⟧ ↦ f.expand 3 (by decide)) hd3
  simp only [map_add, map_mul, map_neg, expand_expand_three] at hd3_exp
  have hφ_rec : φm = φm9 + X * (dissect 3 1 φm).expand 3 (by decide) := by
    have hr := dissect_three_reconstruct φm
    rw [dissect_three_zero_phiNeg, dissect_three_two_phiNeg, expand_expand_three,
      map_zero, mul_zero, add_zero] at hr
    exact hr
  have hLHS_red : φm9 * (X ^ 2 * (phi10 ℤ).expand 9 (by decide) - omegaDiff 0 (psi10 ℤ)) =
      -(X * φm * (dissect 3 1 (psi10 ℤ)).expand 3 (by decide)) := by
    rw [omegaDiff_zero_eq, hφ_rec]
    linear_combination X ^ 2 * hd3_exp
  have hmain : φm3 * (qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6)) *
      (dissect 3 1 (psi10 ℤ)).expand 3 (by decide) =
      φm9 * fTheta (-(X : ℤ⟦X⟧) ^ 3) (-(X : ℤ⟦X⟧) ^ 12) := by
    apply toLSQ_injective
    have hqp3 : qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6) =
        (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide) := by
      rw [expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow,
        PowerSeries.expand_X, ← pow_mul]
    have hf3 : fTheta (-(X : ℤ⟦X⟧) ^ 3) (-(X : ℤ⟦X⟧) ^ 12) =
        (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))).expand 3 (by decide) := by
      unfold fTheta
      have hab1 : (-(X : ℤ⟦X⟧) ^ 3) * (-(X : ℤ⟦X⟧) ^ 12) = X ^ 15 := by rw [neg_mul_neg, ← pow_add]
      have hab2 : (-X : ℤ⟦X⟧) * (-(X ^ 4)) = X ^ 5 := by rw [neg_mul_neg, ← pow_succ']
      rw [hab1, hab2, neg_neg, neg_neg, neg_neg, neg_neg, map_mul, map_mul,
        expand_qPochhammerInf (by decide) (by simp),
        expand_qPochhammerInf (by decide) (by simp),
        expand_qPochhammerInf (by decide) (by simp)]
      simp only [map_pow, PowerSeries.expand_X, ← pow_mul]
    rw [hqp3, hf3, show φm9 = φm3.expand 3 (by decide) from (expand_expand_three φm).symm,
      ← map_mul, ← map_mul, ← map_mul, ← lsExpand_toLSQ 3 (by decide), ← lsExpand_toLSQ 3 (by decide)]
    congr 1
    simp only [map_mul]
    apply mul_left_cancel₀ (toLSQ_eulerProdPow_ne_zero 2 (by decide))
    have hφ1 : toLSQ φm = jTheta 1 1 2 (by omega) := by
      have := (jTheta_phi_neg (k := 1) (by decide)).symm
      simpa only [PowerSeries.expand_one, AlgHom.id_apply, Nat.cast_one, mul_one] using this
    have hφ3 : toLSQ φm3 = jTheta 1 3 6 (by omega) := (jTheta_phi_neg (k := 3) (by decide)).symm
    have hf1 : toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))) = jTheta 1 1 5 (by omega) := by
      rw [show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp]
      exact (jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)).symm
    rw [hφ1, hφ3, hf1, ← lsDissect3_toLSQ_lt 1 (by decide)]
    calc toLSQ (eulerProdPow ℤ 2) *
          (jTheta 1 1 2 (by omega) * toLSQ (qPochhammerInf X (X ^ 2)) * lsDissect3 1 (toLSQ (psi10 ℤ)))
        = jTheta 1 1 2 (by omega) * (toLSQ (qPochhammerInf X (X ^ 2)) * toLSQ (eulerProdPow ℤ 2)) *
            lsDissect3 1 (toLSQ (psi10 ℤ)) := by ring
      _ = jTheta 1 1 2 (by omega) * toLSQ (eulerProdPow ℤ 1) * lsDissect3 1 (toLSQ (psi10 ℤ)) := by
            rw [qPochhammerInf_X_X2_mul_euler]
      _ = jTheta 1 3 6 (by omega) * toLSQ (eulerProdPow ℤ 2) * jTheta 1 1 5 (by omega) := h
      _ = _ := by ring
  set qp := qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6)
  set F := fTheta (-(X : ℤ⟦X⟧) ^ 3) (-(X : ℤ⟦X⟧) ^ 12)
  have hinv1 := mul_invOfUnit_of_eq_one hcc_φm3
  have hinv2 : qp * PowerSeries.invOfUnit qp 1 = 1 := mul_invOfUnit_of_eq_one hcc_qp
  calc qp * (φm3 * (φm9 * (X ^ 2 * (phi10 ℤ).expand 9 (by decide) - omegaDiff 0 (psi10 ℤ))))
      = -(X * φm * (φm3 * qp * (dissect 3 1 (psi10 ℤ)).expand 3 (by decide))) := by
          rw [hLHS_red]; ring
    _ = -(X * φm * (φm9 * F)) := by rw [hmain]
    _ = -(X * φm * (φm3 * PowerSeries.invOfUnit φm3 1) * (φm9 * F) *
          (qp * PowerSeries.invOfUnit qp 1)) := by
          rw [hinv1, hinv2]; ring
    _ = _ := by ring

/-- **Reduction of `LN_p009_mt10_02`** (over any commutative ring `R`) to a single `LSQ`
3-dissection identity for `φ₁₀`:
$$\phi(-q)\, J_1 \cdot \operatorname{lsDissect}_3(0, \phi_{10}) = \phi(-q^3)\, J_2\, j(q^2; q^5).$$ -/
theorem LN_p009_mt10_02_of_lsDissect3 (R : Type*) [CommRing R]
    (h : jTheta 1 1 2 (by omega) * toLSQ (eulerProdPow ℤ 1) * lsDissect3 0 (toLSQ (phi10 ℤ)) =
      jTheta 1 3 6 (by omega) * toLSQ (eulerProdPow ℤ 2) * jTheta 1 2 5 (by omega)) :
    LN_p009_mt10_02_statement R := by
  suffices hZ : LN_p009_mt10_02_statement ℤ by
    unfold LN_p009_mt10_02_statement at hZ ⊢
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hcc1 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)).constantCoeff = 1 := by
      rw [PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanPhi]
    have hcc2 : (qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6)).constantCoeff = 1 :=
      constantCoeff_qPochhammerInf_eq_one (by simp)
    simp only [map_add, map_mul, map_pow, map_neg, PowerSeries.map_X, map_int_expand, map_int_phi10,
      map_int_psi10, map_int_omegaDiff, map_int_negSubst, map_int_ramanujanPhi,
      map_invOfUnit_of_eq_one _ hcc1, map_invOfUnit_of_eq_one _ hcc2,
      map_int_fTheta, map_qPochhammerInf] at hm
    exact hm
  unfold LN_p009_mt10_02_statement
  set φm := negSubst ℤ (ramanujanPhi ℤ)
  set φm3 := φm.expand 3 (by decide)
  set φm9 := φm.expand 9 (by decide)
  have hcc_φm3 : φm3.constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanPhi]
  have hcc_φm9 : φm9.constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanPhi]
  have hcc_qp : (qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6)).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one (by simp)
  apply (isUnit_of_constantCoeff_eq_one hcc_φm9).mul_left_cancel
  apply (isUnit_of_constantCoeff_eq_one hcc_φm3).mul_left_cancel
  apply (isUnit_of_constantCoeff_eq_one hcc_qp).mul_left_cancel
  have hd3 := X_mul_dissect_three_one_phiNeg_mul_phi10 ℤ
  have hmul := (dissect_three_mul_two_term φm (phi10 ℤ) (dissect_three_two_phiNeg ℤ)).1
  rw [dissect_three_zero_phiNeg] at hmul
  rw [hmul] at hd3
  have hd3_exp := congrArg (fun f : ℤ⟦X⟧ ↦ f.expand 3 (by decide)) hd3
  simp only [map_add, map_mul, PowerSeries.expand_X, expand_expand_three] at hd3_exp
  have hφ_rec : φm = φm9 + X * (dissect 3 1 φm).expand 3 (by decide) := by
    have hr := dissect_three_reconstruct φm
    rw [dissect_three_zero_phiNeg, dissect_three_two_phiNeg, expand_expand_three,
      map_zero, mul_zero, add_zero] at hr
    exact hr
  have hLHS_red : φm9 * ((psi10 ℤ).expand 9 (by decide) + X ^ 2 * omegaDiff 1 (phi10 ℤ)) =
      X ^ 2 * φm * (dissect 3 0 (phi10 ℤ)).expand 3 (by decide) := by
    rw [omegaDiff_one_eq, hφ_rec]
    linear_combination -hd3_exp
  have hmain : φm3 * (qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6)) *
      (dissect 3 0 (phi10 ℤ)).expand 3 (by decide) =
      φm9 * fTheta (-(X : ℤ⟦X⟧) ^ 6) (-(X : ℤ⟦X⟧) ^ 9) := by
    apply toLSQ_injective
    have hqp3 : qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6) =
        (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide) := by
      rw [expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow,
        PowerSeries.expand_X, ← pow_mul]
    have hf3 : fTheta (-(X : ℤ⟦X⟧) ^ 6) (-(X : ℤ⟦X⟧) ^ 9) =
        (fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X ^ 3))).expand 3 (by decide) := by
      unfold fTheta
      have hab1 : (-(X : ℤ⟦X⟧) ^ 6) * (-(X : ℤ⟦X⟧) ^ 9) = X ^ 15 := by rw [neg_mul_neg, ← pow_add]
      have hab2 : (-(X : ℤ⟦X⟧) ^ 2) * (-(X ^ 3)) = X ^ 5 := by rw [neg_mul_neg, ← pow_add]
      rw [hab1, hab2, neg_neg, neg_neg, neg_neg, neg_neg, map_mul, map_mul,
        expand_qPochhammerInf (by decide) (by simp),
        expand_qPochhammerInf (by decide) (by simp),
        expand_qPochhammerInf (by decide) (by simp)]
      simp only [map_pow, PowerSeries.expand_X, ← pow_mul]
    rw [hqp3, hf3, show φm9 = φm3.expand 3 (by decide) from (expand_expand_three φm).symm,
      ← map_mul, ← map_mul, ← map_mul, ← lsExpand_toLSQ 3 (by decide), ← lsExpand_toLSQ 3 (by decide)]
    congr 1
    simp only [map_mul]
    apply mul_left_cancel₀ (toLSQ_eulerProdPow_ne_zero 2 (by decide))
    have hφ1 : toLSQ φm = jTheta 1 1 2 (by omega) := by
      have := (jTheta_phi_neg (k := 1) (by decide)).symm
      simpa only [PowerSeries.expand_one, AlgHom.id_apply, Nat.cast_one, mul_one] using this
    have hφ3 : toLSQ φm3 = jTheta 1 3 6 (by omega) := (jTheta_phi_neg (k := 3) (by decide)).symm
    have hf1 : toLSQ (fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X ^ 3))) = jTheta 1 2 5 (by omega) :=
      (jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)).symm
    rw [hφ1, hφ3, hf1, ← lsDissect3_toLSQ_lt 0 (by decide)]
    calc toLSQ (eulerProdPow ℤ 2) *
          (jTheta 1 1 2 (by omega) * toLSQ (qPochhammerInf X (X ^ 2)) * lsDissect3 0 (toLSQ (phi10 ℤ)))
        = jTheta 1 1 2 (by omega) * (toLSQ (qPochhammerInf X (X ^ 2)) * toLSQ (eulerProdPow ℤ 2)) *
            lsDissect3 0 (toLSQ (phi10 ℤ)) := by ring
      _ = jTheta 1 1 2 (by omega) * toLSQ (eulerProdPow ℤ 1) * lsDissect3 0 (toLSQ (phi10 ℤ)) := by
            rw [qPochhammerInf_X_X2_mul_euler]
      _ = jTheta 1 3 6 (by omega) * toLSQ (eulerProdPow ℤ 2) * jTheta 1 2 5 (by omega) := h
      _ = _ := by ring
  set qp := qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6)
  set F := fTheta (-(X : ℤ⟦X⟧) ^ 6) (-(X : ℤ⟦X⟧) ^ 9)
  have hinv1 := mul_invOfUnit_of_eq_one hcc_φm3
  have hinv2 : qp * PowerSeries.invOfUnit qp 1 = 1 := mul_invOfUnit_of_eq_one hcc_qp
  calc qp * (φm3 * (φm9 * ((psi10 ℤ).expand 9 (by decide) + X ^ 2 * omegaDiff 1 (phi10 ℤ))))
      = X ^ 2 * φm * (φm3 * qp * (dissect 3 0 (phi10 ℤ)).expand 3 (by decide)) := by
          rw [hLHS_red]; ring
    _ = X ^ 2 * φm * (φm9 * F) := by rw [hmain]
    _ = X ^ 2 * φm * (φm3 * PowerSeries.invOfUnit φm3 1) * (φm9 * F) *
          (qp * PowerSeries.invOfUnit qp 1) := by
          rw [hinv1, hinv2]; ring
    _ = _ := by ring

/-- **Reduction of `LN_p009_mt10_04`** (over any commutative ring `R`) to a single `LSQ`
3-dissection identity for `X₁₀`:
$$\psi(q)\, J_2 \cdot \operatorname{lsDissect}_3(2, X_{10}) = \psi(q^3)\, J_1\, j(q^2; q^{10}).$$ -/
theorem LN_p009_mt10_04_of_lsDissect3 (R : Type*) [CommRing R]
    (h : jTheta (-1) 0 1 (by omega) * toLSQ (eulerProdPow ℤ 2) * lsDissect3 2 (toLSQ (X10 ℤ)) =
      jTheta (-1) 0 3 (by omega) * toLSQ (eulerProdPow ℤ 1) * jTheta 1 2 10 (by omega)) :
    LN_p009_mt10_04_statement R := by
  suffices hZ : LN_p009_mt10_04_statement ℤ by
    unfold LN_p009_mt10_04_statement at hZ ⊢
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hcc1 : ((ramanujanPsi ℤ).expand 3 (by decide)).constantCoeff = 1 := by
      rw [PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPsi]
    have hcc2 : (qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3)).constantCoeff = 1 :=
      constantCoeff_qPochhammerInf_eq_one (by simp)
    simp only [map_add, map_mul, map_pow, map_neg, PowerSeries.map_X, map_int_expand, map_int_X10,
      map_int_chi10, map_int_omegaDiff, map_int_ramanujanPsi,
      map_invOfUnit_of_eq_one _ hcc1, map_invOfUnit_of_eq_one _ hcc2,
      map_int_fTheta, map_qPochhammerInf] at hm
    exact hm
  unfold LN_p009_mt10_04_statement
  set ψ := ramanujanPsi ℤ
  set ψ3 := ψ.expand 3 (by decide)
  set ψ9 := ψ.expand 9 (by decide)
  have hcc_ψ3 : ψ3.constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPsi]
  have hcc_ψ9 : ψ9.constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPsi]
  have hcc_qp : (qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3)).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one (by simp)
  apply (isUnit_of_constantCoeff_eq_one hcc_ψ9).mul_left_cancel
  apply (isUnit_of_constantCoeff_eq_one hcc_ψ3).mul_left_cancel
  apply (isUnit_of_constantCoeff_eq_one hcc_qp).mul_left_cancel
  have hd3 := X_mul_dissect_three_two_psi_mul_X10 ℤ
  have hmul := (dissect_three_mul_two_term ψ (X10 ℤ) (dissect_three_two_psi ℤ)).2
  rw [dissect_three_one_psi] at hmul
  rw [hmul] at hd3
  have hd3_exp := congrArg (fun f : ℤ⟦X⟧ ↦ f.expand 3 (by decide)) hd3
  simp only [map_add, map_mul, map_neg, PowerSeries.expand_X, expand_expand_three] at hd3_exp
  have hψ_rec : ψ = (dissect 3 0 ψ).expand 3 (by decide) + X * ψ9 := by
    have hr := dissect_three_reconstruct ψ
    rw [dissect_three_one_psi, dissect_three_two_psi, expand_expand_three,
      map_zero, mul_zero, add_zero] at hr
    exact hr
  have hLHS_red : ψ9 * ((chi10 ℤ).expand 9 (by decide) + X ^ 2 * omegaDiff 0 (X10 ℤ)) =
      -(X ^ 3 * ψ * (dissect 3 2 (X10 ℤ)).expand 3 (by decide)) := by
    rw [omegaDiff_zero_eq, hψ_rec]
    have hd3' : X ^ 3 * ((dissect 3 0 ψ).expand 3 (by decide) * (dissect 3 2 (X10 ℤ)).expand 3 (by decide) +
        ψ9 * (dissect 3 1 (X10 ℤ)).expand 3 (by decide)) = -(ψ9 * (chi10 ℤ).expand 9 (by decide)) := hd3_exp
    linear_combination hd3'
  have hmain : ψ3 * (qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3)) *
      (dissect 3 2 (X10 ℤ)).expand 3 (by decide) =
      ψ9 * fTheta (-(X : ℤ⟦X⟧) ^ 6) (-(X : ℤ⟦X⟧) ^ 24) := by
    apply toLSQ_injective
    have hqp3 : qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3) =
        (qPochhammerInf (-X : ℤ⟦X⟧) X).expand 3 (by decide) := by
      rw [expand_qPochhammerInf (by decide) (by simp), map_neg, PowerSeries.expand_X]
    have hf3 : fTheta (-(X : ℤ⟦X⟧) ^ 6) (-(X : ℤ⟦X⟧) ^ 24) =
        (fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X ^ 8))).expand 3 (by decide) := by
      unfold fTheta
      have hab1 : (-(X : ℤ⟦X⟧) ^ 6) * (-(X : ℤ⟦X⟧) ^ 24) = X ^ 30 := by rw [neg_mul_neg, ← pow_add]
      have hab2 : (-(X : ℤ⟦X⟧) ^ 2) * (-(X ^ 8)) = X ^ 10 := by rw [neg_mul_neg, ← pow_add]
      rw [hab1, hab2, neg_neg, neg_neg, neg_neg, neg_neg, map_mul, map_mul,
        expand_qPochhammerInf (by decide) (by simp),
        expand_qPochhammerInf (by decide) (by simp),
        expand_qPochhammerInf (by decide) (by simp)]
      simp only [map_pow, PowerSeries.expand_X, ← pow_mul]
    rw [hqp3, hf3, show ψ9 = ψ3.expand 3 (by decide) from (expand_expand_three ψ).symm,
      ← map_mul, ← map_mul, ← map_mul, ← lsExpand_toLSQ 3 (by decide), ← lsExpand_toLSQ 3 (by decide)]
    congr 1
    simp only [map_mul]
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero_lsq (toLSQ_eulerProdPow_ne_zero 1 (by decide)))
    have hψ1 : 2 * toLSQ ψ = jTheta (-1) 0 1 (by omega) := by
      have := (jTheta_psi (k := 1) (by decide)).symm
      simpa only [PowerSeries.expand_one, AlgHom.id_apply, Nat.cast_one] using this
    have hψ3 : 2 * toLSQ ψ3 = jTheta (-1) 0 3 (by omega) := (jTheta_psi (k := 3) (by decide)).symm
    have hf1 : toLSQ (fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X ^ 8))) = jTheta 1 2 10 (by omega) :=
      (jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)).symm
    rw [hf1, ← lsDissect3_toLSQ_lt 2 (by decide)]
    calc (2 * toLSQ (eulerProdPow ℤ 1)) *
          (toLSQ ψ * toLSQ (qPochhammerInf (-X) X) * lsDissect3 2 (toLSQ (X10 ℤ)))
        = (2 * toLSQ ψ) * (toLSQ (qPochhammerInf (-X) X) * toLSQ (eulerProdPow ℤ 1)) *
            lsDissect3 2 (toLSQ (X10 ℤ)) := by ring
      _ = jTheta (-1) 0 1 (by omega) * toLSQ (eulerProdPow ℤ 2) * lsDissect3 2 (toLSQ (X10 ℤ)) := by
            rw [hψ1, qPochhammerInf_negX_X_mul_euler]
      _ = jTheta (-1) 0 3 (by omega) * toLSQ (eulerProdPow ℤ 1) * jTheta 1 2 10 (by omega) := h
      _ = (2 * toLSQ ψ3) * toLSQ (eulerProdPow ℤ 1) * jTheta 1 2 10 (by omega) := by rw [← hψ3]
      _ = _ := by ring
  set qp := qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3)
  set F := fTheta (-(X : ℤ⟦X⟧) ^ 6) (-(X : ℤ⟦X⟧) ^ 24)
  have hinv1 := mul_invOfUnit_of_eq_one hcc_ψ3
  have hinv2 : qp * PowerSeries.invOfUnit qp 1 = 1 := mul_invOfUnit_of_eq_one hcc_qp
  calc qp * (ψ3 * (ψ9 * ((chi10 ℤ).expand 9 (by decide) + X ^ 2 * omegaDiff 0 (X10 ℤ))))
      = -(X ^ 3 * ψ * (ψ3 * qp * (dissect 3 2 (X10 ℤ)).expand 3 (by decide))) := by
          rw [hLHS_red]; ring
    _ = -(X ^ 3 * ψ * (ψ9 * F)) := by rw [hmain]
    _ = -(X ^ 3 * ψ * (ψ3 * PowerSeries.invOfUnit ψ3 1) * (ψ9 * F) *
          (qp * PowerSeries.invOfUnit qp 1)) := by
          rw [hinv1, hinv2]; ring
    _ = _ := by ring

/-- **Reduction of `LN_p009_mt10_03_corrected`** (over any commutative ring `R`) to a single `LSQ`
3-dissection identity for `χ₁₀`:
$$\psi(q)\, J_2 \cdot \operatorname{lsDissect}_3(1, \chi_{10}) = \psi(q^3)\, J_1\, j(q^4; q^{10}).$$ -/
theorem LN_p009_mt10_03_corrected_of_lsDissect3 (R : Type*) [CommRing R]
    (h : jTheta (-1) 0 1 (by omega) * toLSQ (eulerProdPow ℤ 2) * lsDissect3 1 (toLSQ (chi10 ℤ)) =
      jTheta (-1) 0 3 (by omega) * toLSQ (eulerProdPow ℤ 1) * jTheta 1 4 10 (by omega)) :
    LN_p009_mt10_03_corrected_statement R := by
  suffices hZ : LN_p009_mt10_03_corrected_statement ℤ by
    unfold LN_p009_mt10_03_corrected_statement mt10Id3CorrectedLHS mt10Id3RHS at hZ ⊢
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hcc1 : ((ramanujanPsi ℤ).expand 3 (by decide)).constantCoeff = 1 := by
      rw [PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPsi]
    have hcc2 : (qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3)).constantCoeff = 1 :=
      constantCoeff_qPochhammerInf_eq_one (by simp)
    simp only [map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_int_expand, map_int_X10,
      map_int_chi10, map_int_omegaDiff, map_int_ramanujanPsi,
      map_invOfUnit_of_eq_one _ hcc1, map_invOfUnit_of_eq_one _ hcc2,
      map_int_fTheta, map_qPochhammerInf] at hm
    exact hm
  unfold LN_p009_mt10_03_corrected_statement mt10Id3CorrectedLHS mt10Id3RHS
  set ψ := ramanujanPsi ℤ
  set ψ3 := ψ.expand 3 (by decide)
  set ψ9 := ψ.expand 9 (by decide)
  have hcc_ψ3 : ψ3.constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPsi]
  have hcc_ψ9 : ψ9.constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPsi]
  have hcc_qp : (qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3)).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one (by simp)
  apply (isUnit_of_constantCoeff_eq_one hcc_ψ9).mul_left_cancel
  apply (isUnit_of_constantCoeff_eq_one hcc_ψ3).mul_left_cancel
  apply (isUnit_of_constantCoeff_eq_one hcc_qp).mul_left_cancel
  have hd3 := dissect_three_one_psi_mul_chi10 ℤ
  have hmul := (dissect_three_mul_two_term ψ (chi10 ℤ) (dissect_three_two_psi ℤ)).1
  rw [dissect_three_one_psi] at hmul
  rw [hmul] at hd3
  have hd3_exp := congrArg (fun f : ℤ⟦X⟧ ↦ f.expand 3 (by decide)) hd3
  simp only [map_add, map_mul, expand_expand_three] at hd3_exp
  have hψ_rec : ψ = (dissect 3 0 ψ).expand 3 (by decide) + X * ψ9 := by
    have hr := dissect_three_reconstruct ψ
    rw [dissect_three_one_psi, dissect_three_two_psi, expand_expand_three,
      map_zero, mul_zero, add_zero] at hr
    exact hr
  have hLHS_red : ψ9 * ((X10 ℤ).expand 9 (by decide) - omegaDiff 1 (chi10 ℤ)) =
      ψ * (dissect 3 1 (chi10 ℤ)).expand 3 (by decide) := by
    rw [omegaDiff_one_eq, hψ_rec]
    have hd3' : (dissect 3 0 ψ).expand 3 (by decide) * (dissect 3 1 (chi10 ℤ)).expand 3 (by decide) +
        ψ9 * (dissect 3 0 (chi10 ℤ)).expand 3 (by decide) = ψ9 * (X10 ℤ).expand 9 (by decide) := hd3_exp
    linear_combination -hd3'
  have hmain : ψ3 * (qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3)) *
      (dissect 3 1 (chi10 ℤ)).expand 3 (by decide) =
      ψ9 * fTheta (-(X : ℤ⟦X⟧) ^ 12) (-(X : ℤ⟦X⟧) ^ 18) := by
    apply toLSQ_injective
    have hqp3 : qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3) =
        (qPochhammerInf (-X : ℤ⟦X⟧) X).expand 3 (by decide) := by
      rw [expand_qPochhammerInf (by decide) (by simp), map_neg, PowerSeries.expand_X]
    have hf3 : fTheta (-(X : ℤ⟦X⟧) ^ 12) (-(X : ℤ⟦X⟧) ^ 18) =
        (fTheta (-(X : ℤ⟦X⟧) ^ 4) (-(X ^ 6))).expand 3 (by decide) := by
      unfold fTheta
      have hab1 : (-(X : ℤ⟦X⟧) ^ 12) * (-(X : ℤ⟦X⟧) ^ 18) = X ^ 30 := by rw [neg_mul_neg, ← pow_add]
      have hab2 : (-(X : ℤ⟦X⟧) ^ 4) * (-(X ^ 6)) = X ^ 10 := by rw [neg_mul_neg, ← pow_add]
      rw [hab1, hab2, neg_neg, neg_neg, neg_neg, neg_neg, map_mul, map_mul,
        expand_qPochhammerInf (by decide) (by simp),
        expand_qPochhammerInf (by decide) (by simp),
        expand_qPochhammerInf (by decide) (by simp)]
      simp only [map_pow, PowerSeries.expand_X, ← pow_mul]
    rw [hqp3, hf3, show ψ9 = ψ3.expand 3 (by decide) from (expand_expand_three ψ).symm,
      ← map_mul, ← map_mul, ← map_mul, ← lsExpand_toLSQ 3 (by decide), ← lsExpand_toLSQ 3 (by decide)]
    congr 1
    simp only [map_mul]
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero_lsq (toLSQ_eulerProdPow_ne_zero 1 (by decide)))
    have hψ1 : 2 * toLSQ ψ = jTheta (-1) 0 1 (by omega) := by
      have := (jTheta_psi (k := 1) (by decide)).symm
      simpa only [PowerSeries.expand_one, AlgHom.id_apply, Nat.cast_one] using this
    have hψ3 : 2 * toLSQ ψ3 = jTheta (-1) 0 3 (by omega) := (jTheta_psi (k := 3) (by decide)).symm
    have hf1 : toLSQ (fTheta (-(X : ℤ⟦X⟧) ^ 4) (-(X ^ 6))) = jTheta 1 4 10 (by omega) :=
      (jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)).symm
    rw [hf1, ← lsDissect3_toLSQ_lt 1 (by decide)]
    calc (2 * toLSQ (eulerProdPow ℤ 1)) *
          (toLSQ ψ * toLSQ (qPochhammerInf (-X) X) * lsDissect3 1 (toLSQ (chi10 ℤ)))
        = (2 * toLSQ ψ) * (toLSQ (qPochhammerInf (-X) X) * toLSQ (eulerProdPow ℤ 1)) *
            lsDissect3 1 (toLSQ (chi10 ℤ)) := by ring
      _ = jTheta (-1) 0 1 (by omega) * toLSQ (eulerProdPow ℤ 2) * lsDissect3 1 (toLSQ (chi10 ℤ)) := by
            rw [hψ1, qPochhammerInf_negX_X_mul_euler]
      _ = jTheta (-1) 0 3 (by omega) * toLSQ (eulerProdPow ℤ 1) * jTheta 1 4 10 (by omega) := h
      _ = (2 * toLSQ ψ3) * toLSQ (eulerProdPow ℤ 1) * jTheta 1 4 10 (by omega) := by rw [← hψ3]
      _ = _ := by ring
  set qp := qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3)
  set F := fTheta (-(X : ℤ⟦X⟧) ^ 12) (-(X : ℤ⟦X⟧) ^ 18)
  have hinv1 := mul_invOfUnit_of_eq_one hcc_ψ3
  have hinv2 : qp * PowerSeries.invOfUnit qp 1 = 1 := mul_invOfUnit_of_eq_one hcc_qp
  calc qp * (ψ3 * (ψ9 * ((X10 ℤ).expand 9 (by decide) - omegaDiff 1 (chi10 ℤ))))
      = ψ * (ψ3 * qp * (dissect 3 1 (chi10 ℤ)).expand 3 (by decide)) := by
          rw [hLHS_red]; ring
    _ = ψ * (ψ9 * F) := by rw [hmain]
    _ = ψ * (ψ3 * PowerSeries.invOfUnit ψ3 1) * (ψ9 * F) *
          (qp * PowerSeries.invOfUnit qp 1) := by
          rw [hinv1, hinv2]; ring
    _ = _ := by ring

end LostNotebook.MockTheta.TenthOrder
