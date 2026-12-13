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
    lsDissect3 r (f + g) = lsDissect3 r f + lsDissect3 r g := by ext k; simp

lemma lsDissect3_sub (r : ℤ) (f g : LSQ) :
    lsDissect3 r (f - g) = lsDissect3 r f - lsDissect3 r g := by ext k; simp

lemma lsDissect3_neg (r : ℤ) (f : LSQ) :
    lsDissect3 r (-f) = -lsDissect3 r f := by ext k; simp

lemma lsDissect3_zero (r : ℤ) : lsDissect3 r 0 = 0 := by ext k; simp

lemma lsDissect3_qPow_mul (r s : ℤ) (f : LSQ) :
    lsDissect3 r (qPow s * f) = lsDissect3 (r - s) f := by
  ext k; simp only [coeff_lsDissect3, coeff_qPow_mul]; congr 1; ring

lemma lsDissect3_shift (r m : ℤ) (f : LSQ) :
    lsDissect3 (r + 3 * m) f = qPow (-m) * lsDissect3 r f := by
  ext k; simp only [coeff_lsDissect3, coeff_qPow_mul]; congr 1; ring

lemma lsDissect3_smul_rat (r : ℤ) (c : ℚ) (f : LSQ) :
    lsDissect3 r (HahnSeries.C c * f) = HahnSeries.C c * lsDissect3 r f := by
  ext k; simp only [coeff_lsDissect3, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

lemma lsDissect3_ofNat_mul (r : ℤ) (c : ℕ) (f : LSQ) :
    lsDissect3 r ((c : LSQ) * f) = (c : LSQ) * lsDissect3 r f := by
  simpa using lsDissect3_smul_rat r (c : ℚ) f

lemma lsDissect3_expand3_mul (r : ℤ) (g f : LSQ) :
    lsDissect3 r (lsExpand 3 (by decide) g * f) = g * lsDissect3 r f := by
  obtain ⟨Bg, hBg⟩ := exists_bddBelow_ls g
  obtain ⟨Bf, hBf⟩ := exists_bddBelow_ls f
  have hBge : ∀ d < 3 * Bg, (lsExpand 3 (by decide) g).coeff d = 0 := fun d hd ↦ by
    rw [coeff_lsExpand 3 (by decide)]
    split_ifs with h3
    · exact hBg _ (by omega)
    · rfl
  have hBfd : ∀ d < (Bf - r) / 3 - 1, (lsDissect3 r f).coeff d = 0 := fun d hd ↦ hBf _ (by omega)
  ext k
  rw [coeff_lsDissect3, coeff_mul_eq_sum_Icc _ _ hBge hBf, coeff_mul_eq_sum_Icc _ _ hBg hBfd]
  have hfilt : ∑ j ∈ Finset.Icc (3 * Bg) (3 * k + r - Bf),
      (lsExpand 3 (by decide) g).coeff j * f.coeff (3 * k + r - j) =
      ∑ j ∈ (Finset.Icc (3 * Bg) (3 * k + r - Bf)).filter (fun j : ℤ ↦ (3 : ℤ) ∣ j),
        (lsExpand 3 (by decide) g).coeff j * f.coeff (3 * k + r - j) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    rw [coeff_lsExpand 3 (by decide)]
    simp only [Nat.cast_ofNat, ite_eq_right (fun hd ↦ hnot (Finset.mem_filter.mpr ⟨hj, hd⟩)), zero_mul]
  set M := max (k - ((Bf - r) / 3 - 1)) ((3 * k + r - Bf) / 3)
  have hpadR : ∑ u ∈ Finset.Icc Bg (k - ((Bf - r) / 3 - 1)), g.coeff u * (lsDissect3 r f).coeff (k - u) =
      ∑ u ∈ Finset.Icc Bg M, g.coeff u * (lsDissect3 r f).coeff (k - u) :=
    Finset.sum_subset (fun u hu ↦ by simp only [Finset.mem_Icc] at hu ⊢; omega) fun u hu hnot ↦ by
      simp only [Finset.mem_Icc] at hu hnot; rw [hBfd (k - u) (by omega), mul_zero]
  have hpadL : ∑ j ∈ (Finset.Icc (3 * Bg) (3 * k + r - Bf)).filter (fun j : ℤ ↦ (3 : ℤ) ∣ j),
      (lsExpand 3 (by decide) g).coeff j * f.coeff (3 * k + r - j) =
      ∑ j ∈ (Finset.Icc (3 * Bg) (3 * M)).filter (fun j : ℤ ↦ (3 : ℤ) ∣ j),
        (lsExpand 3 (by decide) g).coeff j * f.coeff (3 * k + r - j) :=
    Finset.sum_subset (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega)
      fun j hj hnot ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hj hnot; rw [hBf (3 * k + r - j) (by omega), mul_zero]
  rw [hfilt, hpadL, hpadR]
  refine Finset.sum_nbij' (fun j ↦ j / 3) (fun u ↦ 3 * u)
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega)
    (fun u hu ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢; exact ⟨⟨by omega, by omega⟩, dvd_mul_right 3 u⟩)
    (fun j hj ↦ by simp only [Finset.mem_filter] at hj; omega) (fun u _ ↦ by omega) fun j hj ↦ ?_
  obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hj).2
  rw [coeff_lsExpand 3 (by decide)]
  simp only [Nat.cast_ofNat, ite_eq_left (dvd_mul_right (3 : ℤ) u)]
  rw [show (3 * u) / 3 = u by omega, coeff_lsDissect3, show 3 * (k - u) + r = 3 * k + r - 3 * u by ring]

lemma lsDissect3_expand3_eq_zero {r : ℤ} (hr : ¬ ((3 : ℤ) ∣ r)) (g : LSQ) :
    lsDissect3 r (lsExpand 3 (by decide) g) = 0 := by
  ext k; rw [coeff_lsDissect3, coeff_lsExpand 3 (by decide), HahnSeries.coeff_zero]
  simp only [Nat.cast_ofNat]
  exact ite_eq_right fun ⟨m, hm⟩ ↦ hr ⟨m - k, by linarith⟩

lemma lsDissect3_toLSQ_lt (r : ℕ) (hr : r < 3) (f : ℤ⟦X⟧) :
    lsDissect3 (r : ℤ) (toLSQ f) = toLSQ (dissect 3 r f) := by
  ext k; cases k with
  | ofNat n =>
    change (toLSQ f).coeff (3 * (n : ℤ) + (r : ℤ)) = (toLSQ (dissect 3 r f)).coeff (n : ℤ)
    rw [show (3 : ℤ) * (n : ℤ) + (r : ℤ) = ((3 * n + r : ℕ) : ℤ) by push_cast; ring,
      coeff_toLSQ_ofNat, coeff_toLSQ_ofNat, coeff_dissect]
  | negSucc n =>
    rw [coeff_lsDissect3, coeff_toLSQ_neg _ (Int.negSucc_lt_zero n)]
    exact coeff_toLSQ_neg f (by rw [Int.negSucc_eq]; omega)

lemma lsDissect3_reconstruct (f : LSQ) :
    f = lsExpand 3 (by decide) (lsDissect3 0 f) +
        qPow 1 * lsExpand 3 (by decide) (lsDissect3 1 f) +
        qPow 2 * lsExpand 3 (by decide) (lsDissect3 2 f) := by
  ext n
  simp only [HahnSeries.coeff_add, coeff_qPow_mul, coeff_lsExpand 3 (by decide), Nat.cast_ofNat]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · rw [ite_eq_left (Int.dvd_of_emod_eq_zero h0), ite_eq_right (by omega), ite_eq_right (by omega),
      add_zero, add_zero, coeff_lsDissect3]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      zero_add, add_zero, coeff_lsDissect3]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      zero_add, zero_add, coeff_lsDissect3]; congr 1; omega

/-! ### Section 2: Reduction of `LN_p009_mt10_01`, `_02`, `_04`, `_03_corrected` via `Dissections3` -/

private lemma coeff_X_pow_expand3_dissect {R : Type*} [CommRing R] (r : ℕ) (hr : r < 3)
    (f : R⟦X⟧) (n : ℕ) :
    (X ^ r * (dissect 3 r f).expand 3 (by decide)).coeff n = if n % 3 = r then f.coeff n else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hge hmod
  · obtain ⟨k, hk⟩ : ∃ k, n - r = 3 * k := ⟨(n - r) / 3, by omega⟩
    rw [hk, PowerSeries.coeff_expand_mul, coeff_dissect, show 3 * k + r = n by omega]
  · exact PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)
  · omega
  · rfl

private lemma omegaDiff_zero_eq {R : Type*} [CommRing R] (f : R⟦X⟧) :
    omegaDiff 0 f = X * (dissect 3 1 f).expand 3 (by decide) - X ^ 2 * (dissect 3 2 f).expand 3 (by decide) := by
  ext n; rw [coeff_omegaDiff, add_zero, map_sub]
  have h1 := coeff_X_pow_expand3_dissect 1 (by decide) f n
  rw [pow_one] at h1
  rw [h1, coeff_X_pow_expand3_dissect 2 (by decide), cubicSign]
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [h]

private lemma omegaDiff_one_eq {R : Type*} [CommRing R] (f : R⟦X⟧) :
    omegaDiff 1 f = (dissect 3 0 f).expand 3 (by decide) - X * (dissect 3 1 f).expand 3 (by decide) := by
  ext n; rw [coeff_omegaDiff, map_sub]
  have h0 := coeff_X_pow_expand3_dissect 0 (by decide) f n
  have h1 := coeff_X_pow_expand3_dissect 1 (by decide) f n
  simp only [pow_zero, one_mul, pow_one] at h0 h1
  rw [h0, h1, cubicSign]
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h
  · simp [h, show (n + 1) % 3 = 1 by omega]
  · simp [h, show (n + 1) % 3 = 2 by omega]
  · simp [h, show (n + 1) % 3 = 0 by omega]

private lemma dissect_three_reconstruct {R : Type*} [CommRing R] (f : R⟦X⟧) :
    f = (dissect 3 0 f).expand 3 (by decide) +
        X * (dissect 3 1 f).expand 3 (by decide) +
        X ^ 2 * (dissect 3 2 f).expand 3 (by decide) := by
  ext n
  have h0 := coeff_X_pow_expand3_dissect 0 (by decide) f n
  have h1 := coeff_X_pow_expand3_dissect 1 (by decide) f n
  have h2 := coeff_X_pow_expand3_dissect 2 (by decide) f n
  simp only [pow_zero, one_mul, pow_one] at h0 h1
  rw [map_add, map_add, h0, h1, h2]
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [h]

private lemma dissect_three_zero_phiNeg (R : Type*) [CommRing R] :
    dissect 3 0 (negSubst R (ramanujanPhi R)) = (negSubst R (ramanujanPhi R)).expand 3 (by decide) := by
  ext n; rw [coeff_dissect, coeff_negSubst, coeff_ramanujanPhi]
  by_cases h3 : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h3
    rw [PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_ramanujanPhi]
    by_cases hk : IsSquare k
    · obtain ⟨m, rfl⟩ := hk
      by_cases hm : m = 0
      · subst hm; simp
      · have hs : (-1 : R) ^ (3 * (3 * (m * m)) + 0) = (-1 : R) ^ (m * m) := by
          rw [show 3 * (3 * (m * m)) + 0 = m * m + 2 * (4 * (m * m)) by ring, pow_add,
            pow_mul (-1 : R) 2, show (-1 : R) ^ 2 = 1 by ring, one_pow, mul_one]
        rw [ite_eq_right (by positivity : 3 * (3 * (m * m)) + 0 ≠ 0), ite_eq_left ⟨3 * m, by ring⟩,
          ite_eq_right (by positivity : m * m ≠ 0), ite_eq_left ⟨m, rfl⟩, hs]
    · have hnsq : ¬ IsSquare (3 * (3 * k) + 0) := fun ⟨t, ht⟩ ↦ by
        obtain ⟨m, rfl⟩ := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) ⟨3 * k, by rw [sq]; linarith⟩
        exact hk ⟨m, by nlinarith⟩
      have hk0 : k ≠ 0 := fun h ↦ hk (h ▸ ⟨0, rfl⟩)
      rw [ite_eq_right (by omega : 3 * (3 * k) + 0 ≠ 0), ite_eq_right hnsq,
        ite_eq_right hk0, ite_eq_right hk, mul_zero, mul_zero]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
    have hnsq : ¬ IsSquare (3 * n + 0) := fun ⟨t, ht⟩ ↦ by
      obtain ⟨m, rfl⟩ := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) (by rw [sq, ← ht]; exact ⟨n, by omega⟩)
      exact h3 ⟨m * m, by nlinarith⟩
    rw [ite_eq_right (fun h0 ↦ h3 ⟨0, by omega⟩), ite_eq_right hnsq, mul_zero]

private lemma dissect_three_two_phiNeg (R : Type*) [CommRing R] :
    dissect 3 2 (negSubst R (ramanujanPhi R)) = 0 := by
  ext n; rw [coeff_dissect, coeff_negSubst, coeff_ramanujanPhi, map_zero]
  have hnsq : ¬ IsSquare (3 * n + 2) := fun ⟨t, ht⟩ ↦ by
    have hsq := Nat.mul_mod t t 3; rw [← ht] at hsq
    have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases this with h | h | h <;> (rw [h] at hsq; omega)
  rw [ite_eq_right (by omega : 3 * n + 2 ≠ 0), ite_eq_right hnsq, mul_zero]

private lemma dissect_three_one_psi (R : Type*) [CommRing R] :
    dissect 3 1 (ramanujanPsi R) = (ramanujanPsi R).expand 3 (by decide) := by
  have hmod3 : ∀ m s : ℕ, m * (m + 1) = 6 * s + 2 → m % 3 = 1 := fun m s hmul ↦ by
    have hpr := Nat.mul_mod m (m + 1) 3; rw [hmul] at hpr
    have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases this with h | h | h
    · rw [h, show (m + 1) % 3 = 1 by omega] at hpr; omega
    · exact h
    · rw [h, show (m + 1) % 3 = 0 by omega] at hpr; omega
  ext n; rw [coeff_dissect, coeff_ramanujanPsi]
  by_cases h3 : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h3
    rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
    have hiff : (∃ m : ℕ, triNat m = 3 * (3 * k) + 1) ↔ (∃ j : ℕ, triNat j = k) := by
      simp only [triNat]
      refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨3 * j + 1, ?_⟩⟩
      · have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
        have hmul : m * (m + 1) = 6 * (3 * k) + 2 := by omega
        have hm1 := hmod3 m (3 * k) hmul
        refine ⟨m / 3, ?_⟩
        have h2' := Nat.div_mul_cancel (Nat.even_mul_succ_self (m / 3)).two_dvd
        rw [show m = 3 * (m / 3) + 1 by omega] at hmul
        have : (m / 3) * (m / 3 + 1) = 2 * k := by nlinarith
        omega
      · have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd
        have h2' := Nat.div_mul_cancel (Nat.even_mul_succ_self (3 * j + 1)).two_dvd
        have : (3 * j + 1) * (3 * j + 1 + 1) = 9 * (j * (j + 1)) + 2 := by ring
        omega
    by_cases h : ∃ j : ℕ, triNat j = k
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hc ↦ h (hiff.mp hc)), ite_eq_right h]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
    refine ite_eq_right fun ⟨m, hm⟩ ↦ ?_
    simp only [triNat] at hm
    have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
    have hmul : m * (m + 1) = 6 * n + 2 := by omega
    have hm1 := hmod3 m n hmul
    obtain ⟨j, rfl⟩ : ∃ j, m = 3 * j + 1 := ⟨m / 3, by omega⟩
    have h2' := Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd
    have : 9 * (j * (j + 1)) + 2 = 6 * n + 2 := by nlinarith
    exact h3 ⟨j * (j + 1) / 2, by omega⟩

private lemma dissect_three_two_psi (R : Type*) [CommRing R] :
    dissect 3 2 (ramanujanPsi R) = 0 := by
  ext n; rw [coeff_dissect, coeff_ramanujanPsi, map_zero]
  refine ite_eq_right fun ⟨m, hm⟩ ↦ ?_
  simp only [triNat] at hm
  have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
  have hmul : m * (m + 1) = 6 * n + 4 := by omega
  have hpr := Nat.mul_mod m (m + 1) 3; rw [hmul] at hpr
  have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases this with h | h | h
  · rw [h, show (m + 1) % 3 = 1 by omega] at hpr; omega
  · rw [h, show (m + 1) % 3 = 2 by omega] at hpr; omega
  · rw [h, show (m + 1) % 3 = 0 by omega] at hpr; omega

private lemma dissect_three_mul_two_term {R : Type*} [CommRing R] (f g : R⟦X⟧)
    (hf2 : dissect 3 2 f = 0) :
    dissect 3 1 (f * g) = dissect 3 0 f * dissect 3 1 g + dissect 3 1 f * dissect 3 0 g ∧
    dissect 3 2 (f * g) = dissect 3 0 f * dissect 3 2 g + dissect 3 1 f * dissect 3 1 g := by
  have hfeq : f = (dissect 3 0 f).expand 3 (by decide) + X * (dissect 3 1 f).expand 3 (by decide) := by
    simpa [hf2] using dissect_three_reconstruct f
  have hmul : f * g =
      (dissect 3 0 f * dissect 3 0 g + X * (dissect 3 1 f * dissect 3 2 g)).expand 3 (by decide) +
      X * (dissect 3 0 f * dissect 3 1 g + dissect 3 1 f * dissect 3 0 g).expand 3 (by decide) +
      X ^ 2 * (dissect 3 0 f * dissect 3 2 g + dissect 3 1 f * dissect 3 1 g).expand 3 (by decide) := by
    conv_lhs => rw [hfeq, dissect_three_reconstruct g]
    simp only [map_add, map_mul, PowerSeries.expand_X]; ring
  rw [hmul]
  constructor <;> ext n
  · rw [coeff_dissect, map_add, map_add, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> [rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]; skip] <;> ring
  · rw [coeff_dissect, map_add, map_add, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), show 3 * n + 2 - 2 = 3 * n by omega,
      PowerSeries.coeff_expand_mul]; ring

private lemma expand_expand_three {R : Type*} [CommRing R] (f : R⟦X⟧) :
    (f.expand 3 (by decide)).expand 3 (by decide) = f.expand 9 (by decide) :=
  expand_expand_eq R (m := 3) (n := 3) (by decide) (by decide) f

private lemma map_int_phi10 (R : Type*) [CommRing R] : PowerSeries.map (Int.castRingHom R) (phi10 ℤ) = phi10 R := by
  unfold phi10; rw [map_psSum]
  refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) (n + 1)
  simp only [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc, map_qPochhammer]

private lemma map_int_psi10 (R : Type*) [CommRing R] : PowerSeries.map (Int.castRingHom R) (psi10 ℤ) = psi10 R := by
  unfold psi10; rw [map_psSum]
  refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) (n + 1)
  simp only [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc, map_qPochhammer]

private lemma map_int_X10 (R : Type*) [CommRing R] : PowerSeries.map (Int.castRingHom R) (X10 ℤ) = X10 R := by
  unfold X10; rw [map_psSum]
  refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) (2 * n)
  simp only [map_mul, map_pow, map_neg, map_one, PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc, map_qPochhammer]

private lemma map_int_chi10 (R : Type*) [CommRing R] : PowerSeries.map (Int.castRingHom R) (chi10 ℤ) = chi10 R := by
  unfold chi10; rw [map_psSum]
  refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (-X : ℤ⟦X⟧) X (2 * n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) (2 * n + 1)
  simp only [map_mul, map_pow, map_neg, map_one, PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc, map_qPochhammer]

private lemma map_int_fTheta (R : Type*) [CommRing R] (a b : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom R) (fTheta a b) =
      fTheta (PowerSeries.map (Int.castRingHom R) a) (PowerSeries.map (Int.castRingHom R) b) := by
  unfold fTheta; simp only [map_mul, map_neg, map_qPochhammerInf]

private lemma map_int_omegaDiff (R : Type*) [CommRing R] (s : ℕ) (f : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom R) (omegaDiff s f) = omegaDiff s (PowerSeries.map (Int.castRingHom R) f) := by
  ext n; simp [PowerSeries.coeff_map, coeff_omegaDiff]

private lemma qPochhammerInf_X_X2_mul_euler :
    toLSQ (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2)) * toLSQ (eulerProdPow ℤ 2) = toLSQ (eulerProdPow ℤ 1) := by
  rw [← map_mul]; congr 1
  simpa [eulerProdPow, sq] using (qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧)) (q := X) (by simp)).symm

private lemma qPochhammerInf_negX_X_mul_euler :
    toLSQ (qPochhammerInf (-X : ℤ⟦X⟧) X) * toLSQ (eulerProdPow ℤ 1) = toLSQ (eulerProdPow ℤ 2) := by
  rw [← map_mul]; congr 1
  simpa [eulerProdPow, mul_comm, sq] using qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧)) (q := X) (by simp)

private lemma two_ne_zero_lsq : (2 : LSQ) ≠ 0 := zC_ne_zero (by decide : (2 : ℤ) ≠ 0)

private lemma expand3_fTheta_neg_pow (a b : ℕ) (ha : 0 < a) (_hb : 0 < b) :
    fTheta (-(X : ℤ⟦X⟧) ^ (3 * a)) (-(X : ℤ⟦X⟧) ^ (3 * b)) =
      (fTheta (-(X : ℤ⟦X⟧) ^ a) (-(X : ℤ⟦X⟧) ^ b)).expand 3 (by decide) := by
  have hcc : ((-(X : ℤ⟦X⟧) ^ a) * (-(X : ℤ⟦X⟧) ^ b)).constantCoeff = 0 := by
    simp [zero_pow (by omega : a ≠ 0)]
  unfold fTheta
  rw [map_mul, map_mul, expand_qPochhammerInf (k := 3) (by decide) hcc,
    expand_qPochhammerInf (k := 3) (by decide) hcc, expand_qPochhammerInf (k := 3) (by decide) hcc]
  simp only [map_mul, map_neg, map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm 3]

private lemma phiNeg_dissect3_main (r a b : ℕ) (hr : r < 3) (ha : 0 < a) (hb : 0 < b) (f : ℤ⟦X⟧)
    (h : jTheta 1 1 2 (by omega) * toLSQ (eulerProdPow ℤ 1) * lsDissect3 (r : ℤ) (toLSQ f) =
      jTheta 1 3 6 (by omega) * toLSQ (eulerProdPow ℤ 2) * jTheta 1 (a : ℤ) ((a + b : ℕ) : ℤ) (by omega)) :
    (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6) *
        (dissect 3 r f).expand 3 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide) *
        fTheta (-(X : ℤ⟦X⟧) ^ (3 * a)) (-(X : ℤ⟦X⟧) ^ (3 * b)) := by
  apply toLSQ_injective
  have hqp3 : qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6) = (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide) := by
    rw [expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow, PowerSeries.expand_X, ← pow_mul]
  rw [hqp3, expand3_fTheta_neg_pow a b ha hb,
    show (negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide) =
      ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)).expand 3 (by decide) from (expand_expand_three _).symm,
    ← map_mul, ← map_mul, ← map_mul, ← lsExpand_toLSQ 3 (by decide), ← lsExpand_toLSQ 3 (by decide)]
  congr 1; simp only [map_mul]
  apply mul_left_cancel₀ (toLSQ_eulerProdPow_ne_zero 2 (by decide))
  have hφ1 : toLSQ (negSubst ℤ (ramanujanPhi ℤ)) = jTheta 1 1 2 (by omega) := by
    simpa only [PowerSeries.expand_one, AlgHom.id_apply, Nat.cast_one, mul_one] using
      (jTheta_phi_neg (k := 1) (by decide)).symm
  have hφ3 : toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)) = jTheta 1 3 6 (by omega) :=
    (jTheta_phi_neg (k := 3) (by decide)).symm
  have hf1 : toLSQ (fTheta (-(X : ℤ⟦X⟧) ^ a) (-(X : ℤ⟦X⟧) ^ b)) = jTheta 1 (a : ℤ) ((a + b : ℕ) : ℤ) (by omega) := by
    have h1 := (jTheta_one_eq_toLSQ_fTheta (a := a) (Q := a + b) ha (by omega)).symm
    rw [Nat.add_sub_cancel_left] at h1; exact h1
  rw [hφ1, hφ3, hf1, ← lsDissect3_toLSQ_lt r hr]
  linear_combination jTheta 1 1 2 (by omega) * lsDissect3 (r : ℤ) (toLSQ f) * qPochhammerInf_X_X2_mul_euler + h

private lemma psi_dissect3_main (r a b : ℕ) (hr : r < 3) (ha : 0 < a) (hb : 0 < b) (f : ℤ⟦X⟧)
    (h : jTheta (-1) 0 1 (by omega) * toLSQ (eulerProdPow ℤ 2) * lsDissect3 (r : ℤ) (toLSQ f) =
      jTheta (-1) 0 3 (by omega) * toLSQ (eulerProdPow ℤ 1) * jTheta 1 (a : ℤ) ((a + b : ℕ) : ℤ) (by omega)) :
    (ramanujanPsi ℤ).expand 3 (by decide) * qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3) *
        (dissect 3 r f).expand 3 (by decide) =
      (ramanujanPsi ℤ).expand 9 (by decide) * fTheta (-(X : ℤ⟦X⟧) ^ (3 * a)) (-(X : ℤ⟦X⟧) ^ (3 * b)) := by
  apply toLSQ_injective
  have hqp3 : qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3) = (qPochhammerInf (-X : ℤ⟦X⟧) X).expand 3 (by decide) := by
    rw [expand_qPochhammerInf (by decide) (by simp), map_neg, PowerSeries.expand_X]
  rw [hqp3, expand3_fTheta_neg_pow a b ha hb,
    show (ramanujanPsi ℤ).expand 9 (by decide) =
      ((ramanujanPsi ℤ).expand 3 (by decide)).expand 3 (by decide) from (expand_expand_three _).symm,
    ← map_mul, ← map_mul, ← map_mul, ← lsExpand_toLSQ 3 (by decide), ← lsExpand_toLSQ 3 (by decide)]
  congr 1; simp only [map_mul]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero_lsq (toLSQ_eulerProdPow_ne_zero 1 (by decide)))
  have hψ1 : 2 * toLSQ (ramanujanPsi ℤ) = jTheta (-1) 0 1 (by omega) := by
    simpa only [PowerSeries.expand_one, AlgHom.id_apply, Nat.cast_one] using (jTheta_psi (k := 1) (by decide)).symm
  have hψ3 : 2 * toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) = jTheta (-1) 0 3 (by omega) :=
    (jTheta_psi (k := 3) (by decide)).symm
  have hf1 : toLSQ (fTheta (-(X : ℤ⟦X⟧) ^ a) (-(X : ℤ⟦X⟧) ^ b)) = jTheta 1 (a : ℤ) ((a + b : ℕ) : ℤ) (by omega) := by
    have h1 := (jTheta_one_eq_toLSQ_fTheta (a := a) (Q := a + b) ha (by omega)).symm
    rw [Nat.add_sub_cancel_left] at h1; exact h1
  rw [hf1, ← lsDissect3_toLSQ_lt r hr]
  linear_combination toLSQ (qPochhammerInf (-X) X) * toLSQ (eulerProdPow ℤ 1) * lsDissect3 (r : ℤ) (toLSQ f) * hψ1 +
    jTheta (-1) 0 1 (by omega) * lsDissect3 (r : ℤ) (toLSQ f) * qPochhammerInf_negX_X_mul_euler + h -
    toLSQ (eulerProdPow ℤ 1) * jTheta 1 (a : ℤ) ((a + b : ℕ) : ℤ) (by omega) * hψ3

private lemma clear_two_invOfUnit {A B C L Rhs : ℤ⟦X⟧} (hA : A.constantCoeff = 1) (hB : B.constantCoeff = 1)
    (hC : C.constantCoeff = 1) (h : B * (C * (A * L)) = A * Rhs) :
    L = Rhs * PowerSeries.invOfUnit C 1 * PowerSeries.invOfUnit B 1 := by
  apply (isUnit_of_constantCoeff_eq_one hA).mul_left_cancel
  apply (isUnit_of_constantCoeff_eq_one hC).mul_left_cancel
  apply (isUnit_of_constantCoeff_eq_one hB).mul_left_cancel
  calc B * (C * (A * L)) = A * Rhs := h
    _ = A * Rhs * (C * PowerSeries.invOfUnit C 1) * (B * PowerSeries.invOfUnit B 1) := by
        rw [mul_invOfUnit_of_eq_one hC, mul_invOfUnit_of_eq_one hB]; ring
    _ = _ := by ring

/-- **Reduction of `LN_p009_mt10_01`** (over any commutative ring `R`) to a single `LSQ`
3-dissection identity for `ψ₁₀`:
$$\phi(-q)\, J_1 \cdot \operatorname{lsDissect}_3(1, \psi_{10}) = \phi(-q^3)\, J_2\, j(q; q^5).$$ -/
theorem LN_p009_mt10_01_of_lsDissect3 (R : Type*) [CommRing R]
    (h : jTheta 1 1 2 (by omega) * toLSQ (eulerProdPow ℤ 1) * lsDissect3 1 (toLSQ (psi10 ℤ)) =
      jTheta 1 3 6 (by omega) * toLSQ (eulerProdPow ℤ 2) * jTheta 1 1 5 (by omega)) :
    LN_p009_mt10_01_statement R := by
  have hcc3 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanPhi]
  have hcc9 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanPhi]
  have hcc_qp : (qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6)).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one (by simp)
  suffices hZ : LN_p009_mt10_01_statement ℤ by
    unfold LN_p009_mt10_01_statement at hZ ⊢
    simpa only [map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_expand, map_int_phi10,
      map_int_psi10, map_int_omegaDiff, map_negSubst, map_ramanujanPhi,
      map_invOfUnit_of_eq_one _ hcc3, map_invOfUnit_of_eq_one _ hcc_qp, map_int_fTheta, map_qPochhammerInf] using
      congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  unfold LN_p009_mt10_01_statement
  set φm := negSubst ℤ (ramanujanPhi ℤ); set φm3 := φm.expand 3 (by decide); set φm9 := φm.expand 9 (by decide)
  have hd3 := dissect_three_two_phiNeg_mul_psi10 ℤ
  rw [(dissect_three_mul_two_term φm (psi10 ℤ) (dissect_three_two_phiNeg ℤ)).2, dissect_three_zero_phiNeg] at hd3
  have hd3_exp := congrArg (fun f : ℤ⟦X⟧ ↦ f.expand 3 (by decide)) hd3
  simp only [map_add, map_mul, map_neg, expand_expand_three] at hd3_exp
  have hφ_rec : φm = φm9 + X * (dissect 3 1 φm).expand 3 (by decide) := by
    simpa [φm, φm9, dissect_three_zero_phiNeg, dissect_three_two_phiNeg, expand_expand_three] using dissect_three_reconstruct φm
  have hLHS_red : φm9 * (X ^ 2 * (phi10 ℤ).expand 9 (by decide) - omegaDiff 0 (psi10 ℤ)) =
      -(X * φm * (dissect 3 1 (psi10 ℤ)).expand 3 (by decide)) := by
    rw [omegaDiff_zero_eq, hφ_rec]; linear_combination X ^ 2 * hd3_exp
  have hmain := phiNeg_dissect3_main 1 1 4 (by decide) (by decide) (by decide) (psi10 ℤ) (by simpa using h)
  norm_num at hmain
  have hres := clear_two_invOfUnit hcc9 hcc_qp hcc3 (by
    rw [hLHS_red]; linear_combination -(X * φm) * hmain :
    qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6) * (φm3 * (φm9 * (X ^ 2 * (phi10 ℤ).expand 9 (by decide) - omegaDiff 0 (psi10 ℤ)))) =
      φm9 * (-(X * φm * fTheta (-(X : ℤ⟦X⟧) ^ 3) (-(X : ℤ⟦X⟧) ^ 12))))
  linear_combination hres

/-- **Reduction of `LN_p009_mt10_02`** (over any commutative ring `R`) to a single `LSQ`
3-dissection identity for `φ₁₀`:
$$\phi(-q)\, J_1 \cdot \operatorname{lsDissect}_3(0, \phi_{10}) = \phi(-q^3)\, J_2\, j(q^2; q^5).$$ -/
theorem LN_p009_mt10_02_of_lsDissect3 (R : Type*) [CommRing R]
    (h : jTheta 1 1 2 (by omega) * toLSQ (eulerProdPow ℤ 1) * lsDissect3 0 (toLSQ (phi10 ℤ)) =
      jTheta 1 3 6 (by omega) * toLSQ (eulerProdPow ℤ 2) * jTheta 1 2 5 (by omega)) :
    LN_p009_mt10_02_statement R := by
  have hcc3 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanPhi]
  have hcc9 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanPhi]
  have hcc_qp : (qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6)).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one (by simp)
  suffices hZ : LN_p009_mt10_02_statement ℤ by
    unfold LN_p009_mt10_02_statement at hZ ⊢
    simpa only [map_add, map_mul, map_pow, map_neg, PowerSeries.map_X, map_expand, map_int_phi10,
      map_int_psi10, map_int_omegaDiff, map_negSubst, map_ramanujanPhi,
      map_invOfUnit_of_eq_one _ hcc3, map_invOfUnit_of_eq_one _ hcc_qp, map_int_fTheta, map_qPochhammerInf] using
      congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  unfold LN_p009_mt10_02_statement
  set φm := negSubst ℤ (ramanujanPhi ℤ); set φm3 := φm.expand 3 (by decide); set φm9 := φm.expand 9 (by decide)
  have hd3 := X_mul_dissect_three_one_phiNeg_mul_phi10 ℤ
  rw [(dissect_three_mul_two_term φm (phi10 ℤ) (dissect_three_two_phiNeg ℤ)).1, dissect_three_zero_phiNeg] at hd3
  have hd3_exp := congrArg (fun f : ℤ⟦X⟧ ↦ f.expand 3 (by decide)) hd3
  simp only [map_add, map_mul, PowerSeries.expand_X, expand_expand_three] at hd3_exp
  have hφ_rec : φm = φm9 + X * (dissect 3 1 φm).expand 3 (by decide) := by
    simpa [φm, φm9, dissect_three_zero_phiNeg, dissect_three_two_phiNeg, expand_expand_three] using dissect_three_reconstruct φm
  have hLHS_red : φm9 * ((psi10 ℤ).expand 9 (by decide) + X ^ 2 * omegaDiff 1 (phi10 ℤ)) =
      X ^ 2 * φm * (dissect 3 0 (phi10 ℤ)).expand 3 (by decide) := by
    rw [omegaDiff_one_eq, hφ_rec]; linear_combination -hd3_exp
  have hmain := phiNeg_dissect3_main 0 2 3 (by decide) (by decide) (by decide) (phi10 ℤ) (by simpa using h)
  norm_num at hmain
  have hres := clear_two_invOfUnit hcc9 hcc_qp hcc3 (by
    rw [hLHS_red]; linear_combination X ^ 2 * φm * hmain :
    qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 6) * (φm3 * (φm9 * ((psi10 ℤ).expand 9 (by decide) + X ^ 2 * omegaDiff 1 (phi10 ℤ)))) =
      φm9 * (X ^ 2 * φm * fTheta (-(X : ℤ⟦X⟧) ^ 6) (-(X : ℤ⟦X⟧) ^ 9)))
  linear_combination hres

/-- **Reduction of `LN_p009_mt10_04`** (over any commutative ring `R`) to a single `LSQ`
3-dissection identity for `X₁₀`:
$$\psi(q)\, J_2 \cdot \operatorname{lsDissect}_3(2, X_{10}) = \psi(q^3)\, J_1\, j(q^2; q^{10}).$$ -/
theorem LN_p009_mt10_04_of_lsDissect3 (R : Type*) [CommRing R]
    (h : jTheta (-1) 0 1 (by omega) * toLSQ (eulerProdPow ℤ 2) * lsDissect3 2 (toLSQ (X10 ℤ)) =
      jTheta (-1) 0 3 (by omega) * toLSQ (eulerProdPow ℤ 1) * jTheta 1 2 10 (by omega)) :
    LN_p009_mt10_04_statement R := by
  have hcc3 : ((ramanujanPsi ℤ).expand 3 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPsi]
  have hcc9 : ((ramanujanPsi ℤ).expand 9 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPsi]
  have hcc_qp : (qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3)).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one (by simp)
  suffices hZ : LN_p009_mt10_04_statement ℤ by
    unfold LN_p009_mt10_04_statement at hZ ⊢
    simpa only [map_add, map_mul, map_pow, map_neg, PowerSeries.map_X, map_expand, map_int_X10,
      map_int_chi10, map_int_omegaDiff, map_ramanujanPsi,
      map_invOfUnit_of_eq_one _ hcc3, map_invOfUnit_of_eq_one _ hcc_qp, map_int_fTheta, map_qPochhammerInf] using
      congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  unfold LN_p009_mt10_04_statement
  set ψ := ramanujanPsi ℤ; set ψ3 := ψ.expand 3 (by decide); set ψ9 := ψ.expand 9 (by decide)
  have hd3 := X_mul_dissect_three_two_psi_mul_X10 ℤ
  rw [(dissect_three_mul_two_term ψ (X10 ℤ) (dissect_three_two_psi ℤ)).2, dissect_three_one_psi] at hd3
  have hd3_exp := congrArg (fun f : ℤ⟦X⟧ ↦ f.expand 3 (by decide)) hd3
  simp only [map_add, map_mul, map_neg, PowerSeries.expand_X, expand_expand_three] at hd3_exp
  have hψ_rec : ψ = (dissect 3 0 ψ).expand 3 (by decide) + X * ψ9 := by
    simpa [ψ, ψ9, dissect_three_one_psi, dissect_three_two_psi, expand_expand_three] using dissect_three_reconstruct ψ
  have hLHS_red : ψ9 * ((chi10 ℤ).expand 9 (by decide) + X ^ 2 * omegaDiff 0 (X10 ℤ)) =
      -(X ^ 3 * ψ * (dissect 3 2 (X10 ℤ)).expand 3 (by decide)) := by
    rw [omegaDiff_zero_eq, hψ_rec]
    have hd3' : X ^ 3 * ((dissect 3 0 ψ).expand 3 (by decide) * (dissect 3 2 (X10 ℤ)).expand 3 (by decide) +
        ψ9 * (dissect 3 1 (X10 ℤ)).expand 3 (by decide)) = -(ψ9 * (chi10 ℤ).expand 9 (by decide)) := hd3_exp
    linear_combination hd3'
  have hmain := psi_dissect3_main 2 2 8 (by decide) (by decide) (by decide) (X10 ℤ) (by simpa using h)
  norm_num at hmain
  have hres := clear_two_invOfUnit hcc9 hcc_qp hcc3 (by
    rw [hLHS_red]; linear_combination -(X ^ 3 * ψ) * hmain :
    qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3) * (ψ3 * (ψ9 * ((chi10 ℤ).expand 9 (by decide) + X ^ 2 * omegaDiff 0 (X10 ℤ)))) =
      ψ9 * (-(X ^ 3 * ψ * fTheta (-(X : ℤ⟦X⟧) ^ 6) (-(X : ℤ⟦X⟧) ^ 24))))
  linear_combination hres

/-- **Reduction of `LN_p009_mt10_03_corrected`** (over any commutative ring `R`) to a single `LSQ`
3-dissection identity for `χ₁₀`:
$$\psi(q)\, J_2 \cdot \operatorname{lsDissect}_3(1, \chi_{10}) = \psi(q^3)\, J_1\, j(q^4; q^{10}).$$ -/
theorem LN_p009_mt10_03_corrected_of_lsDissect3 (R : Type*) [CommRing R]
    (h : jTheta (-1) 0 1 (by omega) * toLSQ (eulerProdPow ℤ 2) * lsDissect3 1 (toLSQ (chi10 ℤ)) =
      jTheta (-1) 0 3 (by omega) * toLSQ (eulerProdPow ℤ 1) * jTheta 1 4 10 (by omega)) :
    LN_p009_mt10_03_corrected_statement R := by
  have hcc3 : ((ramanujanPsi ℤ).expand 3 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPsi]
  have hcc9 : ((ramanujanPsi ℤ).expand 9 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPsi]
  have hcc_qp : (qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3)).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one (by simp)
  suffices hZ : LN_p009_mt10_03_corrected_statement ℤ by
    unfold LN_p009_mt10_03_corrected_statement mt10Id3CorrectedLHS mt10Id3RHS at hZ ⊢
    simpa only [map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_expand, map_int_X10,
      map_int_chi10, map_int_omegaDiff, map_ramanujanPsi,
      map_invOfUnit_of_eq_one _ hcc3, map_invOfUnit_of_eq_one _ hcc_qp, map_int_fTheta, map_qPochhammerInf] using
      congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  unfold LN_p009_mt10_03_corrected_statement mt10Id3CorrectedLHS mt10Id3RHS
  set ψ := ramanujanPsi ℤ; set ψ3 := ψ.expand 3 (by decide); set ψ9 := ψ.expand 9 (by decide)
  have hd3 := dissect_three_one_psi_mul_chi10 ℤ
  rw [(dissect_three_mul_two_term ψ (chi10 ℤ) (dissect_three_two_psi ℤ)).1, dissect_three_one_psi] at hd3
  have hd3_exp := congrArg (fun f : ℤ⟦X⟧ ↦ f.expand 3 (by decide)) hd3
  simp only [map_add, map_mul, expand_expand_three] at hd3_exp
  have hψ_rec : ψ = (dissect 3 0 ψ).expand 3 (by decide) + X * ψ9 := by
    simpa [ψ, ψ9, dissect_three_one_psi, dissect_three_two_psi, expand_expand_three] using dissect_three_reconstruct ψ
  have hLHS_red : ψ9 * ((X10 ℤ).expand 9 (by decide) - omegaDiff 1 (chi10 ℤ)) =
      ψ * (dissect 3 1 (chi10 ℤ)).expand 3 (by decide) := by
    rw [omegaDiff_one_eq, hψ_rec]
    have hd3' : (dissect 3 0 ψ).expand 3 (by decide) * (dissect 3 1 (chi10 ℤ)).expand 3 (by decide) +
        ψ9 * (dissect 3 0 (chi10 ℤ)).expand 3 (by decide) = ψ9 * (X10 ℤ).expand 9 (by decide) := hd3_exp
    linear_combination -hd3'
  have hmain := psi_dissect3_main 1 4 6 (by decide) (by decide) (by decide) (chi10 ℤ) (by simpa using h)
  norm_num at hmain
  have hres := clear_two_invOfUnit hcc9 hcc_qp hcc3 (by
    rw [hLHS_red]; linear_combination ψ * hmain :
    qPochhammerInf (-(X : ℤ⟦X⟧) ^ 3) (X ^ 3) * (ψ3 * (ψ9 * ((X10 ℤ).expand 9 (by decide) - omegaDiff 1 (chi10 ℤ)))) =
      ψ9 * (ψ * fTheta (-(X : ℤ⟦X⟧) ^ 12) (-(X : ℤ⟦X⟧) ^ 18)))
  linear_combination hres

end LostNotebook.MockTheta.TenthOrder
