/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.PartitionTau
public import LostNotebook.Wave3.UchimuraLambert.LambertP47

/-!
# Symmetric Bilateral Cotangent & Cyclic Lambert Square Engine

Proves the master cyclic bilateral Lambert square identity
$$(S(u) + S(v) + S(w))^2 = \tfrac{1}{4} + D(u) + D(v) + D(w) - 6 E$$
for all $u, v, w \in \mathbb{C} \setminus \{1\}$ with $u v w = 1$, where
* $S(u) = \frac{1+u}{2(1-u)} + \sum_{m \ge 1} \left(\frac{u q^m}{1 - u q^m} - \frac{u^{-1} q^m}{1 - u^{-1} q^m}\right)$,
* $D(u) = \frac{u}{(1-u)^2} + \sum_{m \ge 1} \left(\frac{u q^m}{(1 - u q^m)^2} + \frac{u^{-1} q^m}{(1 - u^{-1} q^m)^2}\right)$,
* $E = \sum_{m \ge 1} \frac{m q^m}{1 - q^m} = \frac{1 - P(q)}{24}$.

Used by `LostNotebook.Wave3.SturmLambert` at `(ζ₅, ζ₅², ζ₅²)` / `(ζ₅², ζ₅⁴, ζ₅⁴)` for Book p. 48
(`LN_p048_qs_01`, `LN_p048_qs_02`) and at `(ζ₇, ζ₇², ζ₇⁴)` for Book p. 53 (`LN_p053_qs_leg2`).
-/

@[expose] public section

open Complex Finset Function PowerSeries
open LostNotebook LostNotebook.Wave3.UchimuraLambert

namespace LostNotebook.Wave3.SturmModular

private lemma coeff_psSum_eq_sum_of_ge {f : ℕ → ℂ⟦X⟧} {d N : ℕ}
    (hf : ∀ n k, k < n → (f n).coeff k = 0) (hN : ∀ n, N ≤ n → (f n).coeff d = 0) :
    (psSum f).coeff d = ∑ n ∈ Finset.range N, (f n).coeff d := by
  rw [coeff_psSum_eq_sum hf (N := max N (d + 1)) (by omega), map_sum]
  symm
  exact Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun n _ hnot ↦
    hN n (Nat.le_of_not_lt (by simpa using hnot))

/-- Geometric Lambert term `u q^m / (1 - u q^m)` in `ℂ⟦X⟧` (`m > 0`). -/
noncomputable def geomC (u : ℂ) (m : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.C u * (X : ℂ⟦X⟧) ^ m * PowerSeries.invOfUnit (1 - PowerSeries.C u * (X : ℂ⟦X⟧) ^ m) 1

lemma constantCoeff_one_sub_C_X_pow (u : ℂ) {m : ℕ} (hm : 0 < m) :
    (1 - PowerSeries.C u * (X : ℂ⟦X⟧) ^ m).constantCoeff = 1 := by
  simp [zero_pow hm.ne']

lemma geomC_mul_denom (u : ℂ) {m : ℕ} (hm : 0 < m) :
    geomC u m * (1 - PowerSeries.C u * (X : ℂ⟦X⟧) ^ m) = PowerSeries.C u * (X : ℂ⟦X⟧) ^ m := by
  rw [geomC, mul_assoc, PowerSeries.invOfUnit_mul _ 1 (constantCoeff_one_sub_C_X_pow u hm), mul_one]

lemma coeff_geomC (u : ℂ) {m d : ℕ} (hm : 0 < m) :
    (geomC u m).coeff d = if d ≠ 0 ∧ m ∣ d then u ^ (d / m) else 0 := by
  have h1 : (1 - PowerSeries.C u * (X : ℂ⟦X⟧) ^ m) *
      (PowerSeries.mk fun n ↦ if n ≠ 0 ∧ m ∣ n then u ^ (n / m) else 0) =
      PowerSeries.C u * (X : ℂ⟦X⟧) ^ m := by
    ext n
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
    by_cases hn0 : n = 0
    · subst hn0; simp [show ¬ m ≤ 0 by omega, hm.ne'.symm]
    · by_cases hnm : n = m
      · subst hnm
        rw [ite_eq_left ⟨hn0, dvd_rfl⟩, Nat.div_self hm, pow_one, ite_eq_left le_rfl,
          Nat.sub_self, PowerSeries.coeff_mk, ite_eq_right (by simp), mul_zero, sub_zero,
          ite_eq_left rfl, mul_one]
      · rw [ite_eq_right hnm, mul_zero]
        by_cases hle : m ≤ n
        · rw [ite_eq_left hle, PowerSeries.coeff_mk]
          have hsub : n - m ≠ 0 := by omega
          by_cases hdvd : m ∣ n
          · have hdvd' : m ∣ n - m := Nat.dvd_sub hdvd dvd_rfl
            rw [ite_eq_left ⟨hn0, hdvd⟩, ite_eq_left ⟨hsub, hdvd'⟩]
            obtain ⟨q, rfl⟩ := hdvd
            have hq2 : 2 ≤ q := by rcases q with _ | _ | q <;> simp_all
            have hdiv1 : m * q / m = q := Nat.mul_div_cancel_left q hm
            have hdiv2 : (m * q - m) / m = q - 1 := by
              rw [show m * q - m = m * (q - 1) by rw [Nat.mul_sub_one], Nat.mul_div_cancel_left _ hm]
            rw [hdiv1, hdiv2, ← pow_succ', show q - 1 + 1 = q by omega, sub_self]
          · have hndvd' : ¬ m ∣ n - m := fun h ↦ hdvd (by
              have := dvd_add h (dvd_refl m); rwa [Nat.sub_add_cancel hle] at this)
            rw [ite_eq_right (fun h ↦ hdvd h.2), ite_eq_right (fun h ↦ hndvd' h.2), mul_zero, sub_self]
        · rw [ite_eq_right hle, mul_zero, sub_zero, ite_eq_right]
          rintro ⟨_, hdvd⟩; exact hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
  have hunit : IsUnit (1 - PowerSeries.C u * (X : ℂ⟦X⟧) ^ m) :=
    isUnit_of_constantCoeff_eq_one (constantCoeff_one_sub_C_X_pow u hm)
  have heq : geomC u m = PowerSeries.mk fun n ↦ if n ≠ 0 ∧ m ∣ n then u ^ (n / m) else 0 :=
    hunit.mul_left_cancel (by rw [mul_comm _ (geomC u m), geomC_mul_denom u hm, h1])
  rw [heq, PowerSeries.coeff_mk]

lemma coeff_geomC_eq_zero_of_lt (u : ℂ) {m d : ℕ} (hm : 0 < m) (hd : d < m) :
    (geomC u m).coeff d = 0 := by
  rw [coeff_geomC u hm, ite_eq_right]; rintro ⟨hd0, hdiv⟩
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdiv) (not_le_of_gt hd)

private noncomputable def sgnHalf (m : ℤ) : ℂ :=
  if 0 < m then (1 / 2 : ℂ) else if m < 0 then -(1 / 2 : ℂ) else 0

private lemma sgnHalf_neg (m : ℤ) : sgnHalf (-m) = -sgnHalf m := by
  unfold sgnHalf; rcases lt_trichotomy m 0 with h | rfl | h
  · rw [ite_eq_left (by omega : 0 < -m), ite_eq_right (by omega : ¬ 0 < m), ite_eq_left h]; ring
  · simp
  · rw [ite_eq_right (by omega : ¬ 0 < -m), ite_eq_left (by omega : -m < 0), ite_eq_left h]

private lemma sum_sgnHalf_hex {M : ℕ} {m : ℤ} (hm : m.natAbs ≤ M) :
    ∑ n ∈ (Finset.Icc (-(M : ℤ)) M).filter (fun n ↦ -(m + n) ∈ Finset.Icc (-(M : ℤ)) M), sgnHalf n =
      -(m : ℂ) / 2 := by
  have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
  have haux : ∀ (a b : ℤ), (0 : ℤ) ≤ a → (0 : ℤ) ≤ b →
      ∑ n ∈ Finset.Icc (-a) b, sgnHalf n = ((b : ℂ) - (a : ℂ)) / 2 := by
    intro a b ha hb
    have hsplit : Finset.Icc (-a) b = Finset.Icc (-a) (-1) ∪ ({0} ∪ Finset.Icc 1 b) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hx hy; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
        simp only [Finset.mem_Icc, Finset.mem_singleton] at hx hy; omega),
      Finset.sum_singleton]
    have hneg : ∑ n ∈ Finset.Icc (-a) (-1), sgnHalf n = -(a : ℂ) / 2 := by
      rw [Finset.sum_congr rfl fun x hx ↦ by
        simp only [Finset.mem_Icc] at hx; unfold sgnHalf
        rw [ite_eq_right (by omega), ite_eq_left (by omega)], Finset.sum_const, Int.card_Icc]
      have hcard : ((-1 + 1 - -a).toNat : ℂ) = (a : ℂ) := by
        have : (-1 + 1 - -a).toNat = a.toNat := by omega
        rw [this]; exact_mod_cast Int.toNat_of_nonneg ha
      rw [nsmul_eq_mul, hcard]; ring
    have hpos : ∑ n ∈ Finset.Icc 1 b, sgnHalf n = (b : ℂ) / 2 := by
      rw [Finset.sum_congr rfl fun x hx ↦ by
        simp only [Finset.mem_Icc] at hx; unfold sgnHalf; rw [ite_eq_left (by omega)],
        Finset.sum_const, Int.card_Icc]
      have hcard : ((b + 1 - 1).toNat : ℂ) = (b : ℂ) := by
        have : (b + 1 - 1).toNat = b.toNat := by omega
        rw [this]; exact_mod_cast Int.toNat_of_nonneg hb
      rw [nsmul_eq_mul, hcard]; ring
    have h0 : sgnHalf 0 = 0 := by simp [sgnHalf]
    rw [hneg, h0, hpos]; ring
  by_cases hm0 : 0 ≤ m
  · have hfil : (Finset.Icc (-(M : ℤ)) M).filter (fun n ↦ -(m + n) ∈ Finset.Icc (-(M : ℤ)) M) =
        Finset.Icc (-(M : ℤ)) (M - m) := by ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfil, haux M (M - m) hM0 (by omega)]; push_cast; ring
  · have hfil : (Finset.Icc (-(M : ℤ)) M).filter (fun n ↦ -(m + n) ∈ Finset.Icc (-(M : ℤ)) M) =
        Finset.Icc (-(M + m)) M := by ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfil, haux (M + m) M (by omega) hM0]; push_cast; ring

private noncomputable def bilatA (u : ℂ) (m : ℤ) : ℂ⟦X⟧ :=
  if 0 < m then geomC u m.toNat
  else if m < 0 then -geomC u⁻¹ (-m).toNat
  else PowerSeries.C ((1 + u) / (2 * (1 - u)))

private noncomputable def bilatT (u : ℂ) (m : ℤ) : ℂ⟦X⟧ :=
  PowerSeries.C (sgnHalf m) + bilatA u m

private lemma bilatA_neg {u : ℂ} (hu : u ≠ 0) (hu1 : u ≠ 1) (m : ℤ) :
    bilatA u (-m) = -bilatA u⁻¹ m := by
  unfold bilatA; rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [ite_eq_left (by omega : 0 < -m), ite_eq_right (by omega : ¬ 0 < m), ite_eq_left hm,
      inv_inv, neg_neg]
  · simp only [neg_zero, lt_self_iff_false, ↓reduceIte, ← map_neg]; congr 1
    have h1 : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    have h2 : (1 : ℂ) - u⁻¹ ≠ 0 := sub_ne_zero.mpr (by intro h; exact hu1 (inv_eq_one.mp h.symm))
    field_simp [hu, h1, h2]; ring
  · rw [ite_eq_right (by omega : ¬ 0 < -m), ite_eq_left (by omega : -m < 0), ite_eq_left hm, neg_neg]

private lemma bilatT_neg {u : ℂ} (hu : u ≠ 0) (hu1 : u ≠ 1) (m : ℤ) :
    bilatT u (-m) = -bilatT u⁻¹ m := by
  rw [bilatT, bilatT, sgnHalf_neg, bilatA_neg hu hu1, map_neg]; ring

private lemma coeff_bilatA_eq_zero_of_lt (u : ℂ) {m : ℤ} {d : ℕ} (hd : d < m.natAbs) :
    (bilatA u m).coeff d = 0 := by
  unfold bilatA; rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [ite_eq_right (by omega), ite_eq_left hm, map_neg,
      coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), neg_zero]
  · simp at hd
  · rw [ite_eq_left hm, coeff_geomC_eq_zero_of_lt u (by omega) (by omega)]

private noncomputable def bilatD (u : ℂ) (m : ℤ) : ℂ⟦X⟧ :=
  if 0 < m then 1 - PowerSeries.C u * (X : ℂ⟦X⟧) ^ m.toNat
  else if m < 0 then 1 - PowerSeries.C u⁻¹ * (X : ℂ⟦X⟧) ^ (-m).toNat
  else PowerSeries.C (1 - u)

private noncomputable def bilatN (u : ℂ) (m : ℤ) : ℂ⟦X⟧ :=
  if 0 < m then 1 + PowerSeries.C u * (X : ℂ⟦X⟧) ^ m.toNat
  else if m < 0 then -(1 + PowerSeries.C u⁻¹ * (X : ℂ⟦X⟧) ^ (-m).toNat)
  else PowerSeries.C (1 + u)

private lemma isUnit_bilatD {u : ℂ} {m : ℤ} (h : m = 0 → u ≠ 1) : IsUnit (bilatD u m) := by
  unfold bilatD; rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [ite_eq_right (by omega), ite_eq_left hm]
    exact isUnit_of_constantCoeff_eq_one (constantCoeff_one_sub_C_X_pow u⁻¹ (by omega))
  · simp only [lt_self_iff_false, ↓reduceIte]
    exact (PowerSeries.isUnit_iff_constantCoeff).mpr (by
      rw [PowerSeries.constantCoeff_C]; exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h rfl).symm))
  · rw [ite_eq_left hm]
    exact isUnit_of_constantCoeff_eq_one (constantCoeff_one_sub_C_X_pow u (by omega))

private lemma C_two : PowerSeries.C (2 : ℂ) = (2 : ℂ⟦X⟧) := map_ofNat PowerSeries.C 2
private lemma C_three : PowerSeries.C (3 : ℂ) = (3 : ℂ⟦X⟧) := map_ofNat PowerSeries.C 3
private lemma C_eight : PowerSeries.C (8 : ℂ) = (8 : ℂ⟦X⟧) := map_ofNat PowerSeries.C 8

private lemma two_mul_bilatD_mul_bilatT {u : ℂ} {m : ℤ} (h : m = 0 → u ≠ 1) :
    (2 : ℂ⟦X⟧) * bilatD u m * bilatT u m = bilatN u m := by
  unfold bilatD bilatT bilatN bilatA sgnHalf
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp only [ite_eq_right (by omega : ¬ 0 < m), ite_eq_left hm]
    have hg := geomC_mul_denom u⁻¹ (m := (-m).toNat) (by omega)
    have h2 : (2 : ℂ⟦X⟧) * PowerSeries.C (-(1 / 2 : ℂ)) = -1 := by
      rw [← C_two, ← map_mul]; norm_num
    linear_combination (1 - PowerSeries.C u⁻¹ * (X : ℂ⟦X⟧) ^ (-m).toNat) * h2 - 2 * hg
  · simp only [lt_self_iff_false, ↓reduceIte, map_zero, zero_add]
    have hne : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr (h rfl).symm
    rw [← C_two, ← map_mul, ← map_mul]; congr 1
    field_simp [hne]
  · simp only [ite_eq_left hm]
    have hg := geomC_mul_denom u (m := m.toNat) (by omega)
    have h2 : (2 : ℂ⟦X⟧) * PowerSeries.C (1 / 2 : ℂ) = 1 := by
      rw [← C_two, ← map_mul]; norm_num
    linear_combination (1 - PowerSeries.C u * (X : ℂ⟦X⟧) ^ m.toNat) * h2 + 2 * hg

private lemma bilatT_triple {u v w : ℂ} (huvw : u * v * w = 1) {m n k : ℤ} (hmnk : m + n + k = 0)
    (hu : m = 0 → u ≠ 1) (hv : n = 0 → v ≠ 1) (hw : k = 0 → w ≠ 1) :
    bilatT u m * bilatT v n + bilatT v n * bilatT w k + bilatT w k * bilatT u m =
      PowerSeries.C (-(1 / 4 : ℂ)) := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, zero_mul, zero_mul] at huvw; exact zero_ne_one huvw
  have hv0 : v ≠ 0 := fun h ↦ by rw [h, mul_zero, zero_mul] at huvw; exact zero_ne_one huvw
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, mul_zero] at huvw; exact zero_ne_one huvw
  have hunit : IsUnit ((8 : ℂ⟦X⟧) * bilatD u m * bilatD v n * bilatD w k) := by
    have h8 : IsUnit (8 : ℂ⟦X⟧) := by
      rw [← C_eight, PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]; norm_num
    exact ((h8.mul (isUnit_bilatD hu)).mul (isUnit_bilatD hv)).mul (isUnit_bilatD hw)
  apply hunit.mul_left_cancel
  have hN1 := two_mul_bilatD_mul_bilatT hu
  have hN2 := two_mul_bilatD_mul_bilatT hv
  have hN3 := two_mul_bilatD_mul_bilatT hw
  have h4 : (8 : ℂ⟦X⟧) * PowerSeries.C (-(1 / 4 : ℂ)) = -2 := by
    rw [← C_eight, ← map_mul, show (8 : ℂ) * -(1 / 4 : ℂ) = -(2 : ℂ) by norm_num, map_neg, C_two]
  have hpol : ((8 : ℂ⟦X⟧) * bilatD u m * bilatD v n * bilatD w k) *
      (bilatT u m * bilatT v n + bilatT v n * bilatT w k + bilatT w k * bilatT u m -
        PowerSeries.C (-(1 / 4 : ℂ))) =
      ((bilatN u m + bilatD u m) * (bilatN v n + bilatD v n) * (bilatN w k + bilatD w k) -
       (bilatN u m - bilatD u m) * (bilatN v n - bilatD v n) * (bilatN w k - bilatD w k)) := by
    have hND : (bilatN u m + bilatD u m) * (bilatN v n + bilatD v n) * (bilatN w k + bilatD w k) -
        (bilatN u m - bilatD u m) * (bilatN v n - bilatD v n) * (bilatN w k - bilatD w k) =
        2 * (bilatN u m * bilatN v n * bilatD w k + bilatN v n * bilatN w k * bilatD u m +
          bilatN w k * bilatN u m * bilatD v n + bilatD u m * bilatD v n * bilatD w k) := by ring
    rw [hND, ← hN1, ← hN2, ← hN3]
    linear_combination -(bilatD u m * bilatD v n * bilatD w k) * h4
  rw [← sub_eq_zero, ← mul_sub, hpol, sub_eq_zero]
  have hsum : ∀ (a : ℂ) (j : ℤ),
      bilatN a j + bilatD a j = if 0 ≤ j then 2 else -(2 * PowerSeries.C a⁻¹ * (X : ℂ⟦X⟧) ^ (-j).toNat) := by
    intro a j; unfold bilatN bilatD; rcases lt_trichotomy j 0 with hj | rfl | hj
    · simp only [ite_eq_right (by omega : ¬ 0 < j), ite_eq_left hj, ite_eq_right (by omega : ¬ 0 ≤ j)]; ring
    · simp only [lt_self_iff_false, ↓reduceIte, le_refl, ← map_add]
      rw [show (1 + a) + (1 - a) = (2 : ℂ) by ring, C_two]
    · simp only [ite_eq_left hj, ite_eq_left (by omega : 0 ≤ j)]; ring
  have hdif : ∀ (a : ℂ) (j : ℤ),
      bilatN a j - bilatD a j = if 0 ≤ j then 2 * PowerSeries.C a * (X : ℂ⟦X⟧) ^ j.toNat else -2 := by
    intro a j; unfold bilatN bilatD; rcases lt_trichotomy j 0 with hj | rfl | hj
    · simp only [ite_eq_right (by omega : ¬ 0 < j), ite_eq_left hj, ite_eq_right (by omega : ¬ 0 ≤ j)]; ring
    · simp only [lt_self_iff_false, ↓reduceIte, le_refl, Int.toNat_zero, pow_zero, mul_one]
      rw [← C_two, ← map_sub, ← map_mul]; congr 1; ring
    · simp only [ite_eq_left hj, ite_eq_left (by omega : 0 ≤ j)]; ring
  rw [hsum u m, hsum v n, hsum w k, hdif u m, hdif v n, hdif w k]
  have hC : ∀ a b : ℂ, PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) := fun a b ↦ (map_mul _ _ _).symm
  split_ifs with hm hn hk
  · have h0 : m = 0 ∧ n = 0 ∧ k = 0 := by omega
    rcases h0 with ⟨rfl, rfl, rfl⟩
    simp only [Int.toNat_zero, pow_zero, mul_one]
    rw [show (2 : ℂ⟦X⟧) * PowerSeries.C u * (2 * PowerSeries.C v) * (2 * PowerSeries.C w) =
      8 * (PowerSeries.C u * PowerSeries.C v * PowerSeries.C w) by ring, hC, hC, huvw, map_one]; ring
  · have hexp : (-k).toNat = m.toNat + n.toNat := by omega
    have hwinv : PowerSeries.C w⁻¹ = PowerSeries.C u * PowerSeries.C v := by
      rw [hC]; congr 1; field_simp [hw0]; linear_combination -huvw
    rw [hexp, pow_add, hwinv]; ring
  · have hexp : (-n).toNat = m.toNat + k.toNat := by omega
    have hvinv : PowerSeries.C v⁻¹ = PowerSeries.C u * PowerSeries.C w := by
      rw [hC]; congr 1; field_simp [hv0]; linear_combination -huvw
    rw [hexp, pow_add, hvinv]; ring
  · have hexp : m.toNat = (-n).toNat + (-k).toNat := by omega
    have hu_eq : PowerSeries.C v⁻¹ * PowerSeries.C w⁻¹ = PowerSeries.C u := by
      rw [hC]; congr 1; field_simp [hv0, hw0]; linear_combination -huvw
    rw [hexp, pow_add, ← hu_eq]; ring
  · have hexp : (-m).toNat = n.toNat + k.toNat := by omega
    have huinv : PowerSeries.C u⁻¹ = PowerSeries.C v * PowerSeries.C w := by
      rw [hC]; congr 1; field_simp [hu0]; linear_combination -huvw
    rw [hexp, pow_add, huinv]; ring
  · have hexp : n.toNat = (-m).toNat + (-k).toNat := by omega
    have hv_eq : PowerSeries.C u⁻¹ * PowerSeries.C w⁻¹ = PowerSeries.C v := by
      rw [hC]; congr 1; field_simp [hu0, hw0]; linear_combination -huvw
    rw [hexp, pow_add, ← hv_eq]; ring
  · have hexp : k.toNat = (-m).toNat + (-n).toNat := by omega
    have hw_eq : PowerSeries.C u⁻¹ * PowerSeries.C v⁻¹ = PowerSeries.C w := by
      rw [hC]; congr 1; field_simp [hu0, hv0]; linear_combination -huvw
    rw [hexp, pow_add, ← hw_eq]; ring
  · omega

/-- Bilateral Lambert series `S(u) = (1+u)/(2(1-u)) + ∑_{m≥1} (u q^m/(1-u q^m) - u⁻¹ q^m/(1-u⁻¹ q^m))`. -/
noncomputable def ellS (u : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.C ((1 + u) / (2 * (1 - u))) + psSum fun m ↦ geomC u (m + 1) - geomC u⁻¹ (m + 1)

/-- Moment series `M(u) = ∑_{m≥1} m (u q^m/(1-u q^m) + u⁻¹ q^m/(1-u⁻¹ q^m))`. -/
noncomputable def ellM (u : ℂ) : ℂ⟦X⟧ :=
  psSum fun m ↦ ((m + 1 : ℕ) : ℂ) • (geomC u (m + 1) + geomC u⁻¹ (m + 1))

/-- Squared Lambert series `D(u) = u/(1-u)² + ∑_{m≥1} (u q^m/(1-u q^m)² + u⁻¹ q^m/(1-u⁻¹ q^m)²)`. -/
noncomputable def ellD (u : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.C (u / (1 - u) ^ 2) +
    psSum fun m ↦ (geomC u (m + 1) + geomC u (m + 1) ^ 2) + (geomC u⁻¹ (m + 1) + geomC u⁻¹ (m + 1) ^ 2)

/-- Eisenstein sum `E = ∑_{m≥1} m q^m / (1 - q^m)`. -/
noncomputable def ellE : ℂ⟦X⟧ :=
  psSum fun m ↦ ((m + 1 : ℕ) : ℂ) • geomC 1 (m + 1)

private lemma coeff_ellS_eq_sum (u : ℂ) {d M : ℕ} (hM : d ≤ M) :
    (ellS u).coeff d = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (bilatA u m).coeff d := by
  rw [ellS, map_add, coeff_psSum_eq_sum_of_ge (N := M)
    (fun n k hk ↦ by rw [map_sub, coeff_geomC_eq_zero_of_lt u (by omega) (by omega),
      coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), sub_self])
    (fun n hn ↦ by rw [map_sub, coeff_geomC_eq_zero_of_lt u (by omega) (by omega),
      coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), sub_self])]
  have hsplit : Finset.Icc (-(M : ℤ)) M = Finset.Icc (-(M : ℤ)) (-1) ∪ ({0} ∪ Finset.Icc 1 M) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hx hy; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hx hy; omega),
    Finset.sum_singleton]
  have hpos : ∑ m ∈ Finset.Icc (1 : ℤ) M, (bilatA u m).coeff d =
      ∑ m ∈ Finset.range M, (geomC u (m + 1)).coeff d :=
    Finset.sum_bij (fun m _ ↦ (m - 1).toNat)
      (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun k hk ↦ ⟨(k : ℤ) + 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
      (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; unfold bilatA
        rw [ite_eq_left (by omega : 0 < m), show (m - 1).toNat + 1 = m.toNat by omega])
  have hneg : ∑ m ∈ Finset.Icc (-(M : ℤ)) (-1), (bilatA u m).coeff d =
      -∑ m ∈ Finset.range M, (geomC u⁻¹ (m + 1)).coeff d := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_bij (fun m _ ↦ (-m - 1).toNat)
      (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun k hk ↦ ⟨-((k : ℤ) + 1), by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
      (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; unfold bilatA
        rw [ite_eq_right (by omega : ¬ 0 < m), ite_eq_left (by omega : m < 0), map_neg,
          show (-m - 1).toNat + 1 = (-m).toNat by omega])
  have h0 : bilatA u 0 = PowerSeries.C ((1 + u) / (2 * (1 - u))) := by simp [bilatA]
  rw [hpos, hneg, h0, Finset.sum_congr rfl fun m _ ↦ map_sub _ _ _, Finset.sum_sub_distrib]; ring

private lemma coeff_ellM_eq_sum (u : ℂ) {d M : ℕ} (hM : d ≤ M) :
    (ellM u).coeff d = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (m : ℂ) * (bilatA u m).coeff d := by
  rw [ellM, coeff_psSum_eq_sum_of_ge (N := M)
    (fun n k hk ↦ by rw [map_smul, map_add, coeff_geomC_eq_zero_of_lt u (by omega) (by omega),
      coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), add_zero, smul_zero])
    (fun n hn ↦ by rw [map_smul, map_add, coeff_geomC_eq_zero_of_lt u (by omega) (by omega),
      coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), add_zero, smul_zero])]
  have hsplit : Finset.Icc (-(M : ℤ)) M = Finset.Icc (-(M : ℤ)) (-1) ∪ ({0} ∪ Finset.Icc 1 M) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hx hy; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hx hy; omega),
    Finset.sum_singleton, Int.cast_zero, zero_mul, zero_add]
  have hpos : ∑ m ∈ Finset.Icc (1 : ℤ) M, (m : ℂ) * (bilatA u m).coeff d =
      ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℂ) * (geomC u (m + 1)).coeff d :=
    Finset.sum_bij (fun m _ ↦ (m - 1).toNat)
      (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun k hk ↦ ⟨(k : ℤ) + 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
      (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; unfold bilatA
        rw [ite_eq_left (by omega : 0 < m), show (m - 1).toNat + 1 = m.toNat by omega]
        congr 1; exact_mod_cast (show m = (m.toNat : ℤ) by omega))
  have hneg : ∑ m ∈ Finset.Icc (-(M : ℤ)) (-1), (m : ℂ) * (bilatA u m).coeff d =
      ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℂ) * (geomC u⁻¹ (m + 1)).coeff d :=
    Finset.sum_bij (fun m _ ↦ (-m - 1).toNat)
      (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun k hk ↦ ⟨-((k : ℤ) + 1), by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
      (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; unfold bilatA
        rw [ite_eq_right (by omega : ¬ 0 < m), ite_eq_left (by omega : m < 0), map_neg,
          show (-m - 1).toNat + 1 = (-m).toNat by omega]
        have hm' : (m : ℂ) = -(((-m).toNat : ℕ) : ℂ) := by
          exact_mod_cast (show m = -(((-m).toNat : ℤ)) by omega)
        rw [hm']; ring)
  rw [hpos, hneg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by simp only [map_smul, map_add, smul_eq_mul]; ring

private lemma coeff_bilatT_mul_of_pos (u v : ℂ) {d : ℕ} (hd : 0 < d) (m n : ℤ) :
    (bilatT u m * bilatT v n).coeff d =
      (bilatA u m * bilatA v n).coeff d +
        sgnHalf n * (bilatA u m).coeff d + sgnHalf m * (bilatA v n).coeff d := by
  have h0 : (PowerSeries.C (sgnHalf m) * PowerSeries.C (sgnHalf n)).coeff d = 0 := by
    rw [← map_mul, PowerSeries.coeff_C, ite_eq_right hd.ne']
  have hexp : bilatT u m * bilatT v n =
      PowerSeries.C (sgnHalf m) * PowerSeries.C (sgnHalf n) +
        bilatA u m * bilatA v n +
        PowerSeries.C (sgnHalf n) * bilatA u m +
        PowerSeries.C (sgnHalf m) * bilatA v n := by
    unfold bilatT; ring
  rw [hexp, map_add, map_add, map_add, h0, zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]

private lemma sum_hex_bilatT_mul (u v : ℂ) {d : ℕ} (hd : 0 < d) :
    let M : ℕ := 2 * d
    let H : Finset (ℤ × ℤ) :=
      ((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)).filter
        fun p ↦ -(p.1 + p.2) ∈ Finset.Icc (-(M : ℤ)) M
    ∑ p ∈ H, (bilatT u p.1 * bilatT v p.2).coeff d =
      (ellS u * ellS v).coeff d - (1 / 2 : ℂ) * (ellM u).coeff d - (1 / 2 : ℂ) * (ellM v).coeff d := by
  intro M H
  simp only [coeff_bilatT_mul_of_pos u v hd, Finset.sum_add_distrib]
  have h1 : ∑ p ∈ H, (bilatA u p.1 * bilatA v p.2).coeff d = (ellS u * ellS v).coeff d := by
    have hsub : ((Finset.Icc (-(d : ℤ)) d) ×ˢ (Finset.Icc (-(d : ℤ)) d)) ⊆ H := by
      intro p hp; simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, M] at hp ⊢; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_product, PowerSeries.coeff_mul]
      calc ∑ m ∈ Finset.Icc (-(d : ℤ)) d, ∑ n ∈ Finset.Icc (-(d : ℤ)) d, (bilatA u m * bilatA v n).coeff d
          = ∑ m ∈ Finset.Icc (-(d : ℤ)) d, ∑ n ∈ Finset.Icc (-(d : ℤ)) d,
              ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d, (bilatA u m).coeff kl.1 * (bilatA v n).coeff kl.2 := by
            simp only [PowerSeries.coeff_mul]
        _ = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d,
              (∑ m ∈ Finset.Icc (-(d : ℤ)) d, (bilatA u m).coeff kl.1) *
              (∑ n ∈ Finset.Icc (-(d : ℤ)) d, (bilatA v n).coeff kl.2) := by
            trans (∑ m ∈ Finset.Icc (-(d : ℤ)) d,
              ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d,
                ∑ n ∈ Finset.Icc (-(d : ℤ)) d, (bilatA u m).coeff kl.1 * (bilatA v n).coeff kl.2)
            · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul_sum]
        _ = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d, (ellS u).coeff kl.1 * (ellS v).coeff kl.2 := by
            refine Finset.sum_congr rfl fun kl hkl ↦ ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
            rw [coeff_ellS_eq_sum u (by omega : kl.1 ≤ d), coeff_ellS_eq_sum v (by omega : kl.2 ≤ d)]
    · intro p _ hnot
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun kl hkl ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      simp only [Finset.mem_product, Finset.mem_Icc] at hnot
      by_cases h1 : d < p.1.natAbs
      · rw [coeff_bilatA_eq_zero_of_lt u (by omega : kl.1 < p.1.natAbs), zero_mul]
      · rw [coeff_bilatA_eq_zero_of_lt v (by omega : kl.2 < p.2.natAbs), mul_zero]
  have h2 : ∑ p ∈ H, sgnHalf p.2 * (bilatA u p.1).coeff d = -(1 / 2 : ℂ) * (ellM u).coeff d := by
    have hfib : ∑ p ∈ H, sgnHalf p.2 * (bilatA u p.1).coeff d =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          (∑ n ∈ (Finset.Icc (-(M : ℤ)) M).filter (fun n ↦ -(m + n) ∈ Finset.Icc (-(M : ℤ)) M), sgnHalf n) *
            (bilatA u m).coeff d := by
      simp only [H, Finset.sum_filter, Finset.sum_product, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    rw [hfib, coeff_ellM_eq_sum u (by omega : d ≤ M), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Icc] at hm
    rw [sum_sgnHalf_hex (by omega : m.natAbs ≤ M)]; ring
  have h3 : ∑ p ∈ H, sgnHalf p.1 * (bilatA v p.2).coeff d = -(1 / 2 : ℂ) * (ellM v).coeff d := by
    have hfib : ∑ p ∈ H, sgnHalf p.1 * (bilatA v p.2).coeff d =
        ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
          (∑ m ∈ (Finset.Icc (-(M : ℤ)) M).filter (fun m ↦ -(n + m) ∈ Finset.Icc (-(M : ℤ)) M), sgnHalf m) *
            (bilatA v n).coeff d := by
      simp only [H, Finset.sum_filter, Finset.sum_product_right, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        rw [add_comm m n]; split_ifs <;> ring
    rw [hfib, coeff_ellM_eq_sum v (by omega : d ≤ M), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [Finset.mem_Icc] at hn
    rw [sum_sgnHalf_hex (by omega : n.natAbs ≤ M)]; ring
  rw [h1, h2, h3]; ring

private theorem ellS_triple {u v w : ℂ} (huvw : u * v * w = 1) (hu : u ≠ 1) (hv : v ≠ 1) (hw : w ≠ 1) :
    ellS u * ellS v + ellS v * ellS w + ellS w * ellS u =
      PowerSeries.C (-(1 / 4 : ℂ)) + ellM u + ellM v + ellM w := by
  ext d; cases d with
  | zero =>
    have hcS : ∀ a : ℂ, (ellS a).coeff 0 = (bilatT a 0).coeff 0 := fun a ↦ by
      rw [coeff_ellS_eq_sum a le_rfl]; simp [bilatT, sgnHalf]
    have hcM : ∀ a : ℂ, (ellM a).coeff 0 = 0 := fun a ↦ by
      rw [coeff_ellM_eq_sum a le_rfl]; simp
    have ht := congrArg (PowerSeries.coeff 0) (bilatT_triple huvw (m := 0) (n := 0) (k := 0) rfl
      (fun _ ↦ hu) (fun _ ↦ hv) (fun _ ↦ hw))
    simp only [map_add, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_C] at ht ⊢
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcS, hcM]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using ht
  | succ d =>
    set N := d + 1; have hN : 0 < N := Nat.succ_pos d
    set M := 2 * N
    set H : Finset (ℤ × ℤ) :=
      ((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)).filter
        fun p ↦ -(p.1 + p.2) ∈ Finset.Icc (-(M : ℤ)) M
    have hsum0 : ∑ p ∈ H,
        ((bilatT u p.1 * bilatT v p.2).coeff N + (bilatT v p.2 * bilatT w (-(p.1 + p.2))).coeff N +
          (bilatT w (-(p.1 + p.2)) * bilatT u p.1).coeff N) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have h := congrArg (PowerSeries.coeff N)
        (bilatT_triple huvw (m := p.1) (n := p.2) (k := -(p.1 + p.2)) (by ring)
          (fun _ ↦ hu) (fun _ ↦ hv) (fun _ ↦ hw))
      simp only [map_add, PowerSeries.coeff_C, ite_eq_right hN.ne'] at h; exact h
    have hrot1 : ∑ p ∈ H, (bilatT v p.2 * bilatT w (-(p.1 + p.2))).coeff N =
        ∑ p ∈ H, (bilatT v p.1 * bilatT w p.2).coeff N :=
      Finset.sum_bij (fun p _ ↦ (p.2, -(p.1 + p.2)))
        (fun p hp ↦ by simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega)
        (fun p₁ _ p₂ _ h ↦ by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
          exact Prod.ext (by omega) h1)
        (fun q hq ↦ ⟨(-(q.1 + q.2), q.1),
          by simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢; omega,
          Prod.ext rfl (by ring)⟩)
        (fun _ _ ↦ rfl)
    have hrot2 : ∑ p ∈ H, (bilatT w (-(p.1 + p.2)) * bilatT u p.1).coeff N =
        ∑ p ∈ H, (bilatT w p.1 * bilatT u p.2).coeff N :=
      Finset.sum_bij (fun p _ ↦ (-(p.1 + p.2), p.1))
        (fun p hp ↦ by simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega)
        (fun p₁ _ p₂ _ h ↦ by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
          exact Prod.ext h2 (by omega))
        (fun q hq ↦ ⟨(q.2, -(q.1 + q.2)),
          by simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢; omega,
          Prod.ext (by ring) rfl⟩)
        (fun _ _ ↦ rfl)
    have h1 := sum_hex_bilatT_mul u v hN
    have h2 := sum_hex_bilatT_mul v w hN
    have h3 := sum_hex_bilatT_mul w u hN
    dsimp only at h1 h2 h3
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrot1, hrot2, h1, h2, h3] at hsum0
    simp only [map_add, PowerSeries.coeff_C, ite_eq_right hN.ne', zero_add]
    linear_combination hsum0

private lemma ellS_inv {u : ℂ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) : ellS u⁻¹ = -ellS u := by
  ext d; rw [map_neg, coeff_ellS_eq_sum u⁻¹ le_rfl, coeff_ellS_eq_sum u le_rfl, ← Finset.sum_neg_distrib]
  exact Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun m hm ↦ ⟨-m, by simp only [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩)
    (fun m _ ↦ by rw [bilatA_neg hu0 hu1, map_neg, neg_neg])

private lemma ellM_inv {u : ℂ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) : ellM u⁻¹ = ellM u := by
  ext d; rw [coeff_ellM_eq_sum u⁻¹ le_rfl, coeff_ellM_eq_sum u le_rfl]
  exact Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun m hm ↦ ⟨-m, by simp only [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩)
    (fun m _ ↦ by rw [bilatA_neg hu0 hu1, map_neg, Int.cast_neg]; ring)

private theorem ellS_sq {u : ℂ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    ellS u ^ 2 = PowerSeries.C (1 / 4 : ℂ) + ellD u - (2 : ℂ) • ellE - (2 : ℂ) • ellM u := by
  have hu1' : u⁻¹ ≠ 1 := fun h ↦ hu1 (inv_eq_one.mp h)
  have hDord : ∀ n k, k < n → ((geomC u (n + 1) + geomC u (n + 1) ^ 2) +
      (geomC u⁻¹ (n + 1) + geomC u⁻¹ (n + 1) ^ 2)).coeff k = 0 := fun n k hk ↦ by
    have hg1 : ∀ j ≤ k, (geomC u (n + 1)).coeff j = 0 := fun j hj ↦
      coeff_geomC_eq_zero_of_lt u (by omega) (by omega)
    have hg2 : ∀ j ≤ k, (geomC u⁻¹ (n + 1)).coeff j = 0 := fun j hj ↦
      coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega)
    rw [map_add, map_add, map_add, hg1 k le_rfl, hg2 k le_rfl, sq, sq,
      coeff_mul_eq_zero_of_right_forall_le hg1, coeff_mul_eq_zero_of_right_forall_le hg2]; ring
  ext d; cases d with
  | zero =>
    have hcS : (ellS u).coeff 0 = (1 + u) / (2 * (1 - u)) := by
      rw [coeff_ellS_eq_sum u le_rfl]; simp [bilatA]
    have hcD : (ellD u).coeff 0 = u / (1 - u) ^ 2 := by
      rw [ellD, map_add, PowerSeries.coeff_C, ite_eq_left rfl, coeff_psSum_eq_sum_of_ge (N := 0) hDord
        (fun n _ ↦ by
          have hg1 : ∀ j ≤ 0, (geomC u (n + 1)).coeff j = 0 := fun j hj ↦
            coeff_geomC_eq_zero_of_lt u (by omega) (by omega)
          have hg2 : ∀ j ≤ 0, (geomC u⁻¹ (n + 1)).coeff j = 0 := fun j hj ↦
            coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega)
          rw [map_add, map_add, map_add, hg1 0 le_rfl, hg2 0 le_rfl, sq, sq,
            coeff_mul_eq_zero_of_right_forall_le hg1, coeff_mul_eq_zero_of_right_forall_le hg2]; ring),
        Finset.range_zero, Finset.sum_empty, add_zero]
    have hcE : ellE.coeff 0 = 0 := by
      rw [ellE, coeff_psSum_eq_sum_of_ge (N := 0)
        (fun n k hk ↦ by rw [map_smul, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), smul_zero])
        (fun n _ ↦ by rw [map_smul, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), smul_zero])]
      simp
    have hcM : (ellM u).coeff 0 = 0 := by rw [coeff_ellM_eq_sum u le_rfl]; simp
    have hne : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    simp only [sq, map_sub, map_add, map_smul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      PowerSeries.constantCoeff_C, smul_eq_mul]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hcS, hcD, hcE, hcM]
    field_simp [hne]; ring
  | succ d =>
    set N := d + 1; have hN : 0 < N := Nat.succ_pos d
    set M := 2 * N
    set H : Finset (ℤ × ℤ) :=
      ((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)).filter
        fun p ↦ -(p.1 + p.2) ∈ Finset.Icc (-(M : ℤ)) M
    set H' : Finset (ℤ × ℤ) := H.filter fun p ↦ p.1 + p.2 ≠ 0
    have hsum0 : ∑ p ∈ H',
        ((bilatT u p.1 * bilatT u⁻¹ p.2).coeff N +
          (bilatT u⁻¹ p.2 * bilatT 1 (-(p.1 + p.2))).coeff N +
          (bilatT 1 (-(p.1 + p.2)) * bilatT u p.1).coeff N) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [H', Finset.mem_filter] at hp
      have h := congrArg (PowerSeries.coeff N)
        (bilatT_triple (u := u) (v := u⁻¹) (w := 1) (by field_simp [hu0])
          (m := p.1) (n := p.2) (k := -(p.1 + p.2)) (by ring)
          (fun _ ↦ hu1) (fun _ ↦ hu1') (fun hk ↦ absurd (by omega) hp.2))
      simp only [map_add, PowerSeries.coeff_C, ite_eq_right hN.ne'] at h; exact h
    have hdiag_split : ∑ p ∈ H', (bilatT u p.1 * bilatT u⁻¹ p.2).coeff N =
        (∑ p ∈ H, (bilatT u p.1 * bilatT u⁻¹ p.2).coeff N) -
          ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (bilatT u m * bilatT u⁻¹ (-m)).coeff N := by
      have hH_eq : H = H' ∪ (Finset.Icc (-(M : ℤ)) M).image (fun m ↦ (m, -m)) := by
        ext p; simp only [H', H, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          Finset.mem_product, Finset.mem_Icc]
        constructor
        · intro hp; by_cases h0 : p.1 + p.2 = 0
          · exact Or.inr ⟨p.1, hp.1.1, Prod.ext rfl (by omega)⟩
          · exact Or.inl ⟨hp, h0⟩
        · rintro (⟨hp, _⟩ | ⟨m, hm, rfl⟩)
          · exact hp
          · exact ⟨⟨hm, by omega⟩, by omega⟩
      have hdisj : Disjoint H' ((Finset.Icc (-(M : ℤ)) M).image (fun m ↦ (m, -m))) :=
        Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
          simp only [H', Finset.mem_filter, Finset.mem_image] at hp1 hp2
          obtain ⟨m, _, rfl⟩ := hp2; exact hp1.2 (by ring)
      have hsumH := Finset.sum_union hdisj (f := fun p : ℤ × ℤ ↦ (bilatT u p.1 * bilatT u⁻¹ p.2).coeff N)
      rw [← hH_eq, Finset.sum_image (fun a _ b _ h ↦ congrArg Prod.fst h)] at hsumH
      linear_combination -hsumH
    have hdiag : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (bilatT u m * bilatT u⁻¹ (-m)).coeff N = -(ellD u).coeff N := by
      have hterm : ∀ m : ℤ, (bilatT u m * bilatT u⁻¹ (-m)).coeff N = -(bilatT u m ^ 2).coeff N := fun m ↦ by
        rw [bilatT_neg (inv_ne_zero hu0) hu1', inv_inv, mul_neg, sq, map_neg]
      simp only [hterm, Finset.sum_neg_distrib, neg_inj]
      have hsq_pos : ∀ m : ℕ, 0 < m → (bilatT u m ^ 2).coeff N = (geomC u m + geomC u m ^ 2).coeff N := fun m hm ↦ by
        have h : bilatT u m ^ 2 = PowerSeries.C (1 / 4 : ℂ) + geomC u m + geomC u m ^ 2 := by
          unfold bilatT bilatA sgnHalf
          simp only [ite_eq_left (Int.natCast_pos.mpr hm), Int.toNat_natCast]
          have h1 : PowerSeries.C (1 / 2 : ℂ) ^ 2 = PowerSeries.C (1 / 4 : ℂ) := by
            rw [sq, ← map_mul]; norm_num
          have h2 : (2 : ℂ⟦X⟧) * PowerSeries.C (1 / 2 : ℂ) = 1 := by
            rw [← C_two, ← map_mul]; norm_num
          linear_combination h1 + geomC u m * h2
        rw [h, map_add, map_add, PowerSeries.coeff_C, ite_eq_right hN.ne', zero_add, map_add]
      have hsq_neg : ∀ m : ℕ, 0 < m → (bilatT u (-(m : ℤ)) ^ 2).coeff N = (geomC u⁻¹ m + geomC u⁻¹ m ^ 2).coeff N := fun m hm ↦ by
        have h : bilatT u (-(m : ℤ)) ^ 2 = PowerSeries.C (1 / 4 : ℂ) + geomC u⁻¹ m + geomC u⁻¹ m ^ 2 := by
          unfold bilatT bilatA sgnHalf
          simp only [ite_eq_right (by omega : ¬ 0 < -(m : ℤ)), ite_eq_left (by omega : -(m : ℤ) < 0),
            neg_neg, Int.toNat_natCast]
          have h1 : PowerSeries.C (-(1 / 2 : ℂ)) ^ 2 = PowerSeries.C (1 / 4 : ℂ) := by
            rw [sq, ← map_mul]; norm_num
          have h2 : (2 : ℂ⟦X⟧) * PowerSeries.C (-(1 / 2 : ℂ)) = -1 := by
            rw [← C_two, ← map_mul]; norm_num
          linear_combination h1 - geomC u⁻¹ m * h2
        rw [h, map_add, map_add, PowerSeries.coeff_C, ite_eq_right hN.ne', zero_add, map_add]
      have hsplit : Finset.Icc (-(M : ℤ)) M = Finset.Icc (-(M : ℤ)) (-1) ∪ ({0} ∪ Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hx hy; omega),
        Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
          simp only [Finset.mem_Icc, Finset.mem_singleton] at hx hy; omega),
        Finset.sum_singleton]
      have h0 : (bilatT u 0 ^ 2).coeff N = 0 := by
        unfold bilatT bilatA sgnHalf
        simp only [lt_self_iff_false, ↓reduceIte, map_zero, zero_add, sq, ← map_mul,
          PowerSeries.coeff_C, ite_eq_right hN.ne']
      have hpos : ∑ m ∈ Finset.Icc (1 : ℤ) M, (bilatT u m ^ 2).coeff N =
          ∑ m ∈ Finset.range M, (geomC u (m + 1) + geomC u (m + 1) ^ 2).coeff N :=
        Finset.sum_bij (fun m _ ↦ (m - 1).toNat)
          (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
          (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
          (fun k hk ↦ ⟨(k : ℤ) + 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
          (fun m hm ↦ by
            simp only [Finset.mem_Icc] at hm
            conv_lhs => rw [show m = (((m - 1).toNat + 1 : ℕ) : ℤ) by omega]
            exact hsq_pos _ (by omega))
      have hneg : ∑ m ∈ Finset.Icc (-(M : ℤ)) (-1), (bilatT u m ^ 2).coeff N =
          ∑ m ∈ Finset.range M, (geomC u⁻¹ (m + 1) + geomC u⁻¹ (m + 1) ^ 2).coeff N :=
        Finset.sum_bij (fun m _ ↦ (-m - 1).toNat)
          (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
          (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
          (fun k hk ↦ ⟨-((k : ℤ) + 1), by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
          (fun m hm ↦ by
            simp only [Finset.mem_Icc] at hm
            conv_lhs => rw [show m = -((((-m - 1).toNat + 1 : ℕ) : ℤ)) by omega]
            exact hsq_neg _ (by omega))
      rw [h0, zero_add, hpos, hneg, ← Finset.sum_add_distrib, ellD, map_add, PowerSeries.coeff_C,
        ite_eq_right hN.ne', zero_add, coeff_psSum_eq_sum_of_ge (N := M) hDord
          (fun n hn ↦ hDord n N (by omega))]
      exact Finset.sum_congr rfl fun m _ ↦ by simp only [map_add]; ring
    have hcross : ∀ a : ℂ,
        ∑ p ∈ H.filter (fun p ↦ p.2 ≠ 0), (bilatT a p.1 * bilatT 1 p.2).coeff N =
          -(1 / 2 : ℂ) * (ellM a).coeff N - ellE.coeff N := by
      intro a
      simp only [coeff_bilatT_mul_of_pos a 1 hN, Finset.sum_add_distrib]
      have hA : ∑ p ∈ H.filter (fun p ↦ p.2 ≠ 0), (bilatA a p.1 * bilatA 1 p.2).coeff N = 0 := by
        have hsub : ((Finset.Icc (-(N : ℤ)) N) ×ˢ ((Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0))) ⊆
            H.filter (fun p ↦ p.2 ≠ 0) := by
          intro p hp; simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, M] at hp ⊢; omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_product]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          have hodd : ∀ k : ℤ, k ≠ 0 → bilatA 1 (-k) = -bilatA 1 k := fun k hk ↦ by
            unfold bilatA; rcases lt_trichotomy k 0 with h | rfl | h
            · rw [ite_eq_left (by omega : 0 < -k), ite_eq_right (by omega : ¬ 0 < k), ite_eq_left h, inv_one, neg_neg]
            · exact absurd rfl hk
            · rw [ite_eq_right (by omega : ¬ 0 < -k), ite_eq_left (by omega : -k < 0), ite_eq_left h, inv_one, neg_neg]
          have hsum_neg : ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0), (bilatA a m * bilatA 1 k).coeff N =
              ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0), (bilatA a m * bilatA 1 (-k)).coeff N :=
            Finset.sum_bij (fun k _ ↦ -k)
              (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega)
              (fun _ _ _ _ h ↦ neg_inj.mp h)
              (fun k hk ↦ ⟨-k, by simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩)
              (fun k _ ↦ by rw [neg_neg])
          have hneg2 : ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0), (bilatA a m * bilatA 1 (-k)).coeff N =
              -(∑ k ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0), (bilatA a m * bilatA 1 k).coeff N) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun k hk ↦ by
              rw [hodd k (Finset.mem_filter.mp hk).2, mul_neg, map_neg]
          rw [hneg2] at hsum_neg
          exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination hsum_neg)).resolve_left (by norm_num)
        · intro p hp hnot
          rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun kl hkl ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hnot
          by_cases h1 : N < p.1.natAbs
          · rw [coeff_bilatA_eq_zero_of_lt a (by omega : kl.1 < p.1.natAbs), zero_mul]
          · rw [coeff_bilatA_eq_zero_of_lt 1 (by omega : kl.2 < p.2.natAbs), mul_zero]
      have hB : ∑ p ∈ H.filter (fun p ↦ p.2 ≠ 0), sgnHalf p.2 * (bilatA a p.1).coeff N =
          -(1 / 2 : ℂ) * (ellM a).coeff N := by
        have heq : ∑ p ∈ H.filter (fun p ↦ p.2 ≠ 0), sgnHalf p.2 * (bilatA a p.1).coeff N =
            ∑ p ∈ H, sgnHalf p.2 * (bilatA a p.1).coeff N :=
          Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ by
            have hp2 : p.2 = 0 := by by_contra h; exact hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
            simp [hp2, sgnHalf]
        rw [heq]
        have hfib : ∑ p ∈ H, sgnHalf p.2 * (bilatA a p.1).coeff N =
            ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
              (∑ n ∈ (Finset.Icc (-(M : ℤ)) M).filter (fun n ↦ -(m + n) ∈ Finset.Icc (-(M : ℤ)) M), sgnHalf n) *
                (bilatA a m).coeff N := by
          simp only [H, Finset.sum_filter, Finset.sum_product, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
        rw [hfib, coeff_ellM_eq_sum a (by omega : N ≤ M), Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [Finset.mem_Icc] at hm; rw [sum_sgnHalf_hex (by omega : m.natAbs ≤ M)]; ring
      have hC : ∑ p ∈ H.filter (fun p ↦ p.2 ≠ 0), sgnHalf p.1 * (bilatA 1 p.2).coeff N = -ellE.coeff N := by
        have hfib : ∑ p ∈ H.filter (fun p ↦ p.2 ≠ 0), sgnHalf p.1 * (bilatA 1 p.2).coeff N =
            ∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter (· ≠ 0),
              (∑ m ∈ (Finset.Icc (-(M : ℤ)) M).filter (fun m ↦ -(k + m) ∈ Finset.Icc (-(M : ℤ)) M), sgnHalf m) *
                (bilatA 1 k).coeff N := by
          simp only [H, Finset.filter_filter, Finset.sum_filter, Finset.sum_product_right, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk0 : k ≠ 0
          · rw [ite_eq_left hk0]; exact Finset.sum_congr rfl fun m _ ↦ by
              rw [add_comm m k]; by_cases hm : -(k + m) ∈ Finset.Icc (-(M : ℤ)) M <;> simp [hk0]
          · rw [ite_eq_right hk0]; exact Finset.sum_eq_zero fun m _ ↦ by simp [hk0]
        rw [hfib]
        have hsumE : ∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter (· ≠ 0),
            (-(k : ℂ) / 2) * (bilatA 1 k).coeff N = -ellE.coeff N := by
          have hstep : ∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter (· ≠ 0),
              (k : ℂ) * (bilatA 1 k).coeff N = 2 * ellE.coeff N := by
            have h0 : ∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter (· ≠ 0), (k : ℂ) * (bilatA 1 k).coeff N =
                (ellM 1).coeff N := by
              rw [coeff_ellM_eq_sum 1 (by omega : N ≤ M)]
              exact Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ by
                have hk0 : k = 0 := by by_contra h; exact hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
                simp [hk0]
            rw [h0, ellM, ellE,
              coeff_psSum_eq_sum_of_ge (N := M)
                (fun n k hk ↦ by rw [map_smul, map_add, inv_one, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), add_zero, smul_zero])
                (fun n hn ↦ by rw [map_smul, map_add, inv_one, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), add_zero, smul_zero]),
              coeff_psSum_eq_sum_of_ge (N := M)
                (fun n k hk ↦ by rw [map_smul, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), smul_zero])
                (fun n hn ↦ by rw [map_smul, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), smul_zero]),
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by simp [inv_one, map_add, smul_eq_mul]; ring
          have : ∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter (· ≠ 0), (-(k : ℂ) / 2) * (bilatA 1 k).coeff N =
              -(1 / 2 : ℂ) * ∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter (· ≠ 0), (k : ℂ) * (bilatA 1 k).coeff N := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this, hstep]; ring
        rw [← hsumE]
        exact Finset.sum_congr rfl fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk
          rw [sum_sgnHalf_hex (by omega : k.natAbs ≤ M)]
      rw [hA, hB, hC]; ring
    have hrot1 : ∑ p ∈ H', (bilatT u⁻¹ p.2 * bilatT 1 (-(p.1 + p.2))).coeff N =
        ∑ p ∈ H.filter (fun p ↦ p.2 ≠ 0), (bilatT u⁻¹ p.1 * bilatT 1 p.2).coeff N :=
      Finset.sum_bij (fun p _ ↦ (p.2, -(p.1 + p.2)))
        (fun p hp ↦ by simp only [H', H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega)
        (fun p₁ _ p₂ _ h ↦ by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
          exact Prod.ext (by omega) h1)
        (fun q hq ↦ ⟨(-(q.1 + q.2), q.1),
          by simp only [H', H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢; omega,
          Prod.ext rfl (by ring)⟩)
        (fun _ _ ↦ rfl)
    have hrot2 : ∑ p ∈ H', (bilatT 1 (-(p.1 + p.2)) * bilatT u p.1).coeff N =
        ∑ p ∈ H.filter (fun p ↦ p.2 ≠ 0), (bilatT u p.1 * bilatT 1 p.2).coeff N :=
      Finset.sum_bij (fun p _ ↦ (p.1, -(p.1 + p.2)))
        (fun p hp ↦ by simp only [H', H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega)
        (fun p₁ _ p₂ _ h ↦ by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
          exact Prod.ext h1 (by omega))
        (fun q hq ↦ ⟨(q.1, -(q.1 + q.2)),
          by simp only [H', H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢; omega,
          Prod.ext rfl (by ring)⟩)
        (fun _ _ ↦ by rw [mul_comm])
    have hhex := sum_hex_bilatT_mul u u⁻¹ hN
    dsimp only at hhex
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hdiag_split, hhex, hdiag,
      hrot1, hrot2, hcross u⁻¹, hcross u, ellS_inv hu0 hu1, ellM_inv hu0 hu1,
      mul_neg, map_neg] at hsum0
    simp only [map_sub, map_add, map_smul, PowerSeries.coeff_C, ite_eq_right hN.ne', zero_add,
      smul_eq_mul, sq]
    linear_combination -hsum0

/-- **Master Cyclic Cotangent Square Identity**: for any `u, v, w ∈ ℂ \ {1}` with `u * v * w = 1`,
`(S(u) + S(v) + S(w))² = 1/4 + D(u) + D(v) + D(w) - 6 E`. -/
theorem ellS_cyclic_sq {u v w : ℂ} (huvw : u * v * w = 1)
    (hu : u ≠ 1) (hv : v ≠ 1) (hw : w ≠ 1) :
    (ellS u + ellS v + ellS w) ^ 2 =
      PowerSeries.C (1 / 4 : ℂ) + ellD u + ellD v + ellD w - (6 : ℂ) • ellE := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, zero_mul, zero_mul] at huvw; exact zero_ne_one huvw
  have hv0 : v ≠ 0 := fun h ↦ by rw [h, mul_zero, zero_mul] at huvw; exact zero_ne_one huvw
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, mul_zero] at huvw; exact zero_ne_one huvw
  have h1 := ellS_sq hu0 hu; have h2 := ellS_sq hv0 hv; have h3 := ellS_sq hw0 hw
  have htr := ellS_triple huvw hu hv hw
  have hc : (3 : ℂ⟦X⟧) * PowerSeries.C (1 / 4 : ℂ) + (2 : ℂ⟦X⟧) * PowerSeries.C (-(1 / 4 : ℂ)) =
      PowerSeries.C (1 / 4 : ℂ) := by
    rw [← C_three, ← C_two, ← map_mul, ← map_mul, ← map_add]; norm_num
  have hsm2 : ∀ f : ℂ⟦X⟧, (2 : ℂ) • f = (2 : ℂ⟦X⟧) * f := fun f ↦ by
    ext n; simp [map_smul, smul_eq_mul]
  have hsm6 : (6 : ℂ) • ellE = (6 : ℂ⟦X⟧) * ellE := by
    ext n; simp [map_smul, smul_eq_mul]
  rw [hsm2, hsm2] at h1 h2 h3; rw [hsm6]
  linear_combination h1 + h2 + h3 + 2 * htr + hc

lemma coeff_ellS_zero (u : ℂ) : (ellS u).coeff 0 = (1 + u) / (2 * (1 - u)) := by
  rw [coeff_ellS_eq_sum u le_rfl]; simp [bilatA]

lemma coeff_ellS_pos (u : ℂ) {d : ℕ} (hd : 0 < d) :
    (ellS u).coeff d = ∑ k ∈ d.divisors, (u ^ k - u⁻¹ ^ k) := by
  rw [ellS, map_add, PowerSeries.coeff_C, ite_eq_right hd.ne', zero_add,
    coeff_psSum_eq_sum_of_ge (N := d)
      (fun n k hk ↦ by rw [map_sub, coeff_geomC_eq_zero_of_lt u (by omega) (by omega),
        coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), sub_self])
      (fun n hn ↦ by rw [map_sub, coeff_geomC_eq_zero_of_lt u (by omega) (by omega),
        coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), sub_self])]
  have hsub : ∑ m ∈ Finset.range d, (geomC u (m + 1) - geomC u⁻¹ (m + 1)).coeff d =
      ∑ m ∈ (Finset.range d).filter (fun m ↦ (m + 1) ∣ d), (u ^ (d / (m + 1)) - u⁻¹ ^ (d / (m + 1))) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_sub, coeff_geomC u (by omega), coeff_geomC u⁻¹ (by omega)]
    by_cases hdiv : (m + 1) ∣ d
    · rw [ite_eq_left ⟨hd.ne', hdiv⟩, ite_eq_left ⟨hd.ne', hdiv⟩, ite_eq_left hdiv]
    · rw [ite_eq_right (fun h ↦ hdiv h.2), ite_eq_right (fun h ↦ hdiv h.2), ite_eq_right hdiv, sub_self]
  rw [hsub]
  exact Finset.sum_bij (fun m _ ↦ d / (m + 1))
    (fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm.2, hd.ne'⟩)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
      have h1 := Nat.mul_div_cancel' hm₁.2; have h2 := Nat.mul_div_cancel' hm₂.2; rw [h] at h1
      have hpos : 0 < d / (m₂ + 1) := Nat.div_pos (Nat.le_of_dvd hd hm₂.2) (by omega)
      have := Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm); omega)
    (fun k hk ↦ by
      obtain ⟨hkd, _⟩ := Nat.mem_divisors.mp hk
      have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkd hd
      have hqpos : 0 < d / k := Nat.div_pos (Nat.le_of_dvd hd hkd) hkpos
      refine ⟨d / k - 1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := Nat.div_le_self d k; omega,
          by rw [Nat.sub_add_cancel hqpos]; exact Nat.div_dvd_of_dvd hkd⟩
      · rw [Nat.sub_add_cancel hqpos]; exact Nat.div_div_self hkd hd.ne')
    (fun _ _ ↦ rfl)

lemma coeff_geomC_sq (u : ℂ) {m d : ℕ} (hm : 0 < m) :
    (geomC u m + geomC u m ^ 2).coeff d = if d ≠ 0 ∧ m ∣ d then ((d / m : ℕ) : ℂ) * u ^ (d / m) else 0 := by
  rw [map_add, sq, PowerSeries.coeff_mul, coeff_geomC u hm]
  by_cases h : d ≠ 0 ∧ m ∣ d
  · obtain ⟨hd0, ⟨q, rfl⟩⟩ := h
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun hq ↦ hd0 (by simp [hq])
    rw [ite_eq_left ⟨hd0, dvd_mul_right m q⟩, Nat.mul_div_cancel_left q hm]
    have hsum : ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (m * q), (geomC u m).coeff kl.1 * (geomC u m).coeff kl.2 =
        ((q - 1 : ℕ) : ℂ) * u ^ q := by
      have hfilt : ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (m * q), (geomC u m).coeff kl.1 * (geomC u m).coeff kl.2 =
          ∑ r ∈ Finset.Ico 1 q, u ^ q := by
        symm
        refine Finset.sum_bij_ne_zero (fun r _ _ ↦ (m * r, m * (q - r)))
          (fun r hr _ ↦ by
            simp only [Finset.mem_Ico] at hr
            rw [Finset.HasAntidiagonal.mem_antidiagonal, ← mul_add, Nat.add_sub_cancel' (le_of_lt hr.2)])
          (fun r₁ _ _ r₂ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hm (congrArg Prod.fst h))
          (fun kl hkl hne ↦ by
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
            rw [coeff_geomC u hm, coeff_geomC u hm] at hne
            have h1 : kl.1 ≠ 0 ∧ m ∣ kl.1 := by by_contra hc; exact hne (by rw [ite_eq_right hc, zero_mul])
            have h2 : kl.2 ≠ 0 ∧ m ∣ kl.2 := by by_contra hc; exact hne (by rw [ite_eq_right hc, mul_zero])
            obtain ⟨r, hr⟩ := h1.2; obtain ⟨s, hs⟩ := h2.2
            have hrs : r + s = q := Nat.eq_of_mul_eq_mul_left hm (by rw [mul_add, ← hr, ← hs, hkl])
            have hr0 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ h1.1 (by simp [hr, h0])
            have hs0 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 ↦ h2.1 (by simp [hs, h0])
            exact ⟨r, Finset.mem_Ico.mpr ⟨hr0, by omega⟩, by
              intro hz; rw [hr, hs, ite_eq_left ⟨mul_ne_zero hm.ne' (by omega), dvd_mul_right m r⟩,
                ite_eq_left ⟨mul_ne_zero hm.ne' (by omega), dvd_mul_right m s⟩,
                Nat.mul_div_cancel_left r hm, Nat.mul_div_cancel_left s hm, ← pow_add, hrs] at hne
              exact hne hz, Prod.ext hr.symm (by rw [show q - r = s by omega, hs])⟩)
          (fun r hr _ ↦ by
            simp only [Finset.mem_Ico] at hr
            rw [coeff_geomC u hm, coeff_geomC u hm,
              ite_eq_left ⟨mul_ne_zero hm.ne' (by omega), dvd_mul_right m r⟩,
              ite_eq_left ⟨mul_ne_zero hm.ne' (by omega), dvd_mul_right m (q - r)⟩,
              Nat.mul_div_cancel_left r hm, Nat.mul_div_cancel_left (q - r) hm, ← pow_add,
              Nat.add_sub_cancel' (le_of_lt hr.2)])
      rw [hfilt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hsum, ite_eq_left ⟨hd0, dvd_mul_right m q⟩]
    have hq1 : ((q - 1 : ℕ) : ℂ) + 1 = (q : ℂ) := by exact_mod_cast Nat.sub_add_cancel hq0
    linear_combination u ^ q * hq1
  · rw [ite_eq_right h, zero_add, ite_eq_right h]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [coeff_geomC u hm, coeff_geomC u hm]
    split_ifs with h1 h2
    · exact absurd ⟨by omega, by rw [← hkl]; exact dvd_add h1.2 h2.2⟩ h
    · simp
    · simp
    · simp

lemma coeff_ellD_zero (u : ℂ) : (ellD u).coeff 0 = u / (1 - u) ^ 2 := by
  rw [ellD, map_add, PowerSeries.coeff_C, ite_eq_left rfl,
    coeff_psSum_eq_sum_of_ge (N := 0)
      (fun n k hk ↦ by
        rw [map_add, coeff_geomC_sq u (by omega), coeff_geomC_sq u⁻¹ (by omega),
          ite_eq_right (fun h ↦ absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) h.2) (by omega)),
          ite_eq_right (fun h ↦ absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) h.2) (by omega)), add_zero])
      (fun n _ ↦ by rw [map_add, coeff_geomC_sq u (by omega), coeff_geomC_sq u⁻¹ (by omega)]; simp),
    Finset.range_zero, Finset.sum_empty, add_zero]

lemma coeff_ellD_pos (u : ℂ) {d : ℕ} (hd : 0 < d) :
    (ellD u).coeff d = ∑ k ∈ d.divisors, (k : ℂ) * (u ^ k + u⁻¹ ^ k) := by
  rw [ellD, map_add, PowerSeries.coeff_C, ite_eq_right hd.ne', zero_add,
    coeff_psSum_eq_sum_of_ge (N := d)
      (fun n k hk ↦ by
        rw [map_add, coeff_geomC_sq u (by omega), coeff_geomC_sq u⁻¹ (by omega),
          ite_eq_right (fun h ↦ absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) h.2) (by omega)),
          ite_eq_right (fun h ↦ absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) h.2) (by omega)), add_zero])
      (fun n hn ↦ by
        rw [map_add, coeff_geomC_sq u (by omega), coeff_geomC_sq u⁻¹ (by omega),
          ite_eq_right (fun h ↦ absurd (Nat.le_of_dvd hd h.2) (by omega)),
          ite_eq_right (fun h ↦ absurd (Nat.le_of_dvd hd h.2) (by omega)), add_zero])]
  have hsub : ∑ m ∈ Finset.range d,
        ((geomC u (m + 1) + geomC u (m + 1) ^ 2) + (geomC u⁻¹ (m + 1) + geomC u⁻¹ (m + 1) ^ 2)).coeff d =
      ∑ m ∈ (Finset.range d).filter (fun m ↦ (m + 1) ∣ d),
        ((d / (m + 1) : ℕ) : ℂ) * (u ^ (d / (m + 1)) + u⁻¹ ^ (d / (m + 1))) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_add, coeff_geomC_sq u (by omega), coeff_geomC_sq u⁻¹ (by omega)]
    by_cases hdiv : (m + 1) ∣ d
    · rw [ite_eq_left ⟨hd.ne', hdiv⟩, ite_eq_left ⟨hd.ne', hdiv⟩, ite_eq_left hdiv]; ring
    · rw [ite_eq_right (fun h ↦ hdiv h.2), ite_eq_right (fun h ↦ hdiv h.2), ite_eq_right hdiv, add_zero]
  rw [hsub]
  exact Finset.sum_bij (fun m _ ↦ d / (m + 1))
    (fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm.2, hd.ne'⟩)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
      have h1 := Nat.mul_div_cancel' hm₁.2; have h2 := Nat.mul_div_cancel' hm₂.2; rw [h] at h1
      have hpos : 0 < d / (m₂ + 1) := Nat.div_pos (Nat.le_of_dvd hd hm₂.2) (by omega)
      have := Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm); omega)
    (fun k hk ↦ by
      obtain ⟨hkd, _⟩ := Nat.mem_divisors.mp hk
      have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkd hd
      have hqpos : 0 < d / k := Nat.div_pos (Nat.le_of_dvd hd hkd) hkpos
      refine ⟨d / k - 1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := Nat.div_le_self d k; omega,
          by rw [Nat.sub_add_cancel hqpos]; exact Nat.div_dvd_of_dvd hkd⟩
      · rw [Nat.sub_add_cancel hqpos]; exact Nat.div_div_self hkd hd.ne')
    (fun _ _ ↦ rfl)

lemma coeff_ellE_eq_sigma (d : ℕ) :
    ellE.coeff d = if d = 0 then 0 else ((ArithmeticFunction.sigma 1 d : ℕ) : ℂ) := by
  cases d with
  | zero =>
    rw [ite_eq_left rfl, ellE, coeff_psSum_eq_sum_of_ge (N := 0)
      (fun n k hk ↦ by rw [map_smul, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), smul_zero])
      (fun n _ ↦ by rw [map_smul, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), smul_zero])]
    simp
  | succ d =>
    set N := d + 1; have hN : 0 < N := Nat.succ_pos d
    rw [ite_eq_right hN.ne', ellE, coeff_psSum_eq_sum_of_ge (N := N)
        (fun n k hk ↦ by rw [map_smul, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), smul_zero])
        (fun n hn ↦ by rw [map_smul, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), smul_zero]),
      ArithmeticFunction.sigma_apply]
    simp only [pow_one, Nat.cast_sum]
    have hsub : ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℂ) • geomC 1 (m + 1)).coeff N =
        ∑ m ∈ (Finset.range N).filter (fun m ↦ (m + 1) ∣ N), ((m + 1 : ℕ) : ℂ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_eq_mul, coeff_geomC 1 (by omega), one_pow]
      by_cases hdiv : (m + 1) ∣ N
      · rw [ite_eq_left ⟨hN.ne', hdiv⟩, ite_eq_left hdiv, mul_one]
      · rw [ite_eq_right (fun h ↦ hdiv h.2), ite_eq_right hdiv, mul_zero]
    rw [hsub]
    exact Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hm; exact Nat.mem_divisors.mpr ⟨hm.2, hN.ne'⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ by
        obtain ⟨hkd, _⟩ := Nat.mem_divisors.mp hk
        have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkd hN
        exact ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hN hkd; omega),
          by rwa [Nat.sub_add_cancel hkpos]⟩, Nat.sub_add_cancel hkpos⟩)
      (fun _ _ ↦ rfl)

lemma eisensteinP_eq_one_sub_24_ellE : eisensteinP ℂ = 1 - (24 : ℂ) • ellE := by
  ext d; rw [eisensteinP, map_sub, map_sub, map_smul, map_smul, sigmaGen, PowerSeries.coeff_mk,
    coeff_ellE_eq_sigma]

lemma coeff_lambertProg_diag {r m d : ℕ} (hr : 0 < r) (hrm : r < m) :
    (lambertProg (R := ℂ) m r m r).coeff d =
      if d = 0 then 0 else ∑ k ∈ d.divisors, if k % m = r then (1 : ℂ) else 0 := by
  have hterm : ∀ n : ℕ, (X : ℂ⟦X⟧) ^ (m * n + r) *
      PowerSeries.invOfUnit (1 - (X : ℂ⟦X⟧) ^ (m * n + r)) 1 = geomC 1 (m * n + r) := fun n ↦ by
    simp [geomC]
  rw [lambertProg, psSum_congr hterm]
  have hord : ∀ n k, k < n → (geomC 1 (m * n + r)).coeff k = 0 := fun n k hk ↦
    coeff_geomC_eq_zero_of_lt 1 (by omega) (by nlinarith)
  cases d with
  | zero =>
    rw [ite_eq_left rfl, coeff_psSum_eq_sum_of_ge (N := 0) hord (fun n _ ↦ coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega))]
    simp
  | succ d =>
    set N := d + 1; have hN : 0 < N := Nat.succ_pos d
    rw [ite_eq_right hN.ne', coeff_psSum_eq_sum_of_ge (N := N) hord (fun n hn ↦
      coeff_geomC_eq_zero_of_lt 1 (by omega) (by nlinarith))]
    have hfilt : ∑ n ∈ Finset.range N, (geomC 1 (m * n + r)).coeff N =
        ∑ n ∈ (Finset.range N).filter (fun n ↦ (m * n + r) ∣ N), (1 : ℂ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [coeff_geomC 1 (by omega), one_pow]
      by_cases hdiv : (m * n + r) ∣ N
      · rw [ite_eq_left ⟨hN.ne', hdiv⟩, ite_eq_left hdiv]
      · rw [ite_eq_right (fun h ↦ hdiv h.2), ite_eq_right hdiv]
    rw [hfilt, ← Finset.sum_filter]
    exact Finset.sum_bij (fun n _ ↦ m * n + r)
      (fun n hn ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hn.2, hN.ne'⟩,
          by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]⟩)
      (fun n₁ _ n₂ _ h ↦ by nlinarith)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Nat.mem_divisors] at hk
        refine ⟨k / m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · have hle : k ≤ N := Nat.le_of_dvd hN hk.1.1
          have := Nat.div_add_mod k m; nlinarith
        · rw [← hk.2, Nat.div_add_mod k m]; exact hk.1.1
        · rw [← hk.2, Nat.div_add_mod k m])
      (fun _ _ ↦ rfl)

end LostNotebook.Wave3.SturmModular
