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
  exact (Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun n _ hnot ↦
    hN n (Nat.le_of_not_lt (by simpa using hnot))).symm

private lemma dvd_sub_self_iff {m n : ℕ} (h : m ≤ n) : m ∣ n - m ↔ m ∣ n :=
  ⟨fun ⟨t, ht⟩ ↦ ⟨t + 1, by rw [Nat.mul_succ]; omega⟩,
   fun ⟨t, ht⟩ ↦ match t with
     | 0 => ⟨0, by simp at ht; simp [show n - m = 0 by omega]⟩
     | t + 1 => ⟨t, by rw [Nat.mul_succ] at ht; omega⟩⟩

private lemma sum_Icc_neg_pos {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℤ → α) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f m =
      f 0 + ∑ k ∈ Finset.range M, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) =
        insert ((M : ℤ) + 1) (insert (-((M : ℤ) + 1)) (Finset.Icc (-(M : ℤ)) M)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ]
    ac_rfl

private lemma sum_range_dvd {α : Type*} [AddCommMonoid α] {d : ℕ} (hd : 0 < d) (f : ℕ → α) :
    ∑ m ∈ Finset.range d, (if (m + 1) ∣ d then f (m + 1) else 0) = ∑ k ∈ d.divisors, f k := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun m _ ↦ m + 1)
    (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hm; exact Nat.mem_divisors.mpr ⟨hm.2, hd.ne'⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ by
      obtain ⟨hkd, _⟩ := Nat.mem_divisors.mp hk
      have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkd hd
      exact ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hd hkd; omega),
        by rwa [Nat.sub_add_cancel hk0]⟩, Nat.sub_add_cancel hk0⟩)
    (fun _ _ ↦ rfl)

private lemma sum_range_dvd_div {α : Type*} [AddCommMonoid α] {d : ℕ} (hd : 0 < d) (f : ℕ → α) :
    ∑ m ∈ Finset.range d, (if (m + 1) ∣ d then f (d / (m + 1)) else 0) = ∑ k ∈ d.divisors, f k := by
  rw [sum_range_dvd hd (fun k ↦ f (d / k))]
  exact Finset.sum_bij (fun k _ ↦ d / k)
    (fun k hk ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hk).1, hd.ne'⟩)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      rw [← Nat.div_div_self (Nat.mem_divisors.mp hk₁).1 hd.ne', h,
        Nat.div_div_self (Nat.mem_divisors.mp hk₂).1 hd.ne'])
    (fun k hk ↦ ⟨d / k, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hk).1, hd.ne'⟩,
      Nat.div_div_self (Nat.mem_divisors.mp hk).1 hd.ne'⟩)
    (fun _ _ ↦ rfl)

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
    by_cases hle : m ≤ n
    · simp only [hle, ↓reduceIte, PowerSeries.coeff_mk]
      by_cases hnm : n = m
      · subst hnm; simp [hm.ne', Nat.div_self hm]
      · by_cases hdvd : m ∣ n
        · obtain ⟨q, rfl⟩ := hdvd
          have hq : 2 ≤ q := by rcases q with _ | _ | q <;> simp_all
          have hne1 : m * q ≠ 0 := by positivity
          have hlt : m < m * q := by nlinarith
          have hne2 : m * q - m ≠ 0 := by omega
          rw [ite_eq_left ⟨hne1, dvd_mul_right m q⟩,
            ite_eq_left ⟨hne2, (dvd_sub_self_iff hle).mpr (dvd_mul_right m q)⟩,
            ite_eq_right hnm, mul_zero, Nat.mul_div_cancel_left q hm,
            show (m * q - m) / m = q - 1 by rw [show m * q - m = m * (q - 1) by rw [Nat.mul_sub_one],
              Nat.mul_div_cancel_left _ hm],
            ← pow_succ', show q - 1 + 1 = q by omega, sub_self]
        · simp [hdvd, dvd_sub_self_iff hle, hnm]
    · have hnd : ¬ (n ≠ 0 ∧ m ∣ n) := fun ⟨hn0, hd⟩ ↦ hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd)
      simp [hle, hnd, show n ≠ m by omega]
  have heq : geomC u m = PowerSeries.mk fun n ↦ if n ≠ 0 ∧ m ∣ n then u ^ (n / m) else 0 :=
    (isUnit_of_constantCoeff_eq_one (constantCoeff_one_sub_C_X_pow u hm)).mul_left_cancel
      (by rw [mul_comm _ (geomC u m), geomC_mul_denom u hm, h1])
  rw [heq, PowerSeries.coeff_mk]

lemma coeff_geomC_eq_zero_of_lt (u : ℂ) {m d : ℕ} (hm : 0 < m) (hd : d < m) :
    (geomC u m).coeff d = 0 := by
  rw [coeff_geomC u hm, ite_eq_right]; rintro ⟨hd0, hdiv⟩
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdiv) (not_le_of_gt hd)

lemma coeff_geomC_sq (u : ℂ) {m d : ℕ} (hm : 0 < m) :
    (geomC u m + geomC u m ^ 2).coeff d = if d ≠ 0 ∧ m ∣ d then ((d / m : ℕ) : ℂ) * u ^ (d / m) else 0 := by
  have hrel : (1 - PowerSeries.C u * (X : ℂ⟦X⟧) ^ m) * (geomC u m + geomC u m ^ 2) = geomC u m := by
    linear_combination geomC u m * geomC_mul_denom u hm
  have h1 : (1 - PowerSeries.C u * (X : ℂ⟦X⟧) ^ m) *
      (PowerSeries.mk fun n ↦ if n ≠ 0 ∧ m ∣ n then ((n / m : ℕ) : ℂ) * u ^ (n / m) else 0) = geomC u m := by
    ext n
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_mk, coeff_geomC u hm]
    by_cases hle : m ≤ n
    · simp only [hle, ↓reduceIte, PowerSeries.coeff_mk]
      by_cases h : m ∣ n
      · obtain ⟨q, rfl⟩ := h
        have hq : 1 ≤ q := by rcases q with _ | q <;> [simp_all; omega]
        by_cases hq1 : q = 1
        · subst hq1; simp [hm.ne', Nat.div_self hm]
        · have hq2 : 2 ≤ q := by omega
          have hne1 : m * q ≠ 0 := by positivity
          have hlt : m < m * q := by nlinarith
          have hne2 : m * q - m ≠ 0 := by omega
          rw [ite_eq_left ⟨hne1, dvd_mul_right m q⟩,
            ite_eq_left ⟨hne2, (dvd_sub_self_iff hle).mpr (dvd_mul_right m q)⟩,
            ite_eq_left ⟨hne1, dvd_mul_right m q⟩,
            Nat.mul_div_cancel_left q hm,
            show (m * q - m) / m = q - 1 by rw [show m * q - m = m * (q - 1) by rw [Nat.mul_sub_one],
              Nat.mul_div_cancel_left _ hm], Nat.cast_sub hq, Nat.cast_one]
          have hpow : u * u ^ (q - 1) = u ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq]
          linear_combination -((q : ℂ) - 1) * hpow
      · simp [h, dvd_sub_self_iff hle]
    · have hnd : ¬ (n ≠ 0 ∧ m ∣ n) := fun ⟨hn0, hd⟩ ↦ hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd)
      simp [hle, hnd]
  have heq := (isUnit_of_constantCoeff_eq_one (constantCoeff_one_sub_C_X_pow u hm)).mul_left_cancel
    (hrel.trans h1.symm)
  rw [heq, PowerSeries.coeff_mk]

private lemma coeff_geomC_sq_eq_zero_of_lt (u : ℂ) {m d : ℕ} (hm : 0 < m) (hd : d < m) :
    (geomC u m + geomC u m ^ 2).coeff d = 0 := by
  rw [coeff_geomC_sq u hm, ite_eq_right]; rintro ⟨hd0, hdiv⟩
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdiv) (not_le_of_gt hd)

private noncomputable def sgnHalf (m : ℤ) : ℂ :=
  if 0 < m then (1 / 2 : ℂ) else if m < 0 then -(1 / 2 : ℂ) else 0

private lemma sgnHalf_neg (m : ℤ) : sgnHalf (-m) = -sgnHalf m := by
  unfold sgnHalf; split_ifs <;> first | omega | ring

private lemma sum_sgnHalf_hex {M : ℕ} {m : ℤ} (hm : m.natAbs ≤ M) :
    ∑ n ∈ (Finset.Icc (-(M : ℤ)) M).filter (fun n ↦ -(m + n) ∈ Finset.Icc (-(M : ℤ)) M), sgnHalf n =
      -(m : ℂ) / 2 := by
  have haux : ∀ (a b : ℤ), 0 ≤ a → 0 ≤ b →
      ∑ n ∈ Finset.Icc (-a) b, sgnHalf n = ((b : ℂ) - (a : ℂ)) / 2 := by
    intro a b ha hb; lift a to ℕ using ha; lift b to ℕ using hb
    have h1 : ∀ k : ℕ, ∑ n ∈ Finset.Icc (-(k : ℤ)) 0, sgnHalf n = -(k : ℂ) / 2 := fun k ↦ by
      induction k with
      | zero => simp [sgnHalf]
      | succ k ih =>
        rw [show Finset.Icc (-((k + 1 : ℕ) : ℤ)) 0 = insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) 0) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        simp only [sgnHalf, show ¬ (0 : ℤ) < -((k + 1 : ℕ) : ℤ) by omega, ↓reduceIte,
          show -((k + 1 : ℕ) : ℤ) < 0 by omega]; push_cast; ring
    have h2 : ∀ k : ℕ, ∑ n ∈ Finset.Icc (1 : ℤ) k, sgnHalf n = (k : ℂ) / 2 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show Finset.Icc (1 : ℤ) (k + 1 : ℕ) = insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) k) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        simp only [sgnHalf, show (0 : ℤ) < ((k + 1 : ℕ) : ℤ) by omega, ↓reduceIte]; push_cast; ring
    rw [show Finset.Icc (-(a : ℤ)) b = Finset.Icc (-(a : ℤ)) 0 ∪ Finset.Icc 1 b by
          ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by simp only [Finset.mem_Icc] at hx hy; omega),
        h1 a, h2 b]; push_cast; ring
  by_cases hm0 : 0 ≤ m
  · rw [show (Finset.Icc (-(M : ℤ)) M).filter (fun n ↦ -(m + n) ∈ Finset.Icc (-(M : ℤ)) M) =
        Finset.Icc (-(M : ℤ)) (M - m) by ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
      haux M (M - m) (Int.natCast_nonneg M) (by omega)]; push_cast; ring
  · rw [show (Finset.Icc (-(M : ℤ)) M).filter (fun n ↦ -(m + n) ∈ Finset.Icc (-(M : ℤ)) M) =
        Finset.Icc (-(M + m)) M by ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
      haux (M + m) M (by omega) (Int.natCast_nonneg M)]; push_cast; ring

private noncomputable def bilatA (u : ℂ) (m : ℤ) : ℂ⟦X⟧ :=
  if 0 < m then geomC u m.toNat
  else if m < 0 then -geomC u⁻¹ (-m).toNat
  else PowerSeries.C ((1 + u) / (2 * (1 - u)))

private noncomputable def bilatT (u : ℂ) (m : ℤ) : ℂ⟦X⟧ :=
  PowerSeries.C (sgnHalf m) + bilatA u m

private lemma bilatA_neg {u : ℂ} (hu : u ≠ 0) (hu1 : u ≠ 1) (m : ℤ) :
    bilatA u (-m) = -bilatA u⁻¹ m := by
  unfold bilatA; rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [ite_eq_left (by omega : 0 < -m), ite_eq_right (by omega : ¬ 0 < m), ite_eq_left hm, inv_inv, neg_neg]
  · simp only [neg_zero, lt_self_iff_false, ↓reduceIte, ← map_neg]; congr 1
    have h1 : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    have h2 : (1 : ℂ) - u⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ hu1 (inv_eq_one.mp h.symm)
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
  · simp only [lt_self_iff_false, ↓reduceIte, PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.constantCoeff_C, isUnit_iff_ne_zero]
    exact sub_ne_zero.mpr (h rfl).symm
  · rw [ite_eq_left hm]
    exact isUnit_of_constantCoeff_eq_one (constantCoeff_one_sub_C_X_pow u (by omega))

private lemma two_mul_bilatD_mul_bilatT {u : ℂ} {m : ℤ} (h : m = 0 → u ≠ 1) :
    (2 : ℂ⟦X⟧) * bilatD u m * bilatT u m = bilatN u m := by
  unfold bilatD bilatT bilatN bilatA sgnHalf
  have h2C : ∀ a : ℂ, (2 : ℂ⟦X⟧) * PowerSeries.C a = PowerSeries.C (2 * a) := fun a ↦ by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp only [ite_eq_right (by omega : ¬ 0 < m), ite_eq_left hm]
    have h2 : (2 : ℂ⟦X⟧) * PowerSeries.C (-(1 / 2 : ℂ)) = -1 := by rw [h2C]; norm_num
    linear_combination (1 - PowerSeries.C u⁻¹ * (X : ℂ⟦X⟧) ^ (-m).toNat) * h2 -
      2 * geomC_mul_denom u⁻¹ (m := (-m).toNat) (by omega)
  · simp only [lt_self_iff_false, ↓reduceIte, map_zero, zero_add]
    have hne : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr (h rfl).symm
    rw [h2C, ← map_mul]; congr 1; field_simp [hne]
  · simp only [ite_eq_left hm]
    have h2 : (2 : ℂ⟦X⟧) * PowerSeries.C (1 / 2 : ℂ) = 1 := by rw [h2C]; norm_num
    linear_combination (1 - PowerSeries.C u * (X : ℂ⟦X⟧) ^ m.toNat) * h2 +
      2 * geomC_mul_denom u (m := m.toNat) (by omega)

private lemma bilatT_triple {u v w : ℂ} (huvw : u * v * w = 1) {m n k : ℤ} (hmnk : m + n + k = 0)
    (hu : m = 0 → u ≠ 1) (hv : n = 0 → v ≠ 1) (hw : k = 0 → w ≠ 1) :
    bilatT u m * bilatT v n + bilatT v n * bilatT w k + bilatT w k * bilatT u m =
      PowerSeries.C (-(1 / 4 : ℂ)) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at huvw
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at huvw
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at huvw
  have h8 : IsUnit (8 : ℂ⟦X⟧) := by
    rw [← map_ofNat PowerSeries.C 8, PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]; norm_num
  apply (((h8.mul (isUnit_bilatD hu)).mul (isUnit_bilatD hv)).mul (isUnit_bilatD hw)).mul_left_cancel
  have h4 : (8 : ℂ⟦X⟧) * PowerSeries.C (-(1 / 4 : ℂ)) = -2 := by
    rw [← map_ofNat PowerSeries.C 8, ← map_mul, show (8 : ℂ) * -(1 / 4 : ℂ) = -(2 : ℂ) by norm_num,
      map_neg, map_ofNat]
  have hpol : ((8 : ℂ⟦X⟧) * bilatD u m * bilatD v n * bilatD w k) *
      (bilatT u m * bilatT v n + bilatT v n * bilatT w k + bilatT w k * bilatT u m -
        PowerSeries.C (-(1 / 4 : ℂ))) =
      ((bilatN u m + bilatD u m) * (bilatN v n + bilatD v n) * (bilatN w k + bilatD w k) -
       (bilatN u m - bilatD u m) * (bilatN v n - bilatD v n) * (bilatN w k - bilatD w k)) := by
    have hND : (bilatN u m + bilatD u m) * (bilatN v n + bilatD v n) * (bilatN w k + bilatD w k) -
        (bilatN u m - bilatD u m) * (bilatN v n - bilatD v n) * (bilatN w k - bilatD w k) =
        2 * (bilatN u m * bilatN v n * bilatD w k + bilatN v n * bilatN w k * bilatD u m +
          bilatN w k * bilatN u m * bilatD v n + bilatD u m * bilatD v n * bilatD w k) := by ring
    rw [hND, ← two_mul_bilatD_mul_bilatT hu, ← two_mul_bilatD_mul_bilatT hv, ← two_mul_bilatD_mul_bilatT hw]
    linear_combination -(bilatD u m * bilatD v n * bilatD w k) * h4
  rw [← sub_eq_zero, ← mul_sub, hpol, sub_eq_zero]
  have hsum : ∀ (a : ℂ) (j : ℤ),
      bilatN a j + bilatD a j = if 0 ≤ j then 2 else -(2 * PowerSeries.C a⁻¹ * (X : ℂ⟦X⟧) ^ (-j).toNat) := by
    intro a j; unfold bilatN bilatD; rcases lt_trichotomy j 0 with hj | rfl | hj
    · simp only [ite_eq_right (by omega : ¬ 0 < j), ite_eq_left hj, ite_eq_right (by omega : ¬ 0 ≤ j)]; ring
    · simp only [lt_self_iff_false, ↓reduceIte, le_refl, ← map_add]
      rw [show (1 + a) + (1 - a) = (2 : ℂ) by ring, map_ofNat]
    · simp only [ite_eq_left hj, ite_eq_left (by omega : 0 ≤ j)]; ring
  have hdif : ∀ (a : ℂ) (j : ℤ),
      bilatN a j - bilatD a j = if 0 ≤ j then 2 * PowerSeries.C a * (X : ℂ⟦X⟧) ^ j.toNat else -2 := by
    intro a j; unfold bilatN bilatD; rcases lt_trichotomy j 0 with hj | rfl | hj
    · simp only [ite_eq_right (by omega : ¬ 0 < j), ite_eq_left hj, ite_eq_right (by omega : ¬ 0 ≤ j)]; ring
    · simp only [lt_self_iff_false, ↓reduceIte, le_refl, Int.toNat_zero, pow_zero, mul_one]
      rw [← map_ofNat PowerSeries.C 2, ← map_sub, ← map_mul]; congr 1; ring
    · simp only [ite_eq_left hj, ite_eq_left (by omega : 0 ≤ j)]; ring
  have hC : ∀ a b : ℂ, PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) := fun _ _ ↦ (map_mul _ _ _).symm
  rw [hsum u m, hsum v n, hsum w k, hdif u m, hdif v n, hdif w k]
  split_ifs with hm hn hk
  · obtain ⟨rfl, rfl, rfl⟩ : m = 0 ∧ n = 0 ∧ k = 0 := by omega
    simp only [Int.toNat_zero, pow_zero, mul_one]
    have h1 : PowerSeries.C u * PowerSeries.C v * PowerSeries.C w = 1 := by rw [hC, hC, huvw, map_one]
    linear_combination -8 * h1
  · rw [show (-k).toNat = m.toNat + n.toNat by omega, pow_add,
      show PowerSeries.C w⁻¹ = PowerSeries.C u * PowerSeries.C v by rw [hC]; congr 1; field_simp [hw0]; linear_combination -huvw]; ring
  · rw [show (-n).toNat = m.toNat + k.toNat by omega, pow_add,
      show PowerSeries.C v⁻¹ = PowerSeries.C u * PowerSeries.C w by rw [hC]; congr 1; field_simp [hv0]; linear_combination -huvw]; ring
  · rw [show m.toNat = (-n).toNat + (-k).toNat by omega, pow_add,
      show PowerSeries.C u = PowerSeries.C v⁻¹ * PowerSeries.C w⁻¹ by rw [hC]; congr 1; field_simp [hv0, hw0]; linear_combination huvw]; ring
  · rw [show (-m).toNat = n.toNat + k.toNat by omega, pow_add,
      show PowerSeries.C u⁻¹ = PowerSeries.C v * PowerSeries.C w by rw [hC]; congr 1; field_simp [hu0]; linear_combination -huvw]; ring
  · rw [show n.toNat = (-m).toNat + (-k).toNat by omega, pow_add,
      show PowerSeries.C v = PowerSeries.C u⁻¹ * PowerSeries.C w⁻¹ by rw [hC]; congr 1; field_simp [hu0, hw0]; linear_combination huvw]; ring
  · rw [show k.toNat = (-m).toNat + (-n).toNat by omega, pow_add,
      show PowerSeries.C w = PowerSeries.C u⁻¹ * PowerSeries.C v⁻¹ by rw [hC]; congr 1; field_simp [hu0, hv0]; linear_combination huvw]; ring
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

private lemma bilatA_pos (u : ℂ) (k : ℕ) : bilatA u ((k : ℤ) + 1) = geomC u (k + 1) := by
  unfold bilatA; rw [ite_eq_left (by omega : (0 : ℤ) < k + 1), show ((k : ℤ) + 1).toNat = k + 1 by omega]

private lemma bilatA_neg_succ (u : ℂ) (k : ℕ) : bilatA u (-((k : ℤ) + 1)) = -geomC u⁻¹ (k + 1) := by
  unfold bilatA
  rw [ite_eq_right (by omega : ¬ (0 : ℤ) < -((k : ℤ) + 1)), ite_eq_left (by omega : -((k : ℤ) + 1) < 0),
    neg_neg, show ((k : ℤ) + 1).toNat = k + 1 by omega]

private lemma coeff_ellS_eq_sum (u : ℂ) {d M : ℕ} (hM : d ≤ M) :
    (ellS u).coeff d = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (bilatA u m).coeff d := by
  rw [ellS, map_add, coeff_psSum_eq_sum_of_ge (N := M)
    (fun n k hk ↦ by rw [map_sub, coeff_geomC_eq_zero_of_lt u (by omega) (by omega),
      coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), sub_self])
    (fun n hn ↦ by rw [map_sub, coeff_geomC_eq_zero_of_lt u (by omega) (by omega),
      coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), sub_self]),
    sum_Icc_neg_pos]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [bilatA_pos, bilatA_neg_succ, map_sub, map_neg]; ring

private lemma coeff_ellM_eq_sum (u : ℂ) {d M : ℕ} (hM : d ≤ M) :
    (ellM u).coeff d = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (m : ℂ) * (bilatA u m).coeff d := by
  rw [ellM, coeff_psSum_eq_sum_of_ge (N := M)
    (fun n k hk ↦ by rw [map_smul, map_add, coeff_geomC_eq_zero_of_lt u (by omega) (by omega),
      coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), add_zero, smul_zero])
    (fun n hn ↦ by rw [map_smul, map_add, coeff_geomC_eq_zero_of_lt u (by omega) (by omega),
      coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), add_zero, smul_zero]),
    sum_Icc_neg_pos]
  simp only [Int.cast_zero, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [bilatA_pos, bilatA_neg_succ, map_smul, map_add, map_neg, smul_eq_mul]; push_cast; ring

private lemma coeff_ellE_sum {d N : ℕ} (hN : d ≤ N) :
    ellE.coeff d = ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℂ) • geomC 1 (m + 1)).coeff d :=
  coeff_psSum_eq_sum_of_ge (N := N)
    (fun _ _ _ ↦ by rw [map_smul, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), smul_zero])
    (fun _ _ ↦ by rw [map_smul, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), smul_zero])

private lemma coeff_ellD_sum (u : ℂ) {d N : ℕ} (hN : d ≤ N) :
    (ellD u).coeff d = (if d = 0 then u / (1 - u) ^ 2 else 0) +
      ∑ m ∈ Finset.range N, ((geomC u (m + 1) + geomC u (m + 1) ^ 2) +
        (geomC u⁻¹ (m + 1) + geomC u⁻¹ (m + 1) ^ 2)).coeff d := by
  rw [ellD, map_add, PowerSeries.coeff_C, coeff_psSum_eq_sum_of_ge (N := N)
    (fun _ _ _ ↦ by rw [map_add, coeff_geomC_sq_eq_zero_of_lt u (by omega) (by omega),
      coeff_geomC_sq_eq_zero_of_lt u⁻¹ (by omega) (by omega), add_zero])
    (fun _ _ ↦ by rw [map_add, coeff_geomC_sq_eq_zero_of_lt u (by omega) (by omega),
      coeff_geomC_sq_eq_zero_of_lt u⁻¹ (by omega) (by omega), add_zero])]

private lemma coeff_ellM_one (d : ℕ) : (ellM 1).coeff d = 2 * ellE.coeff d := by
  rw [ellM, coeff_ellE_sum le_rfl, coeff_psSum_eq_sum_of_ge (N := d)
      (fun _ _ _ ↦ by rw [map_smul, map_add, inv_one, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), add_zero, smul_zero])
      (fun _ _ ↦ by rw [map_smul, map_add, inv_one, coeff_geomC_eq_zero_of_lt 1 (by omega) (by omega), add_zero, smul_zero]),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [inv_one, map_add, smul_eq_mul]; ring

private def hexFinset (M : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)).filter
    fun p ↦ -(p.1 + p.2) ∈ Finset.Icc (-(M : ℤ)) M

private lemma sum_hex_sgnHalf_right (M : ℕ) (f : ℤ → ℂ) :
    ∑ p ∈ hexFinset M, sgnHalf p.2 * f p.1 =
      -(1 / 2 : ℂ) * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (m : ℂ) * f m := by
  have hfib : ∑ p ∈ hexFinset M, sgnHalf p.2 * f p.1 =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        (∑ n ∈ (Finset.Icc (-(M : ℤ)) M).filter (fun n ↦ -(m + n) ∈ Finset.Icc (-(M : ℤ)) M), sgnHalf n) * f m := by
    simp only [hexFinset, Finset.sum_filter, Finset.sum_product, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Finset.mem_Icc] at hm
  rw [sum_sgnHalf_hex (by omega : m.natAbs ≤ M)]; ring

private lemma sum_hex_swap (M : ℕ) (f : ℤ × ℤ → ℂ) :
    ∑ p ∈ hexFinset M, f (p.2, p.1) = ∑ p ∈ hexFinset M, f p :=
  Finset.sum_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by simp only [hexFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq ↦ ⟨(q.2, q.1), by simp only [hexFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢; omega, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_hex_rot {M : ℕ} {P Q : ℤ × ℤ → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ p, P p ↔ Q (p.2, -(p.1 + p.2))) (f : ℤ × ℤ → ℂ) :
    ∑ p ∈ (hexFinset M).filter P, f (p.2, -(p.1 + p.2)) = ∑ q ∈ (hexFinset M).filter Q, f q :=
  Finset.sum_bij (fun p _ ↦ (p.2, -(p.1 + p.2)))
    (fun p hp ↦ by
      simp only [hexFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.2⟩, by omega⟩, (hPQ p).mp hp.2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (by have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp at *; omega) (congrArg Prod.fst h))
    (fun q hq ↦ ⟨(-(q.1 + q.2), q.1), by
      simp only [hexFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨⟨hq.1.2, hq.1.1.1⟩, by omega⟩, (hPQ (-(q.1 + q.2), q.1)).mpr (by simpa [show -(-(q.1 + q.2) + q.1) = q.2 by ring] using hq.2)⟩,
      Prod.ext rfl (by ring)⟩)
    (fun _ _ ↦ rfl)

private lemma coeff_bilatT_mul_of_pos (u v : ℂ) {d : ℕ} (hd : 0 < d) (m n : ℤ) :
    (bilatT u m * bilatT v n).coeff d =
      (bilatA u m * bilatA v n).coeff d +
        sgnHalf n * (bilatA u m).coeff d + sgnHalf m * (bilatA v n).coeff d := by
  have h0 : (PowerSeries.C (sgnHalf m) * PowerSeries.C (sgnHalf n)).coeff d = 0 := by
    rw [← map_mul, PowerSeries.coeff_C, ite_eq_right hd.ne']
  have hexp : bilatT u m * bilatT v n =
      PowerSeries.C (sgnHalf m) * PowerSeries.C (sgnHalf n) +
        bilatA u m * bilatA v n + PowerSeries.C (sgnHalf n) * bilatA u m +
        PowerSeries.C (sgnHalf m) * bilatA v n := by unfold bilatT; ring
  rw [hexp, map_add, map_add, map_add, h0, zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]

private lemma sum_hex_bilatT_mul (u v : ℂ) {d : ℕ} (hd : 0 < d) :
    ∑ p ∈ hexFinset (2 * d), (bilatT u p.1 * bilatT v p.2).coeff d =
      (ellS u * ellS v).coeff d - (1 / 2 : ℂ) * (ellM u).coeff d - (1 / 2 : ℂ) * (ellM v).coeff d := by
  simp only [coeff_bilatT_mul_of_pos u v hd, Finset.sum_add_distrib]
  have h1 : ∑ p ∈ hexFinset (2 * d), (bilatA u p.1 * bilatA v p.2).coeff d = (ellS u * ellS v).coeff d := by
    rw [← Finset.sum_subset (s₁ := (Finset.Icc (-(d : ℤ)) d) ×ˢ (Finset.Icc (-(d : ℤ)) d))
      (fun p hp ↦ by simp only [hexFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega)]
    · rw [Finset.sum_product, PowerSeries.coeff_mul]
      simp_rw [PowerSeries.coeff_mul]
      trans (∑ m ∈ Finset.Icc (-(d : ℤ)) d, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d,
          ∑ n ∈ Finset.Icc (-(d : ℤ)) d, (bilatA u m).coeff kl.1 * (bilatA v n).coeff kl.2)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
        rw [← Finset.sum_mul_sum, coeff_ellS_eq_sum u (by omega : kl.1 ≤ d), coeff_ellS_eq_sum v (by omega : kl.2 ≤ d)]
    · intro p _ hnot; rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun kl hkl ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      simp only [Finset.mem_product, Finset.mem_Icc] at hnot
      by_cases h1 : d < p.1.natAbs
      · rw [coeff_bilatA_eq_zero_of_lt u (by omega : kl.1 < p.1.natAbs), zero_mul]
      · rw [coeff_bilatA_eq_zero_of_lt v (by omega : kl.2 < p.2.natAbs), mul_zero]
  have h2 : ∑ p ∈ hexFinset (2 * d), sgnHalf p.2 * (bilatA u p.1).coeff d = -(1 / 2 : ℂ) * (ellM u).coeff d := by
    rw [sum_hex_sgnHalf_right (2 * d) (fun m ↦ (bilatA u m).coeff d), ← coeff_ellM_eq_sum u (by omega)]
  have h3 : ∑ p ∈ hexFinset (2 * d), sgnHalf p.1 * (bilatA v p.2).coeff d = -(1 / 2 : ℂ) * (ellM v).coeff d := by
    rw [← sum_hex_swap (2 * d) (fun p ↦ sgnHalf p.1 * (bilatA v p.2).coeff d),
      sum_hex_sgnHalf_right (2 * d) (fun m ↦ (bilatA v m).coeff d), ← coeff_ellM_eq_sum v (by omega)]
  rw [h1, h2, h3]; ring

private theorem ellS_triple {u v w : ℂ} (huvw : u * v * w = 1) (hu : u ≠ 1) (hv : v ≠ 1) (hw : w ≠ 1) :
    ellS u * ellS v + ellS v * ellS w + ellS w * ellS u =
      PowerSeries.C (-(1 / 4 : ℂ)) + ellM u + ellM v + ellM w := by
  ext d; cases d with
  | zero =>
    have hcS : ∀ a : ℂ, (ellS a).coeff 0 = (bilatT a 0).coeff 0 := fun a ↦ by
      rw [coeff_ellS_eq_sum a le_rfl]; simp [bilatT, sgnHalf]
    have hcM : ∀ a : ℂ, (ellM a).coeff 0 = 0 := fun a ↦ by rw [coeff_ellM_eq_sum a le_rfl]; simp
    have ht := congrArg (PowerSeries.coeff 0) (bilatT_triple huvw (m := 0) (n := 0) (k := 0) rfl
      (fun _ ↦ hu) (fun _ ↦ hv) (fun _ ↦ hw))
    simp only [map_add, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_C] at ht ⊢
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcS, hcM]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using ht
  | succ d =>
    set N := d + 1; have hN : 0 < N := Nat.succ_pos d
    have hsum0 : ∑ p ∈ hexFinset (2 * N),
        ((bilatT u p.1 * bilatT v p.2).coeff N + (bilatT v p.2 * bilatT w (-(p.1 + p.2))).coeff N +
          (bilatT w (-(p.1 + p.2)) * bilatT u p.1).coeff N) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have h := congrArg (PowerSeries.coeff N)
          (bilatT_triple huvw (m := p.1) (n := p.2) (k := -(p.1 + p.2)) (by ring)
            (fun _ ↦ hu) (fun _ ↦ hv) (fun _ ↦ hw))
        simpa [map_add, PowerSeries.coeff_C, ite_eq_right hN.ne'] using h
    have hrot : ∀ f : ℤ × ℤ → ℂ, ∑ p ∈ hexFinset (2 * N), f (p.2, -(p.1 + p.2)) = ∑ p ∈ hexFinset (2 * N), f p :=
      fun f ↦ by simpa using sum_hex_rot (M := 2 * N) (P := fun _ ↦ True) (Q := fun _ ↦ True) (fun _ ↦ Iff.rfl) f
    have hrot2 : ∑ p ∈ hexFinset (2 * N), (bilatT w (-(p.1 + p.2)) * bilatT u p.1).coeff N =
        ∑ p ∈ hexFinset (2 * N), (bilatT w p.1 * bilatT u p.2).coeff N := by
      have := hrot (fun p ↦ (bilatT w p.2 * bilatT u (-(p.1 + p.2))).coeff N)
      rw [hrot (fun p ↦ (bilatT w p.1 * bilatT u p.2).coeff N)] at this
      simpa [show ∀ a b : ℤ, -(b + -(a + b)) = a by intros; ring] using this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      hrot (fun p ↦ (bilatT v p.1 * bilatT w p.2).coeff N), hrot2,
      sum_hex_bilatT_mul u v hN, sum_hex_bilatT_mul v w hN, sum_hex_bilatT_mul w u hN] at hsum0
    simp only [map_add, PowerSeries.coeff_C, ite_eq_right hN.ne', zero_add]
    linear_combination hsum0

private lemma sum_Icc_neg (d : ℕ) (f : ℤ → ℂ) :
    ∑ m ∈ Finset.Icc (-(d : ℤ)) d, f (-m) = ∑ m ∈ Finset.Icc (-(d : ℤ)) d, f m :=
  Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
    (fun _ _ _ _ h ↦ neg_inj.mp h) (fun m hm ↦ ⟨-m, by simp only [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩)
    (fun _ _ ↦ rfl)

private lemma ellS_inv {u : ℂ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) : ellS u⁻¹ = -ellS u := by
  ext d; rw [map_neg, coeff_ellS_eq_sum u⁻¹ le_rfl, coeff_ellS_eq_sum u le_rfl, ← Finset.sum_neg_distrib, ← sum_Icc_neg d]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [bilatA_neg (inv_ne_zero hu0) (fun h ↦ hu1 (inv_eq_one.mp h)), inv_inv, map_neg]

private lemma ellM_inv {u : ℂ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) : ellM u⁻¹ = ellM u := by
  ext d; rw [coeff_ellM_eq_sum u⁻¹ le_rfl, coeff_ellM_eq_sum u le_rfl, ← sum_Icc_neg d]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [bilatA_neg (inv_ne_zero hu0) (fun h ↦ hu1 (inv_eq_one.mp h)), inv_inv, map_neg, Int.cast_neg]; ring

lemma coeff_ellS_zero (u : ℂ) : (ellS u).coeff 0 = (1 + u) / (2 * (1 - u)) := by
  rw [coeff_ellS_eq_sum u le_rfl]; simp [bilatA]

lemma coeff_ellD_zero (u : ℂ) : (ellD u).coeff 0 = u / (1 - u) ^ 2 := by
  simp [coeff_ellD_sum u (N := 0) le_rfl]

lemma coeff_ellE_eq_sigma (d : ℕ) :
    ellE.coeff d = if d = 0 then 0 else ((ArithmeticFunction.sigma 1 d : ℕ) : ℂ) := by
  cases d with
  | zero => simp [coeff_ellE_sum (N := 0) le_rfl]
  | succ d =>
    set N := d + 1; have hN : 0 < N := Nat.succ_pos d
    rw [ite_eq_right hN.ne', coeff_ellE_sum le_rfl, ArithmeticFunction.sigma_apply]
    simp only [pow_one, Nat.cast_sum, ← sum_range_dvd hN fun k ↦ (k : ℂ)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_eq_mul, coeff_geomC 1 (by omega), one_pow]
    by_cases hdiv : (m + 1) ∣ N <;> simp [hdiv, hN.ne']

private theorem ellS_sq {u : ℂ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    ellS u ^ 2 = PowerSeries.C (1 / 4 : ℂ) + ellD u - (2 : ℂ) • ellE - (2 : ℂ) • ellM u := by
  have hu1' : u⁻¹ ≠ 1 := fun h ↦ hu1 (inv_eq_one.mp h)
  ext d; cases d with
  | zero =>
    have hcM : (ellM u).coeff 0 = 0 := by rw [coeff_ellM_eq_sum u le_rfl]; simp
    have hne : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    simp only [sq, map_sub, map_add, map_smul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      PowerSeries.constantCoeff_C, smul_eq_mul]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ellS_zero, coeff_ellD_zero,
      coeff_ellE_eq_sigma, ↓reduceIte, hcM]
    field_simp [hne]; ring
  | succ d =>
    set N := d + 1; have hN : 0 < N := Nat.succ_pos d
    set M := 2 * N
    set H := hexFinset M
    set H' := H.filter fun p ↦ p.1 + p.2 ≠ 0
    have hsum0 : ∑ p ∈ H',
        ((bilatT u p.1 * bilatT u⁻¹ p.2).coeff N +
          (bilatT u⁻¹ p.2 * bilatT 1 (-(p.1 + p.2))).coeff N +
          (bilatT 1 (-(p.1 + p.2)) * bilatT u p.1).coeff N) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        simp only [H', Finset.mem_filter] at hp
        have h := congrArg (PowerSeries.coeff N)
          (bilatT_triple (u := u) (v := u⁻¹) (w := 1) (by field_simp [hu0])
            (m := p.1) (n := p.2) (k := -(p.1 + p.2)) (by ring)
            (fun _ ↦ hu1) (fun _ ↦ hu1') (fun hk ↦ absurd (by omega) hp.2))
        simpa [map_add, PowerSeries.coeff_C, ite_eq_right hN.ne'] using h
    have hdiag_split : ∑ p ∈ H', (bilatT u p.1 * bilatT u⁻¹ p.2).coeff N =
        (∑ p ∈ H, (bilatT u p.1 * bilatT u⁻¹ p.2).coeff N) -
          ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (bilatT u m * bilatT u⁻¹ (-m)).coeff N := by
      have hH_eq : H = H' ∪ (Finset.Icc (-(M : ℤ)) M).image (fun m ↦ (m, -m)) := by
        ext p; simp only [H', H, hexFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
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
      rw [← hH_eq, Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)] at hsumH
      linear_combination -hsumH
    have hdiag : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (bilatT u m * bilatT u⁻¹ (-m)).coeff N = -(ellD u).coeff N := by
      have hterm : ∀ m : ℤ, (bilatT u m * bilatT u⁻¹ (-m)).coeff N = -(bilatT u m ^ 2).coeff N := fun m ↦ by
        rw [bilatT_neg (inv_ne_zero hu0) hu1', inv_inv, mul_neg, sq, map_neg]
      simp only [hterm, Finset.sum_neg_distrib, neg_inj, sum_Icc_neg_pos]
      have h0 : (bilatT u 0 ^ 2).coeff N = 0 := by
        simp [bilatT, bilatA, sgnHalf, sq, ← map_mul, PowerSeries.coeff_C]
      have hsq : ∀ (c : ℂ) (g : ℂ⟦X⟧), c ^ 2 = 1 / 4 → 2 * c = 1 →
          ((PowerSeries.C c + g) ^ 2).coeff N = (g + g ^ 2).coeff N := fun c g hc2 h2c ↦ by
        have h : (PowerSeries.C c + g) ^ 2 = PowerSeries.C (1 / 4 : ℂ) + g + g ^ 2 := by
          have h1 : PowerSeries.C c ^ 2 = PowerSeries.C (1 / 4 : ℂ) := by rw [← map_pow, hc2]
          have h2 : (2 : ℂ⟦X⟧) * PowerSeries.C c = 1 := by
            rw [← map_ofNat PowerSeries.C 2, ← map_mul, h2c, map_one]
          linear_combination h1 + g * h2
        rw [h, map_add, map_add, PowerSeries.coeff_C, ite_eq_right hN.ne', zero_add, map_add]
      rw [h0, zero_add, coeff_ellD_sum u (by omega : N ≤ M), ite_eq_right hN.ne', zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpos : (bilatT u ((k : ℤ) + 1) ^ 2).coeff N = (geomC u (k + 1) + geomC u (k + 1) ^ 2).coeff N := by
        rw [bilatT, bilatA_pos, sgnHalf, ite_eq_left (by omega : (0 : ℤ) < k + 1)]
        exact hsq (1 / 2) (geomC u (k + 1)) (by norm_num) (by norm_num)
      have hneg : (bilatT u (-((k : ℤ) + 1)) ^ 2).coeff N = (geomC u⁻¹ (k + 1) + geomC u⁻¹ (k + 1) ^ 2).coeff N := by
        rw [bilatT, bilatA_neg_succ, sgnHalf, ite_eq_right (by omega : ¬ (0 : ℤ) < -((k : ℤ) + 1)),
          ite_eq_left (by omega : -((k : ℤ) + 1) < 0),
          show (PowerSeries.C (-(1 / 2 : ℂ)) + -geomC u⁻¹ (k + 1)) ^ 2 =
            (PowerSeries.C (1 / 2 : ℂ) + geomC u⁻¹ (k + 1)) ^ 2 by rw [map_neg]; ring]
        exact hsq (1 / 2) (geomC u⁻¹ (k + 1)) (by norm_num) (by norm_num)
      rw [hpos, hneg, ← map_add]
    have hcross : ∀ a : ℂ,
        ∑ p ∈ (hexFinset M).filter (fun p ↦ p.2 ≠ 0), (bilatT a p.1 * bilatT 1 p.2).coeff N =
          -(1 / 2 : ℂ) * (ellM a).coeff N - ellE.coeff N := fun a ↦ by
      simp only [coeff_bilatT_mul_of_pos a 1 hN, Finset.sum_add_distrib]
      have hA : ∑ p ∈ (hexFinset M).filter (fun p ↦ p.2 ≠ 0), (bilatA a p.1 * bilatA 1 p.2).coeff N = 0 := by
        rw [← Finset.sum_subset (s₁ := (Finset.Icc (-(N : ℤ)) N) ×ˢ ((Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0)))
          (fun p hp ↦ by simp only [hexFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, M] at hp ⊢; omega)]
        · rw [Finset.sum_product]; refine Finset.sum_eq_zero fun m _ ↦ ?_
          have hodd : ∀ k : ℤ, k ≠ 0 → bilatA 1 (-k) = -bilatA 1 k := fun k hk ↦ by
            unfold bilatA; rcases lt_trichotomy k 0 with h | rfl | h
            · rw [ite_eq_left (by omega : 0 < -k), ite_eq_right (by omega : ¬ 0 < k), ite_eq_left h, inv_one, neg_neg]
            · exact absurd rfl hk
            · rw [ite_eq_right (by omega : ¬ 0 < -k), ite_eq_left (by omega : -k < 0), ite_eq_left h, inv_one, neg_neg]
          have hneg : ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0), (bilatA a m * bilatA 1 k).coeff N =
              -(∑ k ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0), (bilatA a m * bilatA 1 k).coeff N) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_bij (fun k _ ↦ -k)
              (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega)
              (fun _ _ _ _ h ↦ neg_inj.mp h)
              (fun k hk ↦ ⟨-k, by simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩)
              (fun k hk ↦ by rw [← map_neg, ← mul_neg, hodd k (Finset.mem_filter.mp hk).2, neg_neg])
          exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination hneg)).resolve_left (by norm_num)
        · intro p hp hnot; rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun kl hkl ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hnot
          by_cases h1 : N < p.1.natAbs
          · rw [coeff_bilatA_eq_zero_of_lt a (by omega : kl.1 < p.1.natAbs), zero_mul]
          · rw [coeff_bilatA_eq_zero_of_lt 1 (by omega : kl.2 < p.2.natAbs), mul_zero]
      have hB : ∑ p ∈ (hexFinset M).filter (fun p ↦ p.2 ≠ 0), sgnHalf p.2 * (bilatA a p.1).coeff N =
          -(1 / 2 : ℂ) * (ellM a).coeff N := by
        rw [Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ by
            have hp2 : p.2 = 0 := by by_contra h; exact hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
            simp [hp2, sgnHalf],
          sum_hex_sgnHalf_right M (fun m ↦ (bilatA a m).coeff N), ← coeff_ellM_eq_sum a (by omega)]
      have hC : ∑ p ∈ (hexFinset M).filter (fun p ↦ p.2 ≠ 0), sgnHalf p.1 * (bilatA 1 p.2).coeff N = -ellE.coeff N := by
        have hsw : ∑ p ∈ (hexFinset M).filter (fun p ↦ p.2 ≠ 0), sgnHalf p.1 * (bilatA 1 p.2).coeff N =
            ∑ p ∈ hexFinset M, sgnHalf p.2 * (if p.1 ≠ 0 then (bilatA 1 p.1).coeff N else 0) := by
          rw [Finset.sum_filter, ← sum_hex_swap M (fun p ↦ if p.2 ≠ 0 then sgnHalf p.1 * (bilatA 1 p.2).coeff N else 0)]
          exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
        rw [hsw, sum_hex_sgnHalf_right M (fun m ↦ if m ≠ 0 then (bilatA 1 m).coeff N else 0)]
        have hM1 : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (m : ℂ) * (if m ≠ 0 then (bilatA 1 m).coeff N else 0) =
            (ellM 1).coeff N := by
          rw [coeff_ellM_eq_sum 1 (by omega : N ≤ M)]
          exact Finset.sum_congr rfl fun m _ ↦ by split_ifs with h <;> simp_all
        rw [hM1, coeff_ellM_one]; ring
      rw [hA, hB, hC]; ring
    have hrot1 : ∑ p ∈ H', (bilatT u⁻¹ p.2 * bilatT 1 (-(p.1 + p.2))).coeff N =
        ∑ p ∈ (hexFinset M).filter (fun p ↦ p.2 ≠ 0), (bilatT u⁻¹ p.1 * bilatT 1 p.2).coeff N :=
      sum_hex_rot (M := M) (P := fun p ↦ p.1 + p.2 ≠ 0) (Q := fun p ↦ p.2 ≠ 0)
        (fun p ↦ by dsimp only; omega) (fun p ↦ (bilatT u⁻¹ p.1 * bilatT 1 p.2).coeff N)
    have hrot2 : ∑ p ∈ H', (bilatT 1 (-(p.1 + p.2)) * bilatT u p.1).coeff N =
        ∑ p ∈ (hexFinset M).filter (fun p ↦ p.2 ≠ 0), (bilatT u p.1 * bilatT 1 p.2).coeff N := by
      have h1 : ∑ p ∈ H', (bilatT 1 (-(p.1 + p.2)) * bilatT u p.1).coeff N =
          ∑ p ∈ H', (bilatT u p.2 * bilatT 1 (-(p.1 + p.2))).coeff N := by
        rw [Finset.sum_filter, Finset.sum_filter]
        dsimp only [H]
        rw [← sum_hex_swap M (fun p ↦ if p.1 + p.2 ≠ 0 then (bilatT 1 (-(p.1 + p.2)) * bilatT u p.1).coeff N else 0)]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [add_comm p.2 p.1, mul_comm]
      rw [h1]
      exact sum_hex_rot (M := M) (P := fun p ↦ p.1 + p.2 ≠ 0) (Q := fun p ↦ p.2 ≠ 0)
        (fun p ↦ by dsimp only; omega) (fun p ↦ (bilatT u p.1 * bilatT 1 p.2).coeff N)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hdiag_split, sum_hex_bilatT_mul u u⁻¹ hN,
      hdiag, hrot1, hrot2, hcross u⁻¹, hcross u, ellS_inv hu0 hu1, ellM_inv hu0 hu1,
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
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at huvw
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at huvw
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at huvw
  have h1 := ellS_sq hu0 hu; have h2 := ellS_sq hv0 hv; have h3 := ellS_sq hw0 hw
  have htr := ellS_triple huvw hu hv hw
  have hc : (3 : ℂ⟦X⟧) * PowerSeries.C (1 / 4 : ℂ) + (2 : ℂ⟦X⟧) * PowerSeries.C (-(1 / 4 : ℂ)) =
      PowerSeries.C (1 / 4 : ℂ) := by
    rw [← map_ofNat PowerSeries.C 3, ← map_ofNat PowerSeries.C 2, ← map_mul, ← map_mul, ← map_add]; norm_num
  have hsm : ∀ (n : ℕ) (f : ℂ⟦X⟧), (n : ℂ) • f = (n : ℂ⟦X⟧) * f := fun n f ↦ by
    ext k; simp [map_smul, smul_eq_mul]
  have hsm2 : ∀ f : ℂ⟦X⟧, (2 : ℂ) • f = (2 : ℂ⟦X⟧) * f := by simpa using hsm 2
  have hsm6 : (6 : ℂ) • ellE = (6 : ℂ⟦X⟧) * ellE := by simpa using hsm 6 ellE
  rw [hsm2, hsm2] at h1 h2 h3; rw [hsm6]
  linear_combination h1 + h2 + h3 + 2 * htr + hc

lemma coeff_ellS_pos (u : ℂ) {d : ℕ} (hd : 0 < d) :
    (ellS u).coeff d = ∑ k ∈ d.divisors, (u ^ k - u⁻¹ ^ k) := by
  rw [ellS, map_add, PowerSeries.coeff_C, ite_eq_right hd.ne', zero_add,
    coeff_psSum_eq_sum_of_ge (N := d)
      (fun n k hk ↦ by rw [map_sub, coeff_geomC_eq_zero_of_lt u (by omega) (by omega),
        coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), sub_self])
      (fun n hn ↦ by rw [map_sub, coeff_geomC_eq_zero_of_lt u (by omega) (by omega),
        coeff_geomC_eq_zero_of_lt u⁻¹ (by omega) (by omega), sub_self]),
    ← sum_range_dvd_div hd fun k ↦ u ^ k - u⁻¹ ^ k]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_sub, coeff_geomC u (by omega), coeff_geomC u⁻¹ (by omega)]
  by_cases hdiv : (m + 1) ∣ d <;> simp [hdiv, hd.ne']

lemma coeff_ellD_pos (u : ℂ) {d : ℕ} (hd : 0 < d) :
    (ellD u).coeff d = ∑ k ∈ d.divisors, (k : ℂ) * (u ^ k + u⁻¹ ^ k) := by
  rw [coeff_ellD_sum u le_rfl, ite_eq_right hd.ne', zero_add,
    ← sum_range_dvd_div hd fun k ↦ (k : ℂ) * (u ^ k + u⁻¹ ^ k)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_add, coeff_geomC_sq u (by omega), coeff_geomC_sq u⁻¹ (by omega)]
  by_cases hdiv : (m + 1) ∣ d
  · simp [hdiv, hd.ne']; ring
  · simp [hdiv, hd.ne']

lemma eisensteinP_eq_one_sub_24_ellE : eisensteinP ℂ = 1 - (24 : ℂ) • ellE := by
  ext d; rw [eisensteinP, map_sub, map_sub, map_smul, map_smul, sigmaGen, PowerSeries.coeff_mk,
    coeff_ellE_eq_sigma]

lemma coeff_lambertProg_diag {r m d : ℕ} (hr : 0 < r) (hrm : r < m) :
    (lambertProg (R := ℂ) m r m r).coeff d =
      if d = 0 then 0 else ∑ k ∈ d.divisors, if k % m = r then (1 : ℂ) else 0 := by
  rw [lambertProg, psSum_congr (fun n ↦ by simp [geomC] : ∀ n, _ = geomC 1 (m * n + r))]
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
      by_cases hdiv : (m * n + r) ∣ N <;> simp [hdiv, hN.ne']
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
        · have hle : k ≤ N := Nat.le_of_dvd hN hk.1.1; have := Nat.div_add_mod k m; nlinarith
        · rw [← hk.2, Nat.div_add_mod k m]; exact hk.1.1
        · rw [← hk.2, Nat.div_add_mod k m])
      (fun _ _ ↦ rfl)

end LostNotebook.Wave3.SturmModular
