/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.LowCoeff

/-!
# Wave 3A Slice 2: Book pp. 36–39 Mod-3 Partial Theta Identities and Three Ramanujan Slips

This module formalizes six catalog entries from `catalog/pages/lost_notebook_partial_theta.json`
over any commutative ring `R` (with specializations to `ℤ` and `ℚ` for the manuscript slips):

* **`LN_p038_pt_dissect_slip`** (Book p. 38, eq. (ii)):
  Formal disproof of Ramanujan's parameter slip `dissect 3 1 (ψ_a(x)) = a ψ_a(x³)` via
  `LostNotebook.Core.LowCoeff` (`Low3`, exact degree-3 discrepancy `a⁴ - a²`, equal to `12`
  at `a = 2 ∈ ℤ` and `-3/16` at `a = 1/2 ∈ ℚ`), together with the proof of the exact corrected
  3-dissection `dissect 3 1 (ψ_a(x)) = a ψ_{a³}(x³)` (and `dissect 3 2 (ψ_a(x)) = 0`).
* **`LN_p038_pt_mod3_1_slip`** (Book p. 38, third entry):
  Proof of the exact corrected mod-3 partial-theta Eulerian identity (via a universal 2-parameter
  `q`-difference identity and `rogers_fine_identity`), plus formal disproof of Ramanujan's literal
  `ψ_a(x⁹)` slip (exact degree-10 discrepancy `9/32` at `a = 1/2 ∈ ℚ` and `-36` at `a = 2 ∈ ℤ`).
* **`LN_p038_pt_mod3_2_slip`** (Book p. 38, fourth entry):
  Proof of the twin corrected mod-3 partial-theta Eulerian identity and formal disproof of the
  inherited `ψ_a(x⁹)` slip (exact degree-10 discrepancy `-9/32` at `a = 1/2 ∈ ℚ`).
* **`LN_p039_pt_sum`** (Book p. 39, second entry):
  Sum of the two mod-3 partial-theta Eulerian series (where the `±½(ψ_a(x) - 3ax ψ_{a³}(x⁹))`
  terms cancel cleanly), yielding `1 - a²x³ + a³x⁶ - a⁵x¹⁵ + a⁶x²¹ - ⋯`.
* **`LN_p036_pt_bot`** (Book p. 36, bottom entry):
  Parametric Rogers–Fine identity relating `∑ (-1)^n a^{2n} x^{n²} / (a²x²; x²)_n` to
  `1 - a ∑_{n≥1} a^n x^n / (-ax; x)_n`.
* **`LN_p037_pt_bot`** (Book p. 37, bottom entry):
  False-theta Eulerian identity `∑ (-1)^n (x^{6n²+4n} + x^{6n²+8n+2}) = ∑ x^n / (-x; x²)_{n+1}`,
  proved by combining `rogers_fine_identity` with our master mod-3 theorem at `(c, y) = (-x², x⁴)`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.Wave3.PartialThetaMod3

open LostNotebook LostNotebook.Core.LowCoeff

/-! ### Shared Private Arithmetic & Power-Series Helpers -/

section PrivateHelpers

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  cases n with
  | zero => simp
  | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd

private lemma two_dvd_pent_plus (n : ℕ) : 2 ∣ n * (3 * n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

private lemma two_dvd_pent_minus (n : ℕ) : 2 ∣ n * (3 * n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) - 1), by ring⟩
  · refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
    rw [show 3 * (2 * k + 1) - 1 = 2 * (3 * k + 1) by omega]; ring

private lemma coeff_mul_pow_mul_zero {R : Type*} [CommRing R] {a b z : R⟦X⟧}
    (hz : z.constantCoeff = 0) {n d : ℕ} (h : d < n) : (a * z ^ n * b).coeff d = 0 := by
  rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hz h

private lemma coeff_mul_zero_of_cc_zero {R : Type*} [CommRing R] {w f : R⟦X⟧} {d : ℕ}
    (hw : w.constantCoeff = 0) (hf : ∀ j < d, f.coeff j = 0) : (w * f).coeff d = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have := HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h1 : p.1 = 0
  · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hw, zero_mul]
  · rw [hf p.2 (by omega), mul_zero]

end PrivateHelpers

/-! ### Section 1: Parametric Partial Theta `ψ_a(x)` and Exact Mod-3 Dissection -/

section PartialThetaPsi

variable {R : Type*} [CommRing R]

open Classical in
/-- Parametric triangular partial theta series `ψ_a(x) = ∑_{n ≥ 0} a^n x^{n(n+1)/2}` in `R⟦X⟧`. -/
noncomputable def partialThetaPsi (a : R) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ if h : ∃ n : ℕ, triNat n = d then a ^ h.choose else 0

open Classical in
@[simp]
theorem coeff_partialThetaPsi (a : R) (d : ℕ) :
    (partialThetaPsi a).coeff d = if h : ∃ n : ℕ, triNat n = d then a ^ h.choose else 0 :=
  PowerSeries.coeff_mk d _

theorem coeff_partialThetaPsi_triNat (a : R) (n : ℕ) :
    (partialThetaPsi a).coeff (triNat n) = a ^ n := by
  classical
  have hex : ∃ k : ℕ, triNat k = triNat n := ⟨n, rfl⟩
  rw [coeff_partialThetaPsi, dite_eq_left hex, triNat_injective hex.choose_spec]

theorem coeff_partialThetaPsi_of_not_triNat (a : R) {d : ℕ} (h : ¬ ∃ n : ℕ, triNat n = d) :
    (partialThetaPsi a).coeff d = 0 := by
  classical
  rw [coeff_partialThetaPsi, dite_eq_right h]

theorem partialThetaPsi_one : partialThetaPsi (1 : R) = ramanujanPsi R := by
  classical
  ext d; rw [coeff_partialThetaPsi, coeff_ramanujanPsi]; split_ifs <;> simp

lemma triNat_le_self_mul (n : ℕ) : n ≤ triNat n := by
  have := two_mul_triNat n; nlinarith

lemma triNat_three_mul (m : ℕ) : triNat (3 * m) = 3 * (m * (3 * m + 1) / 2) := by
  have := two_mul_triNat (3 * m); have := Nat.mul_div_cancel' (two_dvd_pent_plus m); nlinarith

lemma triNat_three_mul_add_one (m : ℕ) : triNat (3 * m + 1) = 9 * triNat m + 1 := by
  have := two_mul_triNat (3 * m + 1); have := two_mul_triNat m; nlinarith

lemma triNat_three_mul_add_two (m : ℕ) : triNat (3 * m + 2) = 3 * ((3 * m + 2) * (m + 1) / 2) := by
  have := two_mul_triNat (3 * m + 2)
  have h2 : 2 ∣ (3 * m + 2) * (m + 1) := by
    have := two_dvd_pent_minus (m + 1)
    rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega, mul_comm] at this; exact this
  have := Nat.mul_div_cancel' h2; nlinarith

lemma triNat_mod_three_ne_two (n : ℕ) : triNat n % 3 ≠ 2 := by
  have := Nat.div_add_mod n 3; have : n % 3 < 3 := Nat.mod_lt n (by decide)
  set m := n / 3
  interval_cases n % 3
  · rw [show n = 3 * m by omega, triNat_three_mul]; omega
  · rw [show n = 3 * m + 1 by omega, triNat_three_mul_add_one]; omega
  · rw [show n = 3 * m + 2 by omega, triNat_three_mul_add_two]; omega

private lemma triNat_eq_three_mul_add_one {n d : ℕ} (hn : triNat n = 3 * d + 1) :
    ∃ m : ℕ, n = 3 * m + 1 ∧ d = 3 * triNat m := by
  have := Nat.div_add_mod n 3; have : n % 3 < 3 := Nat.mod_lt n (by decide)
  set m := n / 3
  interval_cases n % 3
  · rw [show n = 3 * m by omega, triNat_three_mul] at hn; omega
  · have h1 : n = 3 * m + 1 := by omega
    rw [h1, triNat_three_mul_add_one] at hn; exact ⟨m, h1, by omega⟩
  · rw [show n = 3 * m + 2 by omega, triNat_three_mul_add_two] at hn; omega

lemma low_partialThetaPsi (a : R) : Low (partialThetaPsi a) 1 a :=
  ⟨by simpa [triNat] using coeff_partialThetaPsi_triNat a 0,
   by simpa [triNat] using coeff_partialThetaPsi_triNat a 1⟩

lemma low3_partialThetaPsi (a : R) : Low3 (partialThetaPsi a) 1 a 0 (a ^ 2) :=
  ⟨(low_partialThetaPsi a).1, (low_partialThetaPsi a).2,
   coeff_partialThetaPsi_of_not_triNat a fun ⟨n, hn⟩ ↦ by
     have := two_mul_triNat n; rcases n with _ | _ | n <;> nlinarith,
   by simpa [triNat] using coeff_partialThetaPsi_triNat a 2⟩

lemma low3_dissect_one_partialThetaPsi (a : R) :
    Low3 (dissect 3 1 (partialThetaPsi a)) a 0 0 (a ^ 4) :=
  ⟨by rw [coeff_dissect]; simpa [triNat] using coeff_partialThetaPsi_triNat a 1,
   by rw [coeff_dissect]; exact coeff_partialThetaPsi_of_not_triNat a fun ⟨n, hn⟩ ↦ by
        have := two_mul_triNat n; rcases n with _ | _ | _ | n <;> nlinarith,
   by rw [coeff_dissect]; exact coeff_partialThetaPsi_of_not_triNat a fun ⟨n, hn⟩ ↦ by
        have := two_mul_triNat n; rcases n with _ | _ | _ | _ | n <;> nlinarith,
   by rw [coeff_dissect]; simpa [triNat] using coeff_partialThetaPsi_triNat a 4⟩

lemma low3_dissect_one_slip_rhs (a : R) :
    Low3 (PowerSeries.C a * (partialThetaPsi a).expand 3 (by decide)) a 0 0 (a ^ 2) := by
  have hexp := low3_expand_three (low_partialThetaPsi a)
  exact ⟨by simp [hexp.1], by simp [hexp.2.1], by simp [hexp.2.2.1], by simp [hexp.2.2.2, sq]⟩

/-- Book p. 38, eq. (i): the `3m + 2` dissection of `ψ_a(x)` vanishes identically over any `R`. -/
theorem dissect_two_partialThetaPsi (a : R) :
    dissect 3 2 (partialThetaPsi a) = 0 := by
  ext d; rw [coeff_dissect, map_zero]
  exact coeff_partialThetaPsi_of_not_triNat a fun ⟨n, hn⟩ ↦ by
    have := triNat_mod_three_ne_two n; omega

/-- Catalog ID: LN_p038_pt_dissect_slip
Corrected general-`a` form of Book p. 38, eq. (ii) over any commutative ring `R`:
extracting the `3d + 1` coefficients of `ψ_a(x) = ∑_{n≥0} a^n x^{n(n+1)/2}` yields
`a * ψ_{a³}(x³)` (corresponding to `3 a x ψ_{a³}(x⁹)` in root-of-unity form, NOT `3 a x ψ_a(x⁹)`). -/
theorem LN_p038_pt_dissect_corrected (a : R) :
    dissect 3 1 (partialThetaPsi a) =
      PowerSeries.C a * (partialThetaPsi (a ^ 3)).expand 3 (by decide) := by
  ext d; rw [coeff_dissect, PowerSeries.coeff_C_mul]
  by_cases hdiv : 3 ∣ d
  · obtain ⟨k, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul]
    by_cases hk : ∃ m : ℕ, triNat m = k
    · obtain ⟨m, rfl⟩ := hk
      rw [show 3 * (3 * triNat m) + 1 = triNat (3 * m + 1) by rw [triNat_three_mul_add_one]; ring,
        coeff_partialThetaPsi_triNat, coeff_partialThetaPsi_triNat, pow_succ', pow_mul]
    · rw [coeff_partialThetaPsi_of_not_triNat (a ^ 3) hk, mul_zero]
      exact coeff_partialThetaPsi_of_not_triNat a fun ⟨n, hn⟩ ↦ by
        obtain ⟨m, _, hm⟩ := triNat_eq_three_mul_add_one hn; exact hk ⟨m, by omega⟩
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hdiv, mul_zero]
    exact coeff_partialThetaPsi_of_not_triNat a fun ⟨n, hn⟩ ↦ by
      obtain ⟨m, _, hm⟩ := triNat_eq_three_mul_add_one hn; exact hdiv ⟨triNat m, hm⟩

/-- Catalog ID: LN_p038_pt_dissect_slip
Exact degree-3 discrepancy of Ramanujan's Book p. 38, eq. (ii) parameter slip over any
commutative ring `R`, computed via `LostNotebook.Core.LowCoeff.Low3`:
`(dissect 3 1 (ψ_a(x)) - a ψ_a(x³)).coeff 3 = a⁴ - a²`. -/
theorem LN_p038_pt_dissect_slip_coeff_three (a : R) :
    (dissect 3 1 (partialThetaPsi a) -
      PowerSeries.C a * (partialThetaPsi a).expand 3 (by decide)).coeff 3 = a ^ 4 - a ^ 2 :=
  ((low3_dissect_one_partialThetaPsi a).sub (low3_dissect_one_slip_rhs a)).2.2.2

/-- Catalog ID: LN_p038_pt_dissect_slip
Formal disproof of Ramanujan's Book p. 38, eq. (ii) parameter slip for any `a : R` with
`a⁴ ≠ a²`, via `ne_of_low3_coeff_three_ne`. -/
theorem LN_p038_pt_dissect_slip_disproof {a : R} (ha : a ^ 4 ≠ a ^ 2) :
    dissect 3 1 (partialThetaPsi a) ≠
      PowerSeries.C a * (partialThetaPsi a).expand 3 (by decide) :=
  ne_of_low3_coeff_three_ne (low3_dissect_one_partialThetaPsi a) (low3_dissect_one_slip_rhs a) ha

/-- Catalog ID: LN_p038_pt_dissect_slip
Concrete disproof over `ℤ` at `a = 2` (exact degree-3 discrepancy `2⁴ - 2² = 12 ≠ 0`). -/
theorem LN_p038_pt_dissect_slip_disproof_int :
    dissect 3 1 (partialThetaPsi (2 : ℤ)) ≠
      PowerSeries.C (2 : ℤ) * (partialThetaPsi (2 : ℤ)).expand 3 (by decide) :=
  LN_p038_pt_dissect_slip_disproof (by norm_num)

/-- Catalog ID: LN_p038_pt_dissect_slip
Concrete disproof over `ℚ` at the catalog test point `a = 1/2` (exact degree-3 discrepancy
`-3/16 ≠ 0`, matching `cas_discrepancy`). -/
theorem LN_p038_pt_dissect_slip_disproof_rat :
    dissect 3 1 (partialThetaPsi ((1 : ℚ) / 2)) ≠
      PowerSeries.C ((1 : ℚ) / 2) * (partialThetaPsi ((1 : ℚ) / 2)).expand 3 (by decide) :=
  LN_p038_pt_dissect_slip_disproof (by norm_num)

/-- The `n ≡ 0 (mod 3)` slice of `ψ_a(x)`: `∑_{m≥0} a^{3m} x^{3m(3m+1)/2}`. -/
noncomputable def psiMod3_0 (a : R) : R⟦X⟧ :=
  psSum fun m ↦ PowerSeries.C (a ^ (3 * m)) * (X : R⟦X⟧) ^ triNat (3 * m)

/-- The `n ≡ 1 (mod 3)` slice of `ψ_a(x)`: `∑_{m≥0} a^{3m+1} x^{(3m+1)(3m+2)/2}`. -/
noncomputable def psiMod3_1 (a : R) : R⟦X⟧ :=
  psSum fun m ↦ PowerSeries.C (a ^ (3 * m + 1)) * (X : R⟦X⟧) ^ triNat (3 * m + 1)

/-- The `n ≡ 2 (mod 3)` slice of `ψ_a(x)`: `∑_{m≥0} a^{3m+2} x^{(3m+2)(3m+3)/2}`. -/
noncomputable def psiMod3_2 (a : R) : R⟦X⟧ :=
  psSum fun m ↦ PowerSeries.C (a ^ (3 * m + 2)) * (X : R⟦X⟧) ^ triNat (3 * m + 2)

lemma psiMod3_1_eq (a : R) :
    psiMod3_1 a = PowerSeries.C a * X * (partialThetaPsi (a ^ 3)).expand 9 (by decide) := by
  ext d; rw [psiMod3_1, coeff_psSum, map_sum, mul_assoc, PowerSeries.coeff_C_mul]
  cases d with
  | zero =>
    simp [show triNat 1 = 1 by rfl]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    have hterm : ∀ m ∈ Finset.range (k + 2),
        (PowerSeries.C (a ^ (3 * m + 1)) * (X : R⟦X⟧) ^ triNat (3 * m + 1)).coeff (k + 1) =
        if 9 * triNat m = k then a ^ (3 * m + 1) else 0 := fun m _ ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, triNat_three_mul_add_one]
      by_cases h : 9 * triNat m = k
      · rw [ite_eq_left (by omega : k + 1 = 9 * triNat m + 1), ite_eq_left h, mul_one]
      · rw [ite_eq_right (by omega : k + 1 ≠ 9 * triNat m + 1), ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases h9 : 9 ∣ k
    · obtain ⟨t, rfl⟩ := h9
      rw [PowerSeries.coeff_expand_mul]
      by_cases ht : ∃ m : ℕ, triNat m = t
      · obtain ⟨m, rfl⟩ := ht
        rw [Finset.sum_eq_single m]
        · rw [ite_eq_left rfl, coeff_partialThetaPsi_triNat, pow_succ', pow_mul]
        · intro b _ hne; exact ite_eq_right fun heq ↦ hne (triNat_injective (by omega))
        · intro hnot; exact absurd (Finset.mem_range.mpr (by have := triNat_le_self_mul m; omega)) hnot
      · rw [coeff_partialThetaPsi_of_not_triNat (a ^ 3) ht, mul_zero]
        exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun heq ↦ ht ⟨m, by omega⟩
    · rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ h9, mul_zero]
      exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun heq ↦ h9 ⟨triNat m, heq.symm⟩

lemma partialThetaPsi_eq_sum_mod3 (a : R) :
    partialThetaPsi a = psiMod3_0 a + psiMod3_1 a + psiMod3_2 a := by
  ext d
  rw [map_add, map_add, psiMod3_0, psiMod3_1, psiMod3_2, coeff_psSum, coeff_psSum, coeff_psSum,
    map_sum, map_sum, map_sum]
  have hterm : ∀ r d : ℕ,
      (∑ m ∈ Finset.range (d + 1),
        (PowerSeries.C (a ^ (3 * m + r)) * (X : R⟦X⟧) ^ triNat (3 * m + r)).coeff d) =
      ∑ m ∈ Finset.range (d + 1), if triNat (3 * m + r) = d then a ^ (3 * m + r) else 0 :=
    fun r d ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases h : triNat (3 * m + r) = d
      · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  have h0 := hterm 0 d; simp only [Nat.add_zero] at h0
  rw [h0, hterm 1 d, hterm 2 d]
  by_cases hd : ∃ n : ℕ, triNat n = d
  · obtain ⟨n, rfl⟩ := hd
    rw [coeff_partialThetaPsi_triNat]
    have hdiv := Nat.div_add_mod n 3; have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    set m := n / 3
    have hsum_eq : ∀ r < 3, (∑ k ∈ Finset.range (triNat n + 1),
        if triNat (3 * k + r) = triNat n then a ^ (3 * k + r) else 0) =
        if n % 3 = r then a ^ n else 0 := by
      intro r hr
      by_cases hmr : n % 3 = r
      · rw [ite_eq_left hmr, Finset.sum_eq_single m]
        · rw [show 3 * m + r = n by omega, ite_eq_left rfl]
        · intro k _ hne; exact ite_eq_right fun heq ↦ by have := triNat_injective heq; omega
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by have := triNat_le_self_mul n; omega)) hnot
      · rw [ite_eq_right hmr]
        exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun heq ↦ by have := triNat_injective heq; omega
    have hs0 := hsum_eq 0 (by decide); simp only [Nat.add_zero] at hs0
    rw [hs0, hsum_eq 1 (by decide), hsum_eq 2 (by decide)]
    interval_cases n % 3 <;> simp
  · rw [coeff_partialThetaPsi_of_not_triNat a hd]
    have hz : ∀ r : ℕ, (∑ m ∈ Finset.range (d + 1),
        if triNat (3 * m + r) = d then a ^ (3 * m + r) else 0) = 0 := fun r ↦
      Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun h ↦ hd ⟨3 * m + r, h⟩
    have hz0 := hz 0; simp only [Nat.add_zero] at hz0
    rw [hz0, hz 1, hz 2, add_zero, add_zero]

end PartialThetaPsi

/-! ### Section 2: Master Two-Variable `q`-Difference & Rogers–Fine Identity `T(c, y)` -/

section MasterMod3

variable {R : Type*} [CommRing R]

/-- The Eulerian series `F(c, z, y) = ∑_{n≥0} (-1)^n c^n z^n y^{n(n-1)/2} / (-c; y)_{n+1}`. -/
noncomputable def qDiffLHS (c z y : R⟦X⟧) : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * c ^ n * z ^ n * y ^ (n * (n - 1) / 2) *
    PowerSeries.invOfUnit (qPochhammer (-c) y (n + 1)) 1

/-- The polynomial-product series `G(c, z, y) = ∑_{k≥0} (-1)^k (-z; y)_k c^k`. -/
noncomputable def qDiffRHS (c z y : R⟦X⟧) : R⟦X⟧ :=
  psSum fun k ↦ (-1 : R⟦X⟧) ^ k * qPochhammer (-z) y k * c ^ k

lemma qDiffLHS_func_eq {c : R⟦X⟧} (hc : c.constantCoeff = 0) (z y : R⟦X⟧) :
    (1 + c) * qDiffLHS c z y = 1 - c * z * qDiffLHS (c * y) z y := by
  have hord : ∀ c' : R⟦X⟧, c'.constantCoeff = 0 → ∀ n d, d < n →
      ((-1 : R⟦X⟧) ^ n * c' ^ n * z ^ n * y ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-c') y (n + 1)) 1).coeff d = 0 := fun c' hc' n d hd ↦ by
    rw [mul_assoc ((-1 : R⟦X⟧) ^ n * c' ^ n), mul_assoc ((-1 : R⟦X⟧) ^ n * c' ^ n)]
    exact coeff_mul_pow_mul_zero hc' hd
  unfold qDiffLHS
  rw [psSum_succ (hord c hc), mul_add, ← psSum_mul_left (1 + c) (fun n d hd ↦ hord c hc (n + 1) d (by omega)),
    sub_eq_add_neg, ← neg_mul, ← psSum_mul_left (-(c * z)) (hord (c * y) (by simp [hc]))]
  congr 1
  · simp only [show 0 * (0 - 1) / 2 = 0 by rfl, pow_zero, one_mul, zero_add, qPochhammer_one,
      sub_neg_eq_add]
    exact mul_invOfUnit_of_eq_one (by simp [hc])
  · refine psSum_congr fun m ↦ ?_
    have hinv : (1 + c) * PowerSeries.invOfUnit (qPochhammer (-c) y (m + 2)) 1 =
        PowerSeries.invOfUnit (qPochhammer (-(c * y)) y (m + 1)) 1 := by
      rw [qPochhammer_succ', sub_neg_eq_add, neg_mul,
        ← invOfUnit_mul_invOfUnit (by simp [hc]) (constantCoeff_qPochhammer_eq_one (by simp [hc]) (m + 1)),
        ← mul_assoc, mul_invOfUnit_of_eq_one (by simp [hc]), one_mul]
    have hexp : (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
      have := two_dvd_mul_pred m
      have : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by
        cases m with | zero => simp | succ t => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [hexp, pow_add y, pow_succ (-1 : R⟦X⟧), pow_succ c, pow_succ z, mul_pow]
    linear_combination ((-1 : R⟦X⟧) ^ m * (-1) * (c ^ m * c) * (z ^ m * z) * (y ^ (m * (m - 1) / 2) * y ^ m)) * hinv

lemma qDiffRHS_func_eq {c : R⟦X⟧} (hc : c.constantCoeff = 0) (z y : R⟦X⟧) :
    (1 + c) * qDiffRHS c z y = 1 - c * z * qDiffRHS (c * y) z y := by
  have hord : ∀ c' : R⟦X⟧, c'.constantCoeff = 0 → ∀ k d, d < k →
      ((-1 : R⟦X⟧) ^ k * qPochhammer (-z) y k * c' ^ k).coeff d = 0 :=
    fun _ hc' _ _ hd ↦ coeff_mul_pow_eq_zero_of_lt hc' hd
  suffices hsum : (1 + c) * qDiffRHS c z y + c * z * qDiffRHS (c * y) z y = 1 by
    linear_combination hsum
  unfold qDiffRHS
  rw [add_mul, one_mul, ← psSum_mul_left c (hord c hc), psSum_succ (hord c hc),
    ← psSum_mul_left (c * z) (hord (c * y) (by simp [hc]))]
  simp only [pow_zero, qPochhammer_zero, mul_one, add_assoc, ← psSum_add]
  rw [show psSum (fun n ↦ (-1 : R⟦X⟧) ^ (n + 1) * qPochhammer (-z) y (n + 1) * c ^ (n + 1) +
        (c * ((-1 : R⟦X⟧) ^ n * qPochhammer (-z) y n * c ^ n) +
          c * z * ((-1 : R⟦X⟧) ^ n * qPochhammer (-z) y n * (c * y) ^ n))) = 0 by
      rw [show (0 : R⟦X⟧) = psSum (fun _ ↦ 0) by ext d; simp [coeff_psSum]]
      refine psSum_congr fun n ↦ ?_
      rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, pow_succ, pow_succ, mul_pow]; ring,
    add_zero]

/-- Two-variable Eulerian `q`-difference identity over any `CommRing R`:
`∑_{n≥0} (-1)^n c^n z^n y^{n(n-1)/2} / (-c; y)_{n+1} = ∑_{k≥0} (-1)^k (-z; y)_k c^k`. -/
theorem qDiffLHS_eq_qDiffRHS {c : R⟦X⟧} (hc : c.constantCoeff = 0) (z y : R⟦X⟧) :
    qDiffLHS c z y = qDiffRHS c z y := by
  let D : R⟦X⟧ → R⟦X⟧ := fun w ↦ qDiffLHS w z y - qDiffRHS w z y
  have hD_fe : ∀ w : R⟦X⟧, w.constantCoeff = 0 → (1 + w) * D w = -(w * z) * D (w * y) := fun w hw ↦ by
    dsimp only [D]; linear_combination qDiffLHS_func_eq hw z y - qDiffRHS_func_eq hw z y
  have hcoeff : ∀ d : ℕ, ∀ w : R⟦X⟧, w.constantCoeff = 0 → (D w).coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro w hw
      have hfe := congrArg (PowerSeries.coeff d) (hD_fe w hw)
      rw [add_mul, one_mul, map_add, coeff_mul_zero_of_cc_zero hw (fun j hj ↦ ih j hj w hw), add_zero,
        show -(w * z) * D (w * y) = w * (-(z * D (w * y))) by ring,
        coeff_mul_zero_of_cc_zero hw (fun j hj ↦ by
          rw [map_neg, neg_eq_zero]
          exact coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ ih s (by omega) (w * y) (by simp [hw]))] at hfe
      exact hfe
  ext d; exact sub_eq_zero.mp (hcoeff d c hc)

/-- **Master Mod-3 Partial Theta Identity** (over any `CommRing R`, `c(0) = y(0) = 0`):
$$\sum_{n=0}^\infty \frac{(-1)^n c^{2n} y^{n(n-1)/2}}{(-c; y)_{n+1}}
  = \sum_{m=0}^\infty c^{3m} y^{m(3m-1)/2} - \sum_{m=0}^\infty c^{3m+1} y^{m(3m+1)/2}.$$ -/
theorem master_mod3_T {c y : R⟦X⟧} (hc : c.constantCoeff = 0) (hy : y.constantCoeff = 0) :
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * c ^ (2 * n) * y ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-c) y (n + 1)) 1) =
      psSum (fun m ↦ c ^ (3 * m) * y ^ (m * (3 * m - 1) / 2)) -
        psSum (fun m ↦ c ^ (3 * m + 1) * y ^ (m * (3 * m + 1) / 2)) := by
  rw [show psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * c ^ (2 * n) * y ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-c) y (n + 1)) 1) = qDiffLHS c c y from
      psSum_congr fun n ↦ by rw [two_mul, pow_add]; ring,
    qDiffLHS_eq_qDiffRHS hc c y]
  have hnc : (-c).constantCoeff = 0 := by simp [hc]
  have hstep1 : qDiffRHS c c y = 1 - c * ((1 + c) * rogersFineLHS (-c) 0 y (-c)) := by
    unfold qDiffRHS rogersFineLHS
    rw [psSum_succ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hc hd)]
    simp only [pow_zero, qPochhammer_zero, mul_one]
    rw [sub_eq_add_neg, ← mul_assoc, ← neg_mul,
      ← psSum_mul_left _ (coeff_rogersFineLHSTerm_eq_zero_of_lt (-c) 0 y hnc)]
    congr 1; refine psSum_congr fun k ↦ ?_
    simp only [rogersFineLHSTerm, zero_mul, qPochhammer_zero_left, invOfUnit_one_eq_one, mul_one]
    rw [qPochhammer_succ', sub_neg_eq_add, show (-c : R⟦X⟧) ^ k = (-1 : R⟦X⟧) ^ k * c ^ k by
      rw [show (-c : R⟦X⟧) = (-1) * c by ring, mul_pow], pow_succ, pow_succ]; ring
  have hrf_simp : (1 + c) * rogersFineRHS (-c) 0 y (-c) =
      psSum (fun n ↦ c ^ (3 * n) * y ^ (n * (3 * n + 1) / 2) * (1 - c ^ 2 * y ^ (2 * n + 1))) := by
    rw [rogersFineRHS, ← psSum_mul_left (1 + c) (coeff_rogersFineRHSTerm_eq_zero_of_lt (-c) 0 y hnc)]
    refine psSum_congr fun n ↦ ?_
    simp only [rogersFineRHSTerm, zero_mul, qPochhammer_zero_left, one_mul]
    have hhom : qPochhammerHom (0 : R⟦X⟧) (-c * -c * y) y n =
        (-1 : R⟦X⟧) ^ n * c ^ (2 * n) * y ^ (n * (n + 1) / 2) := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [qPochhammerHom_succ, ih,
          show (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) by
            rw [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring, Nat.add_mul_div_left _ _ two_pos],
          pow_add, pow_succ, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_succ]; ring
    have hcancel : (1 + c) * qPochhammer (-c * y) y n *
        PowerSeries.invOfUnit (qPochhammer (-c) y (n + 1)) 1 = 1 := by
      rw [← sub_neg_eq_add, ← qPochhammer_succ',
        mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hnc (n + 1))]
    rw [hhom, show (-c : R⟦X⟧) ^ n = (-1 : R⟦X⟧) ^ n * c ^ n by
        rw [show (-c : R⟦X⟧) = (-1) * c by ring, mul_pow],
      show n * (3 * n + 1) / 2 = n * (n + 1) / 2 + n * n by
        rw [show n * (3 * n + 1) = n * (n + 1) + 2 * (n * n) by ring, Nat.add_mul_div_left _ _ two_pos],
      pow_add y, show 3 * n = 2 * n + n by ring, pow_add c]
    have hneg1 : (-1 : R⟦X⟧) ^ n * (-1 : R⟦X⟧) ^ n = 1 := by
      rw [← mul_pow, show (-1 : R⟦X⟧) * -1 = 1 by ring, one_pow]
    linear_combination (c ^ (2 * n) * c ^ n * (y ^ (n * (n + 1) / 2) * y ^ (n * n)) *
        (1 - c ^ 2 * y ^ (2 * n + 1))) *
      (((-1 : R⟦X⟧) ^ n * (-1 : R⟦X⟧) ^ n) * hcancel + hneg1)
  rw [hstep1, rogers_fine_identity (-c) (0 : R⟦X⟧) hy hnc, hrf_simp,
    ← psSum_mul_left c (fun n d hd ↦ by
      rw [mul_assoc (c ^ (3 * n)), mul_comm (c ^ (3 * n))]
      exact coeff_mul_pow_eq_zero_of_lt hc (by omega))]
  have hsplit : psSum (fun n ↦ c * (c ^ (3 * n) * y ^ (n * (3 * n + 1) / 2) *
        (1 - c ^ 2 * y ^ (2 * n + 1)))) =
      psSum (fun n ↦ c ^ (3 * n + 1) * y ^ (n * (3 * n + 1) / 2)) -
        psSum (fun n ↦ c ^ (3 * (n + 1)) * y ^ ((n + 1) * (3 * (n + 1) - 1) / 2)) := by
    rw [← psSum_sub]; refine psSum_congr fun n ↦ ?_
    rw [show (n + 1) * (3 * (n + 1) - 1) / 2 = n * (3 * n + 1) / 2 + (2 * n + 1) by
        rw [show (n + 1) * (3 * (n + 1) - 1) = n * (3 * n + 1) + 2 * (2 * n + 1) by
            rw [show 3 * (n + 1) - 1 = 3 * n + 2 by omega]; ring,
          Nat.add_mul_div_left _ _ two_pos],
      pow_add y, show 3 * (n + 1) = 3 * n + 3 by ring, pow_add c, pow_add c]; ring
  rw [hsplit]
  conv_rhs => arg 1; rw [psSum_succ (fun m d hd ↦ by rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt hc (by omega))]
  simp only [Nat.mul_zero, pow_zero, one_mul]; ring

end MasterMod3

/-! ### Section 3: Book pp. 38–39 Mod-3 Partial Theta Identities and Slips
    (`LN_p038_pt_mod3_1_slip`, `LN_p038_pt_mod3_2_slip`, `LN_p039_pt_sum`) -/

section Mod3Identities

variable {R : Type*} [CommRing R]

/-- First Book p. 38 mod-3 Eulerian partial-theta series:
`∑_{n≥0} (-1)^n a^{2n} x^{n(3n+1)/2} / (-ax; x³)_{n+1}`. -/
noncomputable def mod3Series1 (a : R) : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * PowerSeries.C (a ^ (2 * n)) * (X : R⟦X⟧) ^ (n * (3 * n + 1) / 2) *
    PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) (X ^ 3) (n + 1)) 1

/-- Second Book p. 38 mod-3 Eulerian partial-theta series:
`∑_{n≥0} (-1)^n a^{2n+1} x^{n(3n+5)/2 + 1} / (-ax²; x³)_{n+1}`. -/
noncomputable def mod3Series2 (a : R) : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * PowerSeries.C (a ^ (2 * n + 1)) * (X : R⟦X⟧) ^ (n * (3 * n + 5) / 2 + 1) *
    PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X ^ 2)) (X ^ 3) (n + 1)) 1

/-- The Book p. 38–39 alternating mod-3 pentagonal series:
`1 - a²x³ + a³x⁶ - a⁵x¹⁵ + a⁶x²¹ - ⋯ = ψ^{(0)}_a(x) - ψ^{(2)}_a(x)`. -/
noncomputable def mod3PentSeries (a : R) : R⟦X⟧ :=
  psiMod3_0 a - psiMod3_2 a

lemma mod3Series1_eq (a : R) : mod3Series1 a = psiMod3_0 a - psiMod3_1 a := by
  have h := master_mod3_T (c := PowerSeries.C a * (X : R⟦X⟧)) (y := (X : R⟦X⟧) ^ 3) (by simp) (by simp)
  have hLHS : mod3Series1 a = psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (PowerSeries.C a * X) ^ (2 * n) *
      (X ^ 3) ^ (n * (n - 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) (X ^ 3) (n + 1)) 1) := by
    refine psSum_congr fun n ↦ ?_
    have hexp : 2 * n + 3 * (n * (n - 1) / 2) = n * (3 * n + 1) / 2 := by
      have := two_dvd_mul_pred n; have := two_dvd_pent_plus n
      have : 2 * (2 * n) + 3 * (n * (n - 1)) = n * (3 * n + 1) := by
        cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [mul_pow, ← map_pow, ← pow_mul, ← hexp, pow_add]; ring
  rw [hLHS, h]
  congr 1
  · refine psSum_congr fun m ↦ ?_
    have hexp : 3 * m + 3 * (m * (3 * m - 1) / 2) = triNat (3 * m) := by
      have := two_dvd_pent_minus m; have := two_mul_triNat (3 * m)
      have : 2 * (3 * m) + 3 * (m * (3 * m - 1)) = (3 * m) * (3 * m + 1) := by
        cases m with | zero => simp | succ k => rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]; ring
      omega
    rw [mul_pow, ← map_pow, ← pow_mul, mul_assoc, ← pow_add, hexp]
  · refine psSum_congr fun m ↦ ?_
    have hexp : 3 * m + 1 + 3 * (m * (3 * m + 1) / 2) = triNat (3 * m + 1) := by
      have := Nat.mul_div_cancel' (two_dvd_pent_plus m); have := two_mul_triNat (3 * m + 1); nlinarith
    rw [mul_pow, ← map_pow, ← pow_mul, mul_assoc, ← pow_add, hexp]

lemma mod3Series2_eq (a : R) : mod3Series2 a = psiMod3_1 a - psiMod3_2 a := by
  have hc : (PowerSeries.C a * (X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h := congrArg (PowerSeries.C a * (X : R⟦X⟧) * ·)
    (master_mod3_T hc (by simp : ((X : R⟦X⟧) ^ 3).constantCoeff = 0))
  rw [mul_sub,
    ← psSum_mul_left _ (fun n d hd ↦ by
      rw [mul_assoc ((-1 : R⟦X⟧) ^ n * _)]
      exact coeff_mul_pow_mul_zero hc (by omega)),
    ← psSum_mul_left _ (fun m d hd ↦ by rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt hc (by omega)),
    ← psSum_mul_left _ (fun m d hd ↦ by rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt hc (by omega))] at h
  have hLHS : psSum (fun n ↦ PowerSeries.C a * X *
      ((-1 : R⟦X⟧) ^ n * (PowerSeries.C a * X ^ 2) ^ (2 * n) * (X ^ 3) ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X ^ 2)) (X ^ 3) (n + 1)) 1)) =
      mod3Series2 a := by
    refine psSum_congr fun n ↦ ?_
    have hexp : 1 + 2 * (2 * n) + 3 * (n * (n - 1) / 2) = n * (3 * n + 5) / 2 + 1 := by
      have := two_dvd_mul_pred n
      have h2' : 2 ∣ n * (3 * n + 5) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 * (k + k) + 5), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 4), by ring⟩
      have : 2 * (2 * (2 * n)) + 3 * (n * (n - 1)) = n * (3 * n + 5) := by
        cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← hexp, pow_add X, pow_add X, pow_one,
      pow_succ a (2 * n), map_mul]; ring
  rw [← hLHS, h]
  congr 1
  · refine psSum_congr fun m ↦ ?_
    have hexp : 1 + 2 * (3 * m) + 3 * (m * (3 * m - 1) / 2) = triNat (3 * m + 1) := by
      have := Nat.mul_div_cancel' (two_dvd_pent_minus m); have := two_mul_triNat (3 * m + 1)
      have : 2 * (1 + 2 * (3 * m)) + 3 * (m * (3 * m - 1)) = (3 * m + 1) * (3 * m + 2) := by
        cases m with | zero => simp | succ k => rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]; ring
      nlinarith
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← hexp, pow_add X, pow_add X, pow_one,
      pow_succ a (3 * m), map_mul]; ring
  · refine psSum_congr fun m ↦ ?_
    have hexp : 1 + 2 * (3 * m + 1) + 3 * (m * (3 * m + 1) / 2) = triNat (3 * m + 2) := by
      have := Nat.mul_div_cancel' (two_dvd_pent_plus m); have := two_mul_triNat (3 * m + 2); nlinarith
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← hexp, pow_add X, pow_add X, pow_one,
      pow_succ a (3 * m + 1), map_mul]; ring

/-- Catalog ID: LN_p039_pt_sum
Book p. 39, second entry (over any commutative ring `R` and parameter `a : R`):
the sum of the two Book p. 38 mod-3 partial-theta series equals
`1 - a²x³ + a³x⁶ - a⁵x¹⁵ + a⁶x²¹ - ⋯`. -/
theorem LN_p039_pt_sum (a : R) :
    mod3Series1 a + mod3Series2 a = mod3PentSeries a := by
  rw [mod3Series1_eq, mod3Series2_eq, mod3PentSeries]; ring

/-- Catalog ID: LN_p038_pt_mod3_1_slip
Exact corrected form of Book p. 38, third entry (2× division-free form over any `CommRing R`):
`2 * mod3Series1 a = mod3PentSeries a + (ψ_a(x) - 3 a x ψ_{a³}(x⁹))`. -/
theorem LN_p038_pt_mod3_1_corrected (a : R) :
    2 * mod3Series1 a =
      mod3PentSeries a +
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi (a ^ 3)).expand 9 (by decide)) := by
  unfold mod3PentSeries
  linear_combination 2 * mod3Series1_eq a - partialThetaPsi_eq_sum_mod3 a - 3 * psiMod3_1_eq a

/-- Catalog ID: LN_p038_pt_mod3_2_slip
Exact corrected form of Book p. 38, fourth entry (2× division-free form over any `CommRing R`):
`2 * mod3Series2 a = mod3PentSeries a - (ψ_a(x) - 3 a x ψ_{a³}(x⁹))`. -/
theorem LN_p038_pt_mod3_2_corrected (a : R) :
    2 * mod3Series2 a =
      mod3PentSeries a -
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi (a ^ 3)).expand 9 (by decide)) := by
  unfold mod3PentSeries
  linear_combination 2 * mod3Series2_eq a + partialThetaPsi_eq_sum_mod3 a + 3 * psiMod3_1_eq a

lemma coeff_ten_slip_diff (a : R) :
    (3 * PowerSeries.C a * X *
      ((partialThetaPsi a).expand 9 (by decide) -
        (partialThetaPsi (a ^ 3)).expand 9 (by decide))).coeff 10 =
      3 * (a ^ 2 - a ^ 4) := by
  have hlow : Low (partialThetaPsi a - partialThetaPsi (a ^ 3)) 0 (a - a ^ 3) := by
    simpa using (low_partialThetaPsi a).sub (low_partialThetaPsi (a ^ 3))
  have h9 := PowerSeries.coeff_expand_mul 9 (by decide)
    (partialThetaPsi a - partialThetaPsi (a ^ 3)) 1
  simp only [mul_one, hlow.2] at h9
  rw [← map_sub, show (3 : R⟦X⟧) * PowerSeries.C a * X = PowerSeries.C (3 * a) * X by
      rw [map_mul, map_ofNat],
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, h9]
  ring

private lemma two_mul_C_half : (2 : ℚ⟦X⟧) * PowerSeries.C ((1 : ℚ) / 2) = 1 := by
  rw [show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from rfl, ← map_mul]; norm_num

/-- Catalog ID: LN_p038_pt_mod3_1_slip
Exact degree-10 discrepancy of Ramanujan's Book p. 38, third entry parameter slip (2× form over
any `CommRing R`): replacing `ψ_{a³}(x⁹)` with `ψ_a(x⁹)` yields discrepancy `3(a² - a⁴)` at `x¹⁰`. -/
theorem LN_p038_pt_mod3_1_slip_coeff_ten (a : R) :
    (2 * mod3Series1 a -
      (mod3PentSeries a +
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi a).expand 9 (by decide)))).coeff 10 =
      3 * (a ^ 2 - a ^ 4) := by
  rw [show 2 * mod3Series1 a -
        (mod3PentSeries a +
          (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi a).expand 9 (by decide))) =
      3 * PowerSeries.C a * X *
        ((partialThetaPsi a).expand 9 (by decide) -
          (partialThetaPsi (a ^ 3)).expand 9 (by decide)) by
      linear_combination LN_p038_pt_mod3_1_corrected a,
    coeff_ten_slip_diff]

/-- Catalog ID: LN_p038_pt_mod3_1_slip
Formal disproof of Ramanujan's Book p. 38, third entry slip for any `a : R` with `3(a² - a⁴) ≠ 0`. -/
theorem LN_p038_pt_mod3_1_slip_disproof {a : R} (ha : 3 * (a ^ 2 - a ^ 4) ≠ 0) :
    2 * mod3Series1 a ≠
      mod3PentSeries a +
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi a).expand 9 (by decide)) := fun h ↦ by
  have hc := LN_p038_pt_mod3_1_slip_coeff_ten a
  rw [h, sub_self, map_zero] at hc; exact ha hc.symm

/-- Catalog ID: LN_p038_pt_mod3_1_slip
Concrete disproof over `ℚ` at the catalog test point `a = 1/2` (matching `cas_discrepancy`:
`(LHS - RHS_slip).coeff 10 = 9/32 ≠ 0`). -/
theorem LN_p038_pt_mod3_1_slip_disproof_rat :
    mod3Series1 ((1 : ℚ) / 2) ≠
      PowerSeries.C ((1 : ℚ) / 2) * mod3PentSeries ((1 : ℚ) / 2) +
        PowerSeries.C ((1 : ℚ) / 2) *
          (partialThetaPsi ((1 : ℚ) / 2) -
            3 * PowerSeries.C ((1 : ℚ) / 2) * X *
              (partialThetaPsi ((1 : ℚ) / 2)).expand 9 (by decide)) := fun h ↦
  LN_p038_pt_mod3_1_slip_disproof (a := (1 : ℚ) / 2) (by norm_num) <| by
    linear_combination 2 * h + (mod3PentSeries ((1 : ℚ) / 2) +
      (partialThetaPsi ((1 : ℚ) / 2) - 3 * PowerSeries.C ((1 : ℚ) / 2) * X *
        (partialThetaPsi ((1 : ℚ) / 2)).expand 9 (by decide))) * two_mul_C_half

/-- Catalog ID: LN_p038_pt_mod3_2_slip
Exact degree-10 discrepancy of Ramanujan's Book p. 38, fourth entry parameter slip (2× form over
any `CommRing R`): replacing `ψ_{a³}(x⁹)` with `ψ_a(x⁹)` yields discrepancy `-3(a² - a⁴)` at `x¹⁰`. -/
theorem LN_p038_pt_mod3_2_slip_coeff_ten (a : R) :
    (2 * mod3Series2 a -
      (mod3PentSeries a -
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi a).expand 9 (by decide)))).coeff 10 =
      -(3 * (a ^ 2 - a ^ 4)) := by
  rw [show 2 * mod3Series2 a -
        (mod3PentSeries a -
          (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi a).expand 9 (by decide))) =
      -(3 * PowerSeries.C a * X *
        ((partialThetaPsi a).expand 9 (by decide) -
          (partialThetaPsi (a ^ 3)).expand 9 (by decide))) by
      linear_combination LN_p038_pt_mod3_2_corrected a,
    map_neg, coeff_ten_slip_diff]

/-- Catalog ID: LN_p038_pt_mod3_2_slip
Formal disproof of Ramanujan's Book p. 38, fourth entry slip for any `a : R` with `3(a² - a⁴) ≠ 0`. -/
theorem LN_p038_pt_mod3_2_slip_disproof {a : R} (ha : 3 * (a ^ 2 - a ^ 4) ≠ 0) :
    2 * mod3Series2 a ≠
      mod3PentSeries a -
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi a).expand 9 (by decide)) := fun h ↦ by
  have hc := LN_p038_pt_mod3_2_slip_coeff_ten a
  rw [h, sub_self, map_zero] at hc; exact ha (neg_eq_zero.mp hc.symm)

/-- Catalog ID: LN_p038_pt_mod3_2_slip
Concrete disproof over `ℚ` at the catalog test point `a = 1/2` (matching `cas_discrepancy`:
`(LHS - RHS_slip).coeff 10 = -9/32 ≠ 0`). -/
theorem LN_p038_pt_mod3_2_slip_disproof_rat :
    mod3Series2 ((1 : ℚ) / 2) ≠
      PowerSeries.C ((1 : ℚ) / 2) * mod3PentSeries ((1 : ℚ) / 2) -
        PowerSeries.C ((1 : ℚ) / 2) *
          (partialThetaPsi ((1 : ℚ) / 2) -
            3 * PowerSeries.C ((1 : ℚ) / 2) * X *
              (partialThetaPsi ((1 : ℚ) / 2)).expand 9 (by decide)) := fun h ↦
  LN_p038_pt_mod3_2_slip_disproof (a := (1 : ℚ) / 2) (by norm_num) <| by
    linear_combination 2 * h + (mod3PentSeries ((1 : ℚ) / 2) -
      (partialThetaPsi ((1 : ℚ) / 2) - 3 * PowerSeries.C ((1 : ℚ) / 2) * X *
        (partialThetaPsi ((1 : ℚ) / 2)).expand 9 (by decide))) * two_mul_C_half

end Mod3Identities

/-! ### Section 4: Book p. 36 Bottom and Book p. 37 Bottom Partial-Theta Identities
    (`LN_p036_pt_bot`, `LN_p037_pt_bot`) -/

section BottomIdentities

variable {R : Type*} [CommRing R]

private lemma inv_one_add_mul_poch_shift {u q : R⟦X⟧} (hu : u.constantCoeff = 0) (n : ℕ) :
    PowerSeries.invOfUnit (1 + u) 1 * PowerSeries.invOfUnit (qPochhammer (-u * q) q n) 1 =
      PowerSeries.invOfUnit (qPochhammer (-u) q (n + 1)) 1 := by
  rw [invOfUnit_mul_invOfUnit (by simp [hu]) (constantCoeff_qPochhammer_eq_one (by simp [hu]) n),
    qPochhammer_succ', sub_neg_eq_add]

/-- Catalog ID: LN_p036_pt_bot
Book p. 36, bottom entry (over any commutative ring `R` and parameter `a : R`):
`1 - a²x/(1-a²x²) + a⁴x⁴/((1-a²x²)(1-a²x⁴)) - ⋯ = 1 - a(ax/(1+ax) + a²x²/((1+ax)(1+ax²)) + ⋯)`. -/
theorem LN_p036_pt_bot (a : R) :
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * PowerSeries.C (a ^ (2 * n)) * (X : R⟦X⟧) ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer (PowerSeries.C (a ^ 2) * X ^ 2) (X ^ 2) n) 1) =
      1 - PowerSeries.C a * psSum (fun n ↦ PowerSeries.C (a ^ (n + 1)) * (X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) X (n + 1)) 1) := by
  have hax : (PowerSeries.C a * (X : R⟦X⟧)).constantCoeff = 0 := by simp
  have hrf := congrArg
    (PowerSeries.C (a ^ 2) * (X : R⟦X⟧) * PowerSeries.invOfUnit (1 + PowerSeries.C a * X) 1 * ·)
    (rogers_fine_identity (0 : R⟦X⟧) (-(PowerSeries.C a * X)) PowerSeries.constantCoeff_X hax)
  rw [rogersFineLHS, rogersFineRHS,
    ← psSum_mul_left _ (coeff_rogersFineLHSTerm_eq_zero_of_lt _ _ _ hax),
    ← psSum_mul_left _ (coeff_rogersFineRHSTerm_eq_zero_of_lt _ _ _ hax)] at hrf
  rw [psSum_succ (fun n d hd ↦ coeff_mul_pow_mul_zero PowerSeries.constantCoeff_X (by nlinarith)),
    ← psSum_mul_left (PowerSeries.C a) (fun n d hd ↦ coeff_mul_pow_mul_zero PowerSeries.constantCoeff_X (by omega))]
  simp only [pow_zero, Nat.mul_zero, map_one, one_mul, qPochhammer_zero, invOfUnit_one_eq_one]
  rw [sub_eq_add_neg]
  congr 1
  rw [show psSum (fun n ↦ PowerSeries.C a * (PowerSeries.C (a ^ (n + 1)) * (X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) X (n + 1)) 1)) =
      psSum (fun n ↦ PowerSeries.C (a ^ 2) * X * PowerSeries.invOfUnit (1 + PowerSeries.C a * X) 1 *
        rogersFineLHSTerm 0 (-(PowerSeries.C a * X)) X (PowerSeries.C a * X) n) from
      psSum_congr fun n ↦ by
        simp only [rogersFineLHSTerm, zero_mul, qPochhammer_zero_left, one_mul]
        rw [mul_pow, ← map_pow, ← inv_one_add_mul_poch_shift hax n, pow_succ', pow_succ', map_mul,
          sq, map_mul]; ring,
    hrf, ← psSum_neg]
  refine psSum_congr fun n ↦ ?_
  simp only [rogersFineRHSTerm, zero_mul, qPochhammer_zero_left, one_mul, sub_zero, mul_one,
    qPochhammerHom, Finset.prod_const, Finset.card_range]
  have hinv : PowerSeries.invOfUnit (1 + PowerSeries.C a * X) 1 *
      PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X) * X) X n *
        qPochhammer (PowerSeries.C a * X) X (n + 1)) 1 =
      PowerSeries.invOfUnit (qPochhammer (PowerSeries.C (a ^ 2) * X ^ 2) (X ^ 2) (n + 1)) 1 := by
    rw [invOfUnit_mul_invOfUnit (by simp) (by simp [constantCoeff_qPochhammer_eq_one, hax]),
      ← mul_assoc, ← sub_neg_eq_add, ← qPochhammer_succ', mul_comm, qPochhammer_neg_mul, mul_pow, ← map_pow]
  rw [show (-(PowerSeries.C a * (X : R⟦X⟧))) ^ n = (-1) ^ n * PowerSeries.C (a ^ n) * X ^ n by
      rw [show -(PowerSeries.C a * (X : R⟦X⟧)) = (-1) * (PowerSeries.C a * X) by ring,
        mul_pow, mul_pow, ← map_pow, mul_assoc],
    mul_pow, ← map_pow, pow_succ (-1 : R⟦X⟧),
    show 2 * (n + 1) = 2 + n + n by ring, show (n + 1) * (n + 1) = 1 + n + n + n * n by ring,
    pow_add a, pow_add a, map_mul, map_mul, pow_add X, pow_add X, pow_add X, pow_one, ← hinv]
  ring

/-- Catalog ID: LN_p037_pt_bot
Book p. 37, bottom entry (over any commutative ring `R`):
`1 + x² - x¹⁰ - x¹⁶ + ⋯ = 1/(1+x) + x/((1+x)(1+x³)) + x²/((1+x)(1+x³)(1+x⁵)) + ⋯`,
where the LHS is `∑_{n≥0} (-1)^n x^{6n²+4n} + x² ∑_{n≥0} (-1)^n x^{6n²+8n}`. -/
theorem LN_p037_pt_bot (R : Type*) [CommRing R] :
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 4 * n)) +
      (X : R⟦X⟧) ^ 2 * psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 8 * n)) =
    psSum (fun n ↦ (X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1)) 1) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  set pref : R⟦X⟧ := PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1
  have hpref := congrArg (pref * ·)
    (rogers_fine_identity (0 : R⟦X⟧) (-X) (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0) hX)
  rw [rogersFineLHS, rogersFineRHS,
    ← psSum_mul_left pref (coeff_rogersFineLHSTerm_eq_zero_of_lt _ _ _ hX),
    ← psSum_mul_left pref (coeff_rogersFineRHSTerm_eq_zero_of_lt _ _ _ hX)] at hpref
  have hRHS_eq : psSum (fun n ↦ pref * rogersFineLHSTerm (0 : R⟦X⟧) (-X) (X ^ 2) X n) =
      psSum (fun n ↦ (X : R⟦X⟧) ^ n *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1)) 1) :=
    psSum_congr fun n ↦ by
      simp only [pref, rogersFineLHSTerm, zero_mul, qPochhammer_zero_left, one_mul]
      rw [← mul_assoc, inv_one_add_mul_poch_shift hX n, mul_comm]
  have hMID_eq : psSum (fun n ↦ pref * rogersFineRHSTerm (0 : R⟦X⟧) (-X) (X ^ 2) X n) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (-(X ^ 2 : R⟦X⟧)) ^ (2 * n) *
        ((X : R⟦X⟧) ^ 4) ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-(-(X ^ 2 : R⟦X⟧))) (X ^ 4) (n + 1)) 1) := by
    refine psSum_congr fun n ↦ ?_
    simp only [pref, rogersFineRHSTerm, zero_mul, qPochhammer_zero_left, one_mul, sub_zero,
      mul_one, neg_neg, qPochhammerHom, Finset.prod_const, Finset.card_range]
    have hinv : PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
        PowerSeries.invOfUnit (qPochhammer (-X * X ^ 2) (X ^ 2) n * qPochhammer X (X ^ 2) (n + 1)) 1 =
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (n + 1)) 1 := by
      rw [invOfUnit_mul_invOfUnit (by simp) (by simp [constantCoeff_qPochhammer_eq_one, hX]),
        ← mul_assoc, ← sub_neg_eq_add, ← qPochhammer_succ', mul_comm, qPochhammer_neg_mul,
        show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring]
    have hexp : 4 * n + 4 * (n * (n - 1) / 2) = n + n + 2 * (n * n) := by
      have := two_dvd_mul_pred n
      have : 2 * (4 * n) + 4 * (n * (n - 1)) = 2 * (n + n + 2 * (n * n)) := by
        cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
      omega
    have hXeq : (X : R⟦X⟧) ^ (4 * n) * X ^ (4 * (n * (n - 1) / 2)) =
        X ^ n * X ^ n * X ^ (2 * (n * n)) := by rw [← pow_add, hexp, pow_add, pow_add]
    rw [show (-X : R⟦X⟧) ^ n = (-1 : R⟦X⟧) ^ n * X ^ n by
        rw [show (-X : R⟦X⟧) = (-1) * X by ring, mul_pow],
      show (-(X ^ 2 : R⟦X⟧)) ^ (2 * n) = (X : R⟦X⟧) ^ (4 * n) by
        rw [pow_mul, neg_sq, ← pow_mul, ← pow_mul, show 2 * (2 * n) = 4 * n by ring],
      ← pow_mul, ← pow_mul, ← hinv]
    linear_combination -((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
      PowerSeries.invOfUnit (qPochhammer (-X * X ^ 2) (X ^ 2) n * qPochhammer X (X ^ 2) (n + 1)) 1) * hXeq
  rw [← hRHS_eq, hpref, hMID_eq,
    master_mod3_T (c := -((X : R⟦X⟧) ^ 2)) (y := (X : R⟦X⟧) ^ 4) (by simp) (by simp),
    ← psSum_mul_left ((X : R⟦X⟧) ^ 2) (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hX (by nlinarith)),
    sub_eq_add_neg, ← psSum_neg]
  have hneg3 : ∀ m : ℕ, (-(X ^ 2 : R⟦X⟧)) ^ (3 * m) = (-1 : R⟦X⟧) ^ m * X ^ (6 * m) := fun m ↦ by
    rw [show (-(X ^ 2 : R⟦X⟧)) = (-1) * X ^ 2 by ring, mul_pow, ← pow_mul,
      show (-1 : R⟦X⟧) ^ (3 * m) = ((-1) ^ 3) ^ m by rw [pow_mul],
      show (-1 : R⟦X⟧) ^ 3 = -1 by ring, show 2 * (3 * m) = 6 * m by ring]
  congr 1
  · refine psSum_congr fun m ↦ ?_
    have hexp : 6 * m + 4 * (m * (3 * m - 1) / 2) = 6 * m * m + 4 * m := by
      have := two_dvd_pent_minus m
      have : 6 * m + 2 * (m * (3 * m - 1)) = 6 * m * m + 4 * m := by
        cases m with | zero => simp | succ k => rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]; ring
      omega
    rw [hneg3, ← pow_mul, ← hexp, pow_add]; ring
  · refine psSum_congr fun m ↦ ?_
    have hexp : 6 * m + 4 * (m * (3 * m + 1) / 2) = 6 * m * m + 8 * m := by
      have := two_dvd_pent_plus m
      have : 6 * m + 2 * (m * (3 * m + 1)) = 6 * m * m + 8 * m := by ring
      omega
    rw [pow_succ (-(X ^ 2 : R⟦X⟧)) (3 * m), hneg3, ← pow_mul, ← hexp, pow_add]; ring

end BottomIdentities

end LostNotebook.Wave3.PartialThetaMod3
