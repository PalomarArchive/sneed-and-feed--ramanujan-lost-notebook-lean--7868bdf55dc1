/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.PartitionTau
public import LostNotebook.Core.RamanujanTheta
public import LostNotebook.PartitionTau.Mod5
public import LostNotebook.PartitionTau.TauCongruences
public import LostNotebook.ContinuedFractions.RogersRamanujanCF.Core
public import LostNotebook.Wave3.UchimuraLambert.LambertP47

/-!
# Algebraic Section 3 Closures (Moduli 2, 3, 5, 25)

This module closes six deferred Section 3 Partition & Tau entries by purely algebraic and
existing-library arguments (zero analytic prerequisites):

* `LN_p138_eq3_6`: `(x^5;x^5)_∞ · x · ∑ p(5n+4) x^n ≡ 5 ∑ n σ₁(n) x^n (mod 25)`
* `LN_p151_eq11_1`: `(x^4;x^4)_∞ / (x;x)_∞ ≡ ψ(x) (mod 2)`
* `LN_p151_eq11_4`: `x (x^9;x^9)_∞^3 / (x^3;x^3)_∞ = ∑_{3 ∤ n} x^n / (1 + x^n + x^{2n})`
* `LN_p151_eq11_5`: `(x^9;x^9)_∞ / (x;x)_∞ ≡ ∑_{n ≥ 0} σ₁(3n+1) x^n (mod 3)`
* `LN_p139_eq4_6`: `(x;x)_∞^5 / (x^5;x^5)_∞ = 1 - 5 ∑_{n ≥ 1} (n/5) n x^n / (1 - x^n)`
* `LN_p139_eq4_5`: `x (x^5;x^5)_∞^5 / (x;x)_∞ = ∑_{n ≥ 1} (n/5) x^n / (1 - x^n)^2`

It also exports the canonical Legendre symbols `legendre3`, `legendre5`, `legendre7` and
elementary divisor-sum Lambert series helpers reused across `SturmClosure`.
-/

@[expose] public section

open Finset Function PowerSeries
open scoped ArithmeticFunction.sigma
open LostNotebook LostNotebook.PartitionTau LostNotebook.Wave3.UchimuraLambert

namespace LostNotebook.PartitionTau.SturmClosure

/-! ### Canonical Legendre Symbols mod 3, 5, 7 -/

section LegendreSymbols

/-- Legendre symbol `(n / 3)` on `ℕ`. -/
def legendre3 (n : ℕ) : ℤ :=
  match n % 3 with
  | 1 => 1
  | 2 => -1
  | _ => 0

/-- Legendre symbol `(n / 5)` on `ℕ`. -/
def legendre5 (n : ℕ) : ℤ :=
  match n % 5 with
  | 1 | 4 => 1
  | 2 | 3 => -1
  | _ => 0

/-- Legendre symbol `(n / 7)` on `ℕ`. -/
def legendre7 (n : ℕ) : ℤ :=
  match n % 7 with
  | 1 | 2 | 4 => 1
  | 3 | 5 | 6 => -1
  | _ => 0

@[simp] lemma legendre3_zero : legendre3 0 = 0 := rfl
@[simp] lemma legendre5_zero : legendre5 0 = 0 := rfl
@[simp] lemma legendre7_zero : legendre7 0 = 0 := rfl

lemma legendre3_mod (n : ℕ) : legendre3 (n % 3) = legendre3 n := by simp [legendre3]
lemma legendre5_mod (n : ℕ) : legendre5 (n % 5) = legendre5 n := by simp [legendre5]
lemma legendre7_mod (n : ℕ) : legendre7 (n % 7) = legendre7 n := by simp [legendre7]

lemma legendre3_mul (a b : ℕ) : legendre3 (a * b) = legendre3 a * legendre3 b := by
  have ha := Nat.mod_lt a (by decide : 0 < 3); have hb := Nat.mod_lt b (by decide : 0 < 3)
  unfold legendre3; rw [Nat.mul_mod]; interval_cases (a % 3) <;> interval_cases (b % 3) <;> rfl

lemma legendre5_mul (a b : ℕ) : legendre5 (a * b) = legendre5 a * legendre5 b := by
  have ha := Nat.mod_lt a (by decide : 0 < 5); have hb := Nat.mod_lt b (by decide : 0 < 5)
  unfold legendre5; rw [Nat.mul_mod]; interval_cases (a % 5) <;> interval_cases (b % 5) <;> rfl

lemma legendre7_mul (a b : ℕ) : legendre7 (a * b) = legendre7 a * legendre7 b := by
  have ha := Nat.mod_lt a (by decide : 0 < 7); have hb := Nat.mod_lt b (by decide : 0 < 7)
  unfold legendre7; rw [Nat.mul_mod]; interval_cases (a % 7) <;> interval_cases (b % 7) <;> rfl

lemma legendre5_sq_of_not_dvd {n : ℕ} (hn : ¬ 5 ∣ n) : legendre5 n * legendre5 n = 1 := by
  have hlt := Nat.mod_lt n (by decide : 0 < 5)
  have hne : n % 5 ≠ 0 := fun h ↦ hn (Nat.dvd_of_mod_eq_zero h)
  unfold legendre5; interval_cases (n % 5) <;> first | contradiction | rfl

end LegendreSymbols

/-! ### Elementary `PowerSeries` / `invOfUnit` Helpers -/

section PowerSeriesHelpers

private lemma dvd_sub_self_iff {k m : ℕ} (hle : k ≤ m) : k ∣ m - k ↔ k ∣ m :=
  ⟨fun ⟨t, ht⟩ ↦ ⟨t + 1, by rw [Nat.mul_succ]; omega⟩,
   fun ⟨t, ht⟩ ↦ by
     cases t with
     | zero => exact ⟨0, by simp [ht]⟩
     | succ t => exact ⟨t, by rw [Nat.mul_succ] at ht; omega⟩⟩

private lemma invOfUnit_one_sub_X_pow (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ k) 1 =
      PowerSeries.mk fun m ↦ if k ∣ m then (1 : R) else 0 := by
  have hcc : (1 - (X : R⟦X⟧) ^ k).constantCoeff = 1 := by simp [zero_pow hk.ne']
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  rw [mul_invOfUnit_of_eq_one hcc]
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hle : k ≤ m
  · have hm0 : m ≠ 0 := by omega
    simp [hm0, hle, dvd_sub_self_iff hle]
  · have hnd : k ∣ m ↔ m = 0 := ⟨fun ⟨t, ht⟩ ↦ by cases t <;> [simpa using ht; nlinarith], fun h ↦ h ▸ dvd_zero k⟩
    simp [hle, hnd]

private lemma invOfUnit_one_sub_X_pow_sq (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    (PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ k) 1) ^ 2 =
      PowerSeries.mk fun m ↦ if k ∣ m then ((m / k + 1 : ℕ) : R) else 0 := by
  have hcc : (1 - (X : R⟦X⟧) ^ k).constantCoeff = 1 := by simp [zero_pow hk.ne']
  apply ((isUnit_of_constantCoeff_eq_one hcc).pow 2).mul_left_cancel
  rw [← mul_pow, mul_invOfUnit_of_eq_one hcc, one_pow, pow_two, mul_assoc]
  suffices hmul : (1 - (X : R⟦X⟧) ^ k) *
      (PowerSeries.mk fun m ↦ if k ∣ m then ((m / k + 1 : ℕ) : R) else 0) =
      PowerSeries.mk fun m ↦ if k ∣ m then (1 : R) else 0 by
    rw [hmul, ← invOfUnit_one_sub_X_pow R hk, mul_invOfUnit_of_eq_one hcc]
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_mk]
  by_cases hle : k ≤ m
  · rw [ite_eq_left hle, if_congr (dvd_sub_self_iff hle) rfl rfl]
    split_ifs with hd
    · obtain ⟨t, rfl⟩ := hd
      cases t with
      | zero => omega
      | succ t =>
        rw [Nat.mul_div_right (t + 1) hk, show k * (t + 1) - k = k * t by rw [Nat.mul_succ]; omega,
          Nat.mul_div_right t hk]; push_cast; ring
    · simp
  · have hnd : k ∣ m ↔ m = 0 := ⟨fun ⟨t, ht⟩ ↦ by cases t <;> [simpa using ht; nlinarith], fun h ↦ h ▸ dvd_zero k⟩
    rw [ite_eq_right hle, sub_zero, if_congr hnd rfl rfl, if_congr hnd rfl rfl]
    split_ifs with hm0 <;> [subst hm0; skip] <;> simp

private lemma coeff_X_pow_mul_invOfUnit_one_sub (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ((X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (1 - X ^ n) 1).coeff m =
      if n ∣ m ∧ m ≠ 0 then (1 : R) else 0 := by
  rw [invOfUnit_one_sub_X_pow R hn, PowerSeries.coeff_X_pow_mul']
  by_cases hle : n ≤ m
  · simp [hle, dvd_sub_self_iff hle, show m ≠ 0 by omega]
  · have hnd : ¬ (n ∣ m ∧ m ≠ 0) := fun ⟨h, hm0⟩ ↦ hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h)
    simp [hle, hnd]

private lemma coeff_X_pow_mul_invOfUnit_one_sub_sq (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ((X : R⟦X⟧) ^ n * (PowerSeries.invOfUnit (1 - X ^ n) 1) ^ 2).coeff m =
      if n ∣ m ∧ m ≠ 0 then ((m / n : ℕ) : R) else 0 := by
  rw [invOfUnit_one_sub_X_pow_sq R hn, PowerSeries.coeff_X_pow_mul']
  by_cases hle : n ≤ m
  · have hm0 : m ≠ 0 := by omega
    simp only [hle, ↓reduceIte, PowerSeries.coeff_mk, dvd_sub_self_iff hle]
    rw [if_congr (and_iff_left hm0) rfl rfl]
    split_ifs with hd
    · obtain ⟨t, rfl⟩ := hd
      cases t with
      | zero => omega
      | succ t =>
        rw [show n * (t + 1) - n = n * t by rw [Nat.mul_succ]; omega,
          Nat.mul_div_right t hn, Nat.mul_div_right (t + 1) hn]
    · rfl
  · have hnd : ¬ (n ∣ m ∧ m ≠ 0) := fun ⟨h, hm0⟩ ↦ hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h)
    simp [hle, hnd]

private lemma invOfUnit_cyclotomic3 (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ k + (X : R⟦X⟧) ^ (2 * k)) 1 =
      (1 - (X : R⟦X⟧) ^ k) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (3 * k)) 1 := by
  have hcc1 : (1 + (X : R⟦X⟧) ^ k + (X : R⟦X⟧) ^ (2 * k)).constantCoeff = 1 := by
    simp [zero_pow hk.ne', zero_pow (by omega : 2 * k ≠ 0)]
  have hcc3 : (1 - (X : R⟦X⟧) ^ (3 * k)).constantCoeff = 1 := by
    simp [zero_pow (by omega : 3 * k ≠ 0)]
  have hfac : (1 + (X : R⟦X⟧) ^ k + (X : R⟦X⟧) ^ (2 * k)) * (1 - (X : R⟦X⟧) ^ k) =
      1 - (X : R⟦X⟧) ^ (3 * k) := by
    rw [show (X : R⟦X⟧) ^ (2 * k) = ((X : R⟦X⟧) ^ k) ^ 2 by rw [← pow_mul, mul_comm],
      show (X : R⟦X⟧) ^ (3 * k) = ((X : R⟦X⟧) ^ k) ^ 3 by rw [← pow_mul, mul_comm]]; ring
  apply (isUnit_of_constantCoeff_eq_one hcc1).mul_left_cancel
  rw [mul_invOfUnit_of_eq_one hcc1, ← mul_assoc, hfac, mul_invOfUnit_of_eq_one hcc3]

private lemma expand_expand_ps {R : Type*} [CommRing R] {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (f : R⟦X⟧) :
    (f.expand a ha).expand b hb = f.expand (a * b) (mul_ne_zero ha hb) := by
  ext n
  by_cases hdiv : a * b ∣ n
  · obtain ⟨k, rfl⟩ := hdiv
    rw [show a * b * k = b * (a * k) by ring, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_expand_mul, show b * (a * k) = (a * b) * k by ring,
      PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd (a * b) (mul_ne_zero ha hb) f hdiv]
    by_cases hbd : b ∣ n
    · obtain ⟨m, rfl⟩ := hbd
      rw [PowerSeries.coeff_expand_mul,
        PowerSeries.coeff_expand_of_not_dvd a ha f fun ⟨k, hk⟩ ↦ hdiv ⟨k, by rw [hk]; ring⟩]
    · rw [PowerSeries.coeff_expand_of_not_dvd b hb _ hbd]

private lemma sum_range_dvd_eq_sum_divisors {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
    ∑ n ∈ Finset.range (m + 1), (if n ∣ m ∧ m ≠ 0 then f n else 0) =
      ∑ d ∈ m.divisors, f d := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    exact ⟨fun ⟨_, hnm, _⟩ ↦ ⟨hnm, hm0⟩,
      fun ⟨hnm, _⟩ ↦ ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hnm), hnm, hm0⟩⟩

end PowerSeriesHelpers

/-! ### 1. `LN_p138_eq3_6`: Mod-25 Intermediate Congruence for `p(5n + 4)` -/

section Eq3_6

/-- Catalog ID: LN_p138_eq3_6
Ramanujan's MS p. (4), eq. (3.6) (generating-function congruence in `(ZMod 25)⟦X⟧`):
`(x^5; x^5)_∞ · x · (∑_{n ≥ 0} p(5n+4) x^n) ≡ 5 ∑_{n ≥ 1} n σ₁(n) x^n (mod 25)`. -/
theorem eulerProdPow5_mul_X_mul_dissect5_4_zmod25 :
    eulerProdPow (ZMod 25) 5 * X * dissect 5 4 (partitionGenFun (ZMod 25)) =
      (5 : (ZMod 25)⟦X⟧) * qDeriv (sigmaGen (ZMod 25) 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hLHS : eulerProdPow (ZMod 25) 5 * X * dissect 5 4 (partitionGenFun (ZMod 25)) =
      (5 : (ZMod 25)⟦X⟧) * (X * (eulerProdPow (ZMod 25) 5) ^ 6 * (partitionGenFun (ZMod 25)) ^ 6) := by
    rw [ramanujan_most_beautiful_identity_explicit (ZMod 25), smul_eq_C_mul, map_ofNat]; ring
  rw [hLHS]
  have hmod5 : X * (eulerProdPow (ZMod 5) 5) ^ 6 * (partitionGenFun (ZMod 5)) ^ 6 =
      qDeriv (sigmaGen (ZMod 5) 1) := by
    rw [← LostNotebook.eulerProd_pow_prime_zmod 5, ← tauGenFun_zmod5_eq_qDeriv_sigma1, tauGenFun]
    calc X * ((eulerProd (ZMod 5)) ^ 5) ^ 6 * (partitionGenFun (ZMod 5)) ^ 6
        = X * (eulerProd (ZMod 5)) ^ 24 * (eulerProd (ZMod 5) * partitionGenFun (ZMod 5)) ^ 6 := by ring
      _ = X * (eulerProd (ZMod 5)) ^ 24 := by rw [eulerProd_mul_partitionGenFun, one_pow, mul_one]
  set F : ℤ⟦X⟧ := X * (eulerProdPow ℤ 5) ^ 6 * (partitionGenFun ℤ) ^ 6
  set G : ℤ⟦X⟧ := qDeriv (sigmaGen ℤ 1)
  have hF : ∀ R : Type, [CommRing R] →
      PowerSeries.map (Int.castRingHom R) F = X * (eulerProdPow R 5) ^ 6 * (partitionGenFun R) ^ 6 :=
    fun R _ ↦ by simp [F, map_eulerProdPow, map_partitionGenFun]
  have hG : ∀ R : Type, [CommRing R] →
      PowerSeries.map (Int.castRingHom R) G = qDeriv (sigmaGen R 1) :=
    fun R _ ↦ by ext n; simp [G, coeff_qDeriv, coeff_sigmaGen]
  rw [← hF (ZMod 25), ← hG (ZMod 25)]
  ext n
  rw [← smul_eq_ofNat_mul 5, ← smul_eq_ofNat_mul 5, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    PowerSeries.coeff_map, PowerSeries.coeff_map, Int.coe_castRingHom, smul_eq_mul, smul_eq_mul]
  have hn5 := congrArg (PowerSeries.coeff n) hmod5
  rw [← hF (ZMod 5), ← hG (ZMod 5), PowerSeries.coeff_map, PowerSeries.coeff_map,
    Int.coe_castRingHom] at hn5
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (F.coeff n - G.coeff n) 5).mp
    (by simpa [sub_eq_zero] using hn5)
  have h25 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mpr
    (⟨k, by norm_num at hk; linarith⟩ : (25 : ℤ) ∣ 5 * F.coeff n - 5 * G.coeff n)
  simpa [sub_eq_zero] using h25

end Eq3_6

/-! ### 2. `LN_p151_eq11_1`: Mod-2 Triangular-Number Generating-Function Congruence -/

section Eq11_1

/-- Catalog ID: LN_p151_eq11_1
Ramanujan's MS p. (17), eq. (11.1) in `(ZMod 2)⟦X⟧`:
`(x^4; x^4)_∞ / (x; x)_∞ ≡ ψ(x) (mod 2)`, i.e.,
`eulerProdPow (ZMod 2) 4 * partitionGenFun (ZMod 2) = ramanujanPsi (ZMod 2)`. -/
theorem eulerProdPow4_mul_partitionGenFun_zmod2 :
    eulerProdPow (ZMod 2) 4 * partitionGenFun (ZMod 2) = ramanujanPsi (ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq : (eulerProdPow (ZMod 2) 2) ^ 2 = eulerProdPow (ZMod 2) 4 := by
    rw [eulerProdPow_eq_expand (ZMod 2) (by decide), ← map_pow,
      LostNotebook.eulerProd_pow_prime_zmod 2, eulerProdPow_eq_expand (ZMod 2) (by decide),
      expand_expand_ps (by decide) (by decide), ← eulerProdPow_eq_expand (ZMod 2) (by decide)]
  have hpsi := ramanujanPsi_mul_eulerProd (ZMod 2)
  rw [hsq] at hpsi
  linear_combination -partitionGenFun (ZMod 2) * hpsi +
    ramanujanPsi (ZMod 2) * eulerProd_mul_partitionGenFun (ZMod 2)

end Eq11_1

/-! ### 3. `LN_p151_eq11_4` & `LN_p151_eq11_5`: Level-3 Eta-Lambert Identity & Mod-3 Corollary -/

section Eq11_4_and_11_5

/-- The Lambert series `∑_{3 ∤ n} x^n / (1 + x^n + x^{2n})` in `R⟦X⟧`. -/
noncomputable def lambertMod3 (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦
    if 3 ∣ n then 0
    else (X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ n + (X : R⟦X⟧) ^ (2 * n)) 1

private lemma map_lambertMod3 (R : Type*) [CommRing R] :
    PowerSeries.map (Int.castRingHom R) (lambertMod3 ℤ) = lambertMod3 R := by
  unfold lambertMod3
  rw [map_psSum]
  refine psSum_congr fun n ↦ ?_
  split_ifs with h3
  · simp
  · have hn0 : n ≠ 0 := fun h ↦ h3 (h ▸ dvd_zero 3)
    have hcc : (1 + (X : ℤ⟦X⟧) ^ n + (X : ℤ⟦X⟧) ^ (2 * n)).constantCoeff = 1 := by
      simp [zero_pow hn0, zero_pow (by omega : 2 * n ≠ 0)]
    rw [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one (Int.castRingHom R) hcc,
      map_add, map_add, map_one, map_pow, map_pow, PowerSeries.map_X]

private lemma coeff_lambertMod3_int (m : ℕ) :
    (lambertMod3 ℤ).coeff m =
      if 3 ∣ m then 0 else ∑ d ∈ m.divisors, legendre3 d := by
  have hterm : ∀ n : ℕ,
      (if 3 ∣ n then (0 : ℤ⟦X⟧)
       else (X : ℤ⟦X⟧) ^ n * PowerSeries.invOfUnit (1 + X ^ n + X ^ (2 * n)) 1).coeff m =
      if ¬ 3 ∣ n ∧ n ∣ m then legendre3 (m / n) else 0 := by
    intro n
    by_cases h3 : 3 ∣ n
    · simp [h3]
    · rw [ite_eq_right h3]
      have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ h3 (h ▸ dvd_zero 3)
      rw [invOfUnit_cyclotomic3 ℤ hn0, invOfUnit_one_sub_X_pow ℤ (by omega : 0 < 3 * n),
        show (X : ℤ⟦X⟧) ^ n * ((1 - (X : ℤ⟦X⟧) ^ n) *
            PowerSeries.mk fun k ↦ if 3 * n ∣ k then (1 : ℤ) else 0) =
          (X : ℤ⟦X⟧) ^ n * PowerSeries.mk (fun k ↦ if 3 * n ∣ k then (1 : ℤ) else 0) -
          (X : ℤ⟦X⟧) ^ (2 * n) * PowerSeries.mk (fun k ↦ if 3 * n ∣ k then (1 : ℤ) else 0) by
            rw [show (X : ℤ⟦X⟧) ^ (2 * n) = (X : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ n by rw [← pow_add, two_mul]]; ring,
        map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      simp only [PowerSeries.coeff_mk]
      by_cases hdiv : n ∣ m
      · obtain ⟨q, rfl⟩ := hdiv
        conv_rhs => rw [ite_eq_left ⟨h3, dvd_mul_right n q⟩]
        rw [Nat.mul_div_right q hn0]
        have hmod3 := Nat.mod_lt q (by decide : 0 < 3)
        rcases q with _ | _ | q
        · simp [show ¬ n ≤ 0 by omega, show ¬ 2 * n ≤ 0 by omega]
        · simp [show ¬ 2 * n ≤ n by omega, legendre3]
        · have hd1 : 3 * n ∣ n * (q + 2) - n ↔ (q + 2) % 3 = 1 := by
            rw [show n * (q + 2) - n = n * (q + 1) by rw [Nat.mul_succ]; omega,
              mul_comm 3 n, mul_dvd_mul_iff_left hn0.ne']; omega
          have hd2 : 3 * n ∣ n * (q + 2) - 2 * n ↔ (q + 2) % 3 = 2 := by
            rw [show n * (q + 2) - 2 * n = n * q by rw [Nat.mul_add]; omega,
              mul_comm 3 n, mul_dvd_mul_iff_left hn0.ne']; omega
          rw [ite_eq_left (by nlinarith : n ≤ n * (q + 2)),
            ite_eq_left (by nlinarith : 2 * n ≤ n * (q + 2)),
            if_congr hd1 rfl rfl, if_congr hd2 rfl rfl]
          unfold legendre3; interval_cases ((q + 2) % 3) <;> simp
      · conv_rhs => rw [ite_eq_right (fun hc ↦ hdiv hc.2)]
        have h1 : ∀ h : n ≤ m, ¬ 3 * n ∣ m - n := fun h ⟨t, ht⟩ ↦
          hdiv ⟨3 * t + 1, by have := (Nat.sub_add_cancel h).symm; rw [ht] at this; linarith⟩
        have h2 : ∀ h : 2 * n ≤ m, ¬ 3 * n ∣ m - 2 * n := fun h ⟨t, ht⟩ ↦
          hdiv ⟨3 * t + 2, by have := (Nat.sub_add_cancel h).symm; rw [ht] at this; linarith⟩
        split_ifs <;> first | exact absurd ‹_› (h1 ‹_›) | exact absurd ‹_› (h2 ‹_›) | simp
  unfold lambertMod3
  rw [coeff_psSum_eq_sum (fun n k hk ↦ by
      split_ifs with h3
      · simp
      · rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hk)
    (N := m + 1) (by omega), map_sum]
  simp_rw [hterm]
  by_cases h3m : 3 ∣ m
  · rw [ite_eq_left h3m]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    split_ifs with hc
    · obtain ⟨h3n, hnm⟩ := hc
      obtain ⟨t, ht⟩ := (Nat.Prime.dvd_mul Nat.prime_three).mp
        (by rwa [Nat.mul_div_cancel' hnm]) |>.resolve_left h3n
      simp [legendre3, ht]
    · rfl
  · rw [ite_eq_right h3m]
    have hm0 : m ≠ 0 := fun h ↦ h3m (h ▸ dvd_zero 3)
    have hfilt : ∑ n ∈ Finset.range (m + 1), (if ¬ 3 ∣ n ∧ n ∣ m then legendre3 (m / n) else 0) =
        ∑ n ∈ Finset.range (m + 1), (if n ∣ m ∧ m ≠ 0 then legendre3 (m / n) else 0) :=
      Finset.sum_congr rfl fun n _ ↦ if_congr ⟨fun ⟨_, h⟩ ↦ ⟨h, hm0⟩,
        fun ⟨h, _⟩ ↦ ⟨fun h3n ↦ h3m (h3n.trans h), h⟩⟩ rfl rfl
    rw [hfilt, sum_range_dvd_eq_sum_divisors, Nat.sum_div_divisors (f := legendre3) m]

private lemma sum_legendre3_divisors_mod3_eq_two {m : ℕ} (hm : m % 3 = 2) :
    ∑ d ∈ m.divisors, legendre3 d = 0 := by
  have hpair : 2 * ∑ d ∈ m.divisors, legendre3 d =
      ∑ d ∈ m.divisors, (legendre3 d + legendre3 (m / d)) := by
    rw [Finset.sum_add_distrib, Nat.sum_div_divisors (f := legendre3) m]; ring
  have hzero : ∀ d ∈ m.divisors, legendre3 d + legendre3 (m / d) = 0 := by
    intro d hd
    have hprod : legendre3 d * legendre3 (m / d) = -1 := by
      rw [← legendre3_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      unfold legendre3; rw [hm]; rfl
    have := Nat.mod_lt d (by decide : 0 < 3); have := Nat.mod_lt (m / d) (by decide : 0 < 3)
    unfold legendre3 at hprod ⊢; interval_cases (d % 3) <;> interval_cases ((m / d) % 3) <;> simp_all
  rw [Finset.sum_eq_zero hzero] at hpair; omega

private lemma coeff_lambertProg_3_diff_int (k : ℕ) :
    (lambertProg (R := ℤ) 1 0 3 1 - lambertProg (R := ℤ) 2 1 3 2).coeff k =
      ∑ d ∈ (3 * k + 1).divisors, legendre3 d := by
  have hlp : ∀ a b c d : ℕ, 0 < a → 0 < d →
      (lambertProg (R := ℤ) a b c d).coeff k =
        ∑ j ∈ Finset.range (k + 1),
          if a * j + b ≤ k ∧ (c * j + d) ∣ (k - (a * j + b)) then (1 : ℤ) else 0 := by
    intro a b c d ha hd
    unfold lambertProg
    rw [coeff_psSum_eq_sum (fun n m hm ↦ by
        rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith))
      (N := k + 1) (by omega), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [invOfUnit_one_sub_X_pow ℤ (by omega : 0 < c * j + d), PowerSeries.coeff_X_pow_mul']
    by_cases hle : a * j + b ≤ k <;> by_cases hdiv : (c * j + d) ∣ (k - (a * j + b)) <;> simp [hle, hdiv]
  have hbij : ∀ r ∈ ({1, 2} : Finset ℕ),
      ((Finset.range (k + 1)).filter fun j ↦ r * j + (r - 1) ≤ k ∧ (3 * j + r) ∣ (k - (r * j + (r - 1)))).card =
        ((3 * k + 1).divisors.filter fun d ↦ d % 3 = r).card := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    refine Finset.card_bij (fun j _ ↦ 3 * j + r) ?_ (fun _ _ _ _ h ↦ by omega) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hj ⊢
      obtain ⟨_, hle, t, ht⟩ := hj
      rcases hr with rfl | rfl
      · have hk : k = j + (3 * j + 1) * t := by omega
        exact ⟨⟨⟨3 * t + 1, by linarith⟩, by omega⟩, by omega⟩
      · have hk : k = 2 * j + 1 + (3 * j + 2) * t := by omega
        exact ⟨⟨⟨3 * t + 2, by linarith⟩, by omega⟩, by omega⟩
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨q, hq⟩, _⟩, hdr⟩ := hd
      have hq3 := Nat.mod_lt q (by decide : 0 < 3)
      have hmul : (d % 3) * (q % 3) % 3 = 1 := by rw [← Nat.mul_mod, ← hq]; omega
      rcases hr with rfl | rfl
      · have hq1 : q % 3 = 1 := by rw [hdr] at hmul; omega
        have hlin : k = d / 3 + (3 * (d / 3) + 1) * (q / 3) := by nlinarith [Nat.div_add_mod d 3, Nat.div_add_mod q 3]
        exact ⟨d / 3, ⟨by omega, by omega, ⟨q / 3, by omega⟩⟩, by omega⟩
      · have hq2 : q % 3 = 2 := by rw [hdr] at hmul; omega
        have hlin : k = 2 * (d / 3) + 1 + (3 * (d / 3) + 2) * (q / 3) := by nlinarith [Nat.div_add_mod d 3, Nat.div_add_mod q 3]
        exact ⟨d / 3, ⟨by omega, by omega, ⟨q / 3, by omega⟩⟩, by omega⟩
  have hsplit : ∑ d ∈ (3 * k + 1).divisors, legendre3 d =
      ((3 * k + 1).divisors.filter (fun d ↦ d % 3 = 1)).card -
      ((3 * k + 1).divisors.filter (fun d ↦ d % 3 = 2)).card := by
    rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have := Nat.mod_lt d (by decide : 0 < 3); unfold legendre3; interval_cases (d % 3) <;> simp
  rw [map_sub, hlp 1 0 3 1 (by decide) (by decide), hlp 2 1 3 2 (by decide) (by decide),
    Finset.sum_boole, Finset.sum_boole, hsplit]
  have h1 := hbij 1 (by decide); have h2 := hbij 2 (by decide)
  simp only [Nat.reduceSub] at h1 h2
  rw [h1, h2]

private lemma lambertMod3_eq_X_mul_expand3_int :
    lambertMod3 ℤ =
      X * (lambertProg (R := ℤ) 1 0 3 1 - lambertProg (R := ℤ) 2 1 3 2).expand 3 (by decide) := by
  ext m
  rw [coeff_lambertMod3_int]
  cases m with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul]
    by_cases h3 : 3 ∣ m
    · obtain ⟨k, rfl⟩ := h3
      rw [ite_eq_right (by omega : ¬ 3 ∣ 3 * k + 1), PowerSeries.coeff_expand_mul,
        coeff_lambertProg_3_diff_int]
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
      split_ifs with h3s
      · rfl
      · exact sum_legendre3_divisors_mod3_eq_two (by omega)

/-- Catalog ID: LN_p151_eq11_4
Ramanujan's MS p. (17), eq. (11.4) (cleared-denominator form over any commutative ring `R`):
`(x^3; x^3)_∞ · ∑_{3 ∤ n} x^n / (1 + x^n + x^{2n}) = x (x^9; x^9)_∞^3`. -/
theorem eulerProdPow3_mul_lambertMod3 (R : Type*) [CommRing R] :
    eulerProdPow R 3 * lambertMod3 R = X * (eulerProdPow R 9) ^ 3 := by
  suffices hZ : eulerProdPow ℤ 3 * lambertMod3 ℤ = X * (eulerProdPow ℤ 9) ^ 3 by
    simpa only [map_mul, map_pow, PowerSeries.map_X, map_eulerProdPow, map_lambertMod3] using
      congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  have h47 := congrArg (PowerSeries.expand 3 (by decide)) (lambert_p047_qs_00 ℤ)
  rw [map_mul, map_pow, eulerProdPow_eq_expand ℤ (k := 3) (by decide),
    expand_expand_ps (a := 3) (b := 3) (by decide) (by decide),
    ← eulerProdPow_eq_expand ℤ (k := 9) (by decide)] at h47
  rw [lambertMod3_eq_X_mul_expand3_int, eulerProdPow_eq_expand ℤ (k := 3) (by decide)]
  linear_combination X * h47

/-- Catalog ID: LN_p151_eq11_4
Explicit generating-function form of MS p. (17), eq. (11.4):
`x (x^9; x^9)_∞^3 * (partitionGenFun R).expand 3 = ∑_{3 ∤ n} x^n / (1 + x^n + x^{2n})`. -/
theorem X_mul_eulerProdPow9_cube_div_eulerProdPow3 (R : Type*) [CommRing R] :
    X * (eulerProdPow R 9) ^ 3 * (partitionGenFun R).expand 3 (by decide) = lambertMod3 R := by
  rw [← eulerProdPow3_mul_lambertMod3 R, mul_comm (eulerProdPow R 3), mul_assoc,
    eulerProdPow_eq_expand R (by decide), ← map_mul, eulerProd_mul_partitionGenFun, map_one, mul_one]

/-- Catalog ID: LN_p151_eq11_5
Ramanujan's MS p. (17), eq. (11.5) in `(ZMod 3)⟦X⟧`:
`(x^9; x^9)_∞ / (x; x)_∞ ≡ ∑_{n ≥ 0} σ₁(3n+1) x^n (mod 3)`. -/
theorem eulerProdPow9_mul_partitionGenFun_zmod3 :
    eulerProdPow (ZMod 3) 9 * partitionGenFun (ZMod 3) = dissect 3 1 (sigmaGen (ZMod 3) 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h114 := X_mul_eulerProdPow9_cube_div_eulerProdPow3 (ZMod 3)
  have h9cube : (eulerProdPow (ZMod 3) 9) ^ 3 = (eulerProdPow (ZMod 3) 9).expand 3 (by decide) := by
    rw [eulerProdPow_eq_expand (ZMod 3) (k := 9) (by decide), ← map_pow,
      LostNotebook.eulerProd_pow_prime_zmod 3, eulerProdPow_eq_expand (ZMod 3) (k := 3) (by decide),
      expand_expand_ps (by decide) (by decide), expand_expand_ps (by decide) (by decide)]
  rw [h9cube] at h114
  have hdis := congrArg (dissect 3 1) h114
  have hX : dissect 3 1 (X : (ZMod 3)⟦X⟧) = 1 := by
    ext n; rw [coeff_dissect, PowerSeries.coeff_X, PowerSeries.coeff_one]; cases n <;> simp
  rw [mul_assoc, ← map_mul, mul_comm X, dissect_mul_expand (by decide) (by decide), hX, mul_one] at hdis
  rw [hdis]
  ext n
  rw [coeff_dissect, coeff_dissect, ← map_lambertMod3 (ZMod 3), PowerSeries.coeff_map,
    Int.coe_castRingHom, coeff_lambertMod3_int, ite_eq_right (by omega : ¬ 3 ∣ 3 * n + 1),
    coeff_sigmaGen, ite_eq_right (by omega : 3 * n + 1 ≠ 0), ArithmeticFunction.sigma_apply]
  push_cast
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have := Nat.mod_lt d (by decide : 0 < 3)
  rw [pow_one, ← ZMod.natCast_mod]; unfold legendre3; interval_cases (d % 3) <;> decide

end Eq11_4_and_11_5

/-! ### 4. `LN_p139_eq4_6`: Weight-2 Level-5 Eta-Lambert Identity via Rogers–Ramanujan CF -/

section Eq4_6

/-- The level-5 Legendre–Lambert series `∑_{n ≥ 1} (n/5) · n · x^n / (1 - x^n)` in `R⟦X⟧`. -/
noncomputable def lambertLegendre5_1_1 (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦
    if n = 0 then 0
    else (legendre5 n : R) • ((n : R) • ((X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (1 - X ^ n) 1))

private lemma coeff_lambertLegendre5_1_1 (R : Type*) [CommRing R] (m : ℕ) :
    (lambertLegendre5_1_1 R).coeff m =
      ∑ d ∈ m.divisors, (legendre5 d : R) * (d : R) := by
  unfold lambertLegendre5_1_1
  rw [coeff_psSum_eq_sum (fun n k hk ↦ by
      split_ifs with hn0
      · simp
      · rw [map_smul, map_smul, mul_comm]
        simp [coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hk])
    (N := m + 1) (by omega), map_sum, ← sum_range_dvd_eq_sum_divisors]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [ite_eq_right hn0, map_smul, map_smul,
      coeff_X_pow_mul_invOfUnit_one_sub R (Nat.pos_of_ne_zero hn0)]
    split_ifs <;> simp [smul_eq_mul]

/-- Logarithmic `qDeriv` of a finite q-Pochhammer product `∏_{k < N} (1 - X^{5k + r})`. -/
private lemma qDeriv_qPochhammer_prog (r : ℕ) (hr : 0 < r) (N : ℕ) :
    qDeriv (qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) N) =
      -qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) N *
        ∑ k ∈ Finset.range N,
          ((5 * k + r : ℕ) : ℤ) •
            ((X : ℤ⟦X⟧) ^ (5 * k + r) * PowerSeries.invOfUnit (1 - X ^ (5 * k + r)) 1) := by
  induction N with
  | zero => simp [qPochhammer]
  | succ N ih =>
    have hcc : (1 - (X : ℤ⟦X⟧) ^ (5 * N + r)).constantCoeff = 1 := by
      simp [zero_pow (by omega : 5 * N + r ≠ 0)]
    have hfac : qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) (N + 1) =
        qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) N * (1 - (X : ℤ⟦X⟧) ^ (5 * N + r)) := by
      rw [qPochhammer_succ, ← pow_mul, ← pow_add, add_comm]
    have hqd_one : qDeriv (1 - (X : ℤ⟦X⟧) ^ (5 * N + r)) =
        -(((5 * N + r : ℕ) : ℤ) • (X : ℤ⟦X⟧) ^ (5 * N + r)) := by
      rw [qDeriv_sub, qDeriv_one, zero_sub, qDeriv_X_pow]; rfl
    rw [hfac, qDeriv_mul, ih, hqd_one, Finset.sum_range_succ, mul_add]
    simp only [zsmul_eq_mul, Int.cast_natCast]
    linear_combination
      qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) N * ((5 * N + r : ℕ) : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (5 * N + r) *
        (mul_invOfUnit_of_eq_one hcc)

/-- Logarithmic `qDeriv` of `(X^r; X^5)_∞`. -/
private lemma qDeriv_qPochhammerInf_prog (r : ℕ) (hr : 0 < r) :
    qDeriv (qPochhammerInf ((X : ℤ⟦X⟧) ^ r) (X ^ 5)) =
      -qPochhammerInf ((X : ℤ⟦X⟧) ^ r) (X ^ 5) *
        psSum fun k ↦
          ((5 * k + r : ℕ) : ℤ) •
            ((X : ℤ⟦X⟧) ^ (5 * k + r) * PowerSeries.invOfUnit (1 - X ^ (5 * k + r)) 1) := by
  have hx5 : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  ext m
  have hstab : ∀ j ≤ m, (qPochhammerInf ((X : ℤ⟦X⟧) ^ r) (X ^ 5)).coeff j =
      (qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) (m + 1)).coeff j := fun j hj ↦
    (coeff_qPochhammer_eq_coeff_qPochhammerInf hx5 (by omega)).symm
  have hS : ∀ j ≤ m,
      (psSum fun k ↦ ((5 * k + r : ℕ) : ℤ) •
        ((X : ℤ⟦X⟧) ^ (5 * k + r) * PowerSeries.invOfUnit (1 - X ^ (5 * k + r)) 1)).coeff j =
      (∑ k ∈ Finset.range (m + 1), ((5 * k + r : ℕ) : ℤ) •
        ((X : ℤ⟦X⟧) ^ (5 * k + r) * PowerSeries.invOfUnit (1 - X ^ (5 * k + r)) 1)).coeff j :=
    fun j hj ↦ coeff_psSum_eq_sum (fun k n hn ↦ by
      rw [map_smul, mul_comm ((X : ℤ⟦X⟧) ^ (5 * k + r)),
        coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega), smul_zero]) (by omega)
  rw [coeff_qDeriv, hstab m le_rfl, ← coeff_qDeriv, qDeriv_qPochhammer_prog r hr (m + 1),
    neg_mul, neg_mul, map_neg, map_neg]
  exact congrArg Neg.neg (coeff_mul_eq_of_forall_coeff_eq hstab hS).symm

private lemma qDeriv_rogersCF_eq :
    qDeriv (rogersCF ℤ) = -rogersCF ℤ * lambertLegendre5_1_1 ℤ := by
  have hrel : rogersCF ℤ * rogersHDenom ℤ = rogersGDenom ℤ := by
    linear_combination
      rogersHDenom ℤ * rogersGDenom ℤ * rogersCF_eq_rogersH_div_rogersG ℤ -
      rogersCF ℤ * rogersHDenom ℤ * rogersG_mul_denom ℤ +
      rogersGDenom ℤ * rogersH_mul_denom ℤ
  let S (r : ℕ) : ℤ⟦X⟧ := psSum fun k ↦
    ((5 * k + r : ℕ) : ℤ) •
      ((X : ℤ⟦X⟧) ^ (5 * k + r) * PowerSeries.invOfUnit (1 - X ^ (5 * k + r)) 1)
  have hScoeff : ∀ (r : ℕ) (hr : 0 < r) (hr5 : r < 5) (m : ℕ),
      (S r).coeff m = ∑ d ∈ m.divisors, if d % 5 = r then (d : ℤ) else 0 := by
    intro r hr hr5 m
    dsimp only [S]
    rw [coeff_psSum_eq_sum (fun k n hn ↦ by
        rw [map_smul, mul_comm ((X : ℤ⟦X⟧) ^ (5 * k + r)),
          coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega), smul_zero])
      (N := m + 1) (by omega), map_sum]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (((5 * k + r : ℕ) : ℤ) •
          ((X : ℤ⟦X⟧) ^ (5 * k + r) * PowerSeries.invOfUnit (1 - X ^ (5 * k + r)) 1)).coeff m =
        if (5 * k + r) ∣ m ∧ m ≠ 0 then ((5 * k + r : ℕ) : ℤ) else 0 := fun k _ ↦ by
      rw [map_smul, coeff_X_pow_mul_invOfUnit_one_sub ℤ (by omega)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ 5 * k + r)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hk ⊢; exact ⟨⟨hk.2.1, hk.2.2⟩, by omega⟩)
      (fun _ _ _ _ h ↦ by omega) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdm, hm0⟩, hdr⟩ := hd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm
    exact ⟨d / 5, ⟨by omega, by rwa [show 5 * (d / 5) + r = d by omega], hm0⟩, by omega⟩
  have hSsum : S 1 + S 4 - S 2 - S 3 = lambertLegendre5_1_1 ℤ := by
    ext m
    rw [map_sub, map_sub, map_add, hScoeff 1 (by decide) (by decide),
      hScoeff 4 (by decide) (by decide), hScoeff 2 (by decide) (by decide),
      hScoeff 3 (by decide) (by decide), coeff_lambertLegendre5_1_1,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have := Nat.mod_lt d (by decide : 0 < 5); unfold legendre5; interval_cases (d % 5) <;> simp
  have hdG : qDeriv (rogersGDenom ℤ) = -rogersGDenom ℤ * (S 1 + S 4) := by
    have h1 := qDeriv_qPochhammerInf_prog 1 (by decide); simp only [pow_one] at h1
    rw [rogersGDenom, qDeriv_mul, h1, qDeriv_qPochhammerInf_prog 4 (by decide)]; ring
  have hdH : qDeriv (rogersHDenom ℤ) = -rogersHDenom ℤ * (S 2 + S 3) := by
    rw [rogersHDenom, qDeriv_mul, qDeriv_qPochhammerInf_prog 2 (by decide),
      qDeriv_qPochhammerInf_prog 3 (by decide)]; ring
  have hd := congrArg qDeriv hrel
  rw [qDeriv_mul, hdG, hdH] at hd
  apply (isUnit_rogersHDenom ℤ).mul_right_cancel
  rw [← hSsum]; linear_combination hd + (S 1 + S 4) * hrel

/-- Catalog ID: LN_p139_eq4_6
Ramanujan's MS p. (5), eq. (4.6) (cleared-denominator form over any commutative ring `R`):
`(x; x)_∞^5 = (x^5; x^5)_∞ · (1 - 5 ∑_{n ≥ 1} (n/5) n x^n / (1 - x^n))`. -/
theorem eulerProd_pow_five_eq_eulerProdPow5_mul_lambert (R : Type*) [CommRing R] :
    (eulerProd R) ^ 5 =
      eulerProdPow R 5 * (1 - (5 : R⟦X⟧) * lambertLegendre5_1_1 R) := by
  suffices hZ : (eulerProd ℤ) ^ 5 =
      eulerProdPow ℤ 5 * (1 - (5 : ℤ⟦X⟧) * lambertLegendre5_1_1 ℤ) by
    have hlam : PowerSeries.map (Int.castRingHom R) (lambertLegendre5_1_1 ℤ) =
        lambertLegendre5_1_1 R := by
      ext m; rw [PowerSeries.coeff_map, coeff_lambertLegendre5_1_1, coeff_lambertLegendre5_1_1,
        Int.coe_castRingHom]; push_cast; rfl
    simpa only [map_mul, map_sub, map_one, map_pow, map_ofNat, map_eulerProd, map_eulerProdPow,
      hlam] using congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  have hCF := qDeriv_X_mul_rogersCF_pow_five ℤ
  have hqD : qDeriv (X * (rogersCF ℤ) ^ 5) =
      X * (rogersCF ℤ) ^ 5 * (1 - 5 * lambertLegendre5_1_1 ℤ) := by
    rw [qDeriv_mul, qDeriv_X, qDeriv_pow, qDeriv_rogersCF_eq]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [hqD] at hCF
  refine ((isUnit_rogersCF ℤ).pow 5).mul_left_cancel (mul_X_cancel ?_)
  linear_combination -hCF

/-- Catalog ID: LN_p139_eq4_6
Explicit generating-function form of MS p. (5), eq. (4.6):
`(x; x)_∞^5 * (partitionGenFun R).expand 5 = 1 - 5 ∑_{n ≥ 1} (n/5) n x^n / (1 - x^n)`. -/
theorem eulerProd_pow_five_div_eulerProdPow5 (R : Type*) [CommRing R] :
    (eulerProd R) ^ 5 * (partitionGenFun R).expand 5 (by decide) =
      1 - (5 : R⟦X⟧) * lambertLegendre5_1_1 R := by
  rw [eulerProd_pow_five_eq_eulerProdPow5_mul_lambert R, mul_comm (eulerProdPow R 5), mul_assoc,
    eulerProdPow_eq_expand R (by decide), ← map_mul, eulerProd_mul_partitionGenFun, map_one, mul_one]

end Eq4_6

/-! ### 5. `LN_p139_eq4_5`: Weight-2 Level-5 Eta-Lambert Identity via 5-Dissection -/

section Eq4_5

/-- The level-5 Legendre–Lambert series `∑_{n ≥ 1} (n/5) x^n / (1 - x^n)^2` in `R⟦X⟧`. -/
noncomputable def lambertLegendre5_0_2 (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦
    if n = 0 then 0
    else (legendre5 n : R) • ((X : R⟦X⟧) ^ n * (PowerSeries.invOfUnit (1 - X ^ n) 1) ^ 2)

private lemma coeff_lambertLegendre5_0_2 (R : Type*) [CommRing R] (m : ℕ) :
    (lambertLegendre5_0_2 R).coeff m =
      ∑ d ∈ m.divisors, (legendre5 d : R) * ((m / d : ℕ) : R) := by
  unfold lambertLegendre5_0_2
  rw [coeff_psSum_eq_sum (fun n k hk ↦ by
      split_ifs with hn0
      · simp
      · rw [map_smul, mul_comm, coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hk,
          smul_zero])
    (N := m + 1) (by omega), map_sum, ← sum_range_dvd_eq_sum_divisors]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [ite_eq_right hn0, map_smul,
      coeff_X_pow_mul_invOfUnit_one_sub_sq R (Nat.pos_of_ne_zero hn0)]
    split_ifs <;> simp [smul_eq_mul]

/-- Divisor-sum scaling at multiples of 5: `c(5k) = 5 * c(k)`. -/
private lemma coeff_lambertLegendre5_0_2_five_mul (k : ℕ) :
    (lambertLegendre5_0_2 ℤ).coeff (5 * k) = 5 * (lambertLegendre5_0_2 ℤ).coeff k := by
  rw [coeff_lambertLegendre5_0_2, coeff_lambertLegendre5_0_2]
  simp only [Int.cast_id]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [Finset.mul_sum]
    have h5z : ∀ d, 5 ∣ d → legendre5 d = 0 := fun d ⟨t, ht⟩ ↦ by subst ht; simp [legendre5]
    conv_lhs => rw [← Finset.sum_filter_of_ne (p := fun d ↦ ¬ 5 ∣ d) (fun d _ hne ↦ by
      by_contra h5; exact hne (by rw [h5z d h5, zero_mul]))]
    conv_rhs => rw [← Finset.sum_filter_of_ne (p := fun d ↦ ¬ 5 ∣ d) (fun d _ hne ↦ by
      by_contra h5; exact hne (by rw [h5z d h5, zero_mul, mul_zero]))]
    refine Finset.sum_bij (fun d _ ↦ d) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      have hcop := ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hd.2).symm
      exact ⟨⟨hcop.dvd_of_dvd_mul_left hd.1.1, hk0⟩, hd.2⟩
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      exact ⟨d, ⟨⟨hd.1.1.trans (dvd_mul_left k 5), by omega⟩, hd.2⟩, rfl⟩
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      have hdk := (((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hd.2).symm).dvd_of_dvd_mul_left hd.1.1
      rw [Nat.mul_div_assoc 5 hdk]; push_cast; ring

/-- For `5 ∤ m`, `5 * lambertLegendre5_0_2.coeff m = -legendre5 m * (1 - 5 * lambertLegendre5_1_1).coeff m`. -/
private lemma coeff_lambertLegendre5_0_2_of_not_dvd {m : ℕ} (hm : ¬ 5 ∣ m) :
    5 * (lambertLegendre5_0_2 ℤ).coeff m =
      -legendre5 m * (1 - (5 : ℤ⟦X⟧) * lambertLegendre5_1_1 ℤ).coeff m := by
  have hm0 : m ≠ 0 := fun h ↦ hm (h ▸ dvd_zero 5)
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right hm0, zero_sub, ← smul_eq_ofNat_mul 5,
    PowerSeries.coeff_smul, smul_eq_mul, coeff_lambertLegendre5_0_2, coeff_lambertLegendre5_1_1]
  simp only [Int.cast_id]
  have hsum : ∑ d ∈ m.divisors, legendre5 d * ((m / d : ℕ) : ℤ) =
      legendre5 m * ∑ d ∈ m.divisors, legendre5 d * (d : ℤ) := by
    rw [Finset.mul_sum, ← Nat.sum_div_divisors (f := fun d ↦ legendre5 m * (legendre5 d * (d : ℤ))) m]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hndq : ¬ 5 ∣ m / d := fun h ↦ hm (hmul ▸ dvd_mul_of_dvd_right h d)
    have h1 : legendre5 m = legendre5 d * legendre5 (m / d) := by rw [← legendre5_mul, hmul]
    rw [h1]; linear_combination ((m / d : ℕ) : ℤ) * legendre5 d * (legendre5_sq_of_not_dvd hndq).symm
  rw [hsum]; ring

/-- Helper for extracting `dissect 5 r` from a polynomial in `X` with `expand 5` coefficients. -/
private lemma dissect5_X_pow_mul_expand {r k : ℕ} (hr : r < 5) (hk : k < 5) (f : ℤ⟦X⟧) :
    dissect 5 r ((X : ℤ⟦X⟧) ^ k * f.expand 5 (by decide)) = if r = k then f else 0 := by
  rw [mul_comm, dissect_mul_expand (by decide) hr]
  have hX : dissect 5 r ((X : ℤ⟦X⟧) ^ k) = if r = k then 1 else 0 := by
    ext n; rw [coeff_dissect, PowerSeries.coeff_X_pow]
    by_cases hrk : r = k
    · subst hrk; rw [ite_eq_left rfl, PowerSeries.coeff_one]; cases n with
      | zero => simp
      | succ n => rw [ite_eq_right (by omega), ite_eq_right (Nat.succ_ne_zero n)]
    · rw [ite_eq_right hrk, map_zero, ite_eq_right (by omega)]
  rw [hX]; split_ifs <;> simp

/-- 5-dissection identities linking `dissect 5 r (eulerProd ℤ ^ 5)` to
`dissect 5 (r - 1) (partitionGenFun ℤ)` for `r ∈ {1, 2, 3, 4}`. -/
private lemma dissect5_eulerProd_pow_five_rel (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    dissect 5 r ((eulerProd ℤ) ^ 5) =
      (-5 * legendre5 r) • (dissect 5 (r - 1) (partitionGenFun ℤ) * (eulerProd ℤ) ^ 6) := by
  set R1 := rogersCF ℤ
  set R5 := R1.expand 5 (by decide)
  set f1 := eulerProd ℤ
  set f5 := eulerProdPow ℤ 5
  set f25 := eulerProdPow ℤ 25
  have h7a : f1 * R5 = f25 * (1 - X * R5 - X ^ 2 * R5 ^ 2) :=
    LN_p364_eq7a_corrected_cleared ℤ
  have hf25_exp : f25 = f5.expand 5 (by decide) := by
    rw [show f25 = eulerProdPow ℤ 25 from rfl, show f5 = eulerProdPow ℤ 5 from rfl,
      eulerProdPow_eq_expand ℤ (k := 25) (by decide), eulerProdPow_eq_expand ℤ (k := 5) (by decide),
      expand_expand_ps (a := 5) (b := 5) (by decide) (by decide)]
  have h7b5 : (1 - 11 * X ^ 5 * R5 ^ 5 - X ^ 10 * R5 ^ 10) * f25 ^ 6 = R5 ^ 5 * f5 ^ 6 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (LN_p364_eq7b_cleared ℤ)
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X] at h
    rw [← hf25_exp, ← eulerProdPow_eq_expand ℤ (k := 5) (by decide),
      show ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 by rw [← pow_mul]] at h
    exact h
  set t : ℤ⟦X⟧ := X * R5
  set QR : ℤ⟦X⟧ :=
    1 + t + 2 * t ^ 2 + 3 * t ^ 3 + 5 * t ^ 4 - 3 * t ^ 5 + 2 * t ^ 6 - t ^ 7 + t ^ 8
  have hQR : (1 - t - t ^ 2) * QR = 1 - 11 * t ^ 5 - t ^ 10 := by dsimp only [QR]; ring
  have hpg_rel : partitionGenFun ℤ * R5 ^ 4 * f5 ^ 6 = f25 ^ 5 * QR := by
    apply ((isUnit_expand_iff ℤ (k := 5) (by decide)).mpr (isUnit_rogersCF ℤ)).mul_left_cancel
    have ht1 : 1 - t - t ^ 2 = 1 - X * R5 - X ^ 2 * R5 ^ 2 := by dsimp only [t]; ring
    have ht5 : 1 - 11 * t ^ 5 - t ^ 10 = 1 - 11 * X ^ 5 * R5 ^ 5 - X ^ 10 * R5 ^ 10 := by
      dsimp only [t]; ring
    rw [← ht1] at h7a; rw [← ht5] at h7b5
    linear_combination -partitionGenFun ℤ * h7b5 - partitionGenFun ℤ * f25 ^ 6 * hQR -
      partitionGenFun ℤ * f25 ^ 5 * QR * h7a + R5 * f25 ^ 5 * QR * partitionGenFun_mul_eulerProd ℤ
  have hf5_rel : f1 ^ 5 * R5 ^ 5 = f25 ^ 5 * (1 - t - t ^ 2) ^ 5 := by
    have ht1 : 1 - t - t ^ 2 = 1 - X * R5 - X ^ 2 * R5 ^ 2 := by dsimp only [t]; ring
    rw [ht1, ← mul_pow, ← mul_pow, h7a]
  have hQR_split : f25 ^ 5 * QR =
      X ^ 0 * (f5 ^ 5 * (1 - 3 * X * R1 ^ 5)).expand 5 (by decide) +
      X ^ 1 * (f5 ^ 5 * (R1 + 2 * X * R1 ^ 6)).expand 5 (by decide) +
      X ^ 2 * (f5 ^ 5 * (2 * R1 ^ 2 - X * R1 ^ 7)).expand 5 (by decide) +
      X ^ 3 * (f5 ^ 5 * (3 * R1 ^ 3 + X * R1 ^ 8)).expand 5 (by decide) +
      X ^ 4 * (f5 ^ 5 * (5 * R1 ^ 4)).expand 5 (by decide) := by
    dsimp only [QR, t]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      ← hf25_exp, show R1.expand 5 (by decide) = R5 from rfl]; ring
  have hf5_split : f25 ^ 5 * (1 - t - t ^ 2) ^ 5 =
      X ^ 0 * (f5 ^ 5 * (1 - 11 * X * R1 ^ 5 - X ^ 2 * R1 ^ 10)).expand 5 (by decide) +
      X ^ 1 * (f5 ^ 5 * (-5 * R1 + 15 * X * R1 ^ 6)).expand 5 (by decide) +
      X ^ 2 * (f5 ^ 5 * (5 * R1 ^ 2 + 10 * X * R1 ^ 7)).expand 5 (by decide) +
      X ^ 3 * (f5 ^ 5 * (10 * R1 ^ 3 - 5 * X * R1 ^ 8)).expand 5 (by decide) +
      X ^ 4 * (f5 ^ 5 * (-15 * R1 ^ 4 - 5 * X * R1 ^ 9)).expand 5 (by decide) := by
    dsimp only [t]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.expand_X, ← hf25_exp, show R1.expand 5 (by decide) = R5 from rfl]; ring
  have hdis_pg : ∀ j < 5, dissect 5 j (partitionGenFun ℤ * R5 ^ 4 * f5 ^ 6) =
      dissect 5 j (partitionGenFun ℤ) * (R1 ^ 4 * f1 ^ 6) := fun j hj ↦ by
    have hexp : R5 ^ 4 * f5 ^ 6 = (R1 ^ 4 * f1 ^ 6).expand 5 (by decide) := by
      simp [R5, f5, f1, eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
    rw [mul_assoc, hexp, mul_comm, dissect_mul_expand (by decide) hj, mul_comm]
  have hdis_f5 : ∀ j < 5, dissect 5 j (f1 ^ 5 * R5 ^ 5) = dissect 5 j (f1 ^ 5) * R1 ^ 5 :=
    fun j hj ↦ by
      rw [show R5 ^ 5 = (R1 ^ 5).expand 5 (by decide) by simp [R5], mul_comm,
        dissect_mul_expand (by decide) hj, mul_comm]
  have hdis_split : ∀ (j : ℕ) (hj : j < 5) (g0 g1 g2 g3 g4 : ℤ⟦X⟧),
      dissect 5 j
        (X ^ 0 * g0.expand 5 (by decide) + X ^ 1 * g1.expand 5 (by decide) +
         X ^ 2 * g2.expand 5 (by decide) + X ^ 3 * g3.expand 5 (by decide) +
         X ^ 4 * g4.expand 5 (by decide)) =
      (if j = 0 then g0 else 0) + (if j = 1 then g1 else 0) +
      (if j = 2 then g2 else 0) + (if j = 3 then g3 else 0) +
      (if j = 4 then g4 else 0) := fun j hj g0 g1 g2 g3 g4 ↦ by
    simp only [dissect_add]
    rw [dissect5_X_pow_mul_expand hj (by decide : 0 < 5),
      dissect5_X_pow_mul_expand hj (by decide : 1 < 5),
      dissect5_X_pow_mul_expand hj (by decide : 2 < 5),
      dissect5_X_pow_mul_expand hj (by decide : 3 < 5),
      dissect5_X_pow_mul_expand hj (by decide : 4 < 5)]
  apply ((isUnit_rogersCF ℤ).pow 5).mul_right_cancel
  have hA := congrArg (dissect 5 (r - 1)) hpg_rel
  have hB := congrArg (dissect 5 r) hf5_rel
  rw [hdis_pg (r - 1) (by omega), hQR_split, hdis_split (r - 1) (by omega)] at hA
  rw [hdis_f5 r (by omega), hf5_split, hdis_split r (by omega)] at hB
  interval_cases r <;> (
    norm_num at hA hB
    simp only [Nat.reduceSub, legendre5, Nat.one_mod, show 2 % 5 = 2 by decide,
      show 3 % 5 = 3 by decide, show 4 % 5 = 4 by decide, mul_one, mul_neg_one, neg_neg,
      zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
    first | linear_combination hB + 5 * R1 * hA | linear_combination hB - 5 * R1 * hA)

/-- Catalog ID: LN_p139_eq4_5
Explicit generating-function form of Ramanujan's MS p. (5), eq. (4.5) over any commutative ring `R`:
`x (x^5; x^5)_∞^5 / (x; x)_∞ = ∑_{n ≥ 1} (n/5) x^n / (1 - x^n)^2`. -/
theorem X_mul_eulerProdPow5_pow_five_mul_partitionGenFun (R : Type*) [CommRing R] :
    X * (eulerProdPow R 5) ^ 5 * partitionGenFun R = lambertLegendre5_0_2 R := by
  suffices hZ : X * (eulerProdPow ℤ 5) ^ 5 * partitionGenFun ℤ = lambertLegendre5_0_2 ℤ by
    have hlam : PowerSeries.map (Int.castRingHom R) (lambertLegendre5_0_2 ℤ) =
        lambertLegendre5_0_2 R := by
      ext m; rw [PowerSeries.coeff_map, coeff_lambertLegendre5_0_2, coeff_lambertLegendre5_0_2,
        Int.coe_castRingHom]
      simp only [Int.cast_id, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    simpa only [map_mul, map_pow, PowerSeries.map_X, map_eulerProdPow, map_partitionGenFun,
      hlam] using congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  set L : ℤ⟦X⟧ := X * (eulerProdPow ℤ 5) ^ 5 * partitionGenFun ℤ
  set A46 : ℤ⟦X⟧ := 1 - (5 : ℤ⟦X⟧) * lambertLegendre5_1_1 ℤ
  have hX5 : L = ((eulerProd ℤ) ^ 5).expand 5 (by decide) * (X * partitionGenFun ℤ) := by
    dsimp only [L]; rw [map_pow, ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)]; ring
  have hu5 : uOp 5 L = (5 : ℤ) • L := by
    rw [hX5, uOp, dissect_mul_expand (by decide) (by decide)]
    have hXp : dissect 5 0 (X * partitionGenFun ℤ) = X * dissect 5 4 (partitionGenFun ℤ) := by
      ext n; cases n with
      | zero => simp
      | succ n =>
        rw [coeff_dissect, PowerSeries.coeff_succ_X_mul, coeff_dissect,
          show 5 * (n + 1) + 0 = (5 * n + 4) + 1 by omega, PowerSeries.coeff_succ_X_mul]
    rw [hXp, ramanujan_most_beautiful_identity_explicit ℤ, mul_smul_comm, mul_smul_comm, ← hX5]
    congr 1
    calc (eulerProd ℤ) ^ 5 * (X * ((eulerProdPow ℤ 5) ^ 5 * (partitionGenFun ℤ) ^ 6))
        = X * (eulerProdPow ℤ 5) ^ 5 * partitionGenFun ℤ *
            (eulerProd ℤ * partitionGenFun ℤ) ^ 5 := by ring
      _ = X * (eulerProdPow ℤ 5) ^ 5 * partitionGenFun ℤ := by
            rw [eulerProd_mul_partitionGenFun, one_pow, mul_one]
  have hdis_rel : ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      (5 : ℤ) • dissect 5 r L = (-legendre5 r) • dissect 5 r A46 := by
    intro r hr1 hr4
    have hLdis : dissect 5 r L = (eulerProd ℤ) ^ 5 * dissect 5 (r - 1) (partitionGenFun ℤ) := by
      rw [hX5, dissect_mul_expand (by decide) (by omega)]
      congr 1; simpa using dissect_X_pow_mul_of_le 5 (k := 1) (r := r) hr1 (partitionGenFun ℤ)
    have hA46dis : dissect 5 r A46 = partitionGenFun ℤ * dissect 5 r ((eulerProd ℤ) ^ 5) := by
      rw [show A46 = (eulerProd ℤ) ^ 5 * (partitionGenFun ℤ).expand 5 (by decide) from
            (eulerProd_pow_five_div_eulerProdPow5 ℤ).symm,
          mul_comm, dissect_mul_expand (by decide) (by omega)]
    rw [hLdis, hA46dis, dissect5_eulerProd_pow_five_rel r hr1 hr4, mul_smul_comm, smul_smul,
      show -legendre5 r * (-5 * legendre5 r) = 5 by
        linear_combination 5 * legendre5_sq_of_not_dvd (by omega : ¬ 5 ∣ r)]
    congr 1
    linear_combination -dissect 5 (r - 1) (partitionGenFun ℤ) * (eulerProd ℤ) ^ 5 *
      partitionGenFun_mul_eulerProd ℤ
  ext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp [L, coeff_lambertLegendre5_0_2]
    · by_cases h5 : 5 ∣ m
      · obtain ⟨k, rfl⟩ := h5
        have hL5 := congrArg (PowerSeries.coeff k) hu5
        rw [coeff_uOp, map_zsmul, zsmul_eq_mul, Int.cast_id] at hL5
        rw [hL5, coeff_lambertLegendre5_0_2_five_mul, ih k (by omega)]
      · have hLdis := congrArg (PowerSeries.coeff (m / 5)) (hdis_rel (m % 5) (by omega) (by omega))
        rw [map_zsmul, map_zsmul, coeff_dissect, coeff_dissect, Nat.div_add_mod,
          zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id, legendre5_mod] at hLdis
        have hR : 5 * (lambertLegendre5_0_2 ℤ).coeff m = -legendre5 m * A46.coeff m :=
          coeff_lambertLegendre5_0_2_of_not_dvd h5
        linarith

/-- Catalog ID: LN_p139_eq4_5
Cleared-denominator form of Ramanujan's MS p. (5), eq. (4.5) over any commutative ring `R`:
`x (x^5; x^5)_∞^5 = (x; x)_∞ · ∑_{n ≥ 1} (n/5) x^n / (1 - x^n)^2`. -/
theorem X_mul_eulerProdPow5_pow_five_eq_eulerProd_mul_lambert (R : Type*) [CommRing R] :
    X * (eulerProdPow R 5) ^ 5 = eulerProd R * lambertLegendre5_0_2 R := by
  rw [← X_mul_eulerProdPow5_pow_five_mul_partitionGenFun R]
  linear_combination -X * (eulerProdPow R 5) ^ 5 * eulerProd_mul_partitionGenFun R

end Eq4_5

end LostNotebook.PartitionTau.SturmClosure
