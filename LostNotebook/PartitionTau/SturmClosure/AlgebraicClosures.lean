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

lemma legendre3_mod (n : ℕ) : legendre3 (n % 3) = legendre3 n := by
  simp [legendre3]

lemma legendre5_mod (n : ℕ) : legendre5 (n % 5) = legendre5 n := by
  simp [legendre5]

lemma legendre7_mod (n : ℕ) : legendre7 (n % 7) = legendre7 n := by
  simp [legendre7]

lemma legendre3_mul (a b : ℕ) : legendre3 (a * b) = legendre3 a * legendre3 b := by
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  unfold legendre3
  rw [Nat.mul_mod]
  interval_cases (a % 3) <;> interval_cases (b % 3) <;> rfl

lemma legendre5_mul (a b : ℕ) : legendre5 (a * b) = legendre5 a * legendre5 b := by
  have ha : a % 5 < 5 := Nat.mod_lt a (by decide)
  have hb : b % 5 < 5 := Nat.mod_lt b (by decide)
  unfold legendre5
  rw [Nat.mul_mod]
  interval_cases (a % 5) <;> interval_cases (b % 5) <;> rfl

lemma legendre7_mul (a b : ℕ) : legendre7 (a * b) = legendre7 a * legendre7 b := by
  have ha : a % 7 < 7 := Nat.mod_lt a (by decide)
  have hb : b % 7 < 7 := Nat.mod_lt b (by decide)
  unfold legendre7
  rw [Nat.mul_mod]
  interval_cases (a % 7) <;> interval_cases (b % 7) <;> rfl

lemma legendre5_sq_of_not_dvd {n : ℕ} (hn : ¬ 5 ∣ n) : legendre5 n * legendre5 n = 1 := by
  have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
  have hne : n % 5 ≠ 0 := fun h ↦ hn (Nat.dvd_of_mod_eq_zero h)
  unfold legendre5
  interval_cases (n % 5) <;> first | contradiction | rfl

end LegendreSymbols

/-! ### Elementary `PowerSeries` / `invOfUnit` Helpers -/

section PowerSeriesHelpers

private lemma invOfUnit_one_sub_X_pow (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ k) 1 =
      PowerSeries.mk fun m ↦ if k ∣ m then (1 : R) else 0 := by
  have hcc : (1 - (X : R⟦X⟧) ^ k).constantCoeff = 1 := by
    simp [zero_pow (by omega : k ≠ 0)]
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  rw [mul_invOfUnit_of_eq_one hcc]
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  by_cases hm0 : m = 0
  · subst hm0
    simp [show ¬ k ≤ 0 by omega]
  · rw [PowerSeries.coeff_one, ite_eq_right hm0]
    by_cases hdiv : k ∣ m <;> by_cases hle : k ≤ m
    · rw [ite_eq_left hdiv, ite_eq_left hle, PowerSeries.coeff_mk,
        ite_eq_left (by
          obtain ⟨t, ht⟩ := hdiv
          cases t with
          | zero => omega
          | succ t => exact ⟨t, by rw [Nat.mul_succ] at ht; omega⟩),
        sub_self]
    · obtain ⟨t, ht⟩ := hdiv
      cases t with
      | zero => simp at ht; exact absurd ht hm0
      | succ t => rw [Nat.mul_succ] at ht; omega
    · rw [ite_eq_right hdiv, ite_eq_left hle, PowerSeries.coeff_mk,
        ite_eq_right (by rintro ⟨t, ht⟩; exact hdiv ⟨t + 1, by rw [Nat.mul_succ]; omega⟩),
        sub_self]
    · rw [ite_eq_right hdiv, ite_eq_right hle, sub_self]

private lemma invOfUnit_one_sub_X_pow_sq (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    (PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ k) 1) ^ 2 =
      PowerSeries.mk fun m ↦ if k ∣ m then ((m / k + 1 : ℕ) : R) else 0 := by
  have hcc : (1 - (X : R⟦X⟧) ^ k).constantCoeff = 1 := by
    simp [zero_pow (by omega : k ≠ 0)]
  apply ((isUnit_of_constantCoeff_eq_one hcc).pow 2).mul_left_cancel
  rw [← mul_pow, mul_invOfUnit_of_eq_one hcc, one_pow]
  have hmul : (1 - (X : R⟦X⟧) ^ k) *
      (PowerSeries.mk fun m ↦ if k ∣ m then ((m / k + 1 : ℕ) : R) else 0) =
      PowerSeries.mk fun m ↦ if k ∣ m then (1 : R) else 0 := by
    ext m
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    simp only [PowerSeries.coeff_mk]
    by_cases hdiv : k ∣ m
    · rw [ite_eq_left hdiv, ite_eq_left hdiv]
      by_cases hle : k ≤ m
      · obtain ⟨t, rfl⟩ := hdiv
        cases t with
        | zero => simp at hle; omega
        | succ t =>
          have hd' : k ∣ k * (t + 1) - k := ⟨t, by rw [Nat.mul_succ]; omega⟩
          rw [ite_eq_left hle, ite_eq_left hd']
          have h1 : k * (t + 1) / k = t + 1 := Nat.mul_div_right (t + 1) hk
          have h2 : (k * (t + 1) - k) / k = t := by
            rw [show k * (t + 1) - k = k * t by rw [Nat.mul_succ]; omega]
            exact Nat.mul_div_right t hk
          rw [h1, h2]
          push_cast
          ring
      · obtain ⟨t, rfl⟩ := hdiv
        cases t with
        | zero => simp [show ¬ k ≤ 0 by omega]
        | succ t => exfalso; apply hle; exact Nat.le_mul_of_pos_right k (Nat.succ_pos t)
    · rw [ite_eq_right hdiv, ite_eq_right hdiv]
      by_cases hle : k ≤ m
      · rw [ite_eq_left hle,
          ite_eq_right (by rintro ⟨t, ht⟩; exact hdiv ⟨t + 1, by rw [Nat.mul_succ]; omega⟩),
          sub_self]
      · rw [ite_eq_right hle, sub_self]
  rw [pow_two, mul_assoc, hmul, ← invOfUnit_one_sub_X_pow R hk, mul_invOfUnit_of_eq_one hcc]

private lemma invOfUnit_cyclotomic3 (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ k + (X : R⟦X⟧) ^ (2 * k)) 1 =
      (1 - (X : R⟦X⟧) ^ k) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (3 * k)) 1 := by
  have hcc1 : (1 + (X : R⟦X⟧) ^ k + (X : R⟦X⟧) ^ (2 * k)).constantCoeff = 1 := by
    simp [zero_pow (by omega : k ≠ 0), zero_pow (by omega : 2 * k ≠ 0)]
  have hcc3 : (1 - (X : R⟦X⟧) ^ (3 * k)).constantCoeff = 1 := by
    simp [zero_pow (by omega : 3 * k ≠ 0)]
  have hfac : (1 + (X : R⟦X⟧) ^ k + (X : R⟦X⟧) ^ (2 * k)) * (1 - (X : R⟦X⟧) ^ k) =
      1 - (X : R⟦X⟧) ^ (3 * k) := by
    have h2 : (X : R⟦X⟧) ^ (2 * k) = ((X : R⟦X⟧) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    have h3 : (X : R⟦X⟧) ^ (3 * k) = ((X : R⟦X⟧) ^ k) ^ 3 := by rw [← pow_mul, mul_comm]
    rw [h2, h3]; ring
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
      rw [PowerSeries.coeff_expand_mul]
      have had : ¬ a ∣ m := fun ⟨k, hk⟩ ↦ hdiv ⟨k, by rw [hk]; ring⟩
      rw [PowerSeries.coeff_expand_of_not_dvd a ha f had]
    · rw [PowerSeries.coeff_expand_of_not_dvd b hb _ hbd]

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
  have h47 := ramanujan_most_beautiful_identity_explicit (ZMod 25)
  have hLHS : eulerProdPow (ZMod 25) 5 * X * dissect 5 4 (partitionGenFun (ZMod 25)) =
      (5 : (ZMod 25)⟦X⟧) *
        (X * (eulerProdPow (ZMod 25) 5) ^ 6 * (partitionGenFun (ZMod 25)) ^ 6) := by
    rw [h47, smul_eq_C_mul, map_ofNat]
    ring
  rw [hLHS]
  -- Two series in `(ZMod 25)⟦X⟧` equal after multiplying by 5 iff they agree mod 5.
  have hmod5 :
      X * (eulerProdPow (ZMod 5) 5) ^ 6 * (partitionGenFun (ZMod 5)) ^ 6 =
        qDeriv (sigmaGen (ZMod 5) 1) := by
    have h5 : eulerProdPow (ZMod 5) 5 = (eulerProd (ZMod 5)) ^ 5 :=
      (LostNotebook.eulerProd_pow_prime_zmod 5).symm
    have hprod : (eulerProd (ZMod 5)) ^ 30 * (partitionGenFun (ZMod 5)) ^ 6 =
        (eulerProd (ZMod 5)) ^ 24 := by
      calc (eulerProd (ZMod 5)) ^ 30 * (partitionGenFun (ZMod 5)) ^ 6
          = (eulerProd (ZMod 5)) ^ 24 * (eulerProd (ZMod 5) * partitionGenFun (ZMod 5)) ^ 6 := by
              ring
        _ = (eulerProd (ZMod 5)) ^ 24 := by rw [eulerProd_mul_partitionGenFun, one_pow, mul_one]
    calc X * (eulerProdPow (ZMod 5) 5) ^ 6 * (partitionGenFun (ZMod 5)) ^ 6
        = X * ((eulerProd (ZMod 5)) ^ 30 * (partitionGenFun (ZMod 5)) ^ 6) := by
            rw [h5]; ring
      _ = X * (eulerProd (ZMod 5)) ^ 24 := by rw [hprod]
      _ = tauGenFun (ZMod 5) := rfl
      _ = qDeriv (sigmaGen (ZMod 5) 1) := tauGenFun_zmod5_eq_qDeriv_sigma1
  -- Lift `hmod5` from `ZMod 5` to `5 * _ = 5 * _` in `(ZMod 25)⟦X⟧`.
  set F : ℤ⟦X⟧ := X * (eulerProdPow ℤ 5) ^ 6 * (partitionGenFun ℤ) ^ 6
  set G : ℤ⟦X⟧ := qDeriv (sigmaGen ℤ 1)
  have hF25 : PowerSeries.map (Int.castRingHom (ZMod 25)) F =
      X * (eulerProdPow (ZMod 25) 5) ^ 6 * (partitionGenFun (ZMod 25)) ^ 6 := by
    simp [F, map_mul, map_pow, PowerSeries.map_X, map_eulerProdPow, map_partitionGenFun]
  have hG25 : PowerSeries.map (Int.castRingHom (ZMod 25)) G = qDeriv (sigmaGen (ZMod 25) 1) := by
    ext n; simp [G, coeff_qDeriv, coeff_sigmaGen]
  have hF5 : PowerSeries.map (Int.castRingHom (ZMod 5)) F =
      X * (eulerProdPow (ZMod 5) 5) ^ 6 * (partitionGenFun (ZMod 5)) ^ 6 := by
    simp [F, map_mul, map_pow, PowerSeries.map_X, map_eulerProdPow, map_partitionGenFun]
  have hG5 : PowerSeries.map (Int.castRingHom (ZMod 5)) G = qDeriv (sigmaGen (ZMod 5) 1) := by
    ext n; simp [G, coeff_qDeriv, coeff_sigmaGen]
  rw [← hF25, ← hG25]
  ext n
  rw [← smul_eq_ofNat_mul 5, ← smul_eq_ofNat_mul 5, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    PowerSeries.coeff_map, PowerSeries.coeff_map, Int.coe_castRingHom, smul_eq_mul, smul_eq_mul]
  have hn5 := congrArg (PowerSeries.coeff n) hmod5
  rw [← hF5, ← hG5, PowerSeries.coeff_map, PowerSeries.coeff_map, Int.coe_castRingHom] at hn5
  have hdvd5 : (5 : ℤ) ∣ F.coeff n - G.coeff n :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by simpa [sub_eq_zero] using hn5)
  obtain ⟨k, hk⟩ := hdvd5
  have hdvd25 : (25 : ℤ) ∣ 5 * F.coeff n - 5 * G.coeff n :=
    ⟨k, by linarith⟩
  have h25 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mpr hdvd25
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
      LostNotebook.eulerProd_pow_prime_zmod 2,
      eulerProdPow_eq_expand (ZMod 2) (by decide), expand_expand_ps (by decide) (by decide),
      ← eulerProdPow_eq_expand (ZMod 2) (by decide)]
  have hpsi := ramanujanPsi_mul_eulerProd (ZMod 2)
  rw [hsq] at hpsi
  calc eulerProdPow (ZMod 2) 4 * partitionGenFun (ZMod 2)
      = (eulerProd (ZMod 2) * ramanujanPsi (ZMod 2)) * partitionGenFun (ZMod 2) := by rw [← hpsi]
    _ = ramanujanPsi (ZMod 2) * (eulerProd (ZMod 2) * partitionGenFun (ZMod 2)) := by ring
    _ = ramanujanPsi (ZMod 2) := by rw [eulerProd_mul_partitionGenFun, mul_one]

end Eq11_1

/-! ### 3. `LN_p151_eq11_4` & `LN_p151_eq11_5`: Level-3 Eta-Lambert Identity & Mod-3 Corollary -/

section Eq11_4_and_11_5

/-- The Lambert series `∑_{3 ∤ n} x^n / (1 + x^n + x^{2n})` in `R⟦X⟧`. -/
noncomputable def lambertMod3 (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦
    if 3 ∣ n then 0
    else (X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ n + (X : R⟦X⟧) ^ (2 * n)) 1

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
      rw [invOfUnit_cyclotomic3 ℤ hn0, invOfUnit_one_sub_X_pow ℤ (by omega : 0 < 3 * n)]
      have hmul : (X : ℤ⟦X⟧) ^ n * ((1 - (X : ℤ⟦X⟧) ^ n) *
          PowerSeries.mk fun k ↦ if 3 * n ∣ k then (1 : ℤ) else 0) =
          (X : ℤ⟦X⟧) ^ n * PowerSeries.mk (fun k ↦ if 3 * n ∣ k then (1 : ℤ) else 0) -
          (X : ℤ⟦X⟧) ^ (2 * n) * PowerSeries.mk (fun k ↦ if 3 * n ∣ k then (1 : ℤ) else 0) := by
        rw [show (X : ℤ⟦X⟧) ^ (2 * n) = (X : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ n by
          rw [← pow_add, two_mul]]
        ring
      rw [hmul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      by_cases hdiv : n ∣ m
      · conv_rhs => rw [ite_eq_left ⟨h3, hdiv⟩]
        obtain ⟨q, rfl⟩ := hdiv
        have hq : n * q / n = q := Nat.mul_div_right q hn0
        rw [hq]
        have hmod3 : q % 3 < 3 := Nat.mod_lt q (by decide)
        by_cases hq0 : q = 0
        · subst hq0
          simp [show ¬ n ≤ 0 by omega, show ¬ 2 * n ≤ 0 by omega]
        · have hle1 : n ≤ n * q := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hq0)
          rw [ite_eq_left hle1, PowerSeries.coeff_mk]
          have hd1 : 3 * n ∣ n * q - n ↔ q % 3 = 1 := by
            rw [show n * q - n = n * (q - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
              mul_comm 3 n, mul_dvd_mul_iff_left (by omega : n ≠ 0)]
            omega
          by_cases hle2 : 2 * n ≤ n * q
          · have hq2 : 2 ≤ q := by nlinarith
            rw [ite_eq_left hle2, PowerSeries.coeff_mk]
            have hd2 : 3 * n ∣ n * q - 2 * n ↔ q % 3 = 2 := by
              rw [show n * q - 2 * n = n * (q - 2) by
                  rw [Nat.mul_sub_left_distrib, mul_comm 2 n],
                mul_comm 3 n, mul_dvd_mul_iff_left (by omega : n ≠ 0)]
              omega
            rw [if_congr hd1 rfl rfl, if_congr hd2 rfl rfl]
            unfold legendre3
            interval_cases (q % 3) <;> simp
          · have hq1 : q = 1 := by nlinarith
            subst hq1
            rw [ite_eq_right hle2]
            simp [legendre3]
      · conv_rhs => rw [ite_eq_right (fun hc ↦ hdiv hc.2)]
        have hnot1 : ¬ (n ≤ m ∧ 3 * n ∣ m - n) := by
          rintro ⟨hle, ⟨t, ht⟩⟩
          exact hdiv ⟨3 * t + 1, by
            have : m = m - n + n := (Nat.sub_add_cancel hle).symm
            rw [ht] at this; linarith⟩
        have hnot2 : ¬ (2 * n ≤ m ∧ 3 * n ∣ m - 2 * n) := by
          rintro ⟨hle, ⟨t, ht⟩⟩
          exact hdiv ⟨3 * t + 2, by
            have : m = m - 2 * n + 2 * n := (Nat.sub_add_cancel hle).symm
            rw [ht] at this; linarith⟩
        simp only [PowerSeries.coeff_mk]
        have hl : (if n ≤ m then if 3 * n ∣ m - n then (1 : ℤ) else 0 else 0) = 0 := by
          split_ifs with ha hb
          · exact absurd ⟨ha, hb⟩ hnot1
          · rfl
          · rfl
        have hr : (if 2 * n ≤ m then if 3 * n ∣ m - 2 * n then (1 : ℤ) else 0 else 0) = 0 := by
          split_ifs with ha hb
          · exact absurd ⟨ha, hb⟩ hnot2
          · rfl
          · rfl
        rw [hl, hr, sub_self]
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
      have h3q : 3 ∣ m / n := by
        have hmul : n * (m / n) = m := Nat.mul_div_cancel' hnm
        have h3mul : 3 ∣ n * (m / n) := by rwa [hmul]
        exact (Nat.Prime.dvd_mul Nat.prime_three).mp h3mul |>.resolve_left h3n
      obtain ⟨t, ht⟩ := h3q
      simp [legendre3, ht]
    · rfl
  · rw [ite_eq_right h3m]
    have hm0 : m ≠ 0 := fun h ↦ h3m (h ▸ dvd_zero 3)
    have hsum_eq :
        ∑ n ∈ Finset.range (m + 1), (if ¬ 3 ∣ n ∧ n ∣ m then legendre3 (m / n) else 0) =
        ∑ n ∈ m.divisors, legendre3 (m / n) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · rintro ⟨_, _, hnm⟩; exact ⟨hnm, hm0⟩
      · rintro ⟨hnm, _⟩
        refine ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hnm),
          fun h3n ↦ h3m (h3n.trans hnm), hnm⟩
    rw [hsum_eq]
    exact Nat.sum_div_divisors (f := legendre3) m

private lemma sum_legendre3_divisors_mod3_eq_two {m : ℕ} (hm : m % 3 = 2) :
    ∑ d ∈ m.divisors, legendre3 d = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hpair : 2 * ∑ d ∈ m.divisors, legendre3 d =
      ∑ d ∈ m.divisors, (legendre3 d + legendre3 (m / d)) := by
    rw [Finset.sum_add_distrib, Nat.sum_div_divisors (f := legendre3) m]
    ring
  have hzero : ∀ d ∈ m.divisors, legendre3 d + legendre3 (m / d) = 0 := by
    intro d hd
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hprod : legendre3 d * legendre3 (m / d) = -1 := by
      rw [← legendre3_mul, hmul]; unfold legendre3; rw [hm]; rfl
    have hd3 : d % 3 < 3 := Nat.mod_lt d (by decide)
    have hq3 : (m / d) % 3 < 3 := Nat.mod_lt (m / d) (by decide)
    unfold legendre3 at hprod ⊢
    interval_cases (d % 3) <;> interval_cases ((m / d) % 3) <;> simp_all
  rw [Finset.sum_eq_zero hzero] at hpair
  omega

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
        rw [mul_comm]
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith))
      (N := k + 1) (by omega), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [invOfUnit_one_sub_X_pow ℤ (by omega : 0 < c * j + d), PowerSeries.coeff_X_pow_mul']
    by_cases hle : a * j + b ≤ k <;> by_cases hdiv : (c * j + d) ∣ (k - (a * j + b)) <;>
      simp [hle, hdiv]
  rw [map_sub, hlp 1 0 3 1 (by decide) (by decide), hlp 2 1 3 2 (by decide) (by decide)]
  -- Split divisors of `3 * k + 1` by residue mod 3: none are `0 (mod 3)`.
  have hsplit : ∑ d ∈ (3 * k + 1).divisors, legendre3 d =
      ((3 * k + 1).divisors.filter (fun d ↦ d % 3 = 1)).card -
      ((3 * k + 1).divisors.filter (fun d ↦ d % 3 = 2)).card := by
    have h1 : ∑ d ∈ (3 * k + 1).divisors, legendre3 d =
        ∑ d ∈ (3 * k + 1).divisors,
          ((if d % 3 = 1 then (1 : ℤ) else 0) - (if d % 3 = 2 then (1 : ℤ) else 0)) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hd3 : d % 3 < 3 := Nat.mod_lt d (by decide)
      unfold legendre3
      interval_cases (d % 3) <;> simp
    rw [h1, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  rw [hsplit]
  congr 1
  · -- Bijection between `{j ≤ k : (3j+1) ∣ (k - j)}` and `{d ∣ 3k+1 : d % 3 = 1}` via `j ↦ 3j+1`.
    rw [Finset.sum_boole]
    norm_cast
    refine Finset.card_bij (fun j _ ↦ 3 * j + 1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hj ⊢
      obtain ⟨_, hle, t, ht⟩ := hj
      have hk : k = j + (3 * j + 1) * t := by omega
      refine ⟨⟨⟨3 * t + 1, by linarith⟩, by omega⟩, by omega⟩
    · intro j₁ _ j₂ _ h; omega
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨q, hq⟩, _⟩, hd1⟩ := hd
      have hq1 : q % 3 = 1 := by
        have hmul : (d % 3) * (q % 3) % 3 = 1 := by
          rw [← Nat.mul_mod, ← hq]; omega
        rw [hd1, one_mul] at hmul
        omega
      have hd_eq : d = 3 * (d / 3) + 1 := by omega
      have hq_eq : q = 3 * (q / 3) + 1 := by omega
      have hmul' : 3 * k + 1 = (3 * (d / 3) + 1) * (3 * (q / 3) + 1) := by
        rw [← hd_eq, ← hq_eq]; exact hq
      have hlin : k = d / 3 + (3 * (d / 3) + 1) * (q / 3) := by linarith
      refine ⟨d / 3, ⟨by omega, by omega, ⟨q / 3, by omega⟩⟩, by omega⟩
  · -- Bijection between `{j ≤ k : 2j+1 ≤ k ∧ (3j+2) ∣ (k - (2j+1))}` and `{d ∣ 3k+1 : d % 3 = 2}` via `j ↦ 3j+2`.
    rw [Finset.sum_boole]
    norm_cast
    refine Finset.card_bij (fun j _ ↦ 3 * j + 2) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hj ⊢
      obtain ⟨_, hle, t, ht⟩ := hj
      have hk : k = (2 * j + 1) + (3 * j + 2) * t := by omega
      refine ⟨⟨⟨3 * t + 2, by linarith⟩, by omega⟩, by omega⟩
    · intro j₁ _ j₂ _ h; omega
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨q, hq⟩, _⟩, hd2⟩ := hd
      have hq2 : q % 3 = 2 := by
        have hmul : (d % 3) * (q % 3) % 3 = 1 := by
          rw [← Nat.mul_mod, ← hq]; omega
        rw [hd2] at hmul
        have : q % 3 < 3 := Nat.mod_lt q (by decide)
        omega
      have hd_eq : d = 3 * (d / 3) + 2 := by omega
      have hq_eq : q = 3 * (q / 3) + 2 := by omega
      have hmul' : 3 * k + 1 = (3 * (d / 3) + 2) * (3 * (q / 3) + 2) := by
        rw [← hd_eq, ← hq_eq]; exact hq
      have hlin : k = (2 * (d / 3) + 1) + (3 * (d / 3) + 2) * (q / 3) := by linarith
      refine ⟨d / 3, ⟨by omega, by omega, ⟨q / 3, by omega⟩⟩, by omega⟩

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
      by_cases h3s : 3 ∣ m + 1
      · rw [ite_eq_left h3s]
      · rw [ite_eq_right h3s]
        exact sum_legendre3_divisors_mod3_eq_two (by omega)

/-- Catalog ID: LN_p151_eq11_4
Ramanujan's MS p. (17), eq. (11.4) (cleared-denominator form over any commutative ring `R`):
`(x^3; x^3)_∞ · ∑_{3 ∤ n} x^n / (1 + x^n + x^{2n}) = x (x^9; x^9)_∞^3`. -/
theorem eulerProdPow3_mul_lambertMod3 (R : Type*) [CommRing R] :
    eulerProdPow R 3 * lambertMod3 R = X * (eulerProdPow R 9) ^ 3 := by
  suffices hZ : eulerProdPow ℤ 3 * lambertMod3 ℤ = X * (eulerProdPow ℤ 9) ^ 3 by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hlam : PowerSeries.map (Int.castRingHom R) (lambertMod3 ℤ) = lambertMod3 R := by
      unfold lambertMod3
      rw [map_psSum]
      refine psSum_congr fun n ↦ ?_
      split_ifs with h3
      · simp
      · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ h3 (h ▸ dvd_zero 3)
        have hcc : (1 + (X : ℤ⟦X⟧) ^ n + (X : ℤ⟦X⟧) ^ (2 * n)).constantCoeff = 1 := by
          simp [zero_pow (by omega : n ≠ 0), zero_pow (by omega : 2 * n ≠ 0)]
        rw [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one (Int.castRingHom R) hcc,
          map_add, map_add, map_one, map_pow, map_pow, PowerSeries.map_X]
    simpa only [map_mul, map_pow, PowerSeries.map_X, map_eulerProdPow, hlam] using hmap
  have h47 := congrArg (PowerSeries.expand 3 (by decide)) (lambert_p047_qs_00 ℤ)
  rw [map_mul, map_pow, eulerProdPow_eq_expand ℤ (k := 3) (by decide),
    expand_expand_ps (a := 3) (b := 3) (by decide) (by decide),
    ← eulerProdPow_eq_expand ℤ (k := 9) (by decide)] at h47
  rw [lambertMod3_eq_X_mul_expand3_int, eulerProdPow_eq_expand ℤ (k := 3) (by decide)]
  calc (eulerProd ℤ).expand 3 (by decide) *
        (X * (lambertProg (R := ℤ) 1 0 3 1 - lambertProg (R := ℤ) 2 1 3 2).expand 3 (by decide))
      = X * ((eulerProd ℤ).expand 3 (by decide) *
          (lambertProg (R := ℤ) 1 0 3 1 - lambertProg (R := ℤ) 2 1 3 2).expand 3 (by decide)) := by
          ring
    _ = X * (eulerProdPow ℤ 9) ^ 3 := by rw [h47]

/-- Catalog ID: LN_p151_eq11_4
Explicit generating-function form of MS p. (17), eq. (11.4):
`x (x^9; x^9)_∞^3 * (partitionGenFun R).expand 3 = ∑_{3 ∤ n} x^n / (1 + x^n + x^{2n})`. -/
theorem X_mul_eulerProdPow9_cube_div_eulerProdPow3 (R : Type*) [CommRing R] :
    X * (eulerProdPow R 9) ^ 3 * (partitionGenFun R).expand 3 (by decide) = lambertMod3 R := by
  rw [← eulerProdPow3_mul_lambertMod3 R, mul_comm (eulerProdPow R 3), mul_assoc,
    eulerProdPow_eq_expand R (by decide), ← map_mul, eulerProd_mul_partitionGenFun, map_one,
    mul_one]

/-- Catalog ID: LN_p151_eq11_5
Ramanujan's MS p. (17), eq. (11.5) in `(ZMod 3)⟦X⟧`:
`(x^9; x^9)_∞ / (x; x)_∞ ≡ ∑_{n ≥ 0} σ₁(3n+1) x^n (mod 3)`. -/
theorem eulerProdPow9_mul_partitionGenFun_zmod3 :
    eulerProdPow (ZMod 3) 9 * partitionGenFun (ZMod 3) = dissect 3 1 (sigmaGen (ZMod 3) 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h114 := X_mul_eulerProdPow9_cube_div_eulerProdPow3 (ZMod 3)
  have h9cube : (eulerProdPow (ZMod 3) 9) ^ 3 = (eulerProdPow (ZMod 3) 9).expand 3 (by decide) := by
    rw [eulerProdPow_eq_expand (ZMod 3) (k := 9) (by decide), ← map_pow,
      LostNotebook.eulerProd_pow_prime_zmod 3,
      eulerProdPow_eq_expand (ZMod 3) (k := 3) (by decide),
      expand_expand_ps (by decide) (by decide), expand_expand_ps (by decide) (by decide)]
  rw [h9cube] at h114
  have hdis := congrArg (dissect 3 1) h114
  have hLHS : dissect 3 1
      (X * (eulerProdPow (ZMod 3) 9).expand 3 (by decide) *
        (partitionGenFun (ZMod 3)).expand 3 (by decide)) =
      eulerProdPow (ZMod 3) 9 * partitionGenFun (ZMod 3) := by
    rw [mul_assoc, ← map_mul, mul_comm X, dissect_mul_expand (by decide) (by decide)]
    have hX : dissect 3 1 (X : (ZMod 3)⟦X⟧) = 1 := by
      ext n
      rw [coeff_dissect, PowerSeries.coeff_X, PowerSeries.coeff_one]
      cases n <;> simp
    rw [hX, mul_one]
  rw [hLHS] at hdis
  rw [hdis]
  ext n
  have hmap : PowerSeries.map (Int.castRingHom (ZMod 3)) (lambertMod3 ℤ) = lambertMod3 (ZMod 3) := by
    unfold lambertMod3
    rw [map_psSum]
    refine psSum_congr fun k ↦ ?_
    split_ifs with h3
    · simp
    · have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ h3 (h ▸ dvd_zero 3)
      have hcc : (1 + (X : ℤ⟦X⟧) ^ k + (X : ℤ⟦X⟧) ^ (2 * k)).constantCoeff = 1 := by
        simp [zero_pow (by omega : k ≠ 0), zero_pow (by omega : 2 * k ≠ 0)]
      rw [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one (Int.castRingHom (ZMod 3)) hcc,
        map_add, map_add, map_one, map_pow, map_pow, PowerSeries.map_X]
  rw [coeff_dissect, coeff_dissect, ← hmap, PowerSeries.coeff_map, Int.coe_castRingHom,
    coeff_lambertMod3_int, ite_eq_right (by omega : ¬ 3 ∣ 3 * n + 1), coeff_sigmaGen,
    ite_eq_right (by omega : 3 * n + 1 ≠ 0), ArithmeticFunction.sigma_apply]
  push_cast
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hd3 : d % 3 < 3 := Nat.mod_lt d (by decide)
  rw [pow_one, ← ZMod.natCast_mod]
  unfold legendre3
  interval_cases (d % 3) <;> decide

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
    (N := m + 1) (by omega), map_sum]
  have hterm : ∀ n ∈ Finset.range (m + 1),
      (if n = 0 then (0 : R⟦X⟧)
       else (legendre5 n : R) • ((n : R) • ((X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (1 - X ^ n) 1))).coeff m =
      if n ∣ m ∧ m ≠ 0 then (legendre5 n : R) * (n : R) else 0 := by
    intro n _
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · rw [ite_eq_right hn0]
      have hn : 0 < n := Nat.pos_of_ne_zero hn0
      rw [invOfUnit_one_sub_X_pow R hn, map_smul, map_smul, PowerSeries.coeff_X_pow_mul']
      by_cases hm0 : m = 0
      · subst hm0; simp [show ¬ n ≤ 0 by omega]
      · by_cases hdiv : n ∣ m
        · have hle : n ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdiv
          have hdiv' : n ∣ m - n := by
            obtain ⟨t, rfl⟩ := hdiv
            cases t with
            | zero => simp at hm0
            | succ t => exact ⟨t, by rw [Nat.mul_succ]; omega⟩
          simp [hm0, hdiv, hle, hdiv', smul_eq_mul]
        · by_cases hle : n ≤ m
          · have hndiv' : ¬ n ∣ m - n := by
              rintro ⟨t, ht⟩; exact hdiv ⟨t + 1, by rw [Nat.mul_succ]; omega⟩
            simp [hm0, hdiv, hle, hndiv']
          · simp [hm0, hdiv, hle]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hnm, _⟩; exact ⟨hnm, hm0⟩
    · rintro ⟨hnm, _⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hnm), hnm, hm0⟩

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
    have hexp : (X : ℤ⟦X⟧) ^ r * ((X : ℤ⟦X⟧) ^ 5) ^ N = (X : ℤ⟦X⟧) ^ (5 * N + r) := by
      rw [← pow_mul, ← pow_add, add_comm]
    have hpos : 0 < 5 * N + r := by omega
    have hcc : (1 - (X : ℤ⟦X⟧) ^ (5 * N + r)).constantCoeff = 1 := by
      simp [zero_pow (by omega : 5 * N + r ≠ 0)]
    have hfac : qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) (N + 1) =
        qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) N * (1 - (X : ℤ⟦X⟧) ^ (5 * N + r)) := by
      rw [qPochhammer_succ, hexp]
    have hqd_one : qDeriv (1 - (X : ℤ⟦X⟧) ^ (5 * N + r)) =
        -(((5 * N + r : ℕ) : ℤ) • (X : ℤ⟦X⟧) ^ (5 * N + r)) := by
      rw [qDeriv_sub, qDeriv_one, zero_sub, qDeriv_X_pow]
      rfl
    rw [hfac, qDeriv_mul, ih, hqd_one, Finset.sum_range_succ, mul_add]
    have hinv : (1 - (X : ℤ⟦X⟧) ^ (5 * N + r)) *
        PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (5 * N + r)) 1 = 1 :=
      mul_invOfUnit_of_eq_one hcc
    have hlast :
        -(qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) N * (1 - (X : ℤ⟦X⟧) ^ (5 * N + r))) *
          (((5 * N + r : ℕ) : ℤ) •
            ((X : ℤ⟦X⟧) ^ (5 * N + r) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (5 * N + r)) 1)) =
        qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) N *
          -(((5 * N + r : ℕ) : ℤ) • (X : ℤ⟦X⟧) ^ (5 * N + r)) := by
      rw [zsmul_eq_mul, zsmul_eq_mul]
      calc -(qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) N * (1 - (X : ℤ⟦X⟧) ^ (5 * N + r))) *
            (((5 * N + r : ℕ) : ℤ⟦X⟧) *
              ((X : ℤ⟦X⟧) ^ (5 * N + r) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (5 * N + r)) 1))
          = -qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) N *
              (((5 * N + r : ℕ) : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (5 * N + r)) *
              ((1 - (X : ℤ⟦X⟧) ^ (5 * N + r)) *
                PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (5 * N + r)) 1) := by ring
        _ = qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) N *
              -(((5 * N + r : ℕ) : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (5 * N + r)) := by rw [hinv]; ring
    rw [hlast]; ring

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
  have hL : (qDeriv (qPochhammerInf ((X : ℤ⟦X⟧) ^ r) (X ^ 5))).coeff m =
      (qDeriv (qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ 5) (m + 1))).coeff m := by
    rw [coeff_qDeriv, coeff_qDeriv, hstab m le_rfl]
  have hS : ∀ j ≤ m,
      (psSum fun k ↦ ((5 * k + r : ℕ) : ℤ) •
        ((X : ℤ⟦X⟧) ^ (5 * k + r) * PowerSeries.invOfUnit (1 - X ^ (5 * k + r)) 1)).coeff j =
      (∑ k ∈ Finset.range (m + 1), ((5 * k + r : ℕ) : ℤ) •
        ((X : ℤ⟦X⟧) ^ (5 * k + r) * PowerSeries.invOfUnit (1 - X ^ (5 * k + r)) 1)).coeff j := by
    intro j hj
    exact coeff_psSum_eq_sum (fun k n hn ↦ by
      rw [map_smul, mul_comm ((X : ℤ⟦X⟧) ^ (5 * k + r)),
        coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega), smul_zero]) (by omega)
  rw [hL, qDeriv_qPochhammer_prog r hr (m + 1), neg_mul, neg_mul, map_neg, map_neg]
  congr 1
  exact (coeff_mul_eq_of_forall_coeff_eq hstab hS).symm

private lemma qDeriv_rogersCF_eq :
    qDeriv (rogersCF ℤ) = -rogersCF ℤ * lambertLegendre5_1_1 ℤ := by
  have hrel : rogersCF ℤ * rogersHDenom ℤ = rogersGDenom ℤ := by
    have h1 := rogersCF_eq_rogersH_div_rogersG ℤ
    calc rogersCF ℤ * rogersHDenom ℤ
        = rogersCF ℤ * rogersG ℤ * rogersHDenom ℤ * rogersGDenom ℤ := by
            rw [mul_assoc (rogersCF ℤ), mul_comm (rogersG ℤ), ← mul_assoc,
              mul_assoc (rogersCF ℤ * rogersHDenom ℤ), rogersG_mul_denom, mul_one]
      _ = rogersH ℤ * rogersHDenom ℤ * rogersGDenom ℤ := by rw [h1]
      _ = rogersGDenom ℤ := by rw [rogersH_mul_denom, one_mul]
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
        if (5 * k + r) ∣ m ∧ m ≠ 0 then ((5 * k + r : ℕ) : ℤ) else 0 := by
      intro k _
      have hpos : 0 < 5 * k + r := by omega
      rw [invOfUnit_one_sub_X_pow ℤ hpos, map_smul, PowerSeries.coeff_X_pow_mul']
      by_cases hm0 : m = 0
      · subst hm0; simp [show ¬ 5 * k + r ≤ 0 by omega]
      · by_cases hdiv : (5 * k + r) ∣ m
        · have hle : 5 * k + r ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdiv
          have hdiv' : (5 * k + r) ∣ m - (5 * k + r) := by
            obtain ⟨t, rfl⟩ := hdiv
            cases t with
            | zero => simp at hm0
            | succ t => exact ⟨t, by rw [Nat.mul_succ]; omega⟩
          simp [hm0, hdiv, hle, hdiv']
        · by_cases hle : 5 * k + r ≤ m
          · have hndiv' : ¬ (5 * k + r) ∣ m - (5 * k + r) := by
              rintro ⟨t, ht⟩; exact hdiv ⟨t + 1, by rw [Nat.mul_succ]; omega⟩
            simp [hm0, hdiv, hle, hndiv']
          · simp [hm0, hdiv, hle]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ 5 * k + r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hk ⊢
      exact ⟨⟨hk.2.1, hk.2.2⟩, by omega⟩
    · intro k₁ _ k₂ _ h; omega
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdm, hm0⟩, hdr⟩ := hd
      have hle : d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm
      refine ⟨d / 5, ⟨by omega, ?_, hm0⟩, by omega⟩
      rwa [show 5 * (d / 5) + r = d by omega]
  have hSsum : S 1 + S 4 - S 2 - S 3 = lambertLegendre5_1_1 ℤ := by
    ext m
    rw [map_sub, map_sub, map_add, hScoeff 1 (by decide) (by decide),
      hScoeff 4 (by decide) (by decide), hScoeff 2 (by decide) (by decide),
      hScoeff 3 (by decide) (by decide), coeff_lambertLegendre5_1_1,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hd5 : d % 5 < 5 := Nat.mod_lt d (by decide)
    unfold legendre5
    interval_cases (d % 5) <;> simp
  have hdG : qDeriv (rogersGDenom ℤ) = -rogersGDenom ℤ * (S 1 + S 4) := by
    unfold rogersGDenom
    have h1 := qDeriv_qPochhammerInf_prog 1 (by decide)
    simp only [pow_one] at h1
    rw [qDeriv_mul, h1, qDeriv_qPochhammerInf_prog 4 (by decide)]
    ring
  have hdH : qDeriv (rogersHDenom ℤ) = -rogersHDenom ℤ * (S 2 + S 3) := by
    unfold rogersHDenom
    rw [qDeriv_mul, qDeriv_qPochhammerInf_prog 2 (by decide),
      qDeriv_qPochhammerInf_prog 3 (by decide)]
    ring
  have hd := congrArg qDeriv hrel
  rw [qDeriv_mul, hdG, hdH] at hd
  apply (isUnit_rogersHDenom ℤ).mul_right_cancel
  calc qDeriv (rogersCF ℤ) * rogersHDenom ℤ
      = -rogersGDenom ℤ * (S 1 + S 4) - rogersCF ℤ * (-rogersHDenom ℤ * (S 2 + S 3)) := by
          linear_combination hd
    _ = -rogersCF ℤ * (S 1 + S 4 - S 2 - S 3) * rogersHDenom ℤ := by
          linear_combination hrel * (S 1 + S 4)
    _ = -rogersCF ℤ * lambertLegendre5_1_1 ℤ * rogersHDenom ℤ := by rw [hSsum]

/-- Catalog ID: LN_p139_eq4_6
Ramanujan's MS p. (5), eq. (4.6) (cleared-denominator form over any commutative ring `R`):
`(x; x)_∞^5 = (x^5; x^5)_∞ · (1 - 5 ∑_{n ≥ 1} (n/5) n x^n / (1 - x^n))`. -/
theorem eulerProd_pow_five_eq_eulerProdPow5_mul_lambert (R : Type*) [CommRing R] :
    (eulerProd R) ^ 5 =
      eulerProdPow R 5 * (1 - (5 : R⟦X⟧) * lambertLegendre5_1_1 R) := by
  suffices hZ : (eulerProd ℤ) ^ 5 =
      eulerProdPow ℤ 5 * (1 - (5 : ℤ⟦X⟧) * lambertLegendre5_1_1 ℤ) by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hlam : PowerSeries.map (Int.castRingHom R) (lambertLegendre5_1_1 ℤ) =
        lambertLegendre5_1_1 R := by
      ext m
      rw [PowerSeries.coeff_map, coeff_lambertLegendre5_1_1, coeff_lambertLegendre5_1_1,
        Int.coe_castRingHom]
      push_cast
      rfl
    simpa only [map_mul, map_sub, map_one, map_pow, map_ofNat, map_eulerProd, map_eulerProdPow,
      hlam] using hmap
  have hCF := qDeriv_X_mul_rogersCF_pow_five ℤ
  have hqD : qDeriv (X * (rogersCF ℤ) ^ 5) =
      X * (rogersCF ℤ) ^ 5 * (1 - 5 * lambertLegendre5_1_1 ℤ) := by
    rw [qDeriv_mul, qDeriv_X, qDeriv_pow, qDeriv_rogersCF_eq]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hqD] at hCF
  have hu : IsUnit ((rogersCF ℤ) ^ 5) := (isUnit_rogersCF ℤ).pow 5
  refine hu.mul_left_cancel ?_
  refine mul_X_cancel ?_
  calc X * ((rogersCF ℤ) ^ 5 * (eulerProd ℤ) ^ 5)
      = X * (rogersCF ℤ) ^ 5 * (eulerProd ℤ) ^ 5 := by ring
    _ = X * (rogersCF ℤ) ^ 5 * (1 - 5 * lambertLegendre5_1_1 ℤ) * eulerProdPow ℤ 5 := hCF.symm
    _ = X * ((rogersCF ℤ) ^ 5 *
          (eulerProdPow ℤ 5 * (1 - 5 * lambertLegendre5_1_1 ℤ))) := by ring

/-- Catalog ID: LN_p139_eq4_6
Explicit generating-function form of MS p. (5), eq. (4.6):
`(x; x)_∞^5 * (partitionGenFun R).expand 5 = 1 - 5 ∑_{n ≥ 1} (n/5) n x^n / (1 - x^n)`. -/
theorem eulerProd_pow_five_div_eulerProdPow5 (R : Type*) [CommRing R] :
    (eulerProd R) ^ 5 * (partitionGenFun R).expand 5 (by decide) =
      1 - (5 : R⟦X⟧) * lambertLegendre5_1_1 R := by
  rw [eulerProd_pow_five_eq_eulerProdPow5_mul_lambert R, mul_comm (eulerProdPow R 5), mul_assoc,
    eulerProdPow_eq_expand R (by decide), ← map_mul, eulerProd_mul_partitionGenFun, map_one,
    mul_one]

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
    (N := m + 1) (by omega), map_sum]
  have hterm : ∀ n ∈ Finset.range (m + 1),
      (if n = 0 then (0 : R⟦X⟧)
       else (legendre5 n : R) • ((X : R⟦X⟧) ^ n * (PowerSeries.invOfUnit (1 - X ^ n) 1) ^ 2)).coeff m =
      if n ∣ m ∧ m ≠ 0 then (legendre5 n : R) * ((m / n : ℕ) : R) else 0 := by
    intro n _
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [ite_eq_right hn0]
      have hn : 0 < n := Nat.pos_of_ne_zero hn0
      rw [invOfUnit_one_sub_X_pow_sq R hn, map_smul, PowerSeries.coeff_X_pow_mul']
      by_cases hm0 : m = 0
      · subst hm0; simp [show ¬ n ≤ 0 by omega]
      · by_cases hdiv : n ∣ m
        · have hle : n ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdiv
          obtain ⟨t, rfl⟩ := hdiv
          cases t with
          | zero => simp at hm0
          | succ t =>
            have hdiv' : n ∣ n * (t + 1) - n := ⟨t, by rw [Nat.mul_succ]; omega⟩
            have hq1 : (n * (t + 1) - n) / n = t := by
              rw [show n * (t + 1) - n = n * t by rw [Nat.mul_succ]; omega]
              exact Nat.mul_div_right t hn
            have hq2 : n * (t + 1) / n = t + 1 := Nat.mul_div_right (t + 1) hn
            simp [hm0, hle, hdiv', hq1, hq2, smul_eq_mul]
        · by_cases hle : n ≤ m
          · have hndiv' : ¬ n ∣ m - n := by
              rintro ⟨t, ht⟩; exact hdiv ⟨t + 1, by rw [Nat.mul_succ]; omega⟩
            simp [hm0, hdiv, hle, hndiv']
          · simp [hm0, hdiv, hle]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hnm, _⟩; exact ⟨hnm, hm0⟩
    · rintro ⟨hnm, _⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hnm), hnm, hm0⟩

/-- Divisor-sum scaling at multiples of 5: `c(5k) = 5 * c(k)`. -/
private lemma coeff_lambertLegendre5_0_2_five_mul (k : ℕ) :
    (lambertLegendre5_0_2 ℤ).coeff (5 * k) = 5 * (lambertLegendre5_0_2 ℤ).coeff k := by
  rw [coeff_lambertLegendre5_0_2, coeff_lambertLegendre5_0_2]
  simp only [Int.cast_id]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [Finset.mul_sum]
    have h5zero : ∀ (m d : ℕ), 5 ∣ d → legendre5 d * ((m / d : ℕ) : ℤ) = 0 := by
      intro m d h5d
      obtain ⟨t, rfl⟩ := h5d
      simp [legendre5]
    conv_lhs => rw [← Finset.sum_filter_of_ne (p := fun d ↦ ¬ 5 ∣ d) (fun d _ hne ↦ by
        by_contra h5; exact hne (h5zero (5 * k) d (by tauto)))]
    conv_rhs => rw [← Finset.sum_filter_of_ne (p := fun d ↦ ¬ 5 ∣ d) (fun d _ hne ↦ by
        by_contra h5; exact hne (by rw [h5zero k d (by tauto), mul_zero]))]
    refine Finset.sum_bij (fun d _ ↦ d) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨h5k, _⟩, hnd5⟩ := hd
      have hcop : Nat.Coprime d 5 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd5 |>.symm
      exact ⟨⟨hcop.dvd_of_dvd_mul_left h5k, hk0⟩, hnd5⟩
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdk, _⟩, hnd5⟩ := hd
      exact ⟨d, ⟨⟨hdk.trans (dvd_mul_left k 5), by omega⟩, hnd5⟩, rfl⟩
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨h5k, _⟩, hnd5⟩ := hd
      have hcop : Nat.Coprime d 5 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd5 |>.symm
      have hdk : d ∣ k := hcop.dvd_of_dvd_mul_left h5k
      rw [Nat.mul_div_assoc 5 hdk]
      push_cast; ring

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
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
    have hleg : legendre5 m * legendre5 (m / d) = legendre5 d := by
      have h1 : legendre5 m = legendre5 d * legendre5 (m / d) := by rw [← legendre5_mul, hmul]
      have hndq : ¬ 5 ∣ m / d := fun h ↦ hm (hmul ▸ dvd_mul_of_dvd_right h d)
      calc legendre5 m * legendre5 (m / d)
          = legendre5 d * (legendre5 (m / d) * legendre5 (m / d)) := by rw [h1]; ring
        _ = legendre5 d := by rw [legendre5_sq_of_not_dvd hndq, mul_one]
    calc legendre5 d * ((m / d : ℕ) : ℤ)
        = (legendre5 m * legendre5 (m / d)) * ((m / d : ℕ) : ℤ) := by rw [hleg]
      _ = legendre5 m * (legendre5 (m / d) * ((m / d : ℕ) : ℤ)) := by ring
  rw [hsum]; ring

/-- Helper for extracting `dissect 5 r` from a polynomial in `X` with `expand 5` coefficients. -/
private lemma dissect5_X_pow_mul_expand {r k : ℕ} (hr : r < 5) (hk : k < 5) (f : ℤ⟦X⟧) :
    dissect 5 r ((X : ℤ⟦X⟧) ^ k * f.expand 5 (by decide)) = if r = k then f else 0 := by
  rw [mul_comm, dissect_mul_expand (by decide) hr]
  have hX : dissect 5 r ((X : ℤ⟦X⟧) ^ k) = if r = k then 1 else 0 := by
    ext n
    rw [coeff_dissect, PowerSeries.coeff_X_pow]
    by_cases hrk : r = k
    · subst hrk
      rw [ite_eq_left rfl, PowerSeries.coeff_one]
      cases n with
      | zero => simp
      | succ n => rw [ite_eq_right (by omega), ite_eq_right (Nat.succ_ne_zero n)]
    · rw [ite_eq_right hrk, map_zero, ite_eq_right (by omega)]
  rw [hX]
  split_ifs <;> simp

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
      eulerProdPow_eq_expand ℤ (k := 25) (by decide),
      eulerProdPow_eq_expand ℤ (k := 5) (by decide),
      expand_expand_ps (a := 5) (b := 5) (by decide) (by decide)]
  have h7b5 : (1 - 11 * X ^ 5 * R5 ^ 5 - X ^ 10 * R5 ^ 10) * f25 ^ 6 = R5 ^ 5 * f5 ^ 6 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (LN_p364_eq7b_cleared ℤ)
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X] at h
    rw [← hf25_exp, ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] at h
    have h10 : ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 := by rw [← pow_mul]
    rw [h10] at h
    exact h
  -- Polynomial cofactor `Q_R` satisfying `(1 - t - t^2) * Q_R = 1 - 11 t^5 - t^10`.
  set t : ℤ⟦X⟧ := X * R5
  set QR : ℤ⟦X⟧ :=
    1 + t + 2 * t ^ 2 + 3 * t ^ 3 + 5 * t ^ 4 - 3 * t ^ 5 + 2 * t ^ 6 - t ^ 7 + t ^ 8
  have hQR : (1 - t - t ^ 2) * QR = 1 - 11 * t ^ 5 - t ^ 10 := by
    dsimp only [QR]; ring
  -- Deduce `partitionGenFun ℤ * R5^4 * f5^6 = f25^5 * QR`.
  have hpg_rel : partitionGenFun ℤ * R5 ^ 4 * f5 ^ 6 = f25 ^ 5 * QR := by
    have hR5u : IsUnit R5 := (isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)
    apply hR5u.mul_left_cancel
    have ht1 : 1 - t - t ^ 2 = 1 - X * R5 - X ^ 2 * R5 ^ 2 := by dsimp only [t]; ring
    have ht5 : 1 - 11 * t ^ 5 - t ^ 10 = 1 - 11 * X ^ 5 * R5 ^ 5 - X ^ 10 * R5 ^ 10 := by
      dsimp only [t]; ring
    calc R5 * (partitionGenFun ℤ * R5 ^ 4 * f5 ^ 6)
        = partitionGenFun ℤ * (R5 ^ 5 * f5 ^ 6) := by ring
      _ = partitionGenFun ℤ * ((1 - 11 * X ^ 5 * R5 ^ 5 - X ^ 10 * R5 ^ 10) * f25 ^ 6) := by
            rw [← h7b5]
      _ = partitionGenFun ℤ * (((1 - t - t ^ 2) * QR) * f25 ^ 6) := by rw [← ht5, ← hQR]
      _ = partitionGenFun ℤ * ((f25 * (1 - X * R5 - X ^ 2 * R5 ^ 2)) * (f25 ^ 5 * QR)) := by
            rw [ht1]; ring
      _ = partitionGenFun ℤ * ((f1 * R5) * (f25 ^ 5 * QR)) := by rw [← h7a]
      _ = (partitionGenFun ℤ * f1) * (R5 * (f25 ^ 5 * QR)) := by ring
      _ = R5 * (f25 ^ 5 * QR) := by rw [partitionGenFun_mul_eulerProd, one_mul]
  -- Also raise `h7a` to the 5th power: `f1^5 * R5^5 = f25^5 * (1 - t - t^2)^5`.
  have hf5_rel : f1 ^ 5 * R5 ^ 5 = f25 ^ 5 * (1 - t - t ^ 2) ^ 5 := by
    have ht1 : 1 - t - t ^ 2 = 1 - X * R5 - X ^ 2 * R5 ^ 2 := by dsimp only [t]; ring
    rw [ht1, ← mul_pow, ← mul_pow, h7a]
  -- Expand both `f25^5 * QR` and `f25^5 * (1 - t - t^2)^5` in powers of `X` mod 5.
  have hQR_split : f25 ^ 5 * QR =
      X ^ 0 * (f5 ^ 5 * (1 - 3 * X * R1 ^ 5)).expand 5 (by decide) +
      X ^ 1 * (f5 ^ 5 * (R1 + 2 * X * R1 ^ 6)).expand 5 (by decide) +
      X ^ 2 * (f5 ^ 5 * (2 * R1 ^ 2 - X * R1 ^ 7)).expand 5 (by decide) +
      X ^ 3 * (f5 ^ 5 * (3 * R1 ^ 3 + X * R1 ^ 8)).expand 5 (by decide) +
      X ^ 4 * (f5 ^ 5 * (5 * R1 ^ 4)).expand 5 (by decide) := by
    dsimp only [QR, t]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      ← hf25_exp, show R1.expand 5 (by decide) = R5 from rfl]
    ring
  have hf5_split : f25 ^ 5 * (1 - t - t ^ 2) ^ 5 =
      X ^ 0 * (f5 ^ 5 * (1 - 11 * X * R1 ^ 5 - X ^ 2 * R1 ^ 10)).expand 5 (by decide) +
      X ^ 1 * (f5 ^ 5 * (-5 * R1 + 15 * X * R1 ^ 6)).expand 5 (by decide) +
      X ^ 2 * (f5 ^ 5 * (5 * R1 ^ 2 + 10 * X * R1 ^ 7)).expand 5 (by decide) +
      X ^ 3 * (f5 ^ 5 * (10 * R1 ^ 3 - 5 * X * R1 ^ 8)).expand 5 (by decide) +
      X ^ 4 * (f5 ^ 5 * (-15 * R1 ^ 4 - 5 * X * R1 ^ 9)).expand 5 (by decide) := by
    dsimp only [t]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.expand_X, ← hf25_exp, show R1.expand 5 (by decide) = R5 from rfl]
    ring
  -- Helper for LHS dissection of `hpg_rel` and `hf5_rel`.
  have hdis_pg : ∀ j : ℕ, j < 5 →
      dissect 5 j (partitionGenFun ℤ * R5 ^ 4 * f5 ^ 6) =
        dissect 5 j (partitionGenFun ℤ) * (R1 ^ 4 * f1 ^ 6) := by
    intro j hj
    have hexp : R5 ^ 4 * f5 ^ 6 = (R1 ^ 4 * f1 ^ 6).expand 5 (by decide) := by
      simp [R5, f5, f1, map_mul, map_pow, eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
    rw [mul_assoc, hexp, mul_comm, dissect_mul_expand (by decide) hj, mul_comm]
  have hdis_f5 : ∀ j : ℕ, j < 5 →
      dissect 5 j (f1 ^ 5 * R5 ^ 5) = dissect 5 j (f1 ^ 5) * R1 ^ 5 := by
    intro j hj
    have hexp : R5 ^ 5 = (R1 ^ 5).expand 5 (by decide) := by simp [R5, map_pow]
    rw [hexp, mul_comm, dissect_mul_expand (by decide) hj, mul_comm]
  have hdis_split : ∀ (j : ℕ) (hj : j < 5) (g0 g1 g2 g3 g4 : ℤ⟦X⟧),
      dissect 5 j
        (X ^ 0 * g0.expand 5 (by decide) + X ^ 1 * g1.expand 5 (by decide) +
         X ^ 2 * g2.expand 5 (by decide) + X ^ 3 * g3.expand 5 (by decide) +
         X ^ 4 * g4.expand 5 (by decide)) =
      (if j = 0 then g0 else 0) + (if j = 1 then g1 else 0) +
      (if j = 2 then g2 else 0) + (if j = 3 then g3 else 0) +
      (if j = 4 then g4 else 0) := by
    intro j hj g0 g1 g2 g3 g4
    simp only [dissect_add]
    rw [dissect5_X_pow_mul_expand hj (by decide : 0 < 5),
      dissect5_X_pow_mul_expand hj (by decide : 1 < 5),
      dissect5_X_pow_mul_expand hj (by decide : 2 < 5),
      dissect5_X_pow_mul_expand hj (by decide : 3 < 5),
      dissect5_X_pow_mul_expand hj (by decide : 4 < 5)]
  have hR1u : IsUnit (R1 ^ 5) := (isUnit_rogersCF ℤ).pow 5
  apply hR1u.mul_right_cancel
  interval_cases r
  · have hA := congrArg (dissect 5 0) hpg_rel
    rw [hdis_pg 0 (by decide), hQR_split, hdis_split 0 (by decide)] at hA
    have hB := congrArg (dissect 5 1) hf5_rel
    rw [hdis_f5 1 (by decide), hf5_split, hdis_split 1 (by decide)] at hB
    norm_num at hA hB
    simp only [Nat.reduceSub, legendre5, Nat.one_mod, mul_one, zsmul_eq_mul, Int.cast_neg,
      Int.cast_ofNat]
    linear_combination hB + 5 * R1 * hA
  · have hA := congrArg (dissect 5 1) hpg_rel
    rw [hdis_pg 1 (by decide), hQR_split, hdis_split 1 (by decide)] at hA
    have hB := congrArg (dissect 5 2) hf5_rel
    rw [hdis_f5 2 (by decide), hf5_split, hdis_split 2 (by decide)] at hB
    norm_num at hA hB
    simp only [Nat.reduceSub, legendre5, show 2 % 5 = 2 by decide, mul_neg_one, neg_neg,
      zsmul_eq_mul, Int.cast_ofNat]
    linear_combination hB - 5 * R1 * hA
  · have hA := congrArg (dissect 5 2) hpg_rel
    rw [hdis_pg 2 (by decide), hQR_split, hdis_split 2 (by decide)] at hA
    have hB := congrArg (dissect 5 3) hf5_rel
    rw [hdis_f5 3 (by decide), hf5_split, hdis_split 3 (by decide)] at hB
    norm_num at hA hB
    simp only [Nat.reduceSub, legendre5, show 3 % 5 = 3 by decide, mul_neg_one, neg_neg,
      zsmul_eq_mul, Int.cast_ofNat]
    linear_combination hB - 5 * R1 * hA
  · have hA := congrArg (dissect 5 3) hpg_rel
    rw [hdis_pg 3 (by decide), hQR_split, hdis_split 3 (by decide)] at hA
    have hB := congrArg (dissect 5 4) hf5_rel
    rw [hdis_f5 4 (by decide), hf5_split, hdis_split 4 (by decide)] at hB
    norm_num at hA hB
    simp only [Nat.reduceSub, legendre5, show 4 % 5 = 4 by decide, mul_one, zsmul_eq_mul,
      Int.cast_neg, Int.cast_ofNat]
    linear_combination hB + 5 * R1 * hA

/-- Catalog ID: LN_p139_eq4_5
Explicit generating-function form of Ramanujan's MS p. (5), eq. (4.5) over any commutative ring `R`:
`x (x^5; x^5)_∞^5 / (x; x)_∞ = ∑_{n ≥ 1} (n/5) x^n / (1 - x^n)^2`. -/
theorem X_mul_eulerProdPow5_pow_five_mul_partitionGenFun (R : Type*) [CommRing R] :
    X * (eulerProdPow R 5) ^ 5 * partitionGenFun R = lambertLegendre5_0_2 R := by
  suffices hZ : X * (eulerProdPow ℤ 5) ^ 5 * partitionGenFun ℤ = lambertLegendre5_0_2 ℤ by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hlam : PowerSeries.map (Int.castRingHom R) (lambertLegendre5_0_2 ℤ) =
        lambertLegendre5_0_2 R := by
      ext m
      rw [PowerSeries.coeff_map, coeff_lambertLegendre5_0_2, coeff_lambertLegendre5_0_2,
        Int.coe_castRingHom]
      simp only [Int.cast_id, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    simpa only [map_mul, map_pow, PowerSeries.map_X, map_eulerProdPow, map_partitionGenFun,
      hlam] using hmap
  set L : ℤ⟦X⟧ := X * (eulerProdPow ℤ 5) ^ 5 * partitionGenFun ℤ
  set A46 : ℤ⟦X⟧ := 1 - (5 : ℤ⟦X⟧) * lambertLegendre5_1_1 ℤ
  -- Property (a): `uOp 5 L = 5 * L`.
  have hu5 : uOp 5 L = (5 : ℤ) • L := by
    have hX5 : L = ((eulerProd ℤ) ^ 5).expand 5 (by decide) * (X * partitionGenFun ℤ) := by
      dsimp only [L]
      rw [map_pow, ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
      ring
    rw [hX5, uOp, dissect_mul_expand (by decide) (by decide)]
    have hXp : dissect 5 0 (X * partitionGenFun ℤ) = X * dissect 5 4 (partitionGenFun ℤ) := by
      ext n
      cases n with
      | zero => simp
      | succ n =>
        rw [coeff_dissect, PowerSeries.coeff_succ_X_mul, coeff_dissect,
          show 5 * (n + 1) + 0 = (5 * n + 4) + 1 by omega, PowerSeries.coeff_succ_X_mul]
    rw [hXp, ramanujan_most_beautiful_identity_explicit ℤ, mul_smul_comm, mul_smul_comm]
    congr 1
    rw [← hX5]
    calc (eulerProd ℤ) ^ 5 * (X * ((eulerProdPow ℤ 5) ^ 5 * (partitionGenFun ℤ) ^ 6))
        = X * (eulerProdPow ℤ 5) ^ 5 * partitionGenFun ℤ *
            (eulerProd ℤ * partitionGenFun ℤ) ^ 5 := by ring
      _ = X * (eulerProdPow ℤ 5) ^ 5 * partitionGenFun ℤ := by
            rw [eulerProd_mul_partitionGenFun, one_pow, mul_one]
  -- Property (b): for `r ∈ {1, 2, 3, 4}`, `5 * dissect 5 r L = -legendre5 r * dissect 5 r A46`.
  have hdis_rel : ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      (5 : ℤ) • dissect 5 r L = (-legendre5 r) • dissect 5 r A46 := by
    intro r hr1 hr4
    have hLdis : dissect 5 r L = (eulerProd ℤ) ^ 5 * dissect 5 (r - 1) (partitionGenFun ℤ) := by
      have hX5 : L = ((eulerProd ℤ) ^ 5).expand 5 (by decide) * (X * partitionGenFun ℤ) := by
        dsimp only [L]
        rw [map_pow, ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
        ring
      rw [hX5, dissect_mul_expand (by decide) (by omega)]
      congr 1
      simpa using dissect_X_pow_mul_of_le 5 (k := 1) (r := r) hr1 (partitionGenFun ℤ)
    have hA46dis : dissect 5 r A46 =
        partitionGenFun ℤ * dissect 5 r ((eulerProd ℤ) ^ 5) := by
      rw [show A46 = (eulerProd ℤ) ^ 5 * (partitionGenFun ℤ).expand 5 (by decide) from
            (eulerProd_pow_five_div_eulerProdPow5 ℤ).symm,
          mul_comm, dissect_mul_expand (by decide) (by omega)]
    rw [hLdis, hA46dis, dissect5_eulerProd_pow_five_rel r hr1 hr4, mul_smul_comm, smul_smul]
    have hsq : -legendre5 r * (-5 * legendre5 r) = 5 := by
      have hnd : ¬ 5 ∣ r := by omega
      have h1 := legendre5_sq_of_not_dvd hnd
      linear_combination 5 * h1
    rw [hsq]
    congr 1
    calc (eulerProd ℤ) ^ 5 * dissect 5 (r - 1) (partitionGenFun ℤ)
        = (partitionGenFun ℤ * eulerProd ℤ) *
            ((eulerProd ℤ) ^ 5 * dissect 5 (r - 1) (partitionGenFun ℤ)) := by
            rw [partitionGenFun_mul_eulerProd, one_mul]
      _ = partitionGenFun ℤ * (dissect 5 (r - 1) (partitionGenFun ℤ) * (eulerProd ℤ) ^ 6) := by
            ring
  -- Finish by strong induction on `m`.
  ext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp [L, coeff_lambertLegendre5_0_2]
    · by_cases h5 : 5 ∣ m
      · obtain ⟨k, rfl⟩ := h5
        have hklt : k < 5 * k := by omega
        have hL5 := congrArg (PowerSeries.coeff k) hu5
        rw [coeff_uOp, map_zsmul, zsmul_eq_mul, Int.cast_id] at hL5
        rw [hL5, coeff_lambertLegendre5_0_2_five_mul, ih k hklt]
      · set q := m / 5
        set r := m % 5
        have hr1 : 1 ≤ r := by omega
        have hr4 : r ≤ 4 := by omega
        have hmq : m = 5 * q + r := by omega
        have hLdis := congrArg (PowerSeries.coeff q) (hdis_rel r hr1 hr4)
        rw [map_zsmul, map_zsmul, coeff_dissect, coeff_dissect,
          ← hmq, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id] at hLdis
        have hleg : legendre5 r = legendre5 m := legendre5_mod m
        rw [hleg] at hLdis
        have hR := coeff_lambertLegendre5_0_2_of_not_dvd h5
        change 5 * (lambertLegendre5_0_2 ℤ).coeff m = -legendre5 m * A46.coeff m at hR
        linarith

/-- Catalog ID: LN_p139_eq4_5
Cleared-denominator form of Ramanujan's MS p. (5), eq. (4.5) over any commutative ring `R`:
`x (x^5; x^5)_∞^5 = (x; x)_∞ · ∑_{n ≥ 1} (n/5) x^n / (1 - x^n)^2`. -/
theorem X_mul_eulerProdPow5_pow_five_eq_eulerProd_mul_lambert (R : Type*) [CommRing R] :
    X * (eulerProdPow R 5) ^ 5 = eulerProd R * lambertLegendre5_0_2 R := by
  rw [← X_mul_eulerProdPow5_pow_five_mul_partitionGenFun R]
  calc X * (eulerProdPow R 5) ^ 5
      = X * (eulerProdPow R 5) ^ 5 * (eulerProd R * partitionGenFun R) := by
          rw [eulerProd_mul_partitionGenFun, mul_one]
    _ = eulerProd R * (X * (eulerProdPow R 5) ^ 5 * partitionGenFun R) := by ring

end Eq4_5

end LostNotebook.PartitionTau.SturmClosure

