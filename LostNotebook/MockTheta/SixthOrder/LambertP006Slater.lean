/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.AppellLerch
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.HeckeBaileyPairs
public import LostNotebook.Core.ModularSturm
public import LostNotebook.Wave3.SturmModular.CotangentEngine
public import LostNotebook.Wave3.SturmModular.ZTrunc
public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.LambertP006Theta

/-!
# Slater Identities `(S1)`, `(S2)` and Legendre–Lambert Mod-3 Identity for `LN_p006_mt6_01`

Establishes the three auxiliary `ℤ⟦X⟧` identities needed to close Ramanujan's Lost Notebook
p. 6 / p. 16 sixth-order mock theta identity `LN_p006_mt6_01`:

1. **`eulerProd_mul_slaterS1`**:
   `(q; q)_∞ * ∑_{n ≥ 0} (-q; q²)_n q^{n²} / (q; q)_{2n} = φ(-q⁶)`
   via `bailey_lemma_one_param` (from `unitBaileyPair` at `q²` with `ρ = c = q`) and
   `bailey_pair_limit_one_param` (`ρ = c = -q`).
2. **`eulerProd_mul_slaterS2`**:
   `(q; q)_∞ * ∑_{m ≥ 0} (-q²; q²)_m q^{m(m+1)} / (q; q)_{2m+1} = ψ(-q³)`
   via `bailey_lemma_one_param` (from scaled unit pair at `(q², q²)` with `ρ = q, c = q³`) and
   `bailey_pair_limit_one_param` (`ρ = c = -q²`).
3. **`one_add_six_legendreLambert3_eq`**:
   `1 + 6 ∑_{n ≥ 1} (n/3) q^n / (1 - q^n) = φ(q) φ(q³) + 4 q ψ(q²) ψ(q⁶)`
   via `ellS_cyclic_sq` at `(ζ₃, ζ₃, ζ₃)` + weight-2 `Γ₀(12)` Sturm bound (bound 4) on `etaQuotientMF`.
-/

@[expose] public section

open Finset Function PowerSeries UpperHalfPlane ModularForm EisensteinSeries
open CongruenceSubgroup
open scoped MatrixGroups ModularForm
open LostNotebook LostNotebook.Core.BilateralTheta LostNotebook.Core.ModularSturm
open LostNotebook.Wave3.SturmModular

namespace LostNotebook.MockTheta.SixthOrder

/-! ### Section 1: Slater Identity `(S1)` -/

section SlaterS1

private lemma qPochhammer_two_mul_eq_odd_mul_even {R : Type*} [CommRing R] (n : ℕ) :
    qPochhammer (X : R⟦X⟧) X (2 * n) =
      qPochhammer (X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, qPochhammer_succ, qPochhammer_succ,
      qPochhammer_succ, qPochhammer_succ, ih]
    have h1 : (X : R⟦X⟧) * (X ^ 2) ^ k = X * X ^ (2 * k) := by rw [← pow_mul]
    have h2 : (X : R⟦X⟧) ^ 2 * (X ^ 2) ^ k = X * X ^ (2 * k + 1) := by
      rw [← pow_mul, ← pow_add, ← pow_succ']; congr 1; ring
    rw [h1, h2]; ring

private lemma qPochhammer_two_mul_succ_eq_odd_mul_even {R : Type*} [CommRing R] (n : ℕ) :
    qPochhammer (X : R⟦X⟧) X (2 * n + 1) =
      qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n := by
  rw [qPochhammer_succ, qPochhammer_succ, qPochhammer_two_mul_eq_odd_mul_even n]
  have h1 : (X : R⟦X⟧) * (X ^ 2) ^ n = X * X ^ (2 * n) := by rw [← pow_mul]
  rw [h1]; ring

private lemma two_mul_triPred_nat (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    have h := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    rwa [mul_comm k (k + 1)] at h

private lemma slaterS1_baileyPair :
    IsBaileyPair (1 : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2)
      (fun r ↦ if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (2 * r - 1)) * (1 + X ^ (2 * r)))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * n)) 1) := by
  have hQ : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hunit2 : IsBaileyPair (1 : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2)
      (fun r ↦ (unitBaileyAlpha ℤ r).expand 2 (by decide)) (unitBaileyBeta ℤ) := by
    intro n
    have h := congrArg (PowerSeries.expand 2 (by decide)) (unitBaileyPair ℤ n)
    rw [show (unitBaileyBeta ℤ n).expand 2 (by decide) = unitBaileyBeta ℤ n by
      cases n <;> simp [unitBaileyBeta], map_sum] at h
    rw [h]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcc : (qPochhammer (X : ℤ⟦X⟧) X (n - r) *
        qPochhammer (1 * (X : ℤ⟦X⟧)) X (n + r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X]
    have hinv_exp : (PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n - r) *
          qPochhammer (1 * (X : ℤ⟦X⟧)) X (n + r)) 1).expand 2 (by decide) =
        PowerSeries.invOfUnit ((qPochhammer (X : ℤ⟦X⟧) X (n - r) *
          qPochhammer (1 * (X : ℤ⟦X⟧)) X (n + r)).expand 2 (by decide)) 1 := by
      have hcc' : ((qPochhammer (X : ℤ⟦X⟧) X (n - r) *
          qPochhammer (1 * (X : ℤ⟦X⟧)) X (n + r)).expand 2 (by decide)).constantCoeff = 1 := by
        simpa [PowerSeries.constantCoeff_expand] using hcc
      apply (isUnit_of_constantCoeff_eq_one hcc').mul_left_cancel
      rw [← map_mul, mul_invOfUnit_of_eq_one hcc, map_one, mul_invOfUnit_of_eq_one hcc']
    rw [map_mul, hinv_exp, map_mul]
    simp [qPochhammer, map_prod, PowerSeries.expand_X]
  have h1 := bailey_lemma_one_param (a := (1 : ℤ⟦X⟧)) (ρ := (X : ℤ⟦X⟧))
    (c := (X : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧) ^ 2) PowerSeries.constantCoeff_X hQ (by ring) hunit2
  refine (h1.congr_alpha fun r ↦ ?_).congr_beta fun n ↦ ?_
  · have hinv := mul_invOfUnit_of_eq_one
      (constantCoeff_qPochhammer_eq_one (a := (X : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧) ^ 2) PowerSeries.constantCoeff_X r)
    cases r with
    | zero => simp [unitBaileyAlpha, invOfUnit_one_eq_one]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, unitBaileyAlpha, map_mul, map_pow, map_neg,
        map_one, map_add, PowerSeries.expand_X]
      have hneg_sq : (-1 : ℤ⟦X⟧) ^ (k + 1) * (-1 : ℤ⟦X⟧) ^ (k + 1) = 1 := by
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      have hpow_neg : (-X : ℤ⟦X⟧) ^ (k + 1) = (-1 : ℤ⟦X⟧) ^ (k + 1) * X ^ (k + 1) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hexp : (k + 1) + 2 * ((k + 1) * ((k + 1) - 1) / 2) + 2 * ((k + 1) * k / 2) =
          (k + 1) * (2 * (k + 1) - 1) := by
        have h2 := two_mul_triPred_nat (k + 1)
        simp only [Nat.add_sub_cancel] at h2 ⊢
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
        nlinarith
      calc qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (k + 1) * (-X : ℤ⟦X⟧) ^ (k + 1) *
            ((X : ℤ⟦X⟧) ^ 2) ^ ((k + 1) * ((k + 1) - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (k + 1)) 1 *
            ((-1 : ℤ⟦X⟧) ^ (k + 1) * ((X : ℤ⟦X⟧) ^ 2) ^ ((k + 1) * k / 2) * (1 + ((X : ℤ⟦X⟧) ^ 2) ^ (k + 1)))
          = (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (k + 1) *
              PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (k + 1)) 1) *
            ((-1 : ℤ⟦X⟧) ^ (k + 1) * (-1 : ℤ⟦X⟧) ^ (k + 1)) *
            ((X : ℤ⟦X⟧) ^ (k + 1) * X ^ (2 * ((k + 1) * ((k + 1) - 1) / 2)) *
              X ^ (2 * ((k + 1) * k / 2))) * (1 + X ^ (2 * (k + 1))) := by
            rw [hpow_neg]; simp only [← pow_mul]; ring
        _ = _ := by rw [hinv, hneg_sq, one_mul, one_mul, ← pow_add, ← pow_add, hexp]
  · rw [Finset.sum_eq_single 0]
    · simp only [qPochhammer_zero, pow_zero, zero_mul, Nat.zero_div, mul_one, one_mul,
        Nat.sub_zero, unitBaileyBeta]
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X n)
        (constantCoeff_qPochhammer_eq_one hQ n), ← qPochhammer_two_mul_eq_odd_mul_even]
    · intro k _ hk0; cases k with | zero => exact absurd rfl hk0 | succ m => simp [unitBaileyBeta]
    · simp

/-- **Slater Identity `(S1)`**:
`(q; q)_∞ * ∑_{n ≥ 0} (-q; q²)_n q^{n²} / (q; q)_{2n} = φ(-q⁶)` in `ℤ⟦X⟧`. -/
theorem eulerProd_mul_slaterS1 :
    eulerProd ℤ * psSum (fun n ↦ qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n * (X : ℤ⟦X⟧) ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * n)) 1) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 6 (by decide) := by
  have hQ : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hlim := bailey_pair_limit_one_param (a := (1 : ℤ⟦X⟧)) (ρ := (-X : ℤ⟦X⟧))
    (c := (-X : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧) ^ 2) (by simp) hQ (by ring) slaterS1_baileyPair
  rw [one_mul] at hlim
  have hpow : ∀ k : ℕ, (-(-X : ℤ⟦X⟧)) ^ k * ((X : ℤ⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) =
      (X : ℤ⟦X⟧) ^ (k * k) := fun k ↦ by
    rw [neg_neg, ← pow_mul, two_mul_triPred_nat, ← pow_add]
    congr 1; cases k with | zero => simp | succ m => rw [Nat.add_sub_cancel]; ring
  have hL : psSum (fun k ↦ qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) k * (-(-X : ℤ⟦X⟧)) ^ k *
        ((X : ℤ⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * k)) 1) =
      psSum (fun n ↦ qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n * (X : ℤ⟦X⟧) ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * n)) 1) :=
    psSum_congr fun k ↦ by rw [mul_assoc (qPochhammer _ _ k), hpow]
  have hR_sum : psSum (fun r ↦ qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) r * (-(-X : ℤ⟦X⟧)) ^ r *
        ((X : ℤ⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) r) 1 *
        (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (2 * r - 1)) * (1 + X ^ (2 * r)))) =
      (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 2 (by decide) := by
    have hjtp := jacobi_triple_product_pos_pow ℤ (k := 3) (r := 1) (by decide) (by decide)
    have hf12 : fTheta (X : ℤ⟦X⟧) (X ^ 2) = Core.BilateralTheta.fTheta (X : ℤ⟦X⟧) (X ^ 2) := rfl
    rw [show (3 - 1 : ℕ) = 2 by rfl, pow_one] at hjtp
    rw [hf12, hjtp, jtpPosPowSeries, psBilateralSum]
    have hjtp_pos : ∀ n : ℕ, jtpPowExp 3 1 (n : ℤ) = n * (3 * n + 1) / 2 := fun n ↦ by
      have hc := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) (n : ℤ)
      have htri := two_mul_triInt (n : ℤ)
      have h2 : 2 ∣ n * (3 * n + 1) := by
        rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (3 * (t + t) + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
      have hd := Nat.mul_div_cancel' h2
      simp only [Nat.cast_ofNat, Nat.cast_one] at hc
      zify at hd ⊢; nlinarith
    have hjtp_neg : ∀ m : ℕ, jtpPowExp 3 1 (-((m : ℤ) + 1)) = (m + 1) * (3 * m + 2) / 2 := fun m ↦ by
      have hc := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) (-((m : ℤ) + 1))
      have htri := two_mul_triInt (-((m : ℤ) + 1))
      have h2 : 2 ∣ (m + 1) * (3 * m + 2) := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(t + t + 1) * (3 * t + 1), by ring⟩
        · exact ⟨(t + 1) * (6 * t + 5), by ring⟩
      have hd := Nat.mul_div_cancel' h2
      simp only [Nat.cast_ofNat, Nat.cast_one] at hc
      zify at hd ⊢; nlinarith
    simp_rw [hjtp_pos, hjtp_neg]
    have h2_add : ∀ n : ℕ, 2 ∣ n * (3 * n + 1) := fun n ↦ by
      rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (3 * (t + t) + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
    have h2_sub : ∀ m : ℕ, 2 ∣ (m + 1) * (3 * m + 2) := fun m ↦ by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t + t + 1) * (3 * t + 1), by ring⟩
      · exact ⟨(t + 1) * (6 * t + 5), by ring⟩
    have hexp_pos : (psSum fun n ↦ (X : ℤ⟦X⟧) ^ (n * (3 * n + 1) / 2)).expand 2 (by decide) =
        psSum fun n ↦ (X : ℤ⟦X⟧) ^ (n * (3 * n + 1)) := by
      ext d; by_cases h2 : 2 ∣ d
      · obtain ⟨k, rfl⟩ := h2
        rw [PowerSeries.coeff_expand_mul,
          coeff_psSum_eq_sum (N := 2 * k + 1) (fun n j hj ↦ by
            rw [PowerSeries.coeff_X_pow, ite_eq_right]
            have h := Nat.mul_div_cancel' (h2_add n); intro heq; nlinarith) (by omega),
          coeff_psSum_eq_sum (N := 2 * k + 1) (fun n j hj ↦ by
            rw [PowerSeries.coeff_X_pow, ite_eq_right]; intro heq; nlinarith) (by omega),
          map_sum, map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
        have h := Nat.mul_div_cancel' (h2_add n)
        by_cases he : k = n * (3 * n + 1) / 2
        · rw [ite_eq_left he, ite_eq_left (by omega)]
        · rw [ite_eq_right he, ite_eq_right (by omega)]
      · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, coeff_psSum, map_sum]; symm
        exact Finset.sum_eq_zero fun n _ ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right]
          intro heq; exact h2 ⟨n * (3 * n + 1) / 2, by have := Nat.mul_div_cancel' (h2_add n); omega⟩
    have hexp_neg : (psSum fun m ↦ (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 2) / 2)).expand 2 (by decide) =
        psSum fun m ↦ (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 2)) := by
      ext d; by_cases h2 : 2 ∣ d
      · obtain ⟨k, rfl⟩ := h2
        rw [PowerSeries.coeff_expand_mul,
          coeff_psSum_eq_sum (N := 2 * k + 1) (fun m j hj ↦ by
            rw [PowerSeries.coeff_X_pow, ite_eq_right]
            have h := Nat.mul_div_cancel' (h2_sub m); intro heq; nlinarith) (by omega),
          coeff_psSum_eq_sum (N := 2 * k + 1) (fun m j hj ↦ by
            rw [PowerSeries.coeff_X_pow, ite_eq_right]; intro heq; nlinarith) (by omega),
          map_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
        have h := Nat.mul_div_cancel' (h2_sub m)
        by_cases he : k = (m + 1) * (3 * m + 2) / 2
        · rw [ite_eq_left he, ite_eq_left (by omega)]
        · rw [ite_eq_right he, ite_eq_right (by omega)]
      · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, coeff_psSum, map_sum]; symm
        exact Finset.sum_eq_zero fun m _ ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right]
          intro heq; exact h2 ⟨(m + 1) * (3 * m + 2) / 2,
            by have := Nat.mul_div_cancel' (h2_sub m); omega⟩
    rw [map_add, hexp_pos, hexp_neg]
    ext d
    have hordL : ∀ r k, k < r →
        (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) r * (-(-X : ℤ⟦X⟧)) ^ r *
          ((X : ℤ⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) r) 1 *
          (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (2 * r - 1)) * (1 + X ^ (2 * r)))).coeff k = 0 := by
      intro r k hk
      rw [mul_assoc (qPochhammer _ _ r), hpow, mul_right_comm (qPochhammer _ _ r),
        mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (by simp) r), one_mul]
      cases r with
      | zero => omega
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [← mul_assoc, ← pow_add, PowerSeries.coeff_X_pow_mul', ite_eq_right]
        have : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
        omega
    rw [coeff_psSum_eq_sum hordL (Nat.lt_succ_self d), map_add,
      coeff_psSum_eq_sum (fun n k hk ↦ by rw [PowerSeries.coeff_X_pow, ite_eq_right]; intro heq; nlinarith)
        (Nat.lt_succ_self d),
      coeff_psSum_eq_sum (fun m k hk ↦ by rw [PowerSeries.coeff_X_pow, ite_eq_right]; intro heq; nlinarith)
        (N := d + 1) (by omega),
      map_sum, map_sum, map_sum, Finset.sum_range_succ', Finset.sum_range_succ']
    have hlast_neg : ((X : ℤ⟦X⟧) ^ ((d + 1) * (3 * d + 2))).coeff d = 0 := by
      rw [PowerSeries.coeff_X_pow, ite_eq_right]; nlinarith
    rw [Finset.sum_range_succ, hlast_neg, add_zero]
    simp only [qPochhammer_zero, pow_zero, mul_zero, Nat.zero_div, invOfUnit_one_eq_one, mul_one,
      ↓reduceIte, zero_mul]
    rw [add_right_comm (∑ k ∈ Finset.range d, _), ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc (qPochhammer _ _ (m + 1)), hpow, mul_right_comm (qPochhammer _ _ (m + 1)),
      mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (by simp) (m + 1)), one_mul,
      ite_eq_right (Nat.succ_ne_zero m), ← mul_assoc, ← pow_add, mul_add, mul_one, ← pow_add, map_add,
      show (m + 1) * (m + 1) + (m + 1) * (2 * (m + 1) - 1) = (m + 1) * (3 * m + 2) by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring,
      show (m + 1) * (3 * m + 2) + 2 * (m + 1) = (m + 1) * (3 * (m + 1) + 1) by ring, add_comm]
  rw [hL, hR_sum] at hlim
  -- Multiply `hlim` by `(X; X²)_∞` to get `eulerProd ℤ * S1 = (X²; X⁴)_∞ * f(X², X⁴) = φ(-X⁶)`.
  have hprod_eq : qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) *
      (qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 2) * (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 2 (by decide)) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 6 (by decide) := by
    have hsq : qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 2) =
        qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) := by
      have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧) ^ 2) hQ
      rwa [show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h
    have hf2 : (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 2 (by decide) =
        qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 6) * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 4)) (X ^ 6) *
          qPochhammerInf ((X : ℤ⟦X⟧) ^ 6) (X ^ 6) := by
      unfold fTheta
      rw [show (X : ℤ⟦X⟧) * X ^ 2 = X ^ 3 by ring, map_mul, map_mul,
        expand_qPochhammerInf' 2 (by decide) (by simp),
        expand_qPochhammerInf' 2 (by decide) (by simp),
        expand_qPochhammerInf' 2 (by decide) (by simp)]
      simp [map_neg, map_pow, PowerSeries.expand_X, ← pow_mul]
    have hmulti := qPochhammerInf_multisection (a := -((X : ℤ⟦X⟧) ^ 2)) (q := (X : ℤ⟦X⟧) ^ 2)
      hQ (m := 3) (by decide)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
      pow_one] at hmulti
    rw [show -((X : ℤ⟦X⟧) ^ 2) * X ^ 2 = -(X ^ 4) by ring,
      show -((X : ℤ⟦X⟧) ^ 2) * (X ^ 2) ^ 2 = -(X ^ 6) by ring,
      show ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring] at hmulti
    have heod2 : qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) *
        qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) = 1 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (euler_odd_distinct ℤ)
      rw [map_mul, map_one, expand_qPochhammerInf' 2 (by decide) PowerSeries.constantCoeff_X,
        expand_qPochhammerInf' 2 (by decide) hQ] at h
      rw [mul_comm]
      simpa [map_neg, map_pow, PowerSeries.expand_X, ← pow_mul] using h
    have hphi6 : qPochhammerInf (-((X : ℤ⟦X⟧) ^ 6)) (X ^ 6) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 6 (by decide) =
        qPochhammerInf ((X : ℤ⟦X⟧) ^ 6) (X ^ 6) := by
      have hphi1 : qPochhammerInf (-X : ℤ⟦X⟧) X * negSubst ℤ (ramanujanPhi ℤ) = eulerProd ℤ := by
        rw [negSubst_ramanujanPhi_eq_prod ℤ, mul_comm (eulerProd ℤ), ← mul_assoc,
          mul_comm (qPochhammerInf (-X : ℤ⟦X⟧) X), euler_odd_distinct ℤ, one_mul]
      have h6 := congrArg (PowerSeries.expand 6 (by decide)) hphi1
      rw [map_mul, eulerProd, expand_qPochhammerInf' 6 (by decide) PowerSeries.constantCoeff_X,
        expand_qPochhammerInf' 6 (by decide) PowerSeries.constantCoeff_X] at h6
      simpa [map_neg, PowerSeries.expand_X] using h6
    apply (isUnit_qPochhammerInf (a := -((X : ℤ⟦X⟧) ^ 6)) (q := (X : ℤ⟦X⟧) ^ 6) (by simp)).mul_left_cancel
    rw [hphi6, ← mul_assoc (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2)), hsq, hf2]
    calc qPochhammerInf (-((X : ℤ⟦X⟧) ^ 6)) (X ^ 6) *
          (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
            (qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 6) *
              qPochhammerInf (-((X : ℤ⟦X⟧) ^ 4)) (X ^ 6) *
              qPochhammerInf ((X : ℤ⟦X⟧) ^ 6) (X ^ 6)))
        = (qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 6) *
            qPochhammerInf (-((X : ℤ⟦X⟧) ^ 4)) (X ^ 6) *
            qPochhammerInf (-((X : ℤ⟦X⟧) ^ 6)) (X ^ 6)) *
          qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
          qPochhammerInf ((X : ℤ⟦X⟧) ^ 6) (X ^ 6) := by ring
      _ = (qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) *
            qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4)) *
          qPochhammerInf ((X : ℤ⟦X⟧) ^ 6) (X ^ 6) := by rw [← hmulti]
      _ = qPochhammerInf ((X : ℤ⟦X⟧) ^ 6) (X ^ 6) := by rw [heod2, one_mul]
  rw [eulerProd_split_even_odd ℤ, mul_assoc, show eulerProdPow ℤ 2 = qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) from rfl,
    hlim, hprod_eq]

end SlaterS1

/-! ### Section 2: Slater Identity `(S2)` -/

section SlaterS2

private lemma scaledUnitBaileyPair_q2 :
    IsBaileyPair ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 2)
      (fun r ↦ (-1 : ℤ⟦X⟧) ^ r * ((X : ℤ⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) * (1 - ((X : ℤ⟦X⟧) ^ 2) ^ (2 * r + 1)))
      (fun n ↦ if n = 0 then 1 - (X : ℤ⟦X⟧) ^ 2 else 0) := by
  have hq : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hinv := bailey_inversion_of_constantCoeff_zero hq hq (fun n ↦ if n = 0 then 1 - (X : ℤ⟦X⟧) ^ 2 else 0)
  intro n; rw [hinv n]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1; dsimp only
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.add_zero, Nat.sub_zero, ite_true]
    have h1q : (1 - (X : ℤ⟦X⟧) ^ 2).constantCoeff = 1 := by simp [hq]
    have hqq : (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hq r
    calc (1 - (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ (2 * r)) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ 2) 1 *
          (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) r * (-1 : ℤ⟦X⟧) ^ r * ((X : ℤ⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) r) 1 * (1 - (X : ℤ⟦X⟧) ^ 2))
        = (-1 : ℤ⟦X⟧) ^ r * ((X : ℤ⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
            (1 - (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ (2 * r)) *
            (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ 2) 1 * (1 - (X : ℤ⟦X⟧) ^ 2)) *
            (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) r *
              PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) r) 1) := by ring
      _ = _ := by rw [invOfUnit_mul_of_eq_one h1q, mul_invOfUnit_of_eq_one hqq, mul_one, mul_one, ← pow_succ']
  · intro j _ hj0; rw [ite_eq_right hj0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot

private lemma slaterS2_baileyPair :
    IsBaileyPair ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 2)
      (fun r ↦ (1 - (X : ℤ⟦X⟧)) * (X : ℤ⟦X⟧) ^ (r * (2 * r + 1)) * (1 + X ^ (2 * r + 1)))
      (fun n ↦ (1 - (X : ℤ⟦X⟧)) * (1 - (X : ℤ⟦X⟧) ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * n + 1)) 1) := by
  have hQ : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX3 : ((X : ℤ⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  have h1 := bailey_lemma_one_param (a := (X : ℤ⟦X⟧) ^ 2) (ρ := (X : ℤ⟦X⟧))
    (c := (X : ℤ⟦X⟧) ^ 3) (q := (X : ℤ⟦X⟧) ^ 2) hX3 hQ (by ring) scaledUnitBaileyPair_q2
  refine (h1.congr_alpha fun r ↦ ?_).congr_beta fun n ↦ ?_
  · have hpoch : (1 - (X : ℤ⟦X⟧)) * qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) r =
        qPochhammer (X : ℤ⟦X⟧) (X ^ 2) r * (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) := by
      have hl : (1 - (X : ℤ⟦X⟧)) * qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) r =
          qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (r + 1) := by
        rw [qPochhammer_succ', show (X : ℤ⟦X⟧) * X ^ 2 = X ^ 3 by ring]
      rw [hl, qPochhammer_succ, ← pow_mul, ← pow_succ', add_comm]
    have hdiff : 1 - ((X : ℤ⟦X⟧) ^ 2) ^ (2 * r + 1) =
        (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * (1 + (X : ℤ⟦X⟧) ^ (2 * r + 1)) := by
      rw [← pow_mul, mul_comm 2, pow_mul]; ring
    have hneg_sq : (-1 : ℤ⟦X⟧) ^ r * (-1 : ℤ⟦X⟧) ^ r = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    have hpow_neg : (-((X : ℤ⟦X⟧) ^ 3)) ^ r = (-1 : ℤ⟦X⟧) ^ r * X ^ (3 * r) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    have hexp : 3 * r + 2 * (r * (r - 1) / 2) + 2 * (r * (r - 1) / 2) = r * (2 * r + 1) := by
      have h2 := two_mul_triPred_nat r
      cases r with | zero => simp | succ k => simp only [Nat.add_sub_cancel] at h2 ⊢; nlinarith
    have hinv := mul_invOfUnit_of_eq_one
      (constantCoeff_qPochhammer_eq_one (a := (X : ℤ⟦X⟧) ^ 3) (q := (X : ℤ⟦X⟧) ^ 2) hX3 r)
    calc qPochhammer (X : ℤ⟦X⟧) (X ^ 2) r * (-((X : ℤ⟦X⟧) ^ 3)) ^ r *
          ((X : ℤ⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) r) 1 *
          ((-1 : ℤ⟦X⟧) ^ r * ((X : ℤ⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) * (1 - ((X : ℤ⟦X⟧) ^ 2) ^ (2 * r + 1)))
        = (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) r * (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) r) 1 *
            ((-1 : ℤ⟦X⟧) ^ r * (-1 : ℤ⟦X⟧) ^ r) *
            ((X : ℤ⟦X⟧) ^ (3 * r) * X ^ (2 * (r * (r - 1) / 2)) * X ^ (2 * (r * (r - 1) / 2))) *
            (1 + X ^ (2 * r + 1)) := by
          rw [hdiff, hpow_neg]; simp only [← pow_mul]; ring
      _ = (1 - (X : ℤ⟦X⟧)) * (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) r *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) r) 1) *
            (1 * (X : ℤ⟦X⟧) ^ (r * (2 * r + 1))) * (1 + X ^ (2 * r + 1)) := by
          rw [← hpoch, hneg_sq, ← pow_add, ← pow_add, hexp]; ring
      _ = _ := by rw [hinv, mul_one, one_mul]
  · rw [Finset.sum_eq_single 0]
    · simp only [qPochhammer_zero, pow_zero, zero_mul, Nat.zero_div, mul_one, one_mul,
        Nat.sub_zero, ↓reduceIte]
      have hpoch_odd : (1 - (X : ℤ⟦X⟧)) * qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) n =
          qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (n + 1) := by
        rw [qPochhammer_succ', show (X : ℤ⟦X⟧) * X ^ 2 = X ^ 3 by ring]
      have hcc1 : (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) n).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hX3 n
      have hcc2 : (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) n).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hQ n
      have hcc3 : (qPochhammer (X : ℤ⟦X⟧) X (2 * n + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (2 * n + 1)
      apply (isUnit_of_constantCoeff_eq_one (by simp [hcc1, hcc2, hcc3] :
        (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) n *
          qPochhammer (X : ℤ⟦X⟧) X (2 * n + 1)).constantCoeff = 1)).mul_right_cancel
      have hrel : qPochhammer (X : ℤ⟦X⟧) X (2 * n + 1) =
          (1 - (X : ℤ⟦X⟧)) * qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) n *
            qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) n := by
        rw [qPochhammer_two_mul_succ_eq_odd_mul_even, hpoch_odd]
      calc PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) n) 1 *
            (PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) n) 1 * (1 - (X : ℤ⟦X⟧) ^ 2)) *
            (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) n *
              qPochhammer (X : ℤ⟦X⟧) X (2 * n + 1))
          = (1 - (X : ℤ⟦X⟧) ^ 2) * qPochhammer (X : ℤ⟦X⟧) X (2 * n + 1) *
              (PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) n) 1 *
                qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) n) *
              (PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) n) 1 *
                qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) n) := by ring
        _ = (1 - (X : ℤ⟦X⟧) ^ 2) * qPochhammer (X : ℤ⟦X⟧) X (2 * n + 1) := by
              rw [invOfUnit_mul_of_eq_one hcc1, invOfUnit_mul_of_eq_one hcc2, mul_one, mul_one]
        _ = (1 - (X : ℤ⟦X⟧)) * (1 - (X : ℤ⟦X⟧) ^ 2) *
              (PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * n + 1)) 1 *
                qPochhammer (X : ℤ⟦X⟧) X (2 * n + 1)) *
              (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 2) n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) n) := by
              rw [invOfUnit_mul_of_eq_one hcc3, mul_one, hrel]; ring
        _ = _ := by ring
    · intro k _ hk0; rw [ite_eq_right hk0, mul_zero]
    · simp

/-- **Slater Identity `(S2)`**:
`(q; q)_∞ * ∑_{m ≥ 0} (-q²; q²)_m q^{m(m+1)} / (q; q)_{2m+1} = ψ(-q³)` in `ℤ⟦X⟧`. -/
theorem eulerProd_mul_slaterS2 :
    eulerProd ℤ * psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1) =
      (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide) := by
  have hQ : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hlim := bailey_pair_limit_one_param (a := (X : ℤ⟦X⟧) ^ 2) (ρ := -((X : ℤ⟦X⟧) ^ 2))
    (c := -((X : ℤ⟦X⟧) ^ 2)) (q := (X : ℤ⟦X⟧) ^ 2) (by simp) hQ (by ring) slaterS2_baileyPair
  have hpow : ∀ k : ℕ, (-(-((X : ℤ⟦X⟧) ^ 2))) ^ k * ((X : ℤ⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) =
      (X : ℤ⟦X⟧) ^ (k * (k + 1)) := fun k ↦ by
    rw [neg_neg, ← pow_mul, ← pow_mul, two_mul_triPred_nat, ← pow_add]
    congr 1; cases k with | zero => simp | succ m => rw [Nat.add_sub_cancel]; ring
  have hL_ord : ∀ m d, d < m →
      (qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1).coeff d = 0 := fun m d hd ↦ by
    rw [show qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1 =
        (X : ℤ⟦X⟧) ^ (m * (m + 1)) * (qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1) by ring,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (by nlinarith))]
  have hL : psSum (fun k ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) k * (-(-((X : ℤ⟦X⟧) ^ 2))) ^ k *
        ((X : ℤ⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        ((1 - (X : ℤ⟦X⟧)) * (1 - (X : ℤ⟦X⟧) ^ 2) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * k + 1)) 1)) =
      (1 - (X : ℤ⟦X⟧)) * (1 - (X : ℤ⟦X⟧) ^ 2) *
        psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1) := by
    rw [← psSum_mul_left _ hL_ord]
    exact psSum_congr fun k ↦ by rw [mul_assoc (qPochhammer _ _ k), hpow]; ring
  have hR_ord : ∀ r d, d < r →
      ((X : ℤ⟦X⟧) ^ (r * (3 * r + 2)) + (X : ℤ⟦X⟧) ^ (r * (3 * r + 4) + 1)).coeff d = 0 := fun r d hd ↦ by
    rw [map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), add_zero]
  have hR : psSum (fun r ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) r * (-(-((X : ℤ⟦X⟧) ^ 2))) ^ r *
        ((X : ℤ⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) r) 1 *
        ((1 - (X : ℤ⟦X⟧)) * (X : ℤ⟦X⟧) ^ (r * (2 * r + 1)) * (1 + X ^ (2 * r + 1)))) =
      (1 - (X : ℤ⟦X⟧)) * fTheta (X : ℤ⟦X⟧) (X ^ 5) := by
    have hjtp := jacobi_triple_product_pos_pow ℤ (k := 6) (r := 1) (by decide) (by decide)
    have hf15 : fTheta (X : ℤ⟦X⟧) (X ^ 5) = Core.BilateralTheta.fTheta (X : ℤ⟦X⟧) (X ^ 5) := rfl
    rw [show (6 - 1 : ℕ) = 5 by rfl, pow_one] at hjtp
    have hf15_sum : fTheta (X : ℤ⟦X⟧) (X ^ 5) =
        psSum fun r ↦ (X : ℤ⟦X⟧) ^ (r * (3 * r + 2)) + (X : ℤ⟦X⟧) ^ (r * (3 * r + 4) + 1) := by
      rw [hf15, hjtp, jtpPosPowSeries, psBilateralSum]
      have hpos : ∀ n : ℕ, jtpPowExp 6 1 (n : ℤ) = n * (3 * n + 2) := fun n ↦ by
        have hc := jtpPowExp_cast (k := 6) (r := 1) (by decide) (by decide) (n : ℤ)
        have htri := two_mul_triInt (n : ℤ)
        simp only [Nat.cast_ofNat, Nat.cast_one] at hc
        zify; nlinarith
      have hneg : ∀ m : ℕ, jtpPowExp 6 1 (-((m : ℤ) + 1)) = m * (3 * m + 4) + 1 := fun m ↦ by
        have hc := jtpPowExp_cast (k := 6) (r := 1) (by decide) (by decide) (-((m : ℤ) + 1))
        have htri := two_mul_triInt (-((m : ℤ) + 1))
        simp only [Nat.cast_ofNat, Nat.cast_one] at hc
        zify; nlinarith
      simp_rw [hpos, hneg]
      ext d
      rw [map_add,
        coeff_psSum_eq_sum (fun n k hk ↦ by rw [PowerSeries.coeff_X_pow, ite_eq_right]; intro heq; nlinarith)
          (Nat.lt_succ_self d),
        coeff_psSum_eq_sum (fun m k hk ↦ by rw [PowerSeries.coeff_X_pow, ite_eq_right]; intro heq; nlinarith)
          (Nat.lt_succ_self d),
        coeff_psSum_eq_sum hR_ord (Nat.lt_succ_self d), map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ (map_add _ _ _).symm
    rw [hf15_sum, ← psSum_mul_left (1 - (X : ℤ⟦X⟧)) hR_ord]
    refine psSum_congr fun r ↦ ?_
    have hinv := mul_invOfUnit_of_eq_one
      (constantCoeff_qPochhammer_eq_one (a := -((X : ℤ⟦X⟧) ^ 2)) (q := (X : ℤ⟦X⟧) ^ 2) (by simp) r)
    rw [mul_assoc (qPochhammer _ _ r), hpow, mul_right_comm (qPochhammer _ _ r), hinv, one_mul]
    calc (X : ℤ⟦X⟧) ^ (r * (r + 1)) * ((1 - X) * X ^ (r * (2 * r + 1)) * (1 + X ^ (2 * r + 1)))
        = (1 - (X : ℤ⟦X⟧)) * (X ^ (r * (r + 1)) * X ^ (r * (2 * r + 1)) +
            X ^ (r * (r + 1)) * X ^ (r * (2 * r + 1)) * X ^ (2 * r + 1)) := by ring
      _ = (1 - (X : ℤ⟦X⟧)) * (X ^ (r * (3 * r + 2)) + X ^ (r * (3 * r + 4) + 1)) := by
          rw [← pow_add, ← pow_add]
          congr 2 <;> congr 1 <;> ring
  rw [hL, hR] at hlim
  have h1q : IsUnit (1 - (X : ℤ⟦X⟧)) := isUnit_of_constantCoeff_eq_one (by simp)
  have hq4 : (1 - (X : ℤ⟦X⟧) ^ 2) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 2 * X ^ 2) (X ^ 2) =
      eulerProdPow ℤ 2 := by
    ext d
    have h1 : ∀ j ≤ d, (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2 * X ^ 2) (X ^ 2)).coeff j =
        (qPochhammer ((X : ℤ⟦X⟧) ^ 2 * X ^ 2) (X ^ 2) (d + 1)).coeff j :=
      fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hQ (by omega)).symm
    rw [coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) h1, ← qPochhammer_succ',
      coeff_qPochhammer_eq_coeff_qPochhammerInf hQ (by omega)]
    rfl
  have hlim' : eulerProdPow ℤ 2 *
      psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1) =
      qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) * fTheta (X : ℤ⟦X⟧) (X ^ 5) := by
    apply h1q.mul_left_cancel
    calc (1 - (X : ℤ⟦X⟧)) * (eulerProdPow ℤ 2 *
            psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
              PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1))
        = qPochhammerInf ((X : ℤ⟦X⟧) ^ 2 * X ^ 2) (X ^ 2) *
            ((1 - (X : ℤ⟦X⟧)) * (1 - (X : ℤ⟦X⟧) ^ 2) *
              psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
                PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1)) := by
          rw [← hq4]; ring
      _ = qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) * ((1 - (X : ℤ⟦X⟧)) * fTheta (X : ℤ⟦X⟧) (X ^ 5)) := hlim
      _ = _ := by ring
  have hneg_split : qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 2) * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) =
      qPochhammerInf (-X : ℤ⟦X⟧) X := by
    have h := (qPochhammerInf_split_even_odd (a := (-X : ℤ⟦X⟧)) PowerSeries.constantCoeff_X).symm
    rwa [show (-X : ℤ⟦X⟧) * X = -((X : ℤ⟦X⟧) ^ 2) by ring] at h
  rw [eulerProd_split_even_odd ℤ, mul_assoc, hlim', fTheta_X_X5_eq_chi_mul_negSubst_psi3]
  calc qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) *
        (qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) *
          (ramanujanChi ℤ * (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide)))
      = (qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 2) * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2)) *
          qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide) := by
        unfold ramanujanChi; ring
    _ = (qPochhammerInf (-X : ℤ⟦X⟧) X * qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2)) *
          (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide) := by rw [hneg_split]
    _ = (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide) := by
          rw [mul_comm (qPochhammerInf (-X : ℤ⟦X⟧) X), euler_odd_distinct ℤ, one_mul]

end SlaterS2

/-! ### Section 3: Mod-3 Legendre–Lambert Identity `1 + 6 L₃(q) = φ(q)φ(q³) + 4 q ψ(q²)ψ(q⁶)` -/

section LegendreLambert3

private lemma sum_divisors_dvd_mul3 (N : ℕ) (hN : 0 < N) :
    ∑ k ∈ N.divisors, (if 3 ∣ k then (k : ℂ) else 0) =
      if 3 ∣ N then (3 : ℂ) * ((ArithmeticFunction.sigma 1 (N / 3) : ℕ) : ℂ) else 0 := by
  by_cases hd : 3 ∣ N
  · rw [ite_eq_left hd, ← Finset.sum_filter, ArithmeticFunction.sigma_apply]
    simp only [pow_one, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_bij (fun k _ ↦ k / 3)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Nat.mem_divisors] at hk
        refine Nat.mem_divisors.mpr ⟨?_, (Nat.div_pos (Nat.le_of_dvd hN hd) (by decide)).ne'⟩
        obtain ⟨m, hm⟩ := hk.1.1; obtain ⟨t, ht⟩ := hk.2
        refine ⟨m, ?_⟩; rw [ht, mul_assoc] at hm
        rw [ht, Nat.mul_div_cancel_left _ (by decide), hm, Nat.mul_div_cancel_left _ (by decide)])
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        simp only [Finset.mem_filter] at hk₁ hk₂
        rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, h])
      (fun q hq ↦ by
        obtain ⟨hqd, _⟩ := Nat.mem_divisors.mp hq
        exact ⟨3 * q, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨by have := Nat.mul_dvd_mul_left 3 hqd; rwa [Nat.mul_div_cancel' hd] at this, hN.ne'⟩,
          dvd_mul_right 3 q⟩, Nat.mul_div_cancel_left q (by decide)⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_filter] at hk
        exact_mod_cast (Nat.mul_div_cancel' hk.2).symm)
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun hpk ↦
      hd (Nat.dvd_trans hpk (Nat.dvd_of_mem_divisors hk))

private lemma coeff_ellE_expand3 {N : ℕ} (hN : 0 < N) :
    (ellE.expand 3 (by decide)).coeff N =
      if 3 ∣ N then ((ArithmeticFunction.sigma 1 (N / 3) : ℕ) : ℂ) else 0 := by
  by_cases hd : 3 ∣ N
  · obtain ⟨q, hq⟩ := hd
    have hq0 : q ≠ 0 := fun h ↦ by subst h; simp at hq; omega
    rw [ite_eq_left ⟨q, hq⟩, hq, PowerSeries.coeff_expand_mul,
      Nat.mul_div_cancel_left q (by decide), coeff_ellE_eq_sigma, ite_eq_right hq0]
  · rw [ite_eq_right hd, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hd]

/-- **Mod-3 Square Identity** via `ellS_cyclic_sq` at `(ζ₃, ζ₃, ζ₃)`:
`2 * (1 + 6 * legendreLambert3 ℤ)² = 3 * (eisensteinP ℤ).expand 3 - eisensteinP ℤ`. -/
private theorem two_mul_legendreLambert3_sq :
    2 * (1 + 6 * legendreLambert3 ℤ) ^ 2 =
      3 * (eisensteinP ℤ).expand 3 (by decide) - eisensteinP ℤ := by
  apply powerSeries_eq_of_map_intCast_complex
  set T : ℂ⟦X⟧ := 1 + 6 * legendreLambert3 ℂ
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hz3 : z ^ 3 = 1 := zeta3_pow_three
  have hz_ne1 : z ≠ 1 := by
    intro h; have him := congrArg Complex.im h
    rw [show z = Complex.exp (↑(2 * Real.pi / 3) * Complex.I) by
      simp only [z]; congr 1; push_cast; ring, Complex.exp_mul_I] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, mul_one, zero_add, add_zero] at him
    have hlt : 2 * Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt).ne' him
  have hcyclo3 : 1 + z + z ^ 2 = 0 :=
    (mul_eq_zero.mp (show (z - 1) * (1 + z + z ^ 2) = 0 by linear_combination hz3)).resolve_left
      (sub_ne_zero.mpr hz_ne1)
  have hz0 : z ≠ 0 := zeta3_ne_zero
  have hinv : z⁻¹ = z ^ 2 := by field_simp [hz0]; exact hz3.symm
  have hz_pow_mod (k : ℕ) : z ^ k = z ^ (k % 3) := by
    conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, hz3, one_pow, one_mul]
  set g : ℂ := z - z ^ 2
  have hg_sq : g ^ 2 = -3 := by dsimp only [g]; linear_combination (z - 2) * hz3 + hcyclo3
  have hS : ellS z = PowerSeries.C (g / 6) * T := by
    ext d; cases d with
    | zero =>
      have hL0 : (legendreLambert3 ℂ).coeff 0 = 0 := by simp [legendreLambert3]
      simp only [T, map_add, show (6 : ℂ⟦X⟧) = PowerSeries.C 6 from rfl, PowerSeries.coeff_C_mul,
        coeff_ellS_zero, PowerSeries.coeff_one, ↓reduceIte, hL0, mul_zero, add_zero, mul_one]
      rw [div_eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hz_ne1.symm)) (by norm_num)]
      dsimp only [g]; linear_combination 4 * hcyclo3 - 2 * hz3
    | succ d =>
      set N := d + 1; have hN : 0 < N := Nat.succ_pos d
      simp only [T, map_add, show (6 : ℂ⟦X⟧) = PowerSeries.C 6 from rfl, PowerSeries.coeff_C_mul,
        coeff_ellS_pos _ hN, PowerSeries.coeff_one, ite_eq_right hN.ne', zero_add, hinv,
        legendreLambert3, PowerSeries.coeff_mk]
      rw [show (g / 6) * (6 * ∑ k ∈ N.divisors, (cubicSign k : ℂ)) =
          ∑ k ∈ N.divisors, g * (cubicSign k : ℂ) by rw [← Finset.mul_sum]; ring]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, hz_pow_mod k, hz_pow_mod (2 * k), Nat.mul_mod 2 k 3]
      unfold cubicSign; dsimp only [g]
      have : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases (k % 3) <;> norm_num
  have hcyc := ellS_cyclic_sq (u := z) (v := z) (w := z) (by linear_combination hz3) hz_ne1 hz_ne1 hz_ne1
  have hLHS : (ellS z + ellS z + ellS z) ^ 2 = PowerSeries.C (-(3 / 4 : ℂ)) * T ^ 2 := by
    rw [hS, show PowerSeries.C (g / 6) * T + PowerSeries.C (g / 6) * T + PowerSeries.C (g / 6) * T =
        PowerSeries.C (g / 2) * T by
        have h3 : (g / 6) + (g / 6) + (g / 6) = g / 2 := by ring
        rw [← add_mul, ← add_mul, ← map_add, ← map_add, h3],
      mul_pow, sq, ← map_mul, ← sq]
    congr 2; linear_combination (1 / 4 : ℂ) * hg_sq
  have hRHS : PowerSeries.C (1 / 4 : ℂ) + ellD z + ellD z + ellD z - (6 : ℂ) • ellE =
      PowerSeries.C (-(3 / 8 : ℂ)) * (3 * (eisensteinP ℂ).expand 3 (by decide) - eisensteinP ℂ) := by
    ext d; cases d with
    | zero =>
      have hP0 : (eisensteinP ℂ).coeff 0 = 1 := by
        rw [eisensteinP_eq_one_sub_24_ellE, map_sub, map_smul, coeff_ellE_eq_sigma]; simp
      have hP30 : ((eisensteinP ℂ).expand 3 (by decide)).coeff 0 = 1 := by
        simpa using (PowerSeries.coeff_expand_mul 3 (by decide) (eisensteinP ℂ) 0).trans hP0
      have hD0 : z / (1 - z) ^ 2 = -(1 / 3 : ℂ) := by
        field_simp [sub_ne_zero.mpr hz_ne1.symm]; linear_combination hcyclo3
      simp only [map_add, map_sub, map_smul, show (3 : ℂ⟦X⟧) = PowerSeries.C 3 from rfl,
        PowerSeries.coeff_C, ↓reduceIte, PowerSeries.coeff_C_mul, coeff_ellD_zero,
        coeff_ellE_eq_sigma, smul_eq_mul, hP0, hP30]
      linear_combination 3 * hD0
    | succ d =>
      set N := d + 1; have hN : 0 < N := Nat.succ_pos d
      simp only [map_add, map_sub, map_smul, show (3 : ℂ⟦X⟧) = PowerSeries.C 3 from rfl,
        PowerSeries.coeff_C, ite_eq_right hN.ne', PowerSeries.coeff_C_mul, coeff_ellD_pos _ hN,
        coeff_ellE_eq_sigma, smul_eq_mul, hinv, eisensteinP_eq_one_sub_24_ellE, map_one,
        PowerSeries.coeff_one, coeff_ellE_expand3 hN]
      have hsig : ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 2) ^ k) =
          3 * (if 3 ∣ N then 3 * ((ArithmeticFunction.sigma 1 (N / 3) : ℕ) : ℂ) else 0) -
            ((ArithmeticFunction.sigma 1 N : ℕ) : ℂ) := by
        have hterm : ∀ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 2) ^ k) =
            3 * (if 3 ∣ k then (k : ℂ) else 0) - (k : ℂ) := fun k _ ↦ by
          rw [← pow_mul, hz_pow_mod k, hz_pow_mod (2 * k), Nat.mul_mod 2 k 3]
          simp only [Nat.dvd_iff_mod_eq_zero]
          have : k % 3 < 3 := Nat.mod_lt k (by decide)
          interval_cases (k % 3) <;> norm_num <;> first | (ring; done) | linear_combination (k : ℂ) * hcyclo3
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_divisors_dvd_mul3 N hN]
        simp [ArithmeticFunction.sigma_apply]
      have hcomb : (0 + ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 2) ^ k) +
          ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 2) ^ k) +
          ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 2) ^ k)) =
          3 * ∑ k ∈ N.divisors, (k : ℂ) * (z ^ k + (z ^ 2) ^ k) := by ring
      rw [hcomb, hsig]; by_cases h3 : 3 ∣ N <;> simp [h3] <;> ring
  have hTmap : PowerSeries.map (Int.castRingHom ℂ) (1 + 6 * legendreLambert3 ℤ) = T := by
    simp only [T, map_add, map_mul, map_one, map_ofNat]
    congr 2; ext d; simp [legendreLambert3]
  have hPmap : PowerSeries.map (Int.castRingHom ℂ) (eisensteinP ℤ) = eisensteinP ℂ := by
    ext d; rw [PowerSeries.coeff_map]; cases d with
    | zero => simp [eisensteinP, sigmaGen]
    | succ k => simp [eisensteinP, sigmaGen]
  have hP3map : PowerSeries.map (Int.castRingHom ℂ) ((eisensteinP ℤ).expand 3 (by decide)) =
      (eisensteinP ℂ).expand 3 (by decide) := by
    rw [← hPmap]; ext d; by_cases h3 : 3 ∣ d
    · obtain ⟨q, rfl⟩ := h3; simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
    · simp [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
  simp only [map_sub, map_mul, map_pow, map_ofNat, hTmap, hP3map, hPmap]
  have hU : IsUnit (PowerSeries.C (-(3 / 8 : ℂ))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]; norm_num
  have h2 : PowerSeries.C (-(3 / 4 : ℂ)) = PowerSeries.C (-(3 / 8 : ℂ)) * 2 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
  exact hU.mul_left_cancel (by
    have heq : PowerSeries.C (-(3 / 4 : ℂ)) * T ^ 2 =
        PowerSeries.C (-(3 / 8 : ℂ)) * (3 * (eisensteinP ℂ).expand 3 (by decide) - eisensteinP ℂ) := by
      rw [← hLHS, ← hRHS, hcyc]
    linear_combination heq - T ^ 2 * h2)

private lemma ramanujanPhi_mul_euler14_sq (R : Type*) [CommRing R] :
    ramanujanPhi R * eulerProd R ^ 2 * eulerProdPow R 4 ^ 2 = eulerProdPow R 2 ^ 5 := by
  have hchi : ramanujanChi R * eulerProd R * eulerProdPow R 4 = eulerProdPow R 2 ^ 2 := by
    have h1 : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanChi R =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
      have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp)
      unfold ramanujanChi
      rwa [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h
    have h2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4 = eulerProdPow R 2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (eulerProd_split_even_odd R)
      unfold eulerProd at h
      unfold eulerProdPow at h ⊢
      rw [map_mul,
        expand_qPochhammerInf' 2 (by decide) PowerSeries.constantCoeff_X,
        expand_qPochhammerInf' 2 (by decide) (by simp),
        expand_qPochhammerInf' 2 (by decide) (by simp)] at h
      simpa [map_pow, PowerSeries.expand_X, ← pow_mul] using h.symm
    rw [eulerProd_split_even_odd R]
    calc ramanujanChi R * (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2) * eulerProdPow R 4
        = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanChi R * eulerProdPow R 4) * eulerProdPow R 2 := by ring
      _ = eulerProdPow R 2 ^ 2 := by rw [h1, h2]; ring
  rw [ramanujanPhi_eq_prod R]
  calc eulerProdPow R 2 * ramanujanChi R ^ 2 * eulerProd R ^ 2 * eulerProdPow R 4 ^ 2
      = eulerProdPow R 2 * (ramanujanChi R * eulerProd R * eulerProdPow R 4) ^ 2 := by ring
    _ = eulerProdPow R 2 ^ 5 := by rw [hchi]; ring

private lemma ramanujanPhi_expand3_mul_euler312_sq (R : Type*) [CommRing R] :
    (ramanujanPhi R).expand 3 (by decide) * eulerProdPow R 3 ^ 2 * eulerProdPow R 12 ^ 2 =
      eulerProdPow R 6 ^ 5 := by
  have h := congrArg (PowerSeries.expand 3 (by decide)) (ramanujanPhi_mul_euler14_sq R)
  have he (k : ℕ) (hk : k ≠ 0) : (eulerProdPow R k).expand 3 (by decide) = eulerProdPow R (3 * k) := by
    unfold eulerProdPow
    rw [expand_qPochhammerInf' 3 (by decide) (by simp [zero_pow hk])]
    simp [map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm]
  rw [map_mul, map_mul, map_pow, map_pow, map_pow,
    show eulerProd R = eulerProdPow R 1 from (eulerProdPow_one R).symm,
    he 1 (by decide), he 4 (by decide), he 2 (by decide)] at h
  exact h

private lemma ramanujanPsi_expand2_mul_euler2 (R : Type*) [CommRing R] :
    eulerProdPow R 2 * (ramanujanPsi R).expand 2 (by decide) = eulerProdPow R 4 ^ 2 := by
  have h := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_eulerProd R)
  have he (k : ℕ) (hk : k ≠ 0) : (eulerProdPow R k).expand 2 (by decide) = eulerProdPow R (2 * k) := by
    unfold eulerProdPow
    rw [expand_qPochhammerInf' 2 (by decide) (by simp [zero_pow hk])]
    simp [map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm]
  rw [map_mul, map_pow, show eulerProd R = eulerProdPow R 1 from (eulerProdPow_one R).symm,
    he 1 (by decide), he 2 (by decide)] at h
  exact h

private lemma ramanujanPsi_expand6_mul_euler6 (R : Type*) [CommRing R] :
    eulerProdPow R 6 * (ramanujanPsi R).expand 6 (by decide) = eulerProdPow R 12 ^ 2 := by
  have h := congrArg (PowerSeries.expand 6 (by decide)) (ramanujanPsi_mul_eulerProd R)
  have he (k : ℕ) (hk : k ≠ 0) : (eulerProdPow R k).expand 6 (by decide) = eulerProdPow R (6 * k) := by
    unfold eulerProdPow
    rw [expand_qPochhammerInf' 6 (by decide) (by simp [zero_pow hk])]
    simp [map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm]
  rw [map_mul, map_pow, show eulerProd R = eulerProdPow R 1 from (eulerProdPow_one R).symm,
    he 1 (by decide), he 2 (by decide)] at h
  exact h

private def mA2 (δ : ℕ) : ℤ :=
  match δ with | 1 | 3 | 4 | 12 => -2 | 2 | 6 => 5 | _ => 0

private def mAB (δ : ℕ) : ℤ :=
  match δ with | 1 | 3 => -1 | 2 | 6 => 2 | _ => 0

private def mB2 (δ : ℕ) : ℤ :=
  match δ with | 2 | 6 => -1 | 4 | 12 => 2 | _ => 0

private noncomputable def mfA2 : ModularForm (CongruenceSubgroup.Gamma0 12) 2 :=
  etaQuotientMF (N := 12) mA2 (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide)

private noncomputable def mfAB : ModularForm (CongruenceSubgroup.Gamma0 12) 2 :=
  etaQuotientMF (N := 12) mAB (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide)

private noncomputable def mfB2 : ModularForm (CongruenceSubgroup.Gamma0 12) 2 :=
  etaQuotientMF (N := 12) mB2 (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide)

private lemma prod_divisors_12 (f : ℕ → ℂ⟦X⟧) :
    ∏ δ ∈ (12 : ℕ).divisors, f δ = f 1 * (f 2 * (f 3 * (f 4 * (f 6 * f 12)))) := by
  rw [show (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} by decide]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]

private lemma eulerUnit_inv_mul_pow (d : ℕ) (hd : d ≠ 0) (n : ℕ) :
    ((eulerProdUnit ℂ hd ^ (-(n : ℤ)) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ d ^ n = 1 := by
  rw [← coe_eulerProdUnit ℂ hd, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one]

private lemma eulerUnit_zpow_nat (d : ℕ) (hd : d ≠ 0) (n : ℕ) :
    ((eulerProdUnit ℂ hd ^ (n : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = eulerProdPow ℂ d ^ n := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]

private lemma phi1_eq_eulerUnits :
    ((eulerProdUnit ℂ (by decide : 1 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
      ((eulerProdUnit ℂ (by decide : 4 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
      eulerProdPow ℂ 2 ^ 5 = ramanujanPhi ℂ := by
  have h1 : ((eulerProdUnit ℂ (by decide : 1 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProd ℂ ^ 2 = 1 := by
    simpa [eulerProdPow_one] using eulerUnit_inv_mul_pow 1 (by decide) 2
  have h4 : ((eulerProdUnit ℂ (by decide : 4 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 4 ^ 2 = 1 :=
    eulerUnit_inv_mul_pow 4 (by decide) 2
  have hphi := ramanujanPhi_mul_euler14_sq ℂ
  apply (((isUnit_eulerProd ℂ).pow 2).mul ((isUnit_eulerProdPow ℂ (k := 4) (by decide)).pow 2)).mul_right_cancel
  calc _ = (((eulerProdUnit ℂ (by decide : 1 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProd ℂ ^ 2) *
          (((eulerProdUnit ℂ (by decide : 4 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 4 ^ 2) *
          eulerProdPow ℂ 2 ^ 5 := by ring
    _ = eulerProdPow ℂ 2 ^ 5 := by rw [h1, h4, one_mul, one_mul]
    _ = ramanujanPhi ℂ * (eulerProd ℂ ^ 2 * eulerProdPow ℂ 4 ^ 2) := by rw [← hphi]; ring

private lemma phi3_eq_eulerUnits :
    ((eulerProdUnit ℂ (by decide : 3 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
      ((eulerProdUnit ℂ (by decide : 12 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
      eulerProdPow ℂ 6 ^ 5 = (ramanujanPhi ℂ).expand 3 (by decide) := by
  have h3 : ((eulerProdUnit ℂ (by decide : 3 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 3 ^ 2 = 1 :=
    eulerUnit_inv_mul_pow 3 (by decide) 2
  have h12 : ((eulerProdUnit ℂ (by decide : 12 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 12 ^ 2 = 1 :=
    eulerUnit_inv_mul_pow 12 (by decide) 2
  have hphi := ramanujanPhi_expand3_mul_euler312_sq ℂ
  apply (((isUnit_eulerProdPow ℂ (k := 3) (by decide)).pow 2).mul
    ((isUnit_eulerProdPow ℂ (k := 12) (by decide)).pow 2)).mul_right_cancel
  calc _ = (((eulerProdUnit ℂ (by decide : 3 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 3 ^ 2) *
          (((eulerProdUnit ℂ (by decide : 12 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 12 ^ 2) *
          eulerProdPow ℂ 6 ^ 5 := by ring
    _ = eulerProdPow ℂ 6 ^ 5 := by rw [h3, h12, one_mul, one_mul]
    _ = (ramanujanPhi ℂ).expand 3 (by decide) * (eulerProdPow ℂ 3 ^ 2 * eulerProdPow ℂ 12 ^ 2) := by
          rw [← hphi]; ring

private lemma psi2_eq_eulerUnits :
    ((eulerProdUnit ℂ (by decide : 2 ≠ 0) ^ (-1 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
      eulerProdPow ℂ 4 ^ 2 = (ramanujanPsi ℂ).expand 2 (by decide) := by
  have h2 : ((eulerProdUnit ℂ (by decide : 2 ≠ 0) ^ (-1 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 2 = 1 := by
    rw [← pow_one (eulerProdPow ℂ 2)]; exact eulerUnit_inv_mul_pow 2 (by decide) 1
  have hpsi := ramanujanPsi_expand2_mul_euler2 ℂ
  apply (isUnit_eulerProdPow ℂ (k := 2) (by decide)).mul_right_cancel
  calc _ = (((eulerProdUnit ℂ (by decide : 2 ≠ 0) ^ (-1 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 2) *
          eulerProdPow ℂ 4 ^ 2 := by ring
    _ = eulerProdPow ℂ 4 ^ 2 := by rw [h2, one_mul]
    _ = (ramanujanPsi ℂ).expand 2 (by decide) * eulerProdPow ℂ 2 := by rw [← hpsi]; ring

private lemma psi6_eq_eulerUnits :
    ((eulerProdUnit ℂ (by decide : 6 ≠ 0) ^ (-1 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
      eulerProdPow ℂ 12 ^ 2 = (ramanujanPsi ℂ).expand 6 (by decide) := by
  have h6 : ((eulerProdUnit ℂ (by decide : 6 ≠ 0) ^ (-1 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 6 = 1 := by
    rw [← pow_one (eulerProdPow ℂ 6)]; exact eulerUnit_inv_mul_pow 6 (by decide) 1
  have hpsi := ramanujanPsi_expand6_mul_euler6 ℂ
  apply (isUnit_eulerProdPow ℂ (k := 6) (by decide)).mul_right_cancel
  calc _ = (((eulerProdUnit ℂ (by decide : 6 ≠ 0) ^ (-1 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 6) *
          eulerProdPow ℂ 12 ^ 2 := by ring
    _ = eulerProdPow ℂ 12 ^ 2 := by rw [h6, one_mul]
    _ = (ramanujanPsi ℂ).expand 6 (by decide) * eulerProdPow ℂ 6 := by rw [← hpsi]; ring

private lemma unit_zpow_neg_four_eq_sq (u : (ℂ⟦X⟧)ˣ) :
    ((u ^ (-4 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = ((u ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) ^ 2 := by
  rw [sq, ← Units.val_mul, ← _root_.zpow_add]; rfl

private lemma qExpansion_mfA2 :
    qExpansion 1 (mfA2 : ℍ → ℂ) =
      (ramanujanPhi ℂ * (ramanujanPhi ℂ).expand 3 (by decide)) ^ 2 := by
  have hq : qExpansion 1 (mfA2 : ℍ → ℂ) =
      (X : ℂ⟦X⟧) ^ 0 * etaFormalProd ℂ 12 (fun δ ↦ 2 * mA2 δ) :=
    qExpansion_etaQuotient_eq_eulerProd (N := 12) (r := fun δ ↦ 2 * mA2 δ) (v := 0) (by decide)
  rw [hq, pow_zero, one_mul, etaFormalProd, prod_divisors_12]
  simp only [dite_eq_right (by decide : 1 ≠ 0), dite_eq_right (by decide : 2 ≠ 0),
    dite_eq_right (by decide : 3 ≠ 0), dite_eq_right (by decide : 4 ≠ 0),
    dite_eq_right (by decide : 6 ≠ 0), dite_eq_right (by decide : 12 ≠ 0), mA2]
  simp only [show (2 : ℤ) * (-2) = -4 by rfl, show (2 : ℤ) * 5 = 10 by rfl]
  rw [unit_zpow_neg_four_eq_sq, unit_zpow_neg_four_eq_sq, unit_zpow_neg_four_eq_sq,
    unit_zpow_neg_four_eq_sq,
    show ((eulerProdUnit ℂ (by decide : 2 ≠ 0) ^ (10 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = eulerProdPow ℂ 2 ^ 10 from
      eulerUnit_zpow_nat 2 (by decide) 10,
    show ((eulerProdUnit ℂ (by decide : 6 ≠ 0) ^ (10 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = eulerProdPow ℂ 6 ^ 10 from
      eulerUnit_zpow_nat 6 (by decide) 10,
    ← phi3_eq_eulerUnits, ← phi1_eq_eulerUnits]
  ring

private lemma qExpansion_mfAB :
    qExpansion 1 (mfAB : ℍ → ℂ) =
      X * ramanujanPhi ℂ * (ramanujanPhi ℂ).expand 3 (by decide) *
        (ramanujanPsi ℂ).expand 2 (by decide) * (ramanujanPsi ℂ).expand 6 (by decide) := by
  have hq : qExpansion 1 (mfAB : ℍ → ℂ) =
      (X : ℂ⟦X⟧) ^ 1 * etaFormalProd ℂ 12 (fun δ ↦ 2 * mAB δ) :=
    qExpansion_etaQuotient_eq_eulerProd (N := 12) (r := fun δ ↦ 2 * mAB δ) (v := 1) (by decide)
  rw [hq, pow_one, etaFormalProd, prod_divisors_12]
  simp only [dite_eq_right (by decide : 1 ≠ 0), dite_eq_right (by decide : 2 ≠ 0),
    dite_eq_right (by decide : 3 ≠ 0), dite_eq_right (by decide : 4 ≠ 0),
    dite_eq_right (by decide : 6 ≠ 0), dite_eq_right (by decide : 12 ≠ 0), mAB]
  simp only [show (2 : ℤ) * (-1) = -2 by rfl, show (2 : ℤ) * 2 = 4 by rfl,
    show (2 : ℤ) * 0 = 0 by rfl, zpow_zero, Units.val_one, one_mul, mul_one]
  rw [show ((eulerProdUnit ℂ (by decide : 2 ≠ 0) ^ (4 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = eulerProdPow ℂ 2 ^ 4 from
      eulerUnit_zpow_nat 2 (by decide) 4,
    show ((eulerProdUnit ℂ (by decide : 6 ≠ 0) ^ (4 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = eulerProdPow ℂ 6 ^ 4 from
      eulerUnit_zpow_nat 6 (by decide) 4,
    ← phi3_eq_eulerUnits, ← phi1_eq_eulerUnits, ← psi2_eq_eulerUnits, ← psi6_eq_eulerUnits]
  have h2 : ((eulerProdUnit ℂ (by decide : 2 ≠ 0) ^ (-1 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 2 = 1 := by
    rw [← pow_one (eulerProdPow ℂ 2)]; exact eulerUnit_inv_mul_pow 2 (by decide) 1
  have h4 : ((eulerProdUnit ℂ (by decide : 4 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 4 ^ 2 = 1 :=
    eulerUnit_inv_mul_pow 4 (by decide) 2
  have h6 : ((eulerProdUnit ℂ (by decide : 6 ≠ 0) ^ (-1 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 6 = 1 := by
    rw [← pow_one (eulerProdPow ℂ 6)]; exact eulerUnit_inv_mul_pow 6 (by decide) 1
  have h12 : ((eulerProdUnit ℂ (by decide : 12 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 12 ^ 2 = 1 :=
    eulerUnit_inv_mul_pow 12 (by decide) 2
  calc X * (((eulerProdUnit ℂ (by decide : 1 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
          (eulerProdPow ℂ 2 ^ 4 * (((eulerProdUnit ℂ (by decide : 3 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
            eulerProdPow ℂ 6 ^ 4)))
      = X * (((eulerProdUnit ℂ (by decide : 1 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
          ((eulerProdUnit ℂ (by decide : 3 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
          eulerProdPow ℂ 2 ^ 4 * eulerProdPow ℂ 6 ^ 4) *
          ((((eulerProdUnit ℂ (by decide : 2 ≠ 0) ^ (-1 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 2) *
          (((eulerProdUnit ℂ (by decide : 4 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 4 ^ 2) *
          (((eulerProdUnit ℂ (by decide : 6 ≠ 0) ^ (-1 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 6) *
          (((eulerProdUnit ℂ (by decide : 12 ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 12 ^ 2)) := by
        rw [h2, h4, h6, h12]; ring
    _ = _ := by ring

private lemma qExpansion_mfB2 :
    qExpansion 1 (mfB2 : ℍ → ℂ) =
      (X * (ramanujanPsi ℂ).expand 2 (by decide) * (ramanujanPsi ℂ).expand 6 (by decide)) ^ 2 := by
  have hq : qExpansion 1 (mfB2 : ℍ → ℂ) =
      (X : ℂ⟦X⟧) ^ 2 * etaFormalProd ℂ 12 (fun δ ↦ 2 * mB2 δ) :=
    qExpansion_etaQuotient_eq_eulerProd (N := 12) (r := fun δ ↦ 2 * mB2 δ) (v := 2) (by decide)
  rw [hq, etaFormalProd, prod_divisors_12]
  simp only [dite_eq_right (by decide : 1 ≠ 0), dite_eq_right (by decide : 2 ≠ 0),
    dite_eq_right (by decide : 3 ≠ 0), dite_eq_right (by decide : 4 ≠ 0),
    dite_eq_right (by decide : 6 ≠ 0), dite_eq_right (by decide : 12 ≠ 0), mB2]
  set u2 := eulerProdUnit ℂ (by decide : 2 ≠ 0)
  set u4 := eulerProdUnit ℂ (by decide : 4 ≠ 0)
  set u6 := eulerProdUnit ℂ (by decide : 6 ≠ 0)
  set u12 := eulerProdUnit ℂ (by decide : 12 ≠ 0)
  have hmul (d : ℕ) (hd : d ≠ 0) (n : ℕ) :
      ((eulerProdUnit ℂ hd ^ (-(n : ℤ)) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ d ^ n = 1 := by
    rw [← coe_eulerProdUnit ℂ hd, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
      ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have hpos (d : ℕ) (hd : d ≠ 0) (n : ℕ) :
      ((eulerProdUnit ℂ hd ^ (n : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = eulerProdPow ℂ d ^ n := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]
  have hU : IsUnit (eulerProdPow ℂ 2 ^ 2 * eulerProdPow ℂ 6 ^ 2) :=
    ((isUnit_eulerProdPow ℂ (by decide)).pow 2).mul ((isUnit_eulerProdPow ℂ (by decide)).pow 2)
  apply hU.mul_right_cancel
  have h2 : ((u2 ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 2 ^ 2 = 1 := hmul 2 (by decide) 2
  have h6 : ((u6 ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 6 ^ 2 = 1 := hmul 6 (by decide) 2
  have h4 : ((u4 ^ (4 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = eulerProdPow ℂ 4 ^ 4 := hpos 4 (by decide) 4
  have h12 : ((u12 ^ (4 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = eulerProdPow ℂ 12 ^ 4 := hpos 12 (by decide) 4
  simp only [show (2 : ℤ) * (-1) = -2 by rfl, show (2 : ℤ) * 2 = 4 by rfl,
    show (2 : ℤ) * 0 = 0 by rfl, zpow_zero, Units.val_one, one_mul]
  rw [h4, h12]
  calc _ = X ^ 2 * (((u2 ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 2 ^ 2) *
          (((u6 ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * eulerProdPow ℂ 6 ^ 2) *
          ((eulerProdPow ℂ 4 ^ 2) ^ 2 * (eulerProdPow ℂ 12 ^ 2) ^ 2) := by ring
    _ = X ^ 2 * ((eulerProdPow ℂ 2 * (ramanujanPsi ℂ).expand 2 (by decide)) ^ 2 *
          (eulerProdPow ℂ 6 * (ramanujanPsi ℂ).expand 6 (by decide)) ^ 2) := by
          rw [h2, h6, ramanujanPsi_expand2_mul_euler2 ℂ, ramanujanPsi_expand6_mul_euler6 ℂ]; ring
    _ = _ := by ring

private lemma two_mul_theta_mod3_sq :
    2 * (ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 3 (by decide) +
        4 * (X : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 2 (by decide) *
          (ramanujanPsi ℤ).expand 6 (by decide)) ^ 2 =
      3 * (eisensteinP ℤ).expand 3 (by decide) - eisensteinP ℤ := by
  apply powerSeries_eq_of_map_intCast_complex
  let E_w2 : ModularForm (CongruenceSubgroup.Gamma0 12) 2 :=
    restrictGamma0 (by decide : 3 ∣ 12) (eisenstein2SubScale 3)
  let F_diff : ModularForm (CongruenceSubgroup.Gamma0 12) 2 :=
    (2 : ℂ) • mfA2 + (16 : ℂ) • mfAB + (32 : ℂ) • mfB2 + E_w2
  have hqE : qExpansion 1 (E_w2 : ℍ → ℂ) =
      eisensteinP ℂ - 3 * (eisensteinP ℂ).expand 3 (by decide) := by
    have h1 : (E_w2 : ℍ → ℂ) = (eisenstein2SubScale 3 : ℍ → ℂ) := rfl
    rw [h1, qExpansion_eisenstein2SubScale 3]
    simp only [Nat.cast_ofNat, PowerSeries.smul_eq_C_mul, map_ofNat]
  have hqF : qExpansion 1 (F_diff : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        (2 * (ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 3 (by decide) +
            4 * (X : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 2 (by decide) *
              (ramanujanPsi ℤ).expand 6 (by decide)) ^ 2 -
          (3 * (eisensteinP ℤ).expand 3 (by decide) - eisensteinP ℤ)) := by
    have hadd1 := ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma0 12)
      ((2 : ℂ) • mfA2 + (16 : ℂ) • mfAB + (32 : ℂ) • mfB2) E_w2
    have hadd2 := ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma0 12)
      ((2 : ℂ) • mfA2 + (16 : ℂ) • mfAB) ((32 : ℂ) • mfB2)
    have hadd3 := ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma0 12)
      ((2 : ℂ) • mfA2) ((16 : ℂ) • mfAB)
    have hs1 := ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 12) (2 : ℂ) mfA2
    have hs2 := ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 12) (16 : ℂ) mfAB
    have hs3 := ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 12) (32 : ℂ) mfB2
    have hmap_phi : PowerSeries.map (Int.castRingHom ℂ) (ramanujanPhi ℤ) = ramanujanPhi ℂ :=
      map_ramanujanPhi (R := ℤ) (S := ℂ) (Int.castRingHom ℂ)
    have hmap_psi : PowerSeries.map (Int.castRingHom ℂ) (ramanujanPsi ℤ) = ramanujanPsi ℂ :=
      map_ramanujanPsi (R := ℤ) (S := ℂ) (Int.castRingHom ℂ)
    have hmap_P : PowerSeries.map (Int.castRingHom ℂ) (eisensteinP ℤ) = eisensteinP ℂ := by
      ext d; rw [PowerSeries.coeff_map]; cases d with
      | zero => simp [eisensteinP, sigmaGen]
      | succ k => simp [eisensteinP, sigmaGen]
    have hmap_exp : ∀ (k : ℕ) (hk : k ≠ 0) (f : ℤ⟦X⟧),
        PowerSeries.map (Int.castRingHom ℂ) (f.expand k hk) =
          (PowerSeries.map (Int.castRingHom ℂ) f).expand k hk := fun k hk f ↦ by
      ext d; by_cases hd : k ∣ d
      · obtain ⟨q, rfl⟩ := hd; simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
      · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hd]
    rw [show (F_diff : ℍ → ℂ) = (((2 : ℂ) • mfA2 + (16 : ℂ) • mfAB + (32 : ℂ) • mfB2 : ModularForm _ 2) : ℍ → ℂ) +
        (E_w2 : ℍ → ℂ) from rfl, hadd1,
      show (((2 : ℂ) • mfA2 + (16 : ℂ) • mfAB + (32 : ℂ) • mfB2 : ModularForm _ 2) : ℍ → ℂ) =
        (((2 : ℂ) • mfA2 + (16 : ℂ) • mfAB : ModularForm _ 2) : ℍ → ℂ) + (((32 : ℂ) • mfB2 : ModularForm _ 2) : ℍ → ℂ) from rfl,
      hadd2,
      show (((2 : ℂ) • mfA2 + (16 : ℂ) • mfAB : ModularForm _ 2) : ℍ → ℂ) =
        (((2 : ℂ) • mfA2 : ModularForm _ 2) : ℍ → ℂ) + (((16 : ℂ) • mfAB : ModularForm _ 2) : ℍ → ℂ) from rfl,
      hadd3]
    rw [show (((2 : ℂ) • mfA2 : ModularForm _ 2) : ℍ → ℂ) = (2 : ℂ) • (mfA2 : ℍ → ℂ) from rfl,
      show (((16 : ℂ) • mfAB : ModularForm _ 2) : ℍ → ℂ) = (16 : ℂ) • (mfAB : ℍ → ℂ) from rfl,
      show (((32 : ℂ) • mfB2 : ModularForm _ 2) : ℍ → ℂ) = (32 : ℂ) • (mfB2 : ℍ → ℂ) from rfl,
      hs1, hs2, hs3, qExpansion_mfA2, qExpansion_mfAB, qExpansion_mfB2, hqE]
    simp only [PowerSeries.smul_eq_C_mul, map_sub, map_add, map_mul, map_pow, map_ofNat,
      PowerSeries.map_X, hmap_exp, hmap_phi, hmap_psi, hmap_P]
    ring
  have hord_int : ∀ i ≤ 4,
      (2 * (ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 3 (by decide) +
          4 * (X : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 2 (by decide) *
            (ramanujanPsi ℤ).expand 6 (by decide)) ^ 2 -
        (3 * (eisensteinP ℤ).expand 3 (by decide) - eisensteinP ℤ)).coeff i = 0 := by
    let zPhi : ZTrunc := ztOfFn 4 fun n ↦ if n = 0 then 1 else if n = 1 ∨ n = 4 then 2 else 0
    let zPsi : ZTrunc := ztOfFn 4 fun n ↦ if n = 0 ∨ n = 1 ∨ n = 3 then 1 else 0
    let zP : ZTrunc := ztOfFn 4 fun n ↦ if n = 0 then 1 else -24 * ∑ d ∈ n.divisors, (d : ℤ)
    have hmPhi : MatchesUpTo 4 (ramanujanPhi ℤ) zPhi := fun i hi ↦ by
      rw [ztCoeff_ztOfFn 4 _ hi, coeff_ramanujanPhi]
      interval_cases i
      · simp
      · simp [show IsSquare (1 : ℕ) from ⟨1, rfl⟩]
      · simp [show ¬ IsSquare (2 : ℕ) from fun ⟨k, hk⟩ ↦ by rcases k with _ | _ | k <;> nlinarith]
      · simp [show ¬ IsSquare (3 : ℕ) from fun ⟨k, hk⟩ ↦ by rcases k with _ | _ | k <;> nlinarith]
      · simp [show IsSquare (4 : ℕ) from ⟨2, rfl⟩]
    have hmPsi : MatchesUpTo 4 (ramanujanPsi ℤ) zPsi := fun i hi ↦ by
      rw [ztCoeff_ztOfFn 4 _ hi, coeff_ramanujanPsi]
      interval_cases i
      · simp [show ∃ k : ℕ, triNat k = 0 from ⟨0, rfl⟩]
      · simp [show ∃ k : ℕ, triNat k = 1 from ⟨1, rfl⟩]
      · simp [show ¬ ∃ k : ℕ, triNat k = 2 from fun ⟨k, hk⟩ ↦ by
          have := two_mul_triNat k; rcases k with _ | _ | k <;> nlinarith]
      · simp [show ∃ k : ℕ, triNat k = 3 from ⟨2, rfl⟩]
      · simp [show ¬ ∃ k : ℕ, triNat k = 4 from fun ⟨k, hk⟩ ↦ by
          have := two_mul_triNat k; rcases k with _ | _ | _ | k <;> nlinarith]
    have hmP : MatchesUpTo 4 (eisensteinP ℤ) zP := fun i hi ↦ by
      rw [ztCoeff_ztOfFn 4 _ hi]
      cases i with
      | zero => simp [eisensteinP, sigmaGen]
      | succ k => simp [eisensteinP, sigmaGen, ArithmeticFunction.sigma_apply]
    let zG := ztAdd 4 (ztMul 4 zPhi (ztScale 4 3 zPhi))
      (ztSmul 4 4 (ztShift 4 1 (ztMul 4 (ztScale 4 2 zPsi) (ztScale 4 6 zPsi))))
    let zDiff := ztSub 4 (ztSmul 4 2 (ztPow 4 zG 2))
      (ztSub 4 (ztSmul 4 3 (ztScale 4 3 zP)) zP)
    have hmG : MatchesUpTo 4 (ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 3 (by decide) +
        4 * (X : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 2 (by decide) *
          (ramanujanPsi ℤ).expand 6 (by decide)) zG :=
      matchesUpTo_add (matchesUpTo_mul hmPhi (matchesUpTo_expand (k := 3) (by decide) hmPhi))
        (by
          have h1 := matchesUpTo_intCast_mul 4 (matchesUpTo_X_pow_mul (k := 1)
            (matchesUpTo_mul (matchesUpTo_expand (k := 2) (by decide) hmPsi)
              (matchesUpTo_expand (k := 6) (by decide) hmPsi)))
          simpa only [Int.cast_ofNat, pow_one, mul_assoc] using h1)
    have hmDiff : MatchesUpTo 4 (2 * (ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 3 (by decide) +
          4 * (X : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 2 (by decide) *
            (ramanujanPsi ℤ).expand 6 (by decide)) ^ 2 -
        (3 * (eisensteinP ℤ).expand 3 (by decide) - eisensteinP ℤ)) zDiff :=
      matchesUpTo_sub
        (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul 2 (matchesUpTo_pow hmG 2))
        (matchesUpTo_sub
          (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul 3 (matchesUpTo_expand (k := 3) (by decide) hmP))
          hmP)
    exact coeff_eq_zero_of_matchesUpTo hmDiff (by decide)
  have hF0 : F_diff = 0 := eq_zero_of_gamma0_sturm (N := 12) (k := 2) (f := F_diff) fun i hi ↦ by
    have hi4 : i ≤ 4 := by rw [dedekindPsi_twelve] at hi; omega
    rw [hqF, PowerSeries.coeff_map, hord_int i hi4, map_zero]
  have hq0 : qExpansion 1 (F_diff : ℍ → ℂ) = 0 := by
    rw [hF0]; exact UpperHalfPlane.qExpansion_zero 1
  rw [hqF, map_sub] at hq0
  exact sub_eq_zero.mp hq0

/-- **Mod-3 Legendre–Lambert Theta Identity**:
`1 + 6 ∑_{n ≥ 1} (n/3) q^n / (1 - q^n) = φ(q) φ(q³) + 4 q ψ(q²) ψ(q⁶)` in `ℤ⟦X⟧`. -/
theorem one_add_six_legendreLambert3_eq :
    1 + 6 * legendreLambert3 ℤ =
      ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 3 (by decide) +
        4 * (X : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 2 (by decide) *
          (ramanujanPsi ℤ).expand 6 (by decide) := by
  set A : ℤ⟦X⟧ := 1 + 6 * legendreLambert3 ℤ
  set B : ℤ⟦X⟧ := ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 3 (by decide) +
    4 * (X : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 2 (by decide) * (ramanujanPsi ℤ).expand 6 (by decide)
  have hsq : A ^ 2 = B ^ 2 := by
    have h2 : (2 : ℤ⟦X⟧) * A ^ 2 = 2 * B ^ 2 :=
      two_mul_legendreLambert3_sq.trans two_mul_theta_mod3_sq.symm
    ext d
    have hd := congrArg (PowerSeries.coeff d) h2
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul] at hd
    omega
  have hfac : (A - B) * (A + B) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hA0 : A.constantCoeff = 1 := by
      have hL0 : (legendreLambert3 ℤ).constantCoeff = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [legendreLambert3]
      simp [A, hL0]
    have hB0 : B.constantCoeff = 1 := by
      simp [B, constantCoeff_ramanujanPhi]
    have h0 := congrArg PowerSeries.constantCoeff hadd
    rw [map_add, hA0, hB0, map_zero] at h0
    norm_num at h0

end LegendreLambert3

end LostNotebook.MockTheta.SixthOrder
