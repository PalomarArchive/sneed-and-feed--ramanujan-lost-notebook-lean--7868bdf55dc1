/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm
public import LostNotebook.Core.PartitionTau
public import LostNotebook.PartitionTau.EisensteinIdentities
public import LostNotebook.PartitionTau.TauCongruences
public import LostNotebook.PartitionTau.SturmClosure.AlgebraicClosures
public import LostNotebook.PartitionTau.SturmClosure.WeightThreeEisenstein
public import LostNotebook.Wave3.SturmLambertLeg1
import LostNotebook.Wave3.SturmModular.ZTrunc

/-!
# Ramanujan's Level-7 Weight-3 Identities `(8.1)`, `(8.2)` and Mod-49 Congruence `(8.6)`

This module closes the final three entries of `catalog/pages/partition_tau.json`:

* `LN_p145_eq8_1` (MS p. 11, eq. `(8.1)`):
  `x (x;x)_∞^3 (x^7;x^7)_∞^3 + 8 x^2 (x^7;x^7)_∞^7 / (x;x)_∞ = ∑_{n ≥ 1} (n/7) x^n (1+x^n)/(1-x^n)^3`
* `LN_p145_eq8_2` (MS p. 11, eq. `(8.2)`):
  `49 x (x;x)_∞^3 (x^7;x^7)_∞^3 + 8 (x;x)_∞^7 / (x^7;x^7)_∞ = 8 - 7 ∑_{n ≥ 1} (n/7) n^2 x^n / (1-x^n)`
* `LN_p146_eq8_6` (MS p. 12, eq. `(8.6)`):
  `τ(n) - 3 λ(n) + n σ_9(n) + n σ_3(n) ≡ 0 (mod 49)`, where `∑ λ(n) x^n = x (x;x)_∞^3 (x^7;x^7)_∞^3`.
-/

@[expose] public section

open Complex Finset Function ModularForm PowerSeries
open UpperHalfPlane hiding I
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.PartitionTau
open LostNotebook.Wave3.SturmLambert LostNotebook.Wave3.SturmLambertLeg1
open LostNotebook.Wave3.SturmModular
open scoped ArithmeticFunction.sigma CongruenceSubgroup MatrixGroups Manifold Real Topology

namespace LostNotebook.PartitionTau.SturmClosure

/-! ### Section 1: Allied Level-7 Weight-3 Identity (`LN_p145_eq8_2`) -/

section Level7Eq82

/-- Bridge between `Wave3.SturmLambert.leg7Lambert R 2` and `lambertMod7Type2 R`. -/
theorem leg7Lambert_two_eq_lambertMod7Type2 (R : Type*) [CommRing R] :
    leg7Lambert R 2 = lambertMod7Type2 R := by
  ext n
  rw [coeff_leg7Lambert, lambertMod7Type2, PowerSeries.coeff_mk]
  split_ifs
  · rfl
  · refine Finset.sum_congr rfl fun d _ ↦ rfl

/-- **Ramanujan's Allied Level-7 Weight-3 Identity** (cleared-denominator form, MS p. 11,
eq. `(8.2)`):
`49 x (x;x)_∞^3 (x^7;x^7)_∞^4 + 8 (x;x)_∞^7 = (x^7;x^7)_∞ (8 - 7 ∑_{n ≥ 1} (n/7) n^2 x^n / (1 - x^n))`.

Catalog ID: LN_p145_eq8_2 -/
theorem level7_eq8_2_cleared (R : Type*) [CommRing R] :
    49 * X * (eulerProd R) ^ 3 * (eulerProdPow R 7) ^ 4 + 8 * (eulerProd R) ^ 7 =
      eulerProdPow R 7 * (8 - 7 * lambertMod7Type2 R) := by
  rw [← leg7Lambert_two_eq_lambertMod7Type2, add_comm]
  exact LN_p053_qs_leg1_cleared R

/-- **Ramanujan's Allied Level-7 Weight-3 Identity** (quotient form in `R⟦X⟧`, MS p. 11,
eq. `(8.2)`):
`49 x (x;x)_∞^3 (x^7;x^7)_∞^3 + 8 (x;x)_∞^7 / (x^7;x^7)_∞ = 8 - 7 ∑_{n ≥ 1} (n/7) n^2 x^n / (1 - x^n)`.

Catalog ID: LN_p145_eq8_2 -/
theorem level7_eq8_2 (R : Type*) [CommRing R] :
    49 * X * (eulerProd R) ^ 3 * (eulerProdPow R 7) ^ 3 +
        8 * (eulerProd R) ^ 7 * PowerSeries.invOfUnit (eulerProdPow R 7) 1 =
      8 - 7 * lambertMod7Type2 R := by
  have hmul : eulerProdPow R 7 * PowerSeries.invOfUnit (eulerProdPow R 7) 1 = 1 :=
    mul_invOfUnit_of_eq_one (constantCoeff_eulerProdPow' R (by decide))
  calc 49 * X * (eulerProd R) ^ 3 * (eulerProdPow R 7) ^ 3 +
          8 * (eulerProd R) ^ 7 * PowerSeries.invOfUnit (eulerProdPow R 7) 1
      = (49 * X * (eulerProd R) ^ 3 * (eulerProdPow R 7) ^ 4 + 8 * (eulerProd R) ^ 7) *
          PowerSeries.invOfUnit (eulerProdPow R 7) 1 := by
        calc _ = 49 * X * (eulerProd R) ^ 3 * (eulerProdPow R 7) ^ 3 *
                    (eulerProdPow R 7 * PowerSeries.invOfUnit (eulerProdPow R 7) 1) +
                  8 * (eulerProd R) ^ 7 * PowerSeries.invOfUnit (eulerProdPow R 7) 1 := by
                    rw [hmul, mul_one]
          _ = _ := by ring
    _ = (eulerProdPow R 7 * (8 - 7 * lambertMod7Type2 R)) *
          PowerSeries.invOfUnit (eulerProdPow R 7) 1 := by
        rw [level7_eq8_2_cleared]
    _ = (eulerProdPow R 7 * PowerSeries.invOfUnit (eulerProdPow R 7) 1) *
          (8 - 7 * lambertMod7Type2 R) := by ring
    _ = 8 - 7 * lambertMod7Type2 R := by rw [hmul, one_mul]

end Level7Eq82

/-! ### Section 2: Level-7 Weight-3 Identity (`LN_p145_eq8_1`) -/

section Level7Eq81

private def χ7Z (a : ZMod 7) : ℤ := legendre7 a.val
private def χ7 (a : ZMod 7) : ℂ := (χ7Z a : ℂ)

private lemma χ7Z_zero : χ7Z 0 = 0 := by decide
private lemma χ7Z_one : χ7Z 1 = 1 := by decide
private lemma χ7Z_mul : ∀ a b : ZMod 7, χ7Z (a * b) = χ7Z a * χ7Z b := by decide
private lemma χ7Z_neg : ∀ a : ZMod 7, χ7Z (-a) = -χ7Z a := by decide
private lemma χ7Z_abs_le : ∀ a : ZMod 7, |χ7Z a| ≤ 1 := by decide
private lemma χ7Z_sq : ∀ a : ZMod 7, a ≠ 0 → χ7Z a ^ 2 = 1 := by decide

private lemma χ7_zero : χ7 0 = 0 := by simp [χ7, χ7Z_zero]
private lemma χ7_one : χ7 1 = 1 := by simp [χ7, χ7Z_one]
private lemma χ7_mul (a b : ZMod 7) : χ7 (a * b) = χ7 a * χ7 b := by
  simp only [χ7, χ7Z_mul, Int.cast_mul]
private lemma χ7_neg (a : ZMod 7) : χ7 (-a) = -χ7 a := by
  simp only [χ7, χ7Z_neg, Int.cast_neg]
private lemma χ7_norm (a : ZMod 7) : ‖χ7 a‖ ≤ 1 := by
  rw [χ7, Complex.norm_intCast]
  exact_mod_cast χ7Z_abs_le a
private lemma χ7_quad (a : ZMod 7) (ha : IsUnit a) : χ7 a ^ 2 = 1 := by
  have : Nontrivial (ZMod 7) := ⟨⟨0, 1, by decide⟩⟩
  have hne : a ≠ 0 := ha.ne_zero
  simp only [χ7, ← Int.cast_pow, χ7Z_sq a hne, Int.cast_one]
private lemma χ7_natCast (n : ℕ) : χ7 (n : ZMod 7) = (legendre7 n : ℂ) := by
  rw [χ7, χ7Z, ZMod.val_natCast, legendre7_mod]

private def m_B (δ : ℕ) : ℤ := if δ = 1 then 3 else if δ = 7 then 3 else 0
private def m_BC (δ : ℕ) : ℤ := if δ = 1 then 1 else if δ = 7 then 5 else 0
private def m_C (δ : ℕ) : ℤ := if δ = 1 then -1 else if δ = 7 then 7 else 0

private lemma divisors_seven : (7 : ℕ).divisors = {1, 7} := by decide

private lemma etaFormalProd_seven_val (a b : ℤ) :
    etaFormalProd ℂ 7 (fun δ ↦ if δ = 1 then a else if δ = 7 then b else 0) =
      ((eulerProdUnit ℂ (by decide : (1 : ℕ) ≠ 0) ^ a : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
        ((eulerProdUnit ℂ (by decide : (7 : ℕ) ≠ 0) ^ b : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := by
  rw [etaFormalProd, divisors_seven, Finset.prod_pair (by decide : (1 : ℕ) ≠ 7)]
  simp only [dite_eq_right (by decide : (1 : ℕ) ≠ 0), dite_eq_right (by decide : (7 : ℕ) ≠ 0),
    ↓reduceIte, show (7 : ℕ) ≠ 1 by decide]

private lemma eulerProdUnit_one_zpow_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((eulerProdUnit ℂ (by decide : (1 : ℕ) ≠ 0) ^ (OfNat.ofNat n : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) =
      (eulerProd ℂ) ^ n := by
  rw [show (OfNat.ofNat n : ℤ) = (n : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val,
    coe_eulerProdUnit, eulerProdPow_one]

private lemma eulerProdUnit_seven_zpow_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((eulerProdUnit ℂ (by decide : (7 : ℕ) ≠ 0) ^ (OfNat.ofNat n : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) =
      (eulerProdPow ℂ 7) ^ n := by
  rw [show (OfNat.ofNat n : ℤ) = (n : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val,
    coe_eulerProdUnit]

private lemma eulerProdUnit_one_zpow_neg2_mul_sq :
    ((eulerProdUnit ℂ (by decide : (1 : ℕ) ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
      (eulerProd ℂ) ^ 2 = 1 := by
  rw [← eulerProdUnit_one_zpow_ofNat 2, ← Units.val_mul, ← _root_.zpow_add,
    show (-2 : ℤ) + 2 = 0 by decide, zpow_zero, Units.val_one]

private def zL1_4 : ZTrunc := [0, 1, 5, 8, 21]

private lemma matchesUpTo_lambertMod7Type1_4 :
    MatchesUpTo 4 (lambertMod7Type1 ℤ) zL1_4 := by
  intro i hi
  interval_cases i <;>
    simp only [lambertMod7Type1, PowerSeries.coeff_mk, zL1_4, ztCoeff] <;> decide

/-- **Ramanujan's Level-7 Weight-3 Identity** (cleared-denominator form in `ℤ⟦X⟧`, MS p. 11,
eq. `(8.1)`):
`x (x;x)_∞^4 (x^7;x^7)_∞^3 + 8 x^2 (x^7;x^7)_∞^7 = (x;x)_∞ ∑_{n ≥ 1} (n/7) x^n (1+x^n)/(1-x^n)^3`. -/
theorem level7_eq8_1_cleared_int :
    X * (eulerProd ℤ) ^ 4 * (eulerProdPow ℤ 7) ^ 3 + 8 * X ^ 2 * (eulerProdPow ℤ 7) ^ 7 =
      eulerProd ℤ * lambertMod7Type1 ℤ := by
  have hcusp_check : ∀ m : ℕ → ℤ,
      0 ≤ etaCuspVal24N 7 (fun δ ↦ 2 * m δ) 1 →
      0 ≤ etaCuspVal24N 7 (fun δ ↦ 2 * m δ) 7 →
      ∀ c ∈ (7 : ℕ).divisors, 0 ≤ etaCuspVal24N 7 (fun δ ↦ 2 * m δ) c := by
    intro m h1 h7 c hc
    rw [divisors_seven] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact h1
    · exact h7
  let B_sq : ModularForm (CongruenceSubgroup.Gamma0 7) 6 :=
    etaQuotientMF m_B (k := 6) (by decide) ⟨3, rfl⟩ (by decide) (by decide)
      (hcusp_check m_B (by decide) (by decide))
  let BC : ModularForm (CongruenceSubgroup.Gamma0 7) 6 :=
    etaQuotientMF m_BC (k := 6) (by decide) ⟨3, rfl⟩ (by decide) (by decide)
      (hcusp_check m_BC (by decide) (by decide))
  let C_sq : ModularForm (CongruenceSubgroup.Gamma0 7) 6 :=
    etaQuotientMF m_C (k := 6) (by decide) ⟨3, rfl⟩ (by decide) (by decide)
      (hcusp_check m_C (by decide) (by decide))
  let E_sq : ModularForm (CongruenceSubgroup.Gamma0 7) 6 :=
    E3Norm_sq_modularForm χ7_zero χ7_mul χ7_norm χ7_quad
  let F_diff : ModularForm (CongruenceSubgroup.Gamma0 7) 6 :=
    B_sq + (16 : ℂ) • BC + (64 : ℂ) • C_sq - E_sq
  have hqB : qExpansion 1 (B_sq : ℍ → ℂ) =
      (X : ℂ⟦X⟧) ^ 2 * ((eulerProd ℂ) ^ 6 * (eulerProdPow ℂ 7) ^ 6) := by
    change qExpansion 1 (etaQuotient 7 (fun δ ↦ 2 * m_B δ)) = _
    rw [qExpansion_etaQuotient_eq_eulerProd (N := 7) (v := 2) (by decide)]
    have hfun : (fun δ ↦ 2 * m_B δ) = fun δ ↦ if δ = 1 then 6 else if δ = 7 then 6 else 0 := by
      ext δ; simp only [m_B]; split_ifs <;> norm_num
    rw [hfun, etaFormalProd_seven_val 6 6, eulerProdUnit_one_zpow_ofNat 6,
      eulerProdUnit_seven_zpow_ofNat 6]
  have hqBC : qExpansion 1 (BC : ℍ → ℂ) =
      (X : ℂ⟦X⟧) ^ 3 * ((eulerProd ℂ) ^ 2 * (eulerProdPow ℂ 7) ^ 10) := by
    change qExpansion 1 (etaQuotient 7 (fun δ ↦ 2 * m_BC δ)) = _
    rw [qExpansion_etaQuotient_eq_eulerProd (N := 7) (v := 3) (by decide)]
    have hfun : (fun δ ↦ 2 * m_BC δ) = fun δ ↦ if δ = 1 then 2 else if δ = 7 then 10 else 0 := by
      ext δ; simp only [m_BC]; split_ifs <;> norm_num
    rw [hfun, etaFormalProd_seven_val 2 10, eulerProdUnit_one_zpow_ofNat 2,
      eulerProdUnit_seven_zpow_ofNat 10]
  have hqC_mul : qExpansion 1 (C_sq : ℍ → ℂ) * (eulerProd ℂ) ^ 2 =
      (X : ℂ⟦X⟧) ^ 4 * (eulerProdPow ℂ 7) ^ 14 := by
    change qExpansion 1 (etaQuotient 7 (fun δ ↦ 2 * m_C δ)) * (eulerProd ℂ) ^ 2 = _
    rw [qExpansion_etaQuotient_eq_eulerProd (N := 7) (v := 4) (by decide)]
    have hfun : (fun δ ↦ 2 * m_C δ) = fun δ ↦ if δ = 1 then -2 else if δ = 7 then 14 else 0 := by
      ext δ; simp only [m_C]; split_ifs <;> norm_num
    rw [hfun, etaFormalProd_seven_val (-2) 14, eulerProdUnit_seven_zpow_ofNat 14]
    calc (X : ℂ⟦X⟧) ^ 4 *
            (((eulerProdUnit ℂ (by decide : (1 : ℕ) ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
              (eulerProdPow ℂ 7) ^ 14) * (eulerProd ℂ) ^ 2
        = (X : ℂ⟦X⟧) ^ 4 * (eulerProdPow ℂ 7) ^ 14 *
            (((eulerProdUnit ℂ (by decide : (1 : ℕ) ≠ 0) ^ (-2 : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
              (eulerProd ℂ) ^ 2) := by ring
      _ = (X : ℂ⟦X⟧) ^ 4 * (eulerProdPow ℂ 7) ^ 14 := by
          rw [eulerProdUnit_one_zpow_neg2_mul_sq, mul_one]
  have hE_an_q := E3Norm_qExpansion χ7_zero χ7_mul χ7_neg χ7_norm χ7_one
  have hE_q : qExpansion 1 (E3Norm 7 χ7) = lambertMod7Type1 ℂ := by
    rw [hE_an_q.2]
    ext m
    rw [PowerSeries.coeff_mk, lambertMod7Type1, PowerSeries.coeff_mk]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_congr rfl fun d _ ↦ by rw [χ7_natCast]
  have hqE : qExpansion 1 (E_sq : ℍ → ℂ) = (lambertMod7Type1 ℂ) ^ 2 := by
    rw [E3Norm_sq_modularForm_coe, sq, UpperHalfPlane.qExpansion_mul hE_an_q.1 hE_an_q.1, hE_q, ← sq]
  have han_G7 : ∀ g : ModularForm (CongruenceSubgroup.Gamma0 7) 6,
      AnalyticAt ℂ (cuspFunction 1 (g : ℍ → ℂ)) 0 := fun g ↦
    ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_strictPeriods_gamma0 7)
  let G_Z : ℤ⟦X⟧ :=
    (X * (eulerProd ℤ) ^ 4 * (eulerProdPow ℤ 7) ^ 3 + 8 * X ^ 2 * (eulerProdPow ℤ 7) ^ 7) ^ 2 -
      (eulerProd ℤ * lambertMod7Type1 ℤ) ^ 2
  have hqDiff_mul : qExpansion 1 (F_diff : ℍ → ℂ) * (eulerProd ℂ) ^ 2 =
      PowerSeries.map (Int.castRingHom ℂ) G_Z := by
    have hqDiff : qExpansion 1 (F_diff : ℍ → ℂ) =
        qExpansion 1 (B_sq : ℍ → ℂ) + (16 : ℂ) • qExpansion 1 (BC : ℍ → ℂ) +
          (64 : ℂ) • qExpansion 1 (C_sq : ℍ → ℂ) - qExpansion 1 (E_sq : ℍ → ℂ) := by
      have h1 : (F_diff : ℍ → ℂ) =
          (((B_sq + (16 : ℂ) • BC + (64 : ℂ) • C_sq : ModularForm (CongruenceSubgroup.Gamma0 7) 6) : ℍ → ℂ) -
            (E_sq : ℍ → ℂ)) := rfl
      rw [h1, UpperHalfPlane.qExpansion_sub (han_G7 _) (han_G7 _)]
      have h2 : (((B_sq + (16 : ℂ) • BC + (64 : ℂ) • C_sq : ModularForm (CongruenceSubgroup.Gamma0 7) 6) : ℍ → ℂ)) =
          (((B_sq + (16 : ℂ) • BC : ModularForm (CongruenceSubgroup.Gamma0 7) 6) : ℍ → ℂ) +
            (((64 : ℂ) • C_sq : ModularForm (CongruenceSubgroup.Gamma0 7) 6) : ℍ → ℂ)) := rfl
      rw [h2, UpperHalfPlane.qExpansion_add (han_G7 _) (han_G7 _)]
      have h3 : (((B_sq + (16 : ℂ) • BC : ModularForm (CongruenceSubgroup.Gamma0 7) 6) : ℍ → ℂ)) =
          ((B_sq : ℍ → ℂ) + (((16 : ℂ) • BC : ModularForm (CongruenceSubgroup.Gamma0 7) 6) : ℍ → ℂ)) := rfl
      rw [h3, UpperHalfPlane.qExpansion_add (han_G7 _) (han_G7 _),
        show (((16 : ℂ) • BC : ModularForm (CongruenceSubgroup.Gamma0 7) 6) : ℍ → ℂ) =
          (16 : ℂ) • (BC : ℍ → ℂ) from rfl,
        show (((64 : ℂ) • C_sq : ModularForm (CongruenceSubgroup.Gamma0 7) 6) : ℍ → ℂ) =
          (64 : ℂ) • (C_sq : ℍ → ℂ) from rfl,
        UpperHalfPlane.qExpansion_smul (han_G7 BC), UpperHalfPlane.qExpansion_smul (han_G7 C_sq)]
    have hsmul16 : ∀ f : ℂ⟦X⟧, (16 : ℂ) • f = (16 : ℂ⟦X⟧) * f := fun f ↦ by
      rw [PowerSeries.smul_eq_C_mul, map_ofNat]
    have hsmul64 : ∀ f : ℂ⟦X⟧, (64 : ℂ) • f = (64 : ℂ⟦X⟧) * f := fun f ↦ by
      rw [PowerSeries.smul_eq_C_mul, map_ofNat]
    rw [hqDiff, sub_mul, add_mul, add_mul, hsmul16, hsmul64, mul_assoc (64 : ℂ⟦X⟧),
      hqB, hqBC, hqC_mul, hqE]
    simp only [G_Z, map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eulerProd, map_eulerProdPow, map_lambertMod7Type1]
    ring
  -- Truncated verification of `G_Z` through `q^4` (Sturm bound `⌊6 * 8 / 12⌋ = 4`).
  let zf1 := ztEulerProdPow 4 1
  let zf7 := ztEulerProdPow 4 7
  let zTerm1 := ztShift 4 1 (ztMul 4 (ztPow 4 zf1 4) (ztPow 4 zf7 3))
  let zTerm2 := ztSmul 4 8 (ztShift 4 2 (ztPow 4 zf7 7))
  let zLHS := ztPow 4 (ztAdd 4 zTerm1 zTerm2) 2
  let zRHS := ztPow 4 (ztMul 4 zf1 zL1_4) 2
  let zG := ztSub 4 zLHS zRHS
  have hmG : MatchesUpTo 4 G_Z zG := by
    have hm1 : MatchesUpTo 4 (eulerProd ℤ) zf1 := matchesUpTo_eulerProd 4
    have hm7 : MatchesUpTo 4 (eulerProdPow ℤ 7) zf7 := matchesUpTo_eulerProdPow 4 (by decide)
    have hmT1 : MatchesUpTo 4 (X * (eulerProd ℤ) ^ 4 * (eulerProdPow ℤ 7) ^ 3) zTerm1 := by
      have h := matchesUpTo_X_pow_mul (k := 1)
        (matchesUpTo_mul (matchesUpTo_pow hm1 4) (matchesUpTo_pow hm7 3))
      simpa only [pow_one, mul_assoc] using h
    have hmT2 : MatchesUpTo 4 (8 * X ^ 2 * (eulerProdPow ℤ 7) ^ 7) zTerm2 := by
      have h := matchesUpTo_intCast_mul 8 (matchesUpTo_X_pow_mul (k := 2) (matchesUpTo_pow hm7 7))
      simpa only [Int.cast_ofNat, mul_assoc] using h
    exact matchesUpTo_sub
      (matchesUpTo_pow (matchesUpTo_add hmT1 hmT2) 2)
      (matchesUpTo_pow (matchesUpTo_mul hm1 matchesUpTo_lambertMod7Type1_4) 2)
  have hzG : ∀ i : Fin 5, ztCoeff zG i.1 = 0 := by decide
  have hF0 : F_diff = 0 := by
    apply eq_zero_of_gamma0_sturm (N := 7) (k := 6)
    have hbound : (6 * dedekindPsi 7) / 12 = 4 := by rw [dedekindPsi_seven]
    rw [hbound]
    intro i hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hmul := congrArg (PowerSeries.coeff i) hqDiff_mul
      rw [PowerSeries.coeff_map, hmG i hi, hzG ⟨i, by omega⟩, map_zero,
        PowerSeries.coeff_mul] at hmul
      have hterm : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
          (qExpansion 1 (F_diff : ℍ → ℂ)).coeff p.1 * ((eulerProd ℂ) ^ 2).coeff p.2 =
          (qExpansion 1 (F_diff : ℍ → ℂ)).coeff i * ((eulerProd ℂ) ^ 2).coeff 0 := by
        rw [Finset.sum_eq_single (i, 0)]
        · intro p hp hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          have hp1 : p.1 < i := by
            rcases Nat.eq_zero_or_pos p.2 with h2 | h2
            · exfalso; exact hne (Prod.ext (by omega) h2)
            · omega
          rw [ih p.1 hp1 (by omega), zero_mul]
        · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero i)) h
      have h0 : ((eulerProd ℂ) ^ 2).coeff 0 = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_eulerProd' ℂ, one_pow]
      rw [hterm, h0, mul_one] at hmul
      exact hmul
  have hG0_C : PowerSeries.map (Int.castRingHom ℂ) G_Z = 0 := by
    rw [← hqDiff_mul, hF0]
    change qExpansion 1 (0 : ℍ → ℂ) * _ = 0
    rw [UpperHalfPlane.qExpansion_zero, zero_mul]
  have hG0 : G_Z = 0 :=
    powerSeries_eq_of_map_intCast_complex (by simpa using hG0_C)
  have hsq : (X * (eulerProd ℤ) ^ 4 * (eulerProdPow ℤ 7) ^ 3 + 8 * X ^ 2 * (eulerProdPow ℤ 7) ^ 7) ^ 2 =
      (eulerProd ℤ * lambertMod7Type1 ℤ) ^ 2 := sub_eq_zero.mp hG0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hpos
  · exfalso
    have h1 := congrArg (PowerSeries.coeff 1) hneg
    have hL1 : (X * (eulerProd ℤ) ^ 4 * (eulerProdPow ℤ 7) ^ 3 +
        8 * X ^ 2 * (eulerProdPow ℤ 7) ^ 7).coeff 1 = 1 := by
      rw [map_add, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, map_pow, map_pow, constantCoeff_eulerProd' ℤ,
        constantCoeff_eulerProdPow' ℤ (by decide), one_pow, one_pow, mul_one]
      have h2 : (8 * (X : ℤ⟦X⟧) ^ 2 * (eulerProdPow ℤ 7) ^ 7).coeff 1 = 0 := by
        rw [show 8 * (X : ℤ⟦X⟧) ^ 2 * (eulerProdPow ℤ 7) ^ 7 =
            (X : ℤ⟦X⟧) ^ 2 * (8 * (eulerProdPow ℤ 7) ^ 7) by ring,
          PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide)]
      rw [h2, add_zero]
    have hR1 : (eulerProd ℤ * lambertMod7Type1 ℤ).coeff 1 = 1 := by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
          (eulerProd ℤ).coeff i * (lambertMod7Type1 ℤ).coeff j)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_eulerProd' ℤ, one_mul]
      have h0 : (lambertMod7Type1 ℤ).constantCoeff = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [lambertMod7Type1]
      have h1' : (lambertMod7Type1 ℤ).coeff 1 = 1 := by simp [lambertMod7Type1, legendre7]
      rw [h0, h1']; ring
    rw [hL1, map_neg, hR1] at h1
    omega

/-- **Ramanujan's Level-7 Weight-3 Identity** (cleared-denominator form in `R⟦X⟧`, MS p. 11,
eq. `(8.1)`):
`x (x;x)_∞^4 (x^7;x^7)_∞^3 + 8 x^2 (x^7;x^7)_∞^7 = (x;x)_∞ ∑_{n ≥ 1} (n/7) x^n (1+x^n)/(1-x^n)^3`.

Catalog ID: LN_p145_eq8_1 -/
theorem level7_eq8_1_cleared (R : Type*) [CommRing R] :
    X * (eulerProd R) ^ 4 * (eulerProdPow R 7) ^ 3 + 8 * X ^ 2 * (eulerProdPow R 7) ^ 7 =
      eulerProd R * lambertMod7Type1 R := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) level7_eq8_1_cleared_int
  simpa only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
    map_eulerProd, map_eulerProdPow, map_lambertMod7Type1] using h

/-- **Ramanujan's Level-7 Weight-3 Identity** (quotient form in `R⟦X⟧`, MS p. 11, eq. `(8.1)`):
`x (x;x)_∞^3 (x^7;x^7)_∞^3 + 8 x^2 (x^7;x^7)_∞^7 / (x;x)_∞ = ∑_{n ≥ 1} (n/7) x^n (1+x^n)/(1-x^n)^3`.

Catalog ID: LN_p145_eq8_1 -/
theorem level7_eq8_1 (R : Type*) [CommRing R] :
    X * (eulerProd R) ^ 3 * (eulerProdPow R 7) ^ 3 +
        8 * X ^ 2 * (eulerProdPow R 7) ^ 7 * PowerSeries.invOfUnit (eulerProd R) 1 =
      lambertMod7Type1 R := by
  have hmul : eulerProd R * PowerSeries.invOfUnit (eulerProd R) 1 = 1 :=
    mul_invOfUnit_of_eq_one (constantCoeff_eulerProd' R)
  calc X * (eulerProd R) ^ 3 * (eulerProdPow R 7) ^ 3 +
          8 * X ^ 2 * (eulerProdPow R 7) ^ 7 * PowerSeries.invOfUnit (eulerProd R) 1
      = (X * (eulerProd R) ^ 4 * (eulerProdPow R 7) ^ 3 + 8 * X ^ 2 * (eulerProdPow R 7) ^ 7) *
          PowerSeries.invOfUnit (eulerProd R) 1 := by
        calc _ = X * (eulerProd R) ^ 3 * (eulerProdPow R 7) ^ 3 *
                    (eulerProd R * PowerSeries.invOfUnit (eulerProd R) 1) +
                  8 * X ^ 2 * (eulerProdPow R 7) ^ 7 * PowerSeries.invOfUnit (eulerProd R) 1 := by
                    rw [hmul, mul_one]
          _ = _ := by ring
    _ = (eulerProd R * lambertMod7Type1 R) * PowerSeries.invOfUnit (eulerProd R) 1 := by
        rw [level7_eq8_1_cleared]
    _ = (eulerProd R * PowerSeries.invOfUnit (eulerProd R) 1) * lambertMod7Type1 R := by ring
    _ = lambertMod7Type1 R := by rw [hmul, one_mul]

end Level7Eq81

/-! ### Section 3: Ramanujan's Mod-49 Congruence for `τ(n)` (`LN_p146_eq8_6`) -/

section Mod49TauCongruence

/-- Generating series `∑_{n ≥ 1} λ(n) x^n = x (x;x)_∞^3 (x^7;x^7)_∞^3` of Ramanujan's weight-3
level-7 CM eigenform `λ(n)`. -/
noncomputable def ramanujanLambdaGen (R : Type*) [CommRing R] : R⟦X⟧ :=
  X * (eulerProd R) ^ 3 * (eulerProdPow R 7) ^ 3

/-- Ramanujan's weight-3 level-7 CM coefficients `λ(n)`, defined by
`∑_{n ≥ 1} λ(n) x^n = x (x;x)_∞^3 (x^7;x^7)_∞^3`. -/
noncomputable def ramanujanLambda (n : ℕ) : ℤ :=
  (ramanujanLambdaGen ℤ).coeff n

theorem map_ramanujanLambdaGen {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ramanujanLambdaGen R) = ramanujanLambdaGen S := by
  simp only [ramanujanLambdaGen, map_mul, map_pow, PowerSeries.map_X, map_eulerProd, map_eulerProdPow]

theorem coeff_ramanujanLambdaGen_eq_intCast (R : Type*) [CommRing R] (n : ℕ) :
    (ramanujanLambdaGen R).coeff n = (ramanujanLambda n : R) := by
  have h := congrArg (PowerSeries.coeff n) (map_ramanujanLambdaGen (Int.castRingHom R))
  rw [PowerSeries.coeff_map] at h
  exact h.symm

private lemma zmod49_cast_eq_zero (n : ℕ) (h : 49 ∣ n) : ((n : ℕ) : (ZMod 49)⟦X⟧) = 0 := by
  rw [← map_natCast (PowerSeries.C (R := ZMod 49)), (ZMod.natCast_eq_zero_iff n 49).mpr h, map_zero]

private lemma seven_mul_eq_zmod49_of_zmod7 {f g : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod 7)) f =
      PowerSeries.map (Int.castRingHom (ZMod 7)) g) :
    (7 : (ZMod 49)⟦X⟧) * PowerSeries.map (Int.castRingHom (ZMod 49)) f =
      (7 : (ZMod 49)⟦X⟧) * PowerSeries.map (Int.castRingHom (ZMod 49)) g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hn
  have h7 : (7 : ℤ) ∣ f.coeff n - g.coeff n := by
    rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, sub_eq_zero]
    exact hn
  have h49 : (49 : ℤ) ∣ 7 * f.coeff n - 7 * g.coeff n := by
    obtain ⟨k, hk⟩ := h7
    exact ⟨k, by linarith⟩
  rw [← smul_eq_ofNat_mul 7, ← smul_eq_ofNat_mul 7, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    PowerSeries.coeff_map, PowerSeries.coeff_map, smul_eq_mul, smul_eq_mul]
  change (7 : ZMod 49) * (f.coeff n : ZMod 49) = (7 : ZMod 49) * (g.coeff n : ZMod 49)
  rw [← sub_eq_zero, ← Int.cast_ofNat 7, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h49

private lemma lambertMod7Type2_zmod7_eq_sigma5 :
    lambertMod7Type2 (ZMod 7) = sigmaGen (ZMod 7) 5 := by
  have hpt : ∀ d : ℕ, (legendre7 d : ZMod 7) * (d : ZMod 7) ^ 2 = (d : ZMod 7) ^ 5 := by
    intro d
    rw [← legendre7_mod d, ← ZMod.natCast_mod d 7]
    have hlt : d % 7 < 7 := Nat.mod_lt d (by decide)
    interval_cases (d % 7) <;> decide
  ext n
  rw [lambertMod7Type2, PowerSeries.coeff_mk, coeff_sigmaGen]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [ite_eq_right hn, ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
    exact Finset.sum_congr rfl fun d _ ↦ hpt d

private lemma ramanujanLambdaGen_zmod7_eq_tau :
    ramanujanLambdaGen (ZMod 7) = tauGenFun (ZMod 7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [ramanujanLambdaGen, tauGenFun, ← eulerProd_pow_prime_zmod]
  ring

private lemma seven_mul_lambda_mul_L2_zmod49 :
    (7 : (ZMod 49)⟦X⟧) * ramanujanLambdaGen (ZMod 49) * lambertMod7Type2 (ZMod 49) =
      7 * tauGenFun (ZMod 49) * sigmaGen (ZMod 49) 5 := by
  have hmod7 : PowerSeries.map (Int.castRingHom (ZMod 7)) (ramanujanLambdaGen ℤ * lambertMod7Type2 ℤ) =
      PowerSeries.map (Int.castRingHom (ZMod 7)) (tauGenFun ℤ * sigmaGen ℤ 5) := by
    simp only [map_mul, map_ramanujanLambdaGen, map_lambertMod7Type2, map_tauGenFun, map_sigmaGen,
      ramanujanLambdaGen_zmod7_eq_tau, lambertMod7Type2_zmod7_eq_sigma5]
  have h49 := seven_mul_eq_zmod49_of_zmod7 hmod7
  simp only [map_mul, map_ramanujanLambdaGen, map_lambertMod7Type2, map_tauGenFun, map_sigmaGen,
    ← mul_assoc] at h49
  exact h49

/-- Exact mod-49 relation `λ_gen ≡ Δ · (2 R - 1) (mod 49)` deduced directly from `(8.2)`. -/
theorem ramanujanLambdaGen_eq_tauGenFun_mul_zmod49 :
    ramanujanLambdaGen (ZMod 49) = tauGenFun (ZMod 49) * (2 * eisensteinR (ZMod 49) - 1) := by
  have h49 : (49 : (ZMod 49)⟦X⟧) = 0 := by simpa using zmod49_cast_eq_zero 49 (dvd_refl 49)
  have h82 := level7_eq8_2_cleared (ZMod 49)
  rw [h49, zero_mul, zero_mul, zero_mul, zero_add] at h82
  -- Multiply `8 f₁^7 = f₇ (8 - 7 L₂)` by `-6` (`-48 ≡ 1`, `42 ≡ -7` mod 49):
  have hf7 : (eulerProd (ZMod 49)) ^ 7 =
      eulerProdPow (ZMod 49) 7 * (1 - 7 * lambertMod7Type2 (ZMod 49)) := by
    linear_combination -6 * h82 + ((eulerProd (ZMod 49)) ^ 7 -
      eulerProdPow (ZMod 49) 7 * (1 - lambertMod7Type2 (ZMod 49))) * h49
  -- Cube and multiply by `X f₁^3` to get `Δ = λ_gen - 21 λ_gen L₂`:
  have hDelta : tauGenFun (ZMod 49) =
      ramanujanLambdaGen (ZMod 49) -
        21 * (ramanujanLambdaGen (ZMod 49) * lambertMod7Type2 (ZMod 49)) := by
    have hpow : (eulerProd (ZMod 49)) ^ 24 =
        (eulerProd (ZMod 49)) ^ 3 * ((eulerProd (ZMod 49)) ^ 7) ^ 3 := by ring
    rw [tauGenFun, hpow, hf7, ramanujanLambdaGen]
    linear_combination
      (X * (eulerProd (ZMod 49)) ^ 3 * (eulerProdPow (ZMod 49) 7) ^ 3 *
        (lambertMod7Type2 (ZMod 49)) ^ 2 * (3 - 7 * lambertMod7Type2 (ZMod 49))) * h49
  -- Replace `7 λ_gen L₂` with `7 Δ σ₅` and use `R - 1 = -504 σ₅ ≡ -14 σ₅ (mod 49)`:
  have h7 := seven_mul_lambda_mul_L2_zmod49
  have hR : eisensteinR (ZMod 49) - 1 = -14 * sigmaGen (ZMod 49) 5 := by
    rw [eisensteinR, smul_eq_ofNat_mul]
    linear_combination -10 * sigmaGen (ZMod 49) 5 * h49
  linear_combination -hDelta + 3 * h7 - 2 * tauGenFun (ZMod 49) * hR +
    tauGenFun (ZMod 49) * sigmaGen (ZMod 49) 5 * h49

private lemma exists_eisensteinP_sub_Q_sq_eq_seven_mul :
    ∃ v : (ZMod 49)⟦X⟧, eisensteinP (ZMod 49) = (eisensteinQ (ZMod 49)) ^ 2 + 7 * v := by
  have h7_s7_s1 : ∀ n : ℕ, (7 : ℤ) ∣ (σ 7 n : ℤ) - (σ 1 n : ℤ) := fun n ↦ by
    rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, sub_eq_zero, Int.cast_natCast, Int.cast_natCast,
      ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    simp [ZMod.pow_card]
  let w71 : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 0 else ((σ 7 n : ℤ) - (σ 1 n : ℤ)) / 7
  have hw71 : sigmaGen ℤ 7 = sigmaGen ℤ 1 + 7 * w71 := by
    ext n
    rw [map_add, ← smul_eq_ofNat_mul 7, PowerSeries.coeff_smul, smul_eq_mul, coeff_sigmaGen,
      coeff_sigmaGen, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [ite_eq_right hn]
      have hd := Int.mul_ediv_cancel' (h7_s7_s1 n)
      linarith
  have hZ : eisensteinP ℤ - (eisensteinQ ℤ) ^ 2 =
      7 * (-72 * sigmaGen ℤ 1 - 480 * w71) := by
    rw [eisensteinQ_sq_eq ℤ, eisensteinP, smul_eq_ofNat_mul, hw71]
    ring
  refine ⟨PowerSeries.map (Int.castRingHom (ZMod 49)) (-72 * sigmaGen ℤ 1 - 480 * w71), ?_⟩
  have hmap := congrArg (PowerSeries.map (Int.castRingHom (ZMod 49))) hZ
  rw [map_sub, map_pow, map_eisensteinP, map_eisensteinQ, map_mul, map_ofNat] at hmap
  linear_combination hmap

/-- **Ramanujan's Mod-49 Congruence for `τ(n)`** (generating-function form, MS p. 12, eq. `(8.6)`):
`∑ τ(n) x^n - 3 ∑ λ(n) x^n + ∑ n σ_9(n) x^n + ∑ n σ_3(n) x^n ≡ 0 (mod 49)`.

Catalog ID: LN_p146_eq8_6 -/
theorem tauGenFun_sub_three_lambda_add_qDeriv_sigma_mod49 :
    tauGenFun (ZMod 49) - 3 * ramanujanLambdaGen (ZMod 49) +
        qDeriv (sigmaGen (ZMod 49) 9) + qDeriv (sigmaGen (ZMod 49) 3) = 0 := by
  have h49 : (49 : (ZMod 49)⟦X⟧) = 0 := by simpa using zmod49_cast_eq_zero 49 (dvd_refl 49)
  set P := eisensteinP (ZMod 49)
  set Q := eisensteinQ (ZMod 49)
  set R := eisensteinR (ZMod 49)
  set D := tauGenFun (ZMod 49)
  set S3 := qDeriv (sigmaGen (ZMod 49) 3)
  set S9 := qDeriv (sigmaGen (ZMod 49) 9)
  have hlam : ramanujanLambdaGen (ZMod 49) = D * (2 * R - 1) :=
    ramanujanLambdaGen_eq_tauGenFun_mul_zmod49
  have hD : 1728 * D = Q ^ 3 - R ^ 2 := (eisensteinQ_cube_sub_eisensteinR_sq (ZMod 49)).symm
  have hS3 : 720 * S3 = P * Q - R := (eisensteinP_mul_eisensteinQ_sub_eisensteinR (ZMod 49)).symm
  have hS9 : 1584 * S9 = 3 * Q ^ 3 + 2 * R ^ 2 - 5 * P * Q * R :=
    (three_Q_cube_add_two_R_sq_sub_five_PQR (ZMod 49)).symm
  -- Invert `1728` (`1728 * 34 ≡ 1`), `720` (`720 * 13 ≡ 1`), and `1584` (`1584 * (-3) ≡ 1`) mod 49:
  have hD' : D = 34 * (Q ^ 3 - R ^ 2) := by
    linear_combination 34 * hD - 1199 * D * h49
  have hS3' : S3 = 13 * (P * Q - R) := by
    linear_combination 13 * hS3 - 191 * S3 * h49
  have hS9' : S9 = -3 * (3 * Q ^ 3 + 2 * R ^ 2 - 5 * P * Q * R) := by
    linear_combination -3 * hS9 + 97 * S9 * h49
  -- Write `R = 1 + 7 u` and `P = Q^2 + 7 v`:
  set u : (ZMod 49)⟦X⟧ := -72 * sigmaGen (ZMod 49) 5
  have hR : R = 1 + 7 * u := by
    rw [show R = eisensteinR (ZMod 49) from rfl, eisensteinR, smul_eq_ofNat_mul]
    simp only [u]; ring
  obtain ⟨v, hP⟩ := exists_eisensteinP_sub_Q_sq_eq_seven_mul
  change P = Q ^ 2 + 7 * v at hP
  rw [hlam, hD', hS3', hS9', hR, hP]
  linear_combination
    (-Q ^ 3 + 1 - 27 * u * Q ^ 3 + 45 * u + 4 * v * Q + 470 * u ^ 2 +
      15 * u * v * Q + 1428 * u ^ 3) * h49

/-- **Ramanujan's Mod-49 Congruence for `τ(n)`** (arithmetic form, MS p. 12, eq. `(8.6)`):
`τ(n) - 3 λ(n) + n σ_9(n) + n σ_3(n) ≡ 0 (mod 49)` for all `n : ℕ`, where
`∑_{n ≥ 1} λ(n) x^n = x (x;x)_∞^3 (x^7;x^7)_∞^3`.

Catalog ID: LN_p146_eq8_6 -/
theorem ramanujanTau_sub_three_lambda_mod49 (n : ℕ) :
    ramanujanTau n - 3 * ramanujanLambda n + (n : ℤ) * (σ 9 n : ℤ) + (n : ℤ) * (σ 3 n : ℤ) ≡
      0 [ZMOD 49] := by
  rw [Int.modEq_zero_iff_dvd, show (49 : ℤ) = ((49 : ℕ) : ℤ) from rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hc := congrArg (PowerSeries.coeff n) tauGenFun_sub_three_lambda_add_qDeriv_sigma_mod49
  simp only [map_add, map_sub, map_zero, ← smul_eq_ofNat_mul 3, PowerSeries.coeff_smul, smul_eq_mul,
    coeff_tauGenFun_eq_intCast, coeff_ramanujanLambdaGen_eq_intCast, coeff_qDeriv,
    coeff_sigmaGen] at hc
  by_cases hn : n = 0
  · subst hn
    simp [ramanujanTau, ramanujanLambda, ramanujanLambdaGen]
  · simp only [ite_eq_right hn] at hc
    push_cast
    exact hc

end Mod49TauCongruence

end LostNotebook.PartitionTau.SturmClosure
