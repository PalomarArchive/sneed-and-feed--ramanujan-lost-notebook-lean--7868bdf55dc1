/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG
public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra
public import LostNotebook.MockTheta.SixthOrder.AppellChangeZAx0
public import LostNotebook.MockTheta.SixthOrder.CubicDissection
public import LostNotebook.MockTheta.SixthOrder.Gamma6P017Eval

/-!
# Sixth-Order `γ₆` Identity (`LN_p017_mt6_01`)

Complete elementary proof of Ramanujan's Lost Notebook p. 17 identity over any commutative ring `R`:
$$2\,\gamma_6(q) = 3\,\varphi_6(q) - \frac{\varphi(-q)^2}{f(q, q^2)}.$$

Combines the 0th- and 1st-order `cH 1 1 3` evaluations at `z = q²` (`Gamma6P017Eval`) with:
1. Unified 2D bijection `(k, m) ↔ (U, V) = (k + m + 1, k - m)` (`U + V` odd), proving in one
   framework all three basis identities for `e₀ = j(-q⁵; q⁶)`, `e₁ = q² j(-q⁸; q⁶)`:
   - `e₀ * e₁ = ψ(q³) f(q, q²)`,
   - `W = e₀' e₁ - e₀ e₁' = (q; q)_∞ (q³; q³)³_∞`,
   - `3 S + 4 e₀ e₁ = ψ(q³) ∑_{U ∈ ℤ} (6U + 1) q^{U(3U+1)/2}`.
2. Elementary 2D mod-3 bijection `(m, n) ↔ (a, b)` on `m(m-1)/2 + n²` proving
   `∑_{U ∈ ℤ} (6U + 1) q^{U(3U+1)/2} = (q; q)_∞ φ(-q)²`.
3. Five-line `ring` elimination closing `LN_p017_mt6_01` over `ℤ`, transferred to arbitrary `R`.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook.Core.HickersonG

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

/-! ### Section 1: Elementary `(m, n) ↔ (a, b)` Proof of `∑ (6u + 1) q^{u(3u+1)/2} = (q; q)_∞ φ(-q)²` -/

section QuintupleDeriv

lemma isSummableLS_six_u_plus_one :
    IsSummableLS (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) := by
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear_jExp' (Q := 3) (by omega) 2
  refine ⟨⟨B, fun u d hd ↦ ?_⟩, fun d ↦ ⟨d.natAbs + C + 1, fun u hu ↦ ?_⟩⟩
  · rw [coeff_zC_mul, coeff_qPow, ite_eq_right (by have := (hBC u).1; omega), mul_zero]
  · rw [coeff_zC_mul, coeff_qPow, ite_eq_right (by have := (hBC u).2 d (by omega); omega), mul_zero]

/-- `∑_{u ∈ ℤ} (6u + 1) q^{u(3u+1)/2} = (q; q)_∞ φ(-q)²` in `LSQ`,
proved by the elementary mod-3 bijection `(m, n) = (b + 2a + r, b - a)` on `m(m-1)/2 + n²`. -/
theorem lsSum_six_u_plus_one_eq :
    lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one =
      toLSQ (eulerProd ℤ) * toLSQ (negSubst ℤ (ramanujanPhi ℤ)) ^ 2 := by
  -- Step 1: Product relation `(q²; q²)_∞ * (q; q)_∞ * φ(-q)² = (q; q)³_∞ * φ(-q)`
  have hprod : eulerProdPow ℤ 2 * (eulerProd ℤ * negSubst ℤ (ramanujanPhi ℤ) ^ 2) =
      eulerProd ℤ ^ 3 * negSubst ℤ (ramanujanPhi ℤ) := by
    have hphi := negSubst_ramanujanPhi_eq_prod ℤ
    have hspl : eulerProd ℤ = qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * eulerProdPow ℤ 2 :=
      eulerProd_split_even_odd ℤ
    calc eulerProdPow ℤ 2 * (eulerProd ℤ * negSubst ℤ (ramanujanPhi ℤ) ^ 2)
        = (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * eulerProdPow ℤ 2) *
            eulerProd ℤ ^ 2 * negSubst ℤ (ramanujanPhi ℤ) := by rw [hphi]; ring
      _ = eulerProd ℤ ^ 3 * negSubst ℤ (ramanujanPhi ℤ) := by rw [← hspl]; ring
  -- Step 2: Show `-toLSQ (eulerProdPow ℤ 2) * ∑ (6u+1) q^{jExp 3 2 u} = -toLSQ (eulerProd ℤ ^ 3 * φ(-q))`
  -- Both sides equal `∑_{m, n ∈ ℤ} (-1)^{m+n} (m + 2n) q^{m(m-1)/2 + n²}`!
  have hcube1 : jThetaDeriv 1 0 1 (by omega) = -(toLSQ (eulerProd ℤ)) ^ 3 := by
    have hc := eulerProdPow_cube_eq_jacobiCube (Q := 1) (by omega)
    simp only [show (1 : ℤ).toNat = 1 by decide, eulerProdPow_one] at hc
    rw [hc]
    have hj0 : jTheta 1 0 1 (by omega) = 0 := jTheta_zero_one (by omega)
    have hsub : jThetaDeriv 1 0 1 (by omega) +
        lsSum (fun u : ℤ ↦ zSignPow (-1) u * zC (1 - u) * qPow (jExp 1 0 u))
          (isSummableLS_jacobiCube 1 (by omega)) = 0 := by
      rw [← hj0]
      unfold jThetaDeriv jTheta
      rw [← lsSum_add]
      refine lsSum_congr _ _ fun u ↦ ?_
      rw [sub_eq_add_neg, zC_add, zC_neg, zC_one]; ring
    linear_combination hsub
  have hphi_j : jTheta 1 1 2 (by omega) = toLSQ (negSubst ℤ (ramanujanPhi ℤ)) := by
    have h := jTheta_phi_neg (k := 1) (by decide)
    have he1 : (negSubst ℤ (ramanujanPhi ℤ)).expand 1 (by omega) = negSubst ℤ (ramanujanPhi ℤ) := by
      ext n; simp
    rw [he1] at h
    simpa only [Nat.cast_one, mul_one] using h
  have heul2_j : jTheta 1 2 6 (by omega) = toLSQ (eulerProdPow ℤ 2) := by
    have h := jTheta_euler (k := 2) (by decide)
    simp only [Nat.cast_ofNat, show (3 : ℤ) * 2 = 6 by norm_num] at h
    exact h
  have hmain : -(toLSQ (eulerProdPow ℤ 2) *
      lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one) =
      jThetaDeriv 1 0 1 (by omega) * jTheta 1 1 2 (by omega) := by
    ext d
    have hj1_nn : ∀ m : ℤ, 0 ≤ jExp 1 0 m := fun m ↦ by
      unfold jExp; have h := two_mul_div_two_mul_pred m
      have : 0 ≤ m * (m - 1) := by rcases le_or_gt m 0 with h1 | h1 <;> nlinarith
      omega
    have hj2_nn : ∀ n : ℤ, 0 ≤ jExp 2 1 n := fun n ↦ by
      unfold jExp; have h := two_mul_div_two_mul_pred n
      have : jExp 2 1 n = n * n := by unfold jExp; linarith
      linarith [mul_self_nonneg n]
    have hj32_nn : ∀ u : ℤ, 0 ≤ jExp 3 2 u := fun u ↦ by
      unfold jExp; have h := two_mul_div_two_mul_pred u
      have : 0 ≤ 3 * u * (u - 1) + 4 * u := by
        rcases lt_trichotomy u 0 with h1 | rfl | h1
        · have : u ≤ -1 := by omega
          nlinarith
        · norm_num
        · nlinarith
      linarith
    have hj62_nn : ∀ a : ℤ, 0 ≤ jExp 6 2 a := fun a ↦ by
      unfold jExp; have h := two_mul_div_two_mul_pred a
      have : jExp 6 2 a = 2 * jExp 3 1 a := by unfold jExp; ring
      have : 0 ≤ 3 * a * (a - 1) + 2 * a := by
        rcases le_or_gt a 0 with h1 | h1
        · nlinarith
        · have : 1 ≤ a := by omega
          nlinarith
      linarith
    have hlow_j62 : ∀ e < 0, (jTheta 1 2 6 (by omega)).coeff e = 0 := fun e he ↦ by
      unfold jTheta
      rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta 1 2 (by omega)) (M := 0) (fun a _ ↦
        coeff_zSignPow_qPow_zero' (-1) a _ e (by have := hj62_nn a; omega))]
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
      exact coeff_zSignPow_qPow_zero' (-1) 0 _ e (by have := hj62_nn 0; omega)
    have hlow_s6 : ∀ e < 0, (lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u))
        isSummableLS_six_u_plus_one).coeff e = 0 := fun e he ↦ by
      rw [coeff_lsSum_eq_Icc isSummableLS_six_u_plus_one (M := 0) (fun u _ ↦ by
        rw [coeff_zC_mul, coeff_qPow, ite_eq_right (by have := hj32_nn u; omega), mul_zero])]
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, coeff_zC_mul, coeff_qPow]
      rw [ite_eq_right (by have := hj32_nn 0; omega), mul_zero]
    have hlow_jd1 : ∀ e < 0, (jThetaDeriv 1 0 1 (by omega)).coeff e = 0 := fun e he ↦ by
      unfold jThetaDeriv
      rw [coeff_lsSum_eq_Icc (isSummableLS_jThetaDeriv 1 0 (by omega)) (M := 0) (fun m _ ↦ by
        rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_qPow_zero' (-1) m _ e (by have := hj1_nn m; omega), mul_zero])]
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
      rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_qPow_zero' (-1) 0 _ e (by have := hj1_nn 0; omega), mul_zero]
    have hlow_j21 : ∀ e < 0, (jTheta 1 1 2 (by omega)).coeff e = 0 := fun e he ↦ by
      unfold jTheta
      rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta 1 1 (by omega)) (M := 0) (fun n _ ↦
        coeff_zSignPow_qPow_zero' (-1) n _ e (by have := hj2_nn n; omega))]
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
      exact coeff_zSignPow_qPow_zero' (-1) 0 _ e (by have := hj2_nn 0; omega)
    -- If `d < 0`, both sides are 0!
    by_cases hd0 : d < 0
    · have hL0 : (toLSQ (eulerProdPow ℤ 2) *
          lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one).coeff d = 0 := by
        rw [← heul2_j, coeff_mul_eq_sum_Icc (jTheta 1 2 6 (by omega)) _ hlow_j62 hlow_s6]
        simp [Finset.Icc_eq_empty (by omega : ¬ (0 ≤ d))]
      have hR0 : (jThetaDeriv 1 0 1 (by omega) * jTheta 1 1 2 (by omega)).coeff d = 0 := by
        rw [coeff_mul_eq_sum_Icc (jThetaDeriv 1 0 1 (by omega)) (jTheta 1 1 2 (by omega)) hlow_jd1 hlow_j21]
        simp [Finset.Icc_eq_empty (by omega : ¬ (0 ≤ d))]
      rw [HahnSeries.coeff_neg, hL0, neg_zero, hR0]
    · push Not at hd0
      set R : ℕ := 2 * d.natAbs + 10
      set M : ℕ := 4 * R + 10
      have hRd : (R : ℤ) = 2 * d + 10 := by omega
      have hbig_m : ∀ m : ℤ, (R : ℤ) < m.natAbs → d < jExp 1 0 m := fun m hm ↦ by
        unfold jExp; have := two_mul_div_two_mul_pred m
        rcases le_or_gt m 0 with h1 | h1
        · nlinarith [show m ≤ -(R : ℤ) - 1 by omega]
        · nlinarith [show (R : ℤ) + 1 ≤ m by omega]
      have hbig_n : ∀ n : ℤ, (R : ℤ) < n.natAbs → d < jExp 2 1 n := fun n hn ↦ by
        have h : jExp 2 1 n = n * n := by unfold jExp; have := two_mul_div_two_mul_pred n; linarith
        rw [h]; rcases le_or_gt n 0 with h1 | h1
        · nlinarith [show n ≤ -(R : ℤ) - 1 by omega]
        · nlinarith [show (R : ℤ) + 1 ≤ n by omega]
      have hbig_u : ∀ u : ℤ, (R : ℤ) < u.natAbs → d < jExp 3 2 u := fun u hu ↦ by
        unfold jExp; have := two_mul_div_two_mul_pred u
        rcases le_or_gt u 0 with h1 | h1
        · nlinarith [show u ≤ -(R : ℤ) - 1 by omega]
        · nlinarith [show (R : ℤ) + 1 ≤ u by omega]
      have hbig_a : ∀ a : ℤ, (R : ℤ) < a.natAbs → d < jExp 6 2 a := fun a ha ↦ by
        unfold jExp; have := two_mul_div_two_mul_pred a
        rcases le_or_gt a 0 with h1 | h1
        · nlinarith [show a ≤ -(R : ℤ) - 1 by omega]
        · nlinarith [show (R : ℤ) + 1 ≤ a by omega]
      -- Expand RHS as finite double sum over `m, n ∈ [-M, M]` with weight `m`, then add `2 * n` (whose sum is 0 by `n ↦ -n`!)
      have hRHS_mn : (jThetaDeriv 1 0 1 (by omega) * jTheta 1 1 2 (by omega)).coeff d =
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            if jExp 1 0 m + jExp 2 1 n = d then
              ((m + 2 * n : ℤ) : ℚ) * (if (m + n) % 2 = 0 then (1 : ℚ) else -1)
            else 0 := by
        rw [coeff_mul_eq_sum_Icc (jThetaDeriv 1 0 1 (by omega)) (jTheta 1 1 2 (by omega)) hlow_jd1 hlow_j21, sub_zero]
        have hsum_m : ∑ k ∈ Finset.Icc (0 : ℤ) d,
            (jThetaDeriv 1 0 1 (by omega)).coeff k * (jTheta 1 1 2 (by omega)).coeff (d - k) =
            ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              if jExp 1 0 m + jExp 2 1 n = d then
                (m : ℚ) * (if (m + n) % 2 = 0 then (1 : ℚ) else -1)
              else 0 := by
          have hc1 : ∀ k ∈ Finset.Icc (0 : ℤ) d, (jThetaDeriv 1 0 1 (by omega)).coeff k =
              ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                if jExp 1 0 m = k then (m : ℚ) * (if m % 2 = 0 then (1 : ℚ) else -1) else 0 := by
            intro k hk; simp only [Finset.mem_Icc] at hk
            unfold jThetaDeriv
            rw [coeff_lsSum_eq_Icc (isSummableLS_jThetaDeriv 1 0 (by omega)) (M := M) (fun m hm ↦ by
              rw [mul_assoc, coeff_zC_mul,
                coeff_zSignPow_qPow_zero' (-1) m _ k (by have := hbig_m m (by omega); omega), mul_zero])]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_mul, coeff_qPow]
            by_cases hEq : jExp 1 0 m = k <;> simp [hEq]
          have hc2 : ∀ k ∈ Finset.Icc (0 : ℤ) d, (jTheta 1 1 2 (by omega)).coeff (d - k) =
              ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                if jExp 2 1 n = d - k then (if n % 2 = 0 then (1 : ℚ) else -1) else 0 := by
            intro k hk; simp only [Finset.mem_Icc] at hk
            unfold jTheta
            rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta 1 1 (by omega)) (M := M) (fun n hn ↦
              coeff_zSignPow_qPow_zero' (-1) n _ (d - k) (by have := hbig_n n (by omega); omega))]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [coeff_zSignPow_mul, coeff_qPow]
            by_cases hEq : jExp 2 1 n = d - k <;> simp [hEq]
          have hsgn : ∀ m n : ℤ,
              (if m % 2 = 0 then (1 : ℚ) else -1) * (if n % 2 = 0 then (1 : ℚ) else -1) =
              if (m + n) % 2 = 0 then (1 : ℚ) else -1 := fun m n ↦ by
            rcases Int.emod_two_eq_zero_or_one m with h1 | h1 <;>
              rcases Int.emod_two_eq_zero_or_one n with h2 | h2 <;>
              simp [h1, h2, Int.add_emod]
          calc ∑ k ∈ Finset.Icc (0 : ℤ) d,
                (jThetaDeriv 1 0 1 (by omega)).coeff k * (jTheta 1 1 2 (by omega)).coeff (d - k)
              = ∑ k ∈ Finset.Icc (0 : ℤ) d,
                  ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                    if jExp 1 0 m = k ∧ jExp 2 1 n = d - k then
                      (m : ℚ) * (if (m + n) % 2 = 0 then (1 : ℚ) else -1)
                    else 0 := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [hc1 k hk, hc2 k hk, Finset.sum_mul]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ ↦ ?_
                by_cases h1 : jExp 1 0 m = k
                · by_cases h2 : jExp 2 1 n = d - k
                  · simp only [h1, h2, and_self, ↓reduceIte, mul_assoc, hsgn]
                  · simp [h1, h2]
                · simp [h1]
            _ = ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                  ∑ k ∈ Finset.Icc (0 : ℤ) d,
                    if jExp 1 0 m = k ∧ jExp 2 1 n = d - k then
                      (m : ℚ) * (if (m + n) % 2 = 0 then (1 : ℚ) else -1)
                    else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
                by_cases hEq : jExp 1 0 m + jExp 2 1 n = d
                · rw [ite_eq_left hEq]
                  have hmem : jExp 1 0 m ∈ Finset.Icc (0 : ℤ) d := by
                    simp only [Finset.mem_Icc]; have := hj1_nn m; have := hj2_nn n; omega
                  rw [Finset.sum_eq_single (jExp 1 0 m)]
                  · rw [ite_eq_left ⟨rfl, by omega⟩]
                  · intro k _ hne; rw [ite_eq_right (fun h ↦ hne h.1.symm)]
                  · intro hnm; exact (hnm hmem).elim
                · rw [ite_eq_right hEq]
                  refine Finset.sum_eq_zero fun k _ ↦ ?_
                  rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact hEq (by omega)
        -- The `2 * n` sum vanishes by `n ↦ -n`:
        have hzero_n : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (if jExp 1 0 m + jExp 2 1 n = d then
              (2 * (n : ℚ)) * (if (m + n) % 2 = 0 then (1 : ℚ) else -1)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          have hneg : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              (if jExp 1 0 m + jExp 2 1 n = d then
                (2 * (n : ℚ)) * (if (m + n) % 2 = 0 then (1 : ℚ) else -1)
              else 0) =
              -(∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                if jExp 1 0 m + jExp 2 1 n = d then
                  (2 * (n : ℚ)) * (if (m + n) % 2 = 0 then (1 : ℚ) else -1)
                else 0) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_nbij (fun n ↦ -n) ?_ ?_ ?_ ?_
            · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
            · intro a _ b _ h; dsimp at h; omega
            · intro n hn; exact ⟨-n, by simp only [Finset.mem_coe, Finset.mem_Icc] at hn ⊢; omega, neg_neg n⟩
            · intro n _
              have he : jExp 2 1 (-n) = jExp 2 1 n := by
                have h1 : jExp 2 1 n = n * n := by unfold jExp; have := two_mul_div_two_mul_pred n; linarith
                have h2 : jExp 2 1 (-n) = (-n) * (-n) := by unfold jExp; have := two_mul_div_two_mul_pred (-n); linarith
                rw [h1, h2]; ring
              have hp : (m + -n) % 2 = (m + n) % 2 := by
                have : m + n = (m + -n) + 2 * n := by ring
                rw [this, Int.add_mul_emod_self_left]
              rw [he, hp]; push_cast; split_ifs <;> ring
          linarith
        rw [hsum_m, ← add_zero (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), _), ← hzero_n,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hEq : jExp 1 0 m + jExp 2 1 n = d
        · rw [ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq]; push_cast; ring
        · rw [ite_eq_right hEq, ite_eq_right hEq, ite_eq_right hEq, add_zero]
      -- Now expand LHS as `-∑ a ∈ [-R, R], ∑ u ∈ [-R, R], [jExp 6 2 a + jExp 3 2 u = d] * (6u + 1) * (-1)^a`:
      have hLHS_au : (-(toLSQ (eulerProdPow ℤ 2) *
          lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one)).coeff d =
          ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if jExp 6 2 a + jExp 3 2 u = d then
              -((6 * (u : ℚ) + 1) * (if a % 2 = 0 then (1 : ℚ) else -1))
            else 0 := by
        rw [HahnSeries.coeff_neg, ← heul2_j,
          coeff_mul_eq_sum_Icc (jTheta 1 2 6 (by omega)) _ hlow_j62 hlow_s6, sub_zero]
        have hc1 : ∀ k ∈ Finset.Icc (0 : ℤ) d, (jTheta 1 2 6 (by omega)).coeff k =
            ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
              if jExp 6 2 a = k then (if a % 2 = 0 then (1 : ℚ) else -1) else 0 := by
          intro k hk; simp only [Finset.mem_Icc] at hk
          unfold jTheta
          rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta 1 2 (by omega)) (M := R) (fun a ha ↦
            coeff_zSignPow_qPow_zero' (-1) a _ k (by have := hbig_a a (by omega); omega))]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [coeff_zSignPow_mul, coeff_qPow]; by_cases hEq : jExp 6 2 a = k <;> simp [hEq]
        have hc2 : ∀ k ∈ Finset.Icc (0 : ℤ) d,
            (lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one).coeff (d - k) =
            ∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
              if jExp 3 2 u = d - k then (6 * (u : ℚ) + 1) else 0 := by
          intro k hk; simp only [Finset.mem_Icc] at hk
          rw [coeff_lsSum_eq_Icc isSummableLS_six_u_plus_one (M := R) (fun u hu ↦ by
            rw [coeff_zC_mul, coeff_qPow, ite_eq_right (by have := hbig_u u (by omega); omega), mul_zero])]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [coeff_zC_mul, coeff_qPow]; by_cases hEq : jExp 3 2 u = d - k <;> simp [hEq]
        rw [← Finset.sum_neg_distrib]
        calc ∑ k ∈ Finset.Icc (0 : ℤ) d,
              -((jTheta 1 2 6 (by omega)).coeff k *
                (lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one).coeff (d - k))
            = ∑ k ∈ Finset.Icc (0 : ℤ) d,
                ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
                  if jExp 6 2 a = k ∧ jExp 3 2 u = d - k then
                    -((6 * (u : ℚ) + 1) * (if a % 2 = 0 then (1 : ℚ) else -1))
                  else 0 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [hc1 k hk, hc2 k hk, Finset.sum_mul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases h1 : jExp 6 2 a = k
              · by_cases h2 : jExp 3 2 u = d - k
                · simp only [h1, h2, and_self, ↓reduceIte]; ring
                · simp [h1, h2]
              · simp [h1]
          _ = ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
                ∑ k ∈ Finset.Icc (0 : ℤ) d,
                  if jExp 6 2 a = k ∧ jExp 3 2 u = d - k then
                    -((6 * (u : ℚ) + 1) * (if a % 2 = 0 then (1 : ℚ) else -1))
                  else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases hEq : jExp 6 2 a + jExp 3 2 u = d
              · rw [ite_eq_left hEq]
                have hmem : jExp 6 2 a ∈ Finset.Icc (0 : ℤ) d := by
                  simp only [Finset.mem_Icc]; have := hj62_nn a; have := hj32_nn u; omega
                rw [Finset.sum_eq_single (jExp 6 2 a)]
                · rw [ite_eq_left ⟨rfl, by omega⟩]
                · intro k _ hne; rw [ite_eq_right (fun h ↦ hne h.1.symm)]
                · intro hnm; exact (hnm hmem).elim
              · rw [ite_eq_right hEq]
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact hEq (by omega)
      -- Now split `hRHS_mn` into `r ∈ {0, 1, 2}` where `(m - n) % 3 = r` and apply `(m, n) = (b + 2a + r, b - a)`!
      rw [hLHS_au, hRHS_mn]
      -- Define the 3 classes `S r` over `(a, b) ∈ [-R, R]²`:
      let fMN : ℤ × ℤ → ℚ := fun p ↦
        if jExp 1 0 p.1 + jExp 2 1 p.2 = d then
          ((p.1 + 2 * p.2 : ℤ) : ℚ) * (if (p.1 + p.2) % 2 = 0 then (1 : ℚ) else -1)
        else 0
      -- Split `(m - n) % 3` into classes `0` (`m = -u + 2a, n = -u - a`), `1` (`m = u - 2a + 1, n = u + a`),
      -- and `2` (vanishes via the sign-reversing involution `(m, n) ↦ ((-m + 4n + 2)/3, (2m + n - 1)/3)`).
      have hexp0 : ∀ a u : ℤ, jExp 1 0 (-u + 2 * a) + jExp 2 1 (-u - a) = jExp 6 2 a + jExp 3 2 u := by
        intro a u; unfold jExp
        have := two_mul_div_two_mul_pred (-u + 2 * a); have := two_mul_div_two_mul_pred (-u - a)
        have := two_mul_div_two_mul_pred a; have := two_mul_div_two_mul_pred u; nlinarith
      have hexp1 : ∀ a u : ℤ, jExp 1 0 (u - 2 * a + 1) + jExp 2 1 (u + a) = jExp 6 2 a + jExp 3 2 u := by
        intro a u; unfold jExp
        have := two_mul_div_two_mul_pred (u - 2 * a + 1); have := two_mul_div_two_mul_pred (u + a)
        have := two_mul_div_two_mul_pred a; have := two_mul_div_two_mul_pred u; nlinarith
      -- Split `∑_{m, n ∈ [-M, M]} fMN (m, n)` into the 3 classes `(m - n) % 3 = 0, 1, 2`!
      have hsplit3 : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fMN (m, n) =
          (∑ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun p ↦ (p.1 - p.2) % 3 = 0), fMN p) +
          (∑ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun p ↦ (p.1 - p.2) % 3 = 1), fMN p) +
          (∑ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun p ↦ (p.1 - p.2) % 3 = 2), fMN p) := by
        rw [← Finset.sum_product']
        set S := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
        rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ (p.1 - p.2) % 3 = 2),
          ← Finset.sum_filter_add_sum_filter_not (S.filter (fun p ↦ ¬ (p.1 - p.2) % 3 = 2)) (fun p ↦ (p.1 - p.2) % 3 = 0)]
        have h0 : (S.filter (fun p ↦ ¬ (p.1 - p.2) % 3 = 2)).filter (fun p ↦ (p.1 - p.2) % 3 = 0) =
            S.filter (fun p ↦ (p.1 - p.2) % 3 = 0) := by
          ext p; simp only [Finset.mem_filter]; constructor <;> intro h <;>
            [exact ⟨h.1.1, h.2⟩; exact ⟨⟨h.1, by omega⟩, h.2⟩]
        have h1 : (S.filter (fun p ↦ ¬ (p.1 - p.2) % 3 = 2)).filter (fun p ↦ ¬ (p.1 - p.2) % 3 = 0) =
            S.filter (fun p ↦ (p.1 - p.2) % 3 = 1) := by
          ext p; simp only [Finset.mem_filter]; constructor <;> intro h <;>
            [exact ⟨h.1.1, by omega⟩; exact ⟨⟨h.1, by omega⟩, by omega⟩]
        rw [h0, h1]; ring
      -- Class 0 equals `∑_{a, u ∈ [-R, R]} [jExp 6 2 a + jExp 3 2 u = d] * (-3u) * (-1)^a`:
      have hC0 : ∑ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun p ↦ (p.1 - p.2) % 3 = 0), fMN p =
          ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if jExp 6 2 a + jExp 3 2 u = d then
              -(3 * (u : ℚ)) * (if a % 2 = 0 then (1 : ℚ) else -1)
            else 0 := by
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij_ne_zero (fun q _ _ ↦ (-q.2 + 2 * q.1, -q.2 - q.1)) ?_ ?_ ?_ ?_
        · intro q hq _
          simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_filter] at hq ⊢
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro q₁ _ _ q₂ _ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (by omega) (by omega)
        · intro p hp hne
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          dsimp only [fMN] at hne
          by_cases hEq : jExp 1 0 p.1 + jExp 2 1 p.2 = d
          · set a : ℤ := (p.1 - p.2) / 3
            set u : ℤ := -(p.1 + 2 * p.2) / 3
            have hp1 : p.1 = -u + 2 * a := by omega
            have hp2 : p.2 = -u - a := by omega
            have hEq' : jExp 6 2 a + jExp 3 2 u = d := by rw [← hexp0 a u, ← hp1, ← hp2]; exact hEq
            have ha_le : a.natAbs ≤ R := by
              by_contra hgt; have := hbig_a a (by omega); have := hj32_nn u; omega
            have hu_le : u.natAbs ≤ R := by
              by_contra hgt; have := hbig_u u (by omega); have := hj62_nn a; omega
            refine ⟨(a, u), by simp only [Finset.mem_product, Finset.mem_Icc]; omega, ?_,
              Prod.ext hp1.symm hp2.symm⟩
            rw [ite_eq_left hEq']
            rw [ite_eq_left hEq] at hne
            have h1 : (p.1 + 2 * p.2 : ℤ) = -3 * u := by omega
            have h2 : (p.1 + p.2) % 2 = a % 2 := by
              have : p.1 + p.2 = a + 2 * (-u) := by omega
              rw [this, Int.add_mul_emod_self_left]
            rw [h1, h2] at hne; push_cast at hne ⊢
            intro h0; exact hne (by linear_combination h0)
          · rw [ite_eq_right hEq] at hne; exact (hne rfl).elim
        · intro q _ _
          dsimp only [fMN]
          rw [hexp0 q.1 q.2]
          have h1 : (-q.2 + 2 * q.1 + 2 * (-q.2 - q.1) : ℤ) = -3 * q.2 := by ring
          have h2 : (-q.2 + 2 * q.1 + (-q.2 - q.1)) % 2 = q.1 % 2 := by
            have : -q.2 + 2 * q.1 + (-q.2 - q.1) = q.1 + 2 * (-q.2) := by ring
            rw [this, Int.add_mul_emod_self_left]
          rw [h1, h2]
          by_cases hEq : jExp 6 2 q.1 + jExp 3 2 q.2 = d
          · rw [ite_eq_left hEq, ite_eq_left hEq]; push_cast; ring
          · rw [ite_eq_right hEq, ite_eq_right hEq]
      -- Class 1 equals `∑_{a, u ∈ [-R, R]} [jExp 6 2 a + jExp 3 2 u = d] * -(3u + 1) * (-1)^a`:
      have hC1 : ∑ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun p ↦ (p.1 - p.2) % 3 = 1), fMN p =
          ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if jExp 6 2 a + jExp 3 2 u = d then
              -(3 * (u : ℚ) + 1) * (if a % 2 = 0 then (1 : ℚ) else -1)
            else 0 := by
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij_ne_zero (fun q _ _ ↦ (q.2 - 2 * q.1 + 1, q.2 + q.1)) ?_ ?_ ?_ ?_
        · intro q hq _
          simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_filter] at hq ⊢
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro q₁ _ _ q₂ _ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (by omega) (by omega)
        · intro p hp hne
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          dsimp only [fMN] at hne
          by_cases hEq : jExp 1 0 p.1 + jExp 2 1 p.2 = d
          · set a : ℤ := (1 - (p.1 - p.2)) / 3
            set u : ℤ := (p.1 + 2 * p.2 - 1) / 3
            have hp1 : p.1 = u - 2 * a + 1 := by omega
            have hp2 : p.2 = u + a := by omega
            have hEq' : jExp 6 2 a + jExp 3 2 u = d := by rw [← hexp1 a u, ← hp1, ← hp2]; exact hEq
            have ha_le : a.natAbs ≤ R := by
              by_contra hgt; have := hbig_a a (by omega); have := hj32_nn u; omega
            have hu_le : u.natAbs ≤ R := by
              by_contra hgt; have := hbig_u u (by omega); have := hj62_nn a; omega
            refine ⟨(a, u), by simp only [Finset.mem_product, Finset.mem_Icc]; omega, ?_,
              Prod.ext hp1.symm hp2.symm⟩
            rw [ite_eq_left hEq']
            rw [ite_eq_left hEq] at hne
            have h1 : (p.1 + 2 * p.2 : ℤ) = 3 * u + 1 := by omega
            have h2 : (if (p.1 + p.2) % 2 = 0 then (1 : ℚ) else -1) =
                -(if a % 2 = 0 then (1 : ℚ) else -1) := by
              have : p.1 + p.2 = -a + 1 + 2 * u := by omega
              rw [this]
              rcases Int.emod_two_eq_zero_or_one a with ha | ha <;> simp [ha, Int.add_emod]
            rw [h1, h2] at hne; push_cast at hne ⊢
            intro h0; exact hne (by linear_combination h0)
          · rw [ite_eq_right hEq] at hne; exact (hne rfl).elim
        · intro q _ _
          dsimp only [fMN]
          rw [hexp1 q.1 q.2]
          have h1 : (q.2 - 2 * q.1 + 1 + 2 * (q.2 + q.1) : ℤ) = 3 * q.2 + 1 := by ring
          have h2 : (if (q.2 - 2 * q.1 + 1 + (q.2 + q.1)) % 2 = 0 then (1 : ℚ) else -1) =
              -(if q.1 % 2 = 0 then (1 : ℚ) else -1) := by
            have : q.2 - 2 * q.1 + 1 + (q.2 + q.1) = -q.1 + 1 + 2 * q.2 := by ring
            rw [this]
            rcases Int.emod_two_eq_zero_or_one q.1 with ha | ha <;> simp [ha, Int.add_emod]
          rw [h1, h2]
          by_cases hEq : jExp 6 2 q.1 + jExp 3 2 q.2 = d
          · rw [ite_eq_left hEq, ite_eq_left hEq]; push_cast; ring
          · rw [ite_eq_right hEq, ite_eq_right hEq]
      -- Class 2 vanishes by the sign-reversing involution `(m, n) ↦ ((-m + 4n + 2)/3, (2m + n - 1)/3)`:
      have hC2 : ∑ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun p ↦ (p.1 - p.2) % 3 = 2), fMN p = 0 := by
        set S2 := (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun p ↦ (p.1 - p.2) % 3 = 2)
        let inv2 : ℤ × ℤ → ℤ × ℤ := fun p ↦ ((-p.1 + 4 * p.2 + 2) / 3, (2 * p.1 + p.2 - 1) / 3)
        have hinv_prop : ∀ p : ℤ × ℤ, (p.1 - p.2) % 3 = 2 →
            fMN (inv2 p) = -fMN p ∧ inv2 (inv2 p) = p := by
          intro p hp2
          set q := inv2 p
          have hq1 : 3 * q.1 = -p.1 + 4 * p.2 + 2 := by dsimp only [q, inv2]; omega
          have hq2 : 3 * q.2 = 2 * p.1 + p.2 - 1 := by dsimp only [q, inv2]; omega
          have hq_exp : jExp 1 0 q.1 + jExp 2 1 q.2 = jExp 1 0 p.1 + jExp 2 1 p.2 := by
            have h18 : 18 * (jExp 1 0 q.1 + jExp 2 1 q.2) = 18 * (jExp 1 0 p.1 + jExp 2 1 p.2) := by
              unfold jExp
              have e1 := two_mul_div_two_mul_pred q.1; have e2 := two_mul_div_two_mul_pred q.2
              have e3 := two_mul_div_two_mul_pred p.1; have e4 := two_mul_div_two_mul_pred p.2
              linear_combination 9 * e1 + 18 * e2 - 9 * e3 - 18 * e4 +
                (3 * q.1 - p.1 + 4 * p.2 - 1) * hq1 + 2 * (3 * q.2 + 2 * p.1 + p.2 - 1) * hq2
            linarith
          have hq_sum : q.1 + 2 * q.2 = p.1 + 2 * p.2 := by omega
          have hq_par : (if (q.1 + q.2) % 2 = 0 then (1 : ℚ) else -1) =
              -(if (p.1 + p.2) % 2 = 0 then (1 : ℚ) else -1) := by
            have h3 : 3 * (q.1 + q.2) = p.1 + 5 * p.2 + 1 := by omega
            rcases Int.emod_two_eq_zero_or_one (q.1 + q.2) with h1 | h1 <;>
              rcases Int.emod_two_eq_zero_or_one (p.1 + p.2) with h2 | h2 <;>
              (try omega) <;> simp [h1, h2]
          refine ⟨?_, Prod.ext (by dsimp only [inv2]; omega) (by dsimp only [inv2]; omega)⟩
          dsimp only [fMN]; rw [hq_exp, hq_sum, hq_par]
          by_cases hEq : jExp 1 0 p.1 + jExp 2 1 p.2 = d
          · rw [ite_eq_left hEq, ite_eq_left hEq]; ring
          · rw [ite_eq_right hEq, ite_eq_right hEq, neg_zero]
        have hinv_eq : ∑ p ∈ S2, fMN p = -(∑ p ∈ S2, fMN p) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij_ne_zero (fun p _ _ ↦ inv2 p) ?_ ?_ ?_ ?_
          · intro p hp hne
            simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
            by_cases hEq : jExp 1 0 p.1 + jExp 2 1 p.2 = d
            · have hm_le : p.1.natAbs ≤ R := by
                by_contra hgt; have := hbig_m p.1 (by omega); have := hj2_nn p.2; omega
              have hn_le : p.2.natAbs ≤ R := by
                by_contra hgt; have := hbig_n p.2 (by omega); have := hj1_nn p.1; omega
              dsimp only [inv2]; exact ⟨⟨by omega, by omega⟩, by omega⟩
            · dsimp only [fMN] at hne; rw [ite_eq_right hEq] at hne; exact (hne rfl).elim
          · intro p₁ hp₁ _ p₂ hp₂ _ h
            simp only [S2, Finset.mem_filter] at hp₁ hp₂
            have h1 := (hinv_prop p₁ hp₁.2).2; have h2 := (hinv_prop p₂ hp₂.2).2
            rw [← h1, ← h2, h]
          · intro p hp hne
            simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
            by_cases hEq : jExp 1 0 p.1 + jExp 2 1 p.2 = d
            · have hm_le : p.1.natAbs ≤ R := by
                by_contra hgt; have := hbig_m p.1 (by omega); have := hj2_nn p.2; omega
              have hn_le : p.2.natAbs ≤ R := by
                by_contra hgt; have := hbig_n p.2 (by omega); have := hj1_nn p.1; omega
              obtain ⟨hf, hi⟩ := hinv_prop p hp.2
              refine ⟨inv2 p, by simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, inv2]; exact ⟨⟨by omega, by omega⟩, by omega⟩,
                by intro h0; rw [hf] at h0; exact hne h0, hi⟩
            · dsimp only [fMN] at hne; rw [ite_eq_right hEq] at hne; exact (hne rfl).elim
          · intro p hp _
            simp only [S2, Finset.mem_filter] at hp
            exact ((hinv_prop p hp.2).1).symm ▸ (neg_neg (fMN p)).symm
        linarith
      -- Combine Class 0 + Class 1 + Class 2:
      have hRHS_eq : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (if jExp 1 0 m + jExp 2 1 n = d then
            ((m + 2 * n : ℤ) : ℚ) * (if (m + n) % 2 = 0 then (1 : ℚ) else -1)
          else 0) =
          ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if jExp 6 2 a + jExp 3 2 u = d then
              -((6 * (u : ℚ) + 1) * (if a % 2 = 0 then (1 : ℚ) else -1))
            else 0 := by
        change ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fMN (m, n) = _
        rw [hsplit3, hC0, hC1, hC2, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hEq : jExp 6 2 a + jExp 3 2 u = d
        · rw [ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq]; ring
        · rw [ite_eq_right hEq, ite_eq_right hEq, ite_eq_right hEq, add_zero]
      exact hRHS_eq.symm
  -- Cancel `-toLSQ (eulerProdPow ℤ 2)` (nonzero unit!)
  rw [hcube1, hphi_j] at hmain
  have hprod_lsq : toLSQ (eulerProdPow ℤ 2) *
      (toLSQ (eulerProd ℤ) * toLSQ (negSubst ℤ (ramanujanPhi ℤ)) ^ 2) =
      toLSQ (eulerProd ℤ) ^ 3 * toLSQ (negSubst ℤ (ramanujanPhi ℤ)) := by
    have h := congrArg toLSQ hprod
    simpa only [map_mul, map_pow] using h
  have hne : toLSQ (eulerProdPow ℤ 2) ≠ 0 := by
    intro h0
    have hc := congrArg (fun x : LSQ ↦ x.coeff 0) h0
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, coeff_toLSQ_ofNat, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_eulerProdPow ℤ (by decide : (2 : ℕ) ≠ 0), Int.cast_one, HahnSeries.coeff_zero] at hc
    norm_num at hc
  have hdiff : toLSQ (eulerProdPow ℤ 2) *
      (lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one -
        toLSQ (eulerProd ℤ) * toLSQ (negSubst ℤ (ramanujanPhi ℤ)) ^ 2) = 0 := by
    linear_combination -hmain - hprod_lsq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)

end QuintupleDeriv

/-! ### Section 2: Unified `(k, m) ↔ (U, V)` Bijection for `e₀ e₁`, `W`, and `3 S + 4 e₀ e₁` -/

section BasisIdentities

/-- Unified bilinear identity for `e₀ = j(-q⁵; q⁶)` and `e₁ = q² j(-q⁸; q⁶)` via
`(U, V) = (k + m + 1, k - m)` (`U + V = 2k + 1` odd, `(3k² + 2k) + (3m² + 5m + 2) = jExp 3 2 U + jExp 3 0 V`):
- `e₀ * e₁ = ψ(q³) * f(q, q²)`,
- `W = e₀' e₁ - e₀ e₁' = (q; q)_∞ * (q³; q³)³_∞`,
- `3 S + 4 e₀ e₁ = ψ(q³) * ∑_{U ∈ ℤ} (6U + 1) q^{jExp 3 2 U}`. -/
lemma basis_bijection_triple :
    let e₀ := jTheta (-1) 5 6 (by omega)
    let e₁ := qPow 2 * jTheta (-1) 8 6 (by omega)
    let e₀' := 2 * jThetaDeriv (-1) 5 6 (by omega)
    let e₁' := qPow 2 * (jTheta (-1) 8 6 (by omega) + 2 * jThetaDeriv (-1) 8 6 (by omega))
    e₀ * e₁ = toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) * toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) ∧
    e₀' * e₁ - e₀ * e₁' = toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 3)) ^ 3 ∧
    3 * (e₀' * e₁ + e₀ * e₁') + 4 * (e₀ * e₁) =
      toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) *
        lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one := by
  have hexp_km : ∀ k m : ℤ, jExp 6 5 k + (jExp 6 8 m + 2) = jExp 3 2 (k + m + 1) + jExp 3 0 (k - m) := by
    intro k m; unfold jExp
    have := two_mul_div_two_mul_pred k; have := two_mul_div_two_mul_pred m
    have := two_mul_div_two_mul_pred (k + m + 1); have := two_mul_div_two_mul_pred (k - m); nlinarith
  have hk_nn : ∀ k : ℤ, 0 ≤ jExp 6 5 k := fun k ↦ by
    unfold jExp; have := two_mul_div_two_mul_pred k
    rcases lt_trichotomy k 0 with h1 | rfl | h1
    · nlinarith [show k ≤ -1 by omega]
    · norm_num
    · nlinarith
  have hm_nn : ∀ m : ℤ, 0 ≤ jExp 6 8 m + 2 := fun m ↦ by
    unfold jExp; have := two_mul_div_two_mul_pred m
    rcases le_or_gt m (-2) with h1 | h1
    · nlinarith
    · rcases le_or_gt 0 m with h2 | h2
      · nlinarith
      · have : m = -1 := by omega
        subst this; norm_num
  have hU_nn : ∀ U : ℤ, 0 ≤ jExp 3 2 U := fun U ↦ by
    unfold jExp; have := two_mul_div_two_mul_pred U
    rcases lt_trichotomy U 0 with h1 | rfl | h1
    · nlinarith [show U ≤ -1 by omega]
    · norm_num
    · nlinarith
  have hV_nn : ∀ V : ℤ, 0 ≤ jExp 3 0 V := fun V ↦ by
    unfold jExp; have := two_mul_div_two_mul_pred V
    have : 0 ≤ V * (V - 1) := by rcases le_or_gt V 0 with h1 | h1 <;> nlinarith
    omega
  have hzC2 : (2 : LSQ) = zC 2 := by rw [show (2 : ℤ) = 1 + 1 by rfl, zC_add, zC_one]; ring
  have hzC3 : (3 : LSQ) = zC 3 := by rw [show (3 : ℤ) = 2 + 1 by rfl, zC_add, ← hzC2, zC_one]; ring
  have hzC4 : (4 : LSQ) = zC 4 := by rw [show (4 : ℤ) = 3 + 1 by rfl, zC_add, ← hzC3, zC_one]; ring
  -- Unified master coefficient identity with `ℤ` scalars `c₁, c₂, c₃`:
  have hmaster : ∀ (c₁ c₂ c₃ : ℤ) (d : ℤ),
      (zC c₁ * (jTheta (-1) 5 6 (by omega) * (qPow 2 * jTheta (-1) 8 6 (by omega))) +
       zC c₂ * ((2 * jThetaDeriv (-1) 5 6 (by omega)) * (qPow 2 * jTheta (-1) 8 6 (by omega))) +
       zC c₃ * (jTheta (-1) 5 6 (by omega) * (qPow 2 * (jTheta (-1) 8 6 (by omega) +
         2 * jThetaDeriv (-1) 8 6 (by omega))))).coeff d =
      if d < 0 then 0 else
        let R : ℕ := 2 * d.natAbs + 10
        ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d then
            ((c₁ + c₂ * (U + V - 1) + c₃ * (U - V) : ℤ) : ℚ)
          else 0 := by
    intro c₁ c₂ c₃ d
    set e₀ := jTheta (-1) 5 6 (by omega)
    set e₁ := qPow 2 * jTheta (-1) 8 6 (by omega)
    set e₀' := 2 * jThetaDeriv (-1) 5 6 (by omega)
    set e₁' := qPow 2 * (jTheta (-1) 8 6 (by omega) + 2 * jThetaDeriv (-1) 8 6 (by omega))
    have hlow_j : ∀ (a : ℤ), (∀ n : ℤ, 0 ≤ jExp 6 a n) → ∀ e < 0,
        (jTheta (-1) a 6 (by omega)).coeff e = 0 ∧ (jThetaDeriv (-1) a 6 (by omega)).coeff e = 0 := by
      intro a hnn e he
      refine ⟨?_, ?_⟩
      · unfold jTheta
        rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta (-1) a (by omega)) (M := 0) (fun k _ ↦ by
          rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow, ite_eq_right (by have := hnn k; omega)])]
        simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, neg_neg,
          zSignPow_one_base, one_mul, coeff_qPow]
        exact ite_eq_right (by have := hnn 0; omega)
      · unfold jThetaDeriv
        rw [coeff_lsSum_eq_Icc (isSummableLS_jThetaDeriv (-1) a (by omega)) (M := 0) (fun k _ ↦ by
          rw [neg_neg, zSignPow_one_base, mul_one, coeff_zC_mul, coeff_qPow,
            ite_eq_right (by have := hnn k; omega), mul_zero])]
        simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, neg_neg,
          zSignPow_one_base, mul_one, coeff_zC_mul, coeff_qPow]
        rw [ite_eq_right (by have := hnn 0; omega), mul_zero]
    have he₀_low : ∀ e < 0, e₀.coeff e = 0 := fun e he ↦ (hlow_j 5 hk_nn e he).1
    have he₀'_low : ∀ e < 0, e₀'.coeff e = 0 := fun e he ↦ by
      dsimp only [e₀']; rw [hzC2, coeff_zC_mul, (hlow_j 5 hk_nn e he).2, mul_zero]
    have hlow8 : ∀ e < 0, (jTheta (-1) 8 6 (by omega)).coeff (e - 2) = 0 ∧
        (jThetaDeriv (-1) 8 6 (by omega)).coeff (e - 2) = 0 := fun e he ↦ by
      refine ⟨?_, ?_⟩
      · unfold jTheta
        rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta (-1) 8 (by omega)) (M := 0) (fun m _ ↦ by
          rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow, ite_eq_right (by have := hm_nn m; omega)])]
        simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, neg_neg,
          zSignPow_one_base, one_mul, coeff_qPow]
        exact ite_eq_right (by have := hm_nn 0; omega)
      · unfold jThetaDeriv
        rw [coeff_lsSum_eq_Icc (isSummableLS_jThetaDeriv (-1) 8 (by omega)) (M := 0) (fun m _ ↦ by
          rw [neg_neg, zSignPow_one_base, mul_one, coeff_zC_mul, coeff_qPow,
            ite_eq_right (by have := hm_nn m; omega), mul_zero])]
        simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, neg_neg,
          zSignPow_one_base, mul_one, coeff_zC_mul, coeff_qPow]
        rw [ite_eq_right (by have := hm_nn 0; omega), mul_zero]
    have he₁_low : ∀ e < 0, e₁.coeff e = 0 := fun e he ↦ by
      dsimp only [e₁]; rw [coeff_qPow_mul, (hlow8 e he).1]
    have he₁'_low : ∀ e < 0, e₁'.coeff e = 0 := fun e he ↦ by
      dsimp only [e₁']
      rw [coeff_qPow_mul, HahnSeries.coeff_add, hzC2, coeff_zC_mul,
        (hlow8 e he).1, (hlow8 e he).2, mul_zero, add_zero]
    by_cases hd0 : d < 0
    · rw [ite_eq_left hd0, HahnSeries.coeff_add, HahnSeries.coeff_add,
        coeff_zC_mul, coeff_zC_mul, coeff_zC_mul,
        coeff_mul_eq_sum_Icc e₀ e₁ he₀_low he₁_low,
        coeff_mul_eq_sum_Icc e₀' e₁ he₀'_low he₁_low,
        coeff_mul_eq_sum_Icc e₀ e₁' he₀_low he₁'_low]
      simp [Finset.Icc_eq_empty (by omega : ¬ (0 ≤ d))]
    · rw [ite_eq_right hd0]
      push Not at hd0
      set R : ℕ := 2 * d.natAbs + 10
      have hRd : (R : ℤ) = 2 * d + 10 := by omega
      have hbig_quad : ∀ (Q a c x : ℤ), 3 ≤ Q → |a| ≤ 8 → 0 ≤ c → (R : ℤ) < x.natAbs → d < jExp Q a x + c := by
        intro Q a c x hQ ha hc hx; unfold jExp; have := two_mul_div_two_mul_pred x
        have ha1 : -8 ≤ a ∧ a ≤ 8 := abs_le.mp ha
        have hxx : 0 ≤ x * (x - 1) / 2 := by
          have : 0 ≤ x * (x - 1) := by rcases le_or_gt x 0 with h | h <;> nlinarith
          omega
        have h3Q : 3 * (x * (x - 1) / 2) ≤ Q * (x * (x - 1) / 2) := mul_le_mul_of_nonneg_right hQ hxx
        rcases le_or_gt x 0 with h | h
        · have : x ≤ -(R : ℤ) - 1 := by omega
          nlinarith
        · have : (R : ℤ) + 1 ≤ x := by omega
          nlinarith
      have hbig_k : ∀ k : ℤ, (R : ℤ) < k.natAbs → d < jExp 6 5 k := fun k hk ↦ by
        simpa only [add_zero] using hbig_quad 6 5 0 k (by omega) (by norm_num) (by omega) hk
      have hbig_m : ∀ m : ℤ, (R : ℤ) < m.natAbs → d < jExp 6 8 m + 2 := fun m hm ↦
        hbig_quad 6 8 2 m (by omega) (by norm_num) (by omega) hm
      have hbig_U : ∀ U : ℤ, (R : ℤ) < U.natAbs → d < jExp 3 2 U := fun U hU ↦ by
        simpa only [add_zero] using hbig_quad 3 2 0 U (by omega) (by norm_num) (by omega) hU
      have hbig_V : ∀ V : ℤ, (R : ℤ) < V.natAbs → d < jExp 3 0 V := fun V hV ↦ by
        simpa only [add_zero] using hbig_quad 3 0 0 V (by omega) (by norm_num) (by omega) hV
      have he₀_c : ∀ a ∈ Finset.Icc (0 : ℤ) d,
          e₀.coeff a = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 5 k = a then (1 : ℚ) else 0 := by
        intro a ha; simp only [Finset.mem_Icc] at ha
        dsimp only [e₀]; unfold jTheta
        rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta (-1) 5 (by omega)) (M := R) (fun k hk ↦ by
          rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow,
            ite_eq_right (by have := hbig_k k (by omega); omega)])]
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow]
      have he₀'_c : ∀ a ∈ Finset.Icc (0 : ℤ) d,
          e₀'.coeff a = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 5 k = a then ((2 * k : ℤ) : ℚ) else 0 := by
        intro a ha; simp only [Finset.mem_Icc] at ha
        dsimp only [e₀']; rw [hzC2, coeff_zC_mul]
        unfold jThetaDeriv
        rw [coeff_lsSum_eq_Icc (isSummableLS_jThetaDeriv (-1) 5 (by omega)) (M := R) (fun k hk ↦ by
          rw [neg_neg, zSignPow_one_base, mul_one, coeff_zC_mul, coeff_qPow,
            ite_eq_right (by have := hbig_k k (by omega); omega), mul_zero]),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [neg_neg, zSignPow_one_base, mul_one, coeff_zC_mul, coeff_qPow]
          by_cases hEq : jExp 6 5 k = a <;> simp [hEq]
      have he₁_c : ∀ b ∈ Finset.Icc (0 : ℤ) d,
          e₁.coeff b = ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 8 m + 2 = b then (1 : ℚ) else 0 := by
        intro b hb; simp only [Finset.mem_Icc] at hb
        dsimp only [e₁]; rw [coeff_qPow_mul]; unfold jTheta
        rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta (-1) 8 (by omega)) (M := R) (fun m hm ↦ by
          rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow,
            ite_eq_right (by have := hbig_m m (by omega); omega)])]
        refine Finset.sum_congr rfl fun m _ ↦ by
          rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow]
          have hiff : jExp 6 8 m = b - 2 ↔ jExp 6 8 m + 2 = b := by omega
          by_cases hEq : jExp 6 8 m + 2 = b <;> simp [hiff, hEq]
      have he₁'_c : ∀ b ∈ Finset.Icc (0 : ℤ) d,
          e₁'.coeff b = ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 8 m + 2 = b then ((2 * m + 1 : ℤ) : ℚ) else 0 := by
        intro b hb
        have h1 : (jTheta (-1) 8 6 (by omega)).coeff (b - 2) =
            ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 8 m + 2 = b then (1 : ℚ) else 0 := by
          simpa only [e₁, coeff_qPow_mul] using he₁_c b hb
        simp only [Finset.mem_Icc] at hb
        dsimp only [e₁']
        rw [coeff_qPow_mul, HahnSeries.coeff_add, hzC2, coeff_zC_mul]
        have h2 : (jThetaDeriv (-1) 8 6 (by omega)).coeff (b - 2) =
            ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 8 m + 2 = b then (m : ℚ) else 0 := by
          unfold jThetaDeriv
          rw [coeff_lsSum_eq_Icc (isSummableLS_jThetaDeriv (-1) 8 (by omega)) (M := R) (fun m hm ↦ by
            rw [neg_neg, zSignPow_one_base, mul_one, coeff_zC_mul, coeff_qPow,
              ite_eq_right (by have := hbig_m m (by omega); omega), mul_zero])]
          refine Finset.sum_congr rfl fun m _ ↦ by
            rw [neg_neg, zSignPow_one_base, mul_one, coeff_zC_mul, coeff_qPow]
            have hiff : jExp 6 8 m = b - 2 ↔ jExp 6 8 m + 2 = b := by omega
            by_cases hEq : jExp 6 8 m + 2 = b <;> simp [hiff, hEq]
        rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by
          by_cases hEq : jExp 6 8 m + 2 = b
          · simp only [hEq, ↓reduceIte]; push_cast; ring
          · simp [hEq]
      -- Helper to collapse a product `A * B` into a double sum over `k, m ∈ [-R, R]`:
      have hprod_km : ∀ (A B : LSQ) (wA wB : ℤ → ℚ),
          (∀ e < 0, A.coeff e = 0) → (∀ e < 0, B.coeff e = 0) →
          (∀ a ∈ Finset.Icc (0 : ℤ) d, A.coeff a = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 5 k = a then wA k else 0) →
          (∀ b ∈ Finset.Icc (0 : ℤ) d, B.coeff b = ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 8 m + 2 = b then wB m else 0) →
          (A * B).coeff d =
            ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
              if jExp 6 5 k + (jExp 6 8 m + 2) = d then wA k * wB m else 0 := by
        intro A B wA wB hAl hBl hAc hBc
        rw [coeff_mul_eq_sum_Icc A B hAl hBl, sub_zero]
        calc ∑ a ∈ Finset.Icc (0 : ℤ) d, A.coeff a * B.coeff (d - a)
            = ∑ a ∈ Finset.Icc (0 : ℤ) d,
                ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
                  if jExp 6 5 k = a ∧ jExp 6 8 m + 2 = d - a then wA k * wB m else 0 := by
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              have hda : d - a ∈ Finset.Icc (0 : ℤ) d := by
                simp only [Finset.mem_Icc] at ha ⊢; omega
              rw [hAc a ha, hBc (d - a) hda, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              by_cases h1 : jExp 6 5 k = a <;> by_cases h2 : jExp 6 8 m + 2 = d - a <;>
                simp [h1, h2]
          _ = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
                ∑ a ∈ Finset.Icc (0 : ℤ) d,
                  if jExp 6 5 k = a ∧ jExp 6 8 m + 2 = d - a then wA k * wB m else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
              by_cases hEq : jExp 6 5 k + (jExp 6 8 m + 2) = d
              · rw [ite_eq_left hEq]
                have hmem : jExp 6 5 k ∈ Finset.Icc (0 : ℤ) d := by
                  simp only [Finset.mem_Icc]; have := hk_nn k; have := hm_nn m; omega
                rw [Finset.sum_eq_single (jExp 6 5 k)]
                · rw [ite_eq_left ⟨rfl, by omega⟩]
                · intro a _ hne; rw [ite_eq_right (fun h ↦ hne h.1.symm)]
                · intro hnm; exact (hnm hmem).elim
              · rw [ite_eq_right hEq]
                refine Finset.sum_eq_zero fun a _ ↦ ?_
                rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact hEq (by omega)
      have hp1 := hprod_km e₀ e₁ (fun _ ↦ 1) (fun _ ↦ 1) he₀_low he₁_low he₀_c he₁_c
      have hp2 := hprod_km e₀' e₁ (fun k ↦ ((2 * k : ℤ) : ℚ)) (fun _ ↦ 1) he₀'_low he₁_low he₀'_c he₁_c
      have hp3 := hprod_km e₀ e₁' (fun _ ↦ 1) (fun m ↦ ((2 * m + 1 : ℤ) : ℚ)) he₀_low he₁'_low he₀_c he₁'_c
      have hLHS_km : (zC c₁ * (e₀ * e₁) + zC c₂ * (e₀' * e₁) + zC c₃ * (e₀ * e₁')).coeff d =
          ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if jExp 6 5 k + (jExp 6 8 m + 2) = d then
              ((c₁ + c₂ * (2 * k) + c₃ * (2 * m + 1) : ℤ) : ℚ)
            else 0 := by
        rw [HahnSeries.coeff_add, HahnSeries.coeff_add,
          coeff_zC_mul, coeff_zC_mul, coeff_zC_mul, hp1, hp2, hp3,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hEq : jExp 6 5 k + (jExp 6 8 m + 2) = d
        · simp only [hEq, ↓reduceIte]; push_cast; ring
        · simp [hEq]
      rw [hLHS_km, ← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (p.1 + p.2 + 1, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro p hp hne
        by_cases hEq : jExp 6 5 p.1 + (jExp 6 8 p.2 + 2) = d
        · have hEq' : jExp 3 2 (p.1 + p.2 + 1) + jExp 3 0 (p.1 - p.2) = d := by
            rw [← hexp_km p.1 p.2]; exact hEq
          have hU_le : (p.1 + p.2 + 1).natAbs ≤ R := by
            by_contra hgt; have := hbig_U (p.1 + p.2 + 1) (by omega); have := hV_nn (p.1 - p.2); omega
          have hV_le : (p.1 - p.2).natAbs ≤ R := by
            by_contra hgt; have := hbig_V (p.1 - p.2) (by omega); have := hU_nn (p.1 + p.2 + 1); omega
          simp only [Finset.mem_product, Finset.mem_Icc]; omega
        · rw [ite_eq_right hEq] at hne; exact (hne rfl).elim
      · intro p₁ _ _ p₂ _ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (by omega) (by omega)
      · intro q hq hne
        by_cases hcond : (q.1 + q.2) % 2 ≠ 0 ∧ jExp 3 2 q.1 + jExp 3 0 q.2 = d
        · set k : ℤ := (q.1 + q.2 - 1) / 2
          set m : ℤ := (q.1 - q.2 - 1) / 2
          have hq1 : k + m + 1 = q.1 := by omega
          have hq2 : k - m = q.2 := by omega
          have hEq : jExp 6 5 k + (jExp 6 8 m + 2) = d := by
            rw [hexp_km k m, hq1, hq2]; exact hcond.2
          have hk_le : k.natAbs ≤ R := by
            by_contra hgt; have := hbig_k k (by omega); have := hm_nn m; omega
          have hm_le : m.natAbs ≤ R := by
            by_contra hgt; have := hbig_m m (by omega); have := hk_nn k; omega
          refine ⟨(k, m), by simp only [Finset.mem_product, Finset.mem_Icc]; omega, ?_,
            Prod.ext hq1 hq2⟩
          rw [ite_eq_left hEq]
          rw [ite_eq_left hcond] at hne
          have h2k : 2 * k = q.1 + q.2 - 1 := by omega
          have h2m : 2 * m + 1 = q.1 - q.2 := by omega
          rwa [h2k, h2m]
        · rw [ite_eq_right hcond] at hne; exact (hne rfl).elim
      · intro p _ _
        have hodd : ((p.1 + p.2 + 1) + (p.1 - p.2)) % 2 ≠ 0 := by omega
        have h2k : (p.1 + p.2 + 1) + (p.1 - p.2) - 1 = 2 * p.1 := by ring
        have h2m : (p.1 + p.2 + 1) - (p.1 - p.2) = 2 * p.2 + 1 := by ring
        rw [hexp_km p.1 p.2, h2k, h2m]
        by_cases hEq : jExp 3 2 (p.1 + p.2 + 1) + jExp 3 0 (p.1 - p.2) = d
        · rw [ite_eq_left hEq, ite_eq_left ⟨hodd, hEq⟩]
        · rw [ite_eq_right hEq, ite_eq_right (fun h ↦ hEq h.2)]
  -- Helper lemmas for the `V`-sum over `V ∈ [-R, R]` with `(U + V) % 2 ≠ 0`:
  have hj30_symm : ∀ V : ℤ, jExp 3 0 (1 - V) = jExp 3 0 V := fun V ↦ by
    unfold jExp
    have h1 := two_mul_div_two_mul_pred (1 - V)
    have h2 := two_mul_div_two_mul_pred V
    have hmul : (1 - V) * (1 - V - 1) = V * (V - 1) := by ring
    omega
  -- General `V ↦ 1 - V` reindexing lemma for `jExp 3 0 V = b` on `Icc (-R) R`:
  have hsum_one_sub : ∀ (R : ℕ) (b : ℤ) (hbig : ∀ V : ℤ, (R : ℤ) < V.natAbs → b < jExp 3 0 V)
      (f g : ℤ → ℚ) (hf : ∀ V, jExp 3 0 V ≠ b → f V = 0) (hg : ∀ V, jExp 3 0 V ≠ b → g V = 0)
      (hfg : ∀ V, f V = g (1 - V)),
      ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), f V = ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), g V := by
    intro R b hbig f g hf hg hfg
    refine Finset.sum_bij_ne_zero (fun V _ _ ↦ 1 - V) ?_ (fun _ _ _ _ _ _ h ↦ by omega) ?_ (fun V _ _ ↦ hfg V)
    · intro V _ hne
      have heq : jExp 3 0 V = b := by by_contra h; exact hne (hf V h)
      have hle : (1 - V).natAbs ≤ R := by
        by_contra hgt; have := hbig (1 - V) (by omega); rw [hj30_symm] at this; omega
      simp only [Finset.mem_Icc]; omega
    · intro V _ hne
      have heq : jExp 3 0 V = b := by by_contra h; exact hne (hg V h)
      have hle : (1 - V).natAbs ≤ R := by
        by_contra hgt; have := hbig (1 - V) (by omega); rw [hj30_symm] at this; omega
      refine ⟨1 - V, by simp only [Finset.mem_Icc]; omega, ?_, by ring⟩
      rw [hfg (1 - V), show 1 - (1 - V) = V by ring]; exact hne
  have hpsi3_coeff : ∀ (d : ℤ), 0 ≤ d →
      let R : ℕ := 2 * d.natAbs + 10
      ∀ (U b : ℤ), 0 ≤ b → b ≤ d →
        ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          (if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then (1 : ℚ) else 0) =
        (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide))).coeff b := by
    intro d hd0 R U b hb0 hbd
    have hpsi_j : 2 * toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) = jTheta (-1) 0 3 (by omega) :=
      (jTheta_psi (k := 3) (by decide)).symm
    have hRd : (R : ℤ) = 2 * d + 10 := by omega
    have hbig_V : ∀ V : ℤ, (R : ℤ) < V.natAbs → b < jExp 3 0 V := fun V hV ↦ by
      unfold jExp; have := two_mul_div_two_mul_pred V
      rcases le_or_gt V 0 with h | h
      · have : V ≤ -(R : ℤ) - 1 := by omega
        nlinarith
      · have : (R : ℤ) + 1 ≤ V := by omega
        nlinarith
    have h2psi : 2 * (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide))).coeff b =
        ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 3 0 V = b then (1 : ℚ) else 0 := by
      have hc := congrArg (fun x : LSQ ↦ x.coeff b) hpsi_j
      rw [hzC2, coeff_zC_mul] at hc
      rw [show ((2 : ℤ) : ℚ) = (2 : ℚ) by norm_num] at hc
      rw [hc]; unfold jTheta
      rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta (-1) 0 (by omega)) (M := R) (fun V hV ↦ by
        rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow,
          ite_eq_right (by have := hbig_V V (by omega); omega)])]
      refine Finset.sum_congr rfl fun V _ ↦ by rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow]
    have hsplit_V : ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (if jExp 3 0 V = b then (1 : ℚ) else 0) =
        (∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then (1 : ℚ) else 0) +
        (∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if (U + V) % 2 = 0 ∧ jExp 3 0 V = b then (1 : ℚ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun V _ ↦ by
        by_cases hp : (U + V) % 2 = 0 <;> by_cases he : jExp 3 0 V = b <;> simp [hp, he]
    have hswap_V := hsum_one_sub R b hbig_V
      (fun V ↦ if (U + V) % 2 = 0 ∧ jExp 3 0 V = b then (1 : ℚ) else 0)
      (fun V ↦ if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then (1 : ℚ) else 0)
      (fun V h ↦ by simp [h]) (fun V h ↦ by simp [h]) (fun V ↦ by
        rw [hj30_symm]; have : (U + (1 - V)) % 2 ≠ 0 ↔ (U + V) % 2 = 0 := by omega
        by_cases hp : (U + V) % 2 = 0 <;> by_cases he : jExp 3 0 V = b <;> simp [this, hp, he])
    linarith
  have hcube3_coeff : ∀ (d : ℤ), 0 ≤ d →
      let R : ℕ := 2 * d.natAbs + 10
      ∀ (U b : ℤ), 0 ≤ b → b ≤ d →
        ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          (if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then ((2 * V - 1 : ℤ) : ℚ) else 0) =
        (if U % 2 = 0 then (1 : ℚ) else -1) * ((toLSQ (eulerProdPow ℤ 3)) ^ 3).coeff b := by
    intro d hd0 R U b hb0 hbd
    have hRd : (R : ℤ) = 2 * d + 10 := by omega
    have hbig_V : ∀ V : ℤ, (R : ℤ) < V.natAbs → b < jExp 3 0 V := fun V hV ↦ by
      unfold jExp; have := two_mul_div_two_mul_pred V
      rcases le_or_gt V 0 with h | h
      · have : V ≤ -(R : ℤ) - 1 := by omega
        nlinarith
      · have : (R : ℤ) + 1 ≤ V := by omega
        nlinarith
    have h1 : ((toLSQ (eulerProdPow ℤ 3)) ^ 3).coeff b =
        ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if jExp 3 0 V = b then ((V - 1 : ℤ) : ℚ) * (if (V - 1) % 2 = 0 then (1 : ℚ) else -1) else 0 := by
      rw [← jThetaDeriv_one_three_three]; unfold jThetaDeriv
      have hexp33 : ∀ k : ℤ, jExp 3 3 k = jExp 3 0 (k + 1) := fun k ↦ by
        unfold jExp; have := two_mul_div_two_mul_pred k; have := two_mul_div_two_mul_pred (k + 1)
        have : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by ring
        omega
      rw [coeff_lsSum_eq_Icc (isSummableLS_jThetaDeriv 1 3 (by omega)) (M := R + 1) (fun k hk ↦ by
        rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_qPow_zero' (-1) k _ b
          (by rw [hexp33]; have := hbig_V (k + 1) (by omega); omega), mul_zero])]
      refine Finset.sum_bij_ne_zero (fun k _ _ ↦ k + 1) ?_ (fun _ _ _ _ _ _ h ↦ by omega) ?_ ?_
      · intro k _ hne
        rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_mul, coeff_qPow, hexp33] at hne
        by_cases hEq : jExp 3 0 (k + 1) = b
        · have hle : (k + 1).natAbs ≤ R := by by_contra hgt; have := hbig_V (k + 1) (by omega); omega
          simp only [Finset.mem_Icc]; omega
        · rw [ite_eq_right hEq, mul_zero, mul_zero] at hne; exact (hne rfl).elim
      · intro V _ hne
        by_cases hEq : jExp 3 0 V = b
        · have hVle : V.natAbs ≤ R := by by_contra hgt; have := hbig_V V (by omega); omega
          refine ⟨V - 1, by simp only [Finset.mem_Icc]; omega, ?_, by ring⟩
          rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_mul, coeff_qPow, hexp33,
            show V - 1 + 1 = V by ring, ite_eq_left hEq, mul_one]
          rw [ite_eq_left hEq] at hne; simpa only [Int.cast_neg, Int.cast_one] using hne
        · rw [ite_eq_right hEq] at hne; exact (hne rfl).elim
      · intro k _ _
        rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_mul, coeff_qPow, hexp33, show k + 1 - 1 = k by ring]
        by_cases hEq : jExp 3 0 (k + 1) = b <;> simp [hEq]
    have h2 : ((toLSQ (eulerProdPow ℤ 3)) ^ 3).coeff b =
        ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if jExp 3 0 V = b then (V : ℚ) * (if (V - 1) % 2 = 0 then (1 : ℚ) else -1) else 0 := by
      rw [h1]
      exact hsum_one_sub R b hbig_V
        (fun V ↦ if jExp 3 0 V = b then ((V - 1 : ℤ) : ℚ) * (if (V - 1) % 2 = 0 then (1 : ℚ) else -1) else 0)
        (fun V ↦ if jExp 3 0 V = b then (V : ℚ) * (if (V - 1) % 2 = 0 then (1 : ℚ) else -1) else 0)
        (fun V h ↦ by simp [h]) (fun V h ↦ by simp [h]) (fun V ↦ by
          rw [hj30_symm]
          have hpar : (if (1 - V - 1) % 2 = 0 then (1 : ℚ) else -1) =
              -(if (V - 1) % 2 = 0 then (1 : ℚ) else -1) := by
            rcases Int.emod_two_eq_zero_or_one V with hV | hV <;>
              simp [Int.sub_emod, hV]
          by_cases hEq : jExp 3 0 V = b
          · rw [ite_eq_left hEq, ite_eq_left hEq, hpar]; push_cast; ring
          · rw [ite_eq_right hEq, ite_eq_right hEq])
    have h2cube : 2 * ((toLSQ (eulerProdPow ℤ 3)) ^ 3).coeff b =
        ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if jExp 3 0 V = b then ((2 * V - 1 : ℤ) : ℚ) * (if (V - 1) % 2 = 0 then (1 : ℚ) else -1) else 0 := by
      have hadd := congrArg₂ (· + ·) h1 h2
      rw [← two_mul, ← Finset.sum_add_distrib] at hadd
      rw [hadd]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      by_cases hEq : jExp 3 0 V = b
      · rw [ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq]; push_cast; ring
      · rw [ite_eq_right hEq, ite_eq_right hEq, ite_eq_right hEq, add_zero]
    have hsplit : (if U % 2 = 0 then (1 : ℚ) else -1) * (2 * ((toLSQ (eulerProdPow ℤ 3)) ^ 3).coeff b) =
        (∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then ((2 * V - 1 : ℤ) : ℚ) else 0) +
        (∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if (U + V) % 2 = 0 ∧ jExp 3 0 V = b then -((2 * V - 1 : ℤ) : ℚ) else 0) := by
      rw [h2cube, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      by_cases hEq : jExp 3 0 V = b
      · rcases Int.emod_two_eq_zero_or_one U with hU | hU <;>
          rcases Int.emod_two_eq_zero_or_one V with hV | hV <;>
          simp [hEq, hU, hV, Int.add_emod, Int.sub_emod]
      · simp [hEq]
    have hswap := hsum_one_sub R b hbig_V
      (fun V ↦ if (U + V) % 2 = 0 ∧ jExp 3 0 V = b then -((2 * V - 1 : ℤ) : ℚ) else 0)
      (fun V ↦ if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then ((2 * V - 1 : ℤ) : ℚ) else 0)
      (fun V h ↦ by simp [h]) (fun V h ↦ by simp [h]) (fun V ↦ by
        rw [hj30_symm]; have : (U + (1 - V)) % 2 ≠ 0 ↔ (U + V) % 2 = 0 := by omega
        by_cases hp : (U + V) % 2 = 0 <;> by_cases he : jExp 3 0 V = b
        · simp only [this, hp, he, and_self, ↓reduceIte]; push_cast; ring
        · simp [this, hp, he]
        · simp [this, hp, he]
        · simp [this, hp, he])
    linarith
  -- Helper: collapse a double sum `∑ U, ∑ V` with `jExp 3 2 U + jExp 3 0 V = d` into a Cauchy product `(A * B).coeff d`:
  have hcollapse_UV : ∀ (A B : LSQ) (wU : ℤ → ℚ) (wUV : ℤ → ℤ → ℚ)
      (hAl : ∀ e < 0, A.coeff e = 0) (hBl : ∀ e < 0, B.coeff e = 0)
      (hAc : ∀ d : ℤ, 0 ≤ d → ∀ a ∈ Finset.Icc (0 : ℤ) d,
        A.coeff a = ∑ U ∈ Finset.Icc (-((2 * d.natAbs + 10 : ℕ) : ℤ)) ((2 * d.natAbs + 10 : ℕ) : ℤ),
          if jExp 3 2 U = a then wU U else 0)
      (hBc : ∀ d : ℤ, 0 ≤ d → ∀ U b : ℤ, 0 ≤ b → b ≤ d →
        ∑ V ∈ Finset.Icc (-((2 * d.natAbs + 10 : ℕ) : ℤ)) ((2 * d.natAbs + 10 : ℕ) : ℤ),
          (if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then wUV U V else 0) = wU U * B.coeff b),
      ∀ (d : ℤ),
        (if d < 0 then 0 else
          let R : ℕ := 2 * d.natAbs + 10
          ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d then wUV U V else 0) =
        (A * B).coeff d := by
    intro A B wU wUV hAl hBl hAc hBc d
    by_cases hd0 : d < 0
    · rw [ite_eq_left hd0, coeff_mul_eq_sum_Icc A B hAl hBl]
      simp [Finset.Icc_eq_empty (by omega : ¬ (0 ≤ d))]
    · rw [ite_eq_right hd0]
      push Not at hd0
      set R : ℕ := 2 * d.natAbs + 10
      rw [coeff_mul_eq_sum_Icc A B hAl hBl, sub_zero]
      symm
      calc ∑ a ∈ Finset.Icc (0 : ℤ) d, A.coeff a * B.coeff (d - a)
          = ∑ a ∈ Finset.Icc (0 : ℤ) d,
              ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
                if jExp 3 2 U = a then wU U * B.coeff (d - a) else 0 := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [hAc d hd0 a ha, Finset.sum_mul]
            refine Finset.sum_congr rfl fun U _ ↦ by
              by_cases hEq : jExp 3 2 U = a <;> simp [hEq]
        _ = ∑ a ∈ Finset.Icc (0 : ℤ) d,
              ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
                ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
                  if jExp 3 2 U = a ∧ (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = d - a then wUV U V else 0 := by
            refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun U _ ↦ ?_
            simp only [Finset.mem_Icc] at ha
            by_cases hEq : jExp 3 2 U = a
            · rw [ite_eq_left hEq, ← hBc d hd0 U (d - a) (by omega) (by omega)]
              refine Finset.sum_congr rfl fun V _ ↦ by
                by_cases h2 : (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = d - a <;> simp [hEq, h2]
            · rw [ite_eq_right hEq]
              exact (Finset.sum_eq_zero fun V _ ↦ by simp [hEq]).symm
        _ = ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
              ∑ a ∈ Finset.Icc (0 : ℤ) d,
                if jExp 3 2 U = a ∧ (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = d - a then wUV U V else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun V _ ↦ ?_
            by_cases hcond : (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d
            · rw [ite_eq_left hcond]
              have hmem : jExp 3 2 U ∈ Finset.Icc (0 : ℤ) d := by
                simp only [Finset.mem_Icc]; have := hU_nn U; have := hV_nn V; omega
              rw [Finset.sum_eq_single (jExp 3 2 U)]
              · rw [ite_eq_left ⟨rfl, hcond.1, by omega⟩]
              · intro a _ hne; rw [ite_eq_right (fun h ↦ hne h.1.symm)]
              · intro hnm; exact (hnm hmem).elim
            · rw [ite_eq_right hcond]
              refine Finset.sum_eq_zero fun a _ ↦ ?_
              rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; exact hcond ⟨h2, by omega⟩
  -- Auxiliary `jExp 3 2` big bound:
  have hbig_U_gen : ∀ (d : ℤ), 0 ≤ d → ∀ U : ℤ, ((2 * d.natAbs + 10 : ℕ) : ℤ) < U.natAbs → d < jExp 3 2 U := by
    intro d hd0 U hU
    have hRd : ((2 * d.natAbs + 10 : ℕ) : ℤ) = 2 * d + 10 := by omega
    unfold jExp; have := two_mul_div_two_mul_pred U
    rcases le_or_gt U 0 with h | h
    · have : U ≤ -(2 * d + 10) - 1 := by omega
      nlinarith
    · have : (2 * d + 10) + 1 ≤ U := by omega
      nlinarith
  have hpsi_low : ∀ e < 0, (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide))).coeff e = 0 :=
    fun e he ↦ coeff_toLSQ_neg _ he
  have hcube_low : ∀ e < 0, ((toLSQ (eulerProdPow ℤ 3)) ^ 3).coeff e = 0 := fun e he ↦ by
    rw [← map_pow]; exact coeff_toLSQ_neg _ he
  have hexp31 : ∀ u : ℤ, jExp 3 1 (-u) = jExp 3 2 u := fun u ↦ by
    unfold jExp; have := two_mul_div_two_mul_pred (-u); have := two_mul_div_two_mul_pred u; nlinarith
  -- Now deduce all three conjuncts!
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `e₀ * e₁ = ψ(q³) * f(q, q²)`
    rw [mul_comm (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)))]
    ext d
    have hm := hmaster 1 0 0 d
    simp only [zC_one, zC_zero, one_mul, zero_mul, add_zero, Int.cast_one] at hm
    rw [hm]
    have hf12 : toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) = jTheta (-1) 2 3 (by omega) := by
      rw [toLSQ_fTheta12_eq_jTheta]; unfold jTheta
      rw [← lsSum_neg_idx (isSummableLS_jTheta (-1) 1 (by omega))]
      refine lsSum_congr _ _ fun u ↦ by rw [hexp31 u, neg_neg, zSignPow_one_base, zSignPow_one_base]
    exact hcollapse_UV (toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)))
      (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide))) (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun e he ↦ coeff_toLSQ_neg _ he) hpsi_low
      (fun d' hd' a ha ↦ by
        simp only [Finset.mem_Icc] at ha; rw [hf12]; unfold jTheta
        rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta (-1) 2 (by omega)) (M := 2 * d'.natAbs + 10)
          (fun U hU ↦ by rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow,
            ite_eq_right (by have := hbig_U_gen d' hd' U (by omega); omega)])]
        refine Finset.sum_congr rfl fun U _ ↦ by rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow])
      (fun d' hd' U b hb0 hbd ↦ by rw [one_mul]; exact hpsi3_coeff d' hd' U b hb0 hbd) d
  · -- (2) `e₀' * e₁ - e₀ * e₁' = (q; q)_∞ * (q³; q³)³_∞`
    ext d
    have hm := hmaster 0 1 (-1) d
    have hL : (zC 0 * (jTheta (-1) 5 6 (by omega) * (qPow 2 * jTheta (-1) 8 6 (by omega))) +
        zC 1 * ((2 * jThetaDeriv (-1) 5 6 (by omega)) * (qPow 2 * jTheta (-1) 8 6 (by omega))) +
        zC (-1) * (jTheta (-1) 5 6 (by omega) * (qPow 2 * (jTheta (-1) 8 6 (by omega) +
          2 * jThetaDeriv (-1) 8 6 (by omega))))) =
        (2 * jThetaDeriv (-1) 5 6 (by omega)) * (qPow 2 * jTheta (-1) 8 6 (by omega)) -
        jTheta (-1) 5 6 (by omega) * (qPow 2 * (jTheta (-1) 8 6 (by omega) +
          2 * jThetaDeriv (-1) 8 6 (by omega))) := by
      rw [zC_zero, zC_one, zC_neg, zC_one]; ring
    rw [hL] at hm; rw [hm]
    have hrew : (if d < 0 then 0 else
        let R : ℕ := 2 * d.natAbs + 10
        ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d then
            ((0 + 1 * (U + V - 1) + -1 * (U - V) : ℤ) : ℚ)
          else 0) =
        (if d < 0 then 0 else
          let R : ℕ := 2 * d.natAbs + 10
          ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d then ((2 * V - 1 : ℤ) : ℚ) else 0) := by
      split_ifs
      · rfl
      · refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun V _ ↦ by
          rw [show (0 : ℤ) + 1 * (U + V - 1) + -1 * (U - V) = 2 * V - 1 by ring]
    rw [hrew]
    have heul : toLSQ (eulerProd ℤ) = jTheta 1 2 3 (by omega) := by
      have h := jTheta_euler (k := 1) (by decide)
      simp only [Nat.cast_one, mul_one, eulerProdPow_one] at h
      rw [← h]; unfold jTheta
      rw [← lsSum_neg_idx (isSummableLS_jTheta 1 1 (by omega))]
      refine lsSum_congr _ _ fun u ↦ by rw [hexp31 u, zSignPow_neg]
    exact hcollapse_UV (toLSQ (eulerProd ℤ)) ((toLSQ (eulerProdPow ℤ 3)) ^ 3)
      (fun U ↦ if U % 2 = 0 then (1 : ℚ) else -1) (fun _ V ↦ ((2 * V - 1 : ℤ) : ℚ))
      (fun e he ↦ coeff_toLSQ_neg _ he) hcube_low
      (fun d' hd' a ha ↦ by
        simp only [Finset.mem_Icc] at ha; rw [heul]; unfold jTheta
        rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta 1 2 (by omega)) (M := 2 * d'.natAbs + 10)
          (fun U hU ↦ coeff_zSignPow_qPow_zero' (-1) U _ a (by have := hbig_U_gen d' hd' U (by omega); omega))]
        refine Finset.sum_congr rfl fun U _ ↦ by
          rw [coeff_zSignPow_mul, coeff_qPow]; by_cases hEq : jExp 3 2 U = a <;> simp [hEq])
      (fun d' hd' U b hb0 hbd ↦ hcube3_coeff d' hd' U b hb0 hbd) d
  · -- (3) `3 * (e₀' * e₁ + e₀ * e₁') + 4 * (e₀ * e₁) = ψ(q³) * ∑ (6U + 1) q^{jExp 3 2 U}`
    rw [mul_comm (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)))]
    ext d
    have hm := hmaster 4 3 3 d
    have hL : (zC 4 * (jTheta (-1) 5 6 (by omega) * (qPow 2 * jTheta (-1) 8 6 (by omega))) +
        zC 3 * ((2 * jThetaDeriv (-1) 5 6 (by omega)) * (qPow 2 * jTheta (-1) 8 6 (by omega))) +
        zC 3 * (jTheta (-1) 5 6 (by omega) * (qPow 2 * (jTheta (-1) 8 6 (by omega) +
          2 * jThetaDeriv (-1) 8 6 (by omega))))) =
        3 * ((2 * jThetaDeriv (-1) 5 6 (by omega)) * (qPow 2 * jTheta (-1) 8 6 (by omega)) +
          jTheta (-1) 5 6 (by omega) * (qPow 2 * (jTheta (-1) 8 6 (by omega) +
            2 * jThetaDeriv (-1) 8 6 (by omega)))) +
        4 * (jTheta (-1) 5 6 (by omega) * (qPow 2 * jTheta (-1) 8 6 (by omega))) := by
      rw [← hzC4, ← hzC3]; ring
    rw [hL] at hm; rw [hm]
    have hrew : (if d < 0 then 0 else
        let R : ℕ := 2 * d.natAbs + 10
        ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d then
            ((4 + 3 * (U + V - 1) + 3 * (U - V) : ℤ) : ℚ)
          else 0) =
        (if d < 0 then 0 else
          let R : ℕ := 2 * d.natAbs + 10
          ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d then ((6 * U + 1 : ℤ) : ℚ) else 0) := by
      split_ifs
      · rfl
      · refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun V _ ↦ by
          rw [show (4 : ℤ) + 3 * (U + V - 1) + 3 * (U - V) = 6 * U + 1 by ring]
    rw [hrew]
    exact hcollapse_UV
      (lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one)
      (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)))
      (fun U ↦ ((6 * U + 1 : ℤ) : ℚ)) (fun U _ ↦ ((6 * U + 1 : ℤ) : ℚ))
      (fun e he ↦ by
        rw [coeff_lsSum_eq_Icc isSummableLS_six_u_plus_one (M := 0) (fun U _ ↦ by
          rw [coeff_zC_mul, coeff_qPow, ite_eq_right (by have := hU_nn U; omega), mul_zero])]
        simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
          coeff_zC_mul, coeff_qPow]
        rw [ite_eq_right (by have := hU_nn 0; omega), mul_zero])
      hpsi_low
      (fun d' hd' a ha ↦ by
        simp only [Finset.mem_Icc] at ha
        rw [coeff_lsSum_eq_Icc isSummableLS_six_u_plus_one (M := 2 * d'.natAbs + 10) (fun U hU ↦ by
          rw [coeff_zC_mul, coeff_qPow,
            ite_eq_right (by have := hbig_U_gen d' hd' U (by omega); omega), mul_zero])]
        refine Finset.sum_congr rfl fun U _ ↦ by
          rw [coeff_zC_mul, coeff_qPow]; by_cases hEq : jExp 3 2 U = a <;> simp [hEq])
      (fun d' hd' U b hb0 hbd ↦ by
        rw [← hpsi3_coeff d' hd' U b hb0 hbd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun V _ ↦ by
          by_cases hc : (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b <;> simp [hc]) d

end BasisIdentities

/-! ### Section 3: Final Algebraic Elimination for `LN_p017_mt6_01` -/

section FinalGamma6

/-- Cleared-denominator `LN_p017_mt6_01` over `ℤ`:
`2 * f(q, q²) * γ₆(q) = 3 * f(q, q²) * φ₆(q) - φ(-q)²`. -/
theorem LN_p017_mt6_01_cleared_int :
    2 * fTheta (X : ℤ⟦X⟧) (X ^ 2) * gamma6 ℤ =
      3 * fTheta (X : ℤ⟦X⟧) (X ^ 2) * phi6 ℤ - negSubst ℤ (ramanujanPhi ℤ) ^ 2 := by
  set e₀ := jTheta (-1) 5 6 (by omega)
  set e₁ := qPow 2 * jTheta (-1) 8 6 (by omega)
  set e₀' := 2 * jThetaDeriv (-1) 5 6 (by omega)
  set e₁' := qPow 2 * (jTheta (-1) 8 6 (by omega) + 2 * jThetaDeriv (-1) 8 6 (by omega))
  set J₁ := toLSQ (eulerProd ℤ)
  set J₃ := toLSQ (eulerProdPow ℤ 3)
  set Ψ₃ := toLSQ ((ramanujanPsi ℤ).expand 3 (by decide))
  set F₁₂ := toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2))
  set Φ := toLSQ (negSubst ℤ (ramanujanPhi ℤ))
  -- (A) `cH(0) e₀ + cH(1) e₁ = -J₃³` and `cH(0) e₀' + cH(1) e₁' = J₃³ (gamma6SNe0 + 1)`:
  have heval0 : cH 1 1 3 (by omega) 0 * e₀ + cH 1 1 3 (by omega) 1 * e₁ = -(J₃ ^ 3) :=
    cH_1_1_3_eval_q2_zero
  have heval1 : cH 1 1 3 (by omega) 0 * e₀' + cH 1 1 3 (by omega) 1 * e₁' =
      J₃ ^ 3 * (gamma6SNe0 + 1) :=
    cH_1_1_3_eval_q2_one
  -- (B) `cH(0) e₀ - cH(1) e₁ = Ψ₃ * F₁₂ * toLSQ (phi6 ℤ)`:
  have hphi_eval : cH 1 1 3 (by omega) 0 * e₀ - cH 1 1 3 (by omega) 1 * e₁ =
      Ψ₃ * F₁₂ * toLSQ (phi6 ℤ) := by
    have hbas := jTheta_mul_appellM_eq_basis (sx := 1) (by norm_num) 1
      (sz := -1) (by norm_num) 2 (Q := 3) (by omega) (by decide)
    have hpsi3 : jTheta ((1 : ℤ) * (-1)) (1 + 2) 3 (by omega) = 2 * Ψ₃ := by
      have hp := jTheta_psi (k := 3) (by decide)
      simp only [Nat.cast_ofNat] at hp
      rw [show (1 : ℤ) * (-1) = -1 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num, ← hp]
      unfold jTheta
      rw [← lsSum_shift (isSummableLS_jTheta (-1) 0 (by omega)) 1]
      refine lsSum_congr _ _ fun u ↦ ?_
      have hexp : jExp 3 0 (u + 1) = jExp 3 3 u := by
        unfold jExp
        have := two_mul_div_two_mul_pred (u + 1); have := two_mul_div_two_mul_pred u
        have : (u + 1) * (u + 1 - 1) = u * (u - 1) + 2 * u := by ring
        omega
      rw [hexp, neg_neg, zSignPow_one_base, zSignPow_one_base]
    have hphi := toLSQ_fTheta12_mul_phi6_eq_appellM
    simp only [show (1 : ℤ) + 2 * 2 = 5 by norm_num, show (3 : ℤ) + 1 + 2 * 2 = 8 by norm_num,
      show (2 : ℤ) * 3 = 6 by norm_num, zC_neg, zC_one] at hbas
    rw [hpsi3] at hbas
    have h1 : 2 * Ψ₃ * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 1 3 (by norm_num : (-1 : ℤ) ^ 2 = 1) 2 (by omega) =
        Ψ₃ * F₁₂ * toLSQ (phi6 ℤ) := by
      linear_combination -Ψ₃ * hphi
    linear_combination h1 - hbas
  -- (C) Basis identities and quintuple-derivative sum:
  obtain ⟨he01, hW, h3S⟩ := basis_bijection_triple
  have hS_full : 3 * (e₀' * e₁ + e₀ * e₁') + 4 * (e₀ * e₁) = Ψ₃ * (J₁ * Φ ^ 2) := by
    rw [h3S, lsSum_six_u_plus_one_eq]
  have hgam : J₁ * toLSQ (gamma6 ℤ) = 1 + 3 * gamma6SNe0 := by
    simpa only [map_mul] using toLSQ_eulerProd_mul_gamma6_eq
  -- (D) Pure `ring` elimination in `LSQ`:
  have hprod_eq : (Ψ₃ * J₁ * J₃ ^ 3) * (2 * F₁₂ * toLSQ (gamma6 ℤ)) =
      (Ψ₃ * J₁ * J₃ ^ 3) * (3 * F₁₂ * toLSQ (phi6 ℤ) - Φ ^ 2) := by
    have helim : 2 * (e₀ * e₁) * J₃ ^ 3 * (1 + 3 * gamma6SNe0) =
        3 * (Ψ₃ * F₁₂ * toLSQ (phi6 ℤ)) * (e₀' * e₁ - e₀ * e₁') -
        J₃ ^ 3 * (3 * (e₀' * e₁ + e₀ * e₁') + 4 * (e₀ * e₁)) := by
      linear_combination
        -6 * e₀ * e₁ * heval1
        + 3 * (e₀' * e₁) * (heval0 + hphi_eval)
        + 3 * (e₀ * e₁') * (heval0 - hphi_eval)
    rw [hS_full, he01, hW, ← hgam] at helim
    linear_combination helim
  have hunit_ne : Ψ₃ * J₁ * J₃ ^ 3 ≠ 0 := by
    intro h0
    have hc := congrArg (fun x : LSQ ↦ x.coeff 0) h0
    have hmap : Ψ₃ * J₁ * J₃ ^ 3 =
        toLSQ ((ramanujanPsi ℤ).expand 3 (by decide) * eulerProd ℤ * (eulerProdPow ℤ 3) ^ 3) := by
      simp only [Ψ₃, J₁, J₃, map_mul, map_pow]
    rw [hmap, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, coeff_toLSQ_ofNat,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, map_pow,
      PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPsi, constantCoeff_eulerProd,
      constantCoeff_eulerProdPow ℤ (by decide : (3 : ℕ) ≠ 0), one_pow, mul_one, mul_one, Int.cast_one,
      HahnSeries.coeff_zero] at hc
    norm_num at hc
  have hLSQ : 2 * F₁₂ * toLSQ (gamma6 ℤ) = 3 * F₁₂ * toLSQ (phi6 ℤ) - Φ ^ 2 :=
    mul_left_cancel₀ hunit_ne hprod_eq
  -- Pull back from `LSQ` to `ℤ⟦X⟧`:
  ext n
  apply Int.cast_injective (α := ℚ)
  have hc := congrArg (fun x : LSQ ↦ x.coeff (n : ℤ)) hLSQ
  have hL : 2 * F₁₂ * toLSQ (gamma6 ℤ) = toLSQ (2 * fTheta (X : ℤ⟦X⟧) (X ^ 2) * gamma6 ℤ) := by
    simp only [F₁₂, map_mul, map_ofNat]
  have hR : 3 * F₁₂ * toLSQ (phi6 ℤ) - Φ ^ 2 =
      toLSQ (3 * fTheta (X : ℤ⟦X⟧) (X ^ 2) * phi6 ℤ - negSubst ℤ (ramanujanPhi ℤ) ^ 2) := by
    simp only [F₁₂, Φ, map_sub, map_mul, map_pow, map_ofNat]
  rw [hL, hR, coeff_toLSQ_ofNat, coeff_toLSQ_ofNat] at hc
  exact hc

/-- Catalog ID: LN_p017_mt6_01 -/
theorem LN_p017_mt6_01 (R : Type*) [CommRing R] : LN_p017_mt6_01_statement R := by
  unfold LN_p017_mt6_01_statement
  have hZ := congrArg (PowerSeries.map (Int.castRingHom R)) LN_p017_mt6_01_cleared_int
  have hmap_fTheta : PowerSeries.map (Int.castRingHom R) (fTheta (X : ℤ⟦X⟧) (X ^ 2)) =
      fTheta (X : R⟦X⟧) (X ^ 2) := by
    unfold fTheta
    simp only [map_mul, map_qPochhammerInf, map_neg, map_pow, PowerSeries.map_X]
  have hmap_gamma6 : PowerSeries.map (Int.castRingHom R) (gamma6 ℤ) = gamma6 R := by
    unfold gamma6
    ext d
    rw [PowerSeries.coeff_map, coeff_psSum, coeff_psSum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← PowerSeries.coeff_map]
    congr 1
    have hcc : (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 3) n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) n
    simp only [map_mul, map_pow, PowerSeries.map_X, map_qPochhammer,
      map_invOfUnit_of_eq_one (Int.castRingHom R) hcc]
  have hmap_phi6 : PowerSeries.map (Int.castRingHom R) (phi6 ℤ) = phi6 R := by
    unfold phi6
    ext d
    rw [PowerSeries.coeff_map, coeff_psSum, coeff_psSum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← PowerSeries.coeff_map]
    congr 1
    have hcc : (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) (2 * n)
    simp only [map_mul, map_pow, map_neg, map_one, PowerSeries.map_X, map_qPochhammer,
      map_invOfUnit_of_eq_one (Int.castRingHom R) hcc]
  have hmap_negPhi : PowerSeries.map (Int.castRingHom R) (negSubst ℤ (ramanujanPhi ℤ)) =
      negSubst R (ramanujanPhi R) := by
    ext d
    rw [PowerSeries.coeff_map, coeff_negSubst, coeff_negSubst, map_mul, map_pow, map_neg, map_one,
      ← PowerSeries.coeff_map, map_ramanujanPhi]
  simp only [map_sub, map_mul, map_pow, map_ofNat, hmap_fTheta, hmap_gamma6, hmap_phi6,
    hmap_negPhi] at hZ
  have hcc : (fTheta (X : R⟦X⟧) (X ^ 2)).constantCoeff = 1 := by
    unfold fTheta; simp
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  calc fTheta (X : R⟦X⟧) (X ^ 2) * (2 * gamma6 R)
      = 2 * fTheta (X : R⟦X⟧) (X ^ 2) * gamma6 R := by ring
    _ = 3 * fTheta (X : R⟦X⟧) (X ^ 2) * phi6 R - negSubst R (ramanujanPhi R) ^ 2 := hZ
    _ = 3 * fTheta (X : R⟦X⟧) (X ^ 2) * phi6 R -
        negSubst R (ramanujanPhi R) ^ 2 *
          (fTheta (X : R⟦X⟧) (X ^ 2) * PowerSeries.invOfUnit (fTheta (X : R⟦X⟧) (X ^ 2)) 1) := by
        rw [mul_invOfUnit_of_eq_one hcc, mul_one]
    _ = fTheta (X : R⟦X⟧) (X ^ 2) *
        (3 * phi6 R - negSubst R (ramanujanPhi R) ^ 2 *
          PowerSeries.invOfUnit (fTheta (X : R⟦X⟧) (X ^ 2)) 1) := by ring

end FinalGamma6

end LostNotebook.MockTheta.SixthOrder
