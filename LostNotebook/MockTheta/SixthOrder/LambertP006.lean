/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG
public import LostNotebook.MockTheta.SixthOrder.LambertP006Theta
public import LostNotebook.MockTheta.SixthOrder.LambertP006Eval
public import LostNotebook.MockTheta.SixthOrder.LambertP006Slater

/-!
# Ramanujan's Lost Notebook p. 6 / p. 16 Sixth-Order Mock Theta Identity (`LN_p006_mt6_01`)

Proves the final 6th-order mock theta catalog identity:
`φ₆(q) + 2 ∑_{n ≥ 1} q^n (-q; q)_{2n-1} / (q; q²)_n
  = ((-q; q²)_∞ / φ(-q²)) * (1 + 6 ∑_{n ≥ 1} (n/3) q^{2n} / (1 - q^{2n}))`
over an arbitrary commutative ring `R`.

## Proof Architecture
1. `cH_p006` satisfies the degree-2 theta recurrence `cH_p006 (k + 2) = q^{2 + 2k} cH_p006 k`
   (`cH_p006_rec` from `LambertP006Master`).
2. `theta_deg2_evalZ_eq_basis` expresses `H(1)`, `H(-1)`, and `H(-q)` as linear combinations of
   the theta basis `{φ(q²), 2 ψ(q⁴)}` with coefficients `c₀ = cH_p006 0` and `c₁ = cH_p006 1`.
3. Combining `evalZ_cH_p006_negOne` + `eulerProd_mul_slaterS1` + `phi_mul_phi3_sub_four_psi2_psi6`
   and `evalZ_cH_p006_negQ` + `eulerProd_mul_slaterS2` + `psiNeg_mul_psiNeg3` uniquely determines
   `c₀ = ψ(q) φ(q⁶)` and `c₁ = 2 q² ψ(q) ψ(q¹²)` via elimination in the integral domain `LSQ`.
4. Substituting `(c₀, c₁)` into `H(1)` (`evalZ_cH_p006_one`) yields
   `(q²; q²)²_∞ (φ₆(q) + 2 S_p006(q)) = ψ(q) (φ(q²) φ(q⁶) + 4 q² ψ(q⁴) ψ(q¹²))`.
5. Applying `one_add_six_legendreLambert3_eq` (expanded by 2) and
   `psi_mul_phiNeg2_eq_euler2_sq_mul_chi`, cancelling the unit `(q²; q²)²_∞`, multiplying by
   `φ(-q²)⁻¹`, and transferring from `ℤ` to arbitrary `[CommRing R]` proves `LN_p006_mt6_01`.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook LostNotebook.Core.HickersonG

namespace LostNotebook.MockTheta.SixthOrder

section Helpers

private lemma map_expand_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (f.expand k hk) = (PowerSeries.map φ f).expand k hk := by
  ext d
  by_cases hd : k ∣ d
  · obtain ⟨r, rfl⟩ := hd
    rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_map]
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd k hk _ hd,
      PowerSeries.coeff_expand_of_not_dvd k hk _ hd, map_zero]

private lemma map_negSubst_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (negSubst R f) = negSubst S (PowerSeries.map φ f) := by
  ext d
  simp [negSubst]

private lemma map_invOfUnit_of_eq_one {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {f : R⟦X⟧} (hf : f.constantCoeff = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit f 1) =
      PowerSeries.invOfUnit (PowerSeries.map φ f) 1 := by
  have hf' : (PowerSeries.map φ f).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, map_one]
  apply (isUnit_of_constantCoeff_eq_one hf').mul_left_cancel
  rw [← map_mul, mul_invOfUnit_of_eq_one hf, map_one, mul_invOfUnit_of_eq_one hf']

private lemma jTheta_negOne_2_4 :
    jTheta (-1) 2 4 (by decide) = toLSQ ((ramanujanPhi ℤ).expand 2 (by decide)) :=
  jTheta_phi_pos (k := 2) (by decide)

private lemma jTheta_negOne_6_4 :
    jTheta (-1) 6 4 (by decide) = qPow (-2) * toLSQ ((ramanujanPhi ℤ).expand 2 (by decide)) := by
  have h := jTheta_shift (s := -1) (by norm_num) 2 (Q := 4) (by decide)
  simpa only [show (2 : ℤ) + 4 = 6 by decide, zC_neg, zC_one, neg_neg, one_mul,
    jTheta_negOne_2_4] using h

private lemma jTheta_negOne_4_4 :
    jTheta (-1) 4 4 (by decide) = 2 * toLSQ ((ramanujanPsi ℤ).expand 4 (by decide)) := by
  ext d
  unfold jTheta
  have hker : ∀ n : ℤ, jExp 4 4 n = 2 * (n * (n + 1)) := fun n ↦ by
    unfold jExp
    have h2 := two_mul_div_two_mul_pred n
    nlinarith
  have hnonneg : ∀ n : ℤ, 0 ≤ n * (n + 1) := fun n ↦ by
    rcases le_or_gt 0 n with hn | hn
    · nlinarith
    · have : n + 1 ≤ 0 := by omega
      nlinarith
  have hM : ∀ n : ℤ, d.natAbs + 2 < n.natAbs →
      (zSignPow (-(-1 : ℤ)) n * qPow (jExp 4 4 n)).coeff d = 0 := fun n hn ↦ by
    rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, ite_eq_right]
    have hna : (n.natAbs : ℤ) * ((n.natAbs : ℤ) - 1) ≤ n * (n + 1) := by
      cases n with
      | ofNat k => simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; nlinarith
      | negSucc k =>
        rw [Int.natAbs_negSucc, Int.negSucc_eq, Nat.succ_eq_add_one]; push_cast; nlinarith
    have hdle : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    have hn' : (d.natAbs : ℤ) + 2 < (n.natAbs : ℤ) := by omega
    have : d < 2 * (n * (n + 1)) := by nlinarith
    omega
  rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta (-1) 4 (by decide)) hM,
    show (2 : LSQ) = zC 2 by rw [show (2 : ℤ) = 1 + 1 by rfl, zC_add, zC_one]; ring,
    coeff_zC_mul]
  cases d with
  | negSucc m =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero m), mul_zero]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, ite_eq_right]
    have := hnonneg n; omega
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    rw [coeff_toLSQ_ofNat]
    by_cases h4 : 4 ∣ m
    · obtain ⟨r, rfl⟩ := h4
      rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
      by_cases hex : ∃ k : ℕ, triNat k = r
      · obtain ⟨k, hk⟩ := hex
        rw [ite_eq_left ⟨k, hk⟩, Int.cast_one, Int.cast_ofNat, mul_one]
        have htri : 2 * r = k * (k + 1) := by rw [← hk]; exact two_mul_triNat k
        have hk_le : k ≤ 4 * r + 1 := by
          cases k with
          | zero => omega
          | succ j => nlinarith
        have hmem1 : (k : ℤ) ∈ Finset.Icc (-((4 * r + 2 : ℕ) : ℤ)) ((4 * r + 2 : ℕ) : ℤ) := by
          simp only [Finset.mem_Icc]; push_cast; omega
        have hmem2 : (-(k : ℤ) - 1) ∈ Finset.Icc (-((4 * r + 2 : ℕ) : ℤ)) ((4 * r + 2 : ℕ) : ℤ) := by
          simp only [Finset.mem_Icc]; push_cast; omega
        have hne : (k : ℤ) ≠ -(k : ℤ) - 1 := by omega
        have hsub : ({(k : ℤ), -(k : ℤ) - 1} : Finset ℤ) ⊆
            Finset.Icc (-((4 * r + 2 : ℕ) : ℤ)) ((4 * r + 2 : ℕ) : ℤ) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hne]
          have he1 : jExp 4 4 (k : ℤ) = ((4 * r : ℕ) : ℤ) := by
            rw [hker]; zify at htri; push_cast; linarith
          have he2 : jExp 4 4 (-(k : ℤ) - 1) = ((4 * r : ℕ) : ℤ) := by
            rw [hker]; zify at htri; push_cast; linarith
          simp only [neg_neg, zSignPow_one_base, one_mul, he1, he2, coeff_qPow, ↓reduceIte]
          norm_num
        · intro n _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, ite_eq_right]
          intro heq
          have hprod : (n - (k : ℤ)) * (n + (k : ℤ) + 1) = 0 := by
            zify at htri; push_cast at heq; nlinarith
          rcases mul_eq_zero.mp hprod with h1 | h2
          · exact hnot.1 (by omega)
          · exact hnot.2 (by omega)
      · rw [ite_eq_right hex, Int.cast_zero, mul_zero]
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, ite_eq_right]
        intro heq
        apply hex
        rcases le_or_gt 0 n with hn | hn
        · lift n to ℕ using hn
          refine ⟨n, ?_⟩
          have ht := two_mul_triNat n
          zify at ht ⊢; push_cast at heq; linarith
        · lift (-n - 1) to ℕ using (by omega) with k hk
          refine ⟨k, ?_⟩
          have ht := two_mul_triNat k
          zify at ht ⊢; push_cast at heq; nlinarith
    · rw [PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ h4, Int.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, ite_eq_right]
      intro heq
      apply h4
      have heven : 2 ∣ n * (n + 1) := by
        rcases Int.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (t + t + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
      obtain ⟨t, ht⟩ := heven
      have ht0 : 0 ≤ t := by have := hnonneg n; omega
      lift t to ℕ using ht0
      exact ⟨t, by omega⟩

end Helpers

/-! ### Main Theorem (`LN_p006_mt6_01`) -/

private theorem LN_p006_mt6_01_int : LN_p006_mt6_01_statement ℤ := by
  set φ₂ : ℤ⟦X⟧ := (ramanujanPhi ℤ).expand 2 (by decide)
  set φ₆ : ℤ⟦X⟧ := (ramanujanPhi ℤ).expand 6 (by decide)
  set ψ₁ : ℤ⟦X⟧ := ramanujanPsi ℤ
  set ψ₄ : ℤ⟦X⟧ := (ramanujanPsi ℤ).expand 4 (by decide)
  set ψ₁₂ : ℤ⟦X⟧ := (ramanujanPsi ℤ).expand 12 (by decide)
  -- Step 1: Apply degree-2 theta basis theorem to `cH_p006` at `z = 1, -1, -q`.
  have hB_one :
      lsSum (fun k ↦ cH_p006 k * zSignPow 1 k * qPow (0 * k)) isSummableLS_cH_p006_one =
        cH_p006 0 * toLSQ φ₂ + 2 * cH_p006 1 * toLSQ ψ₄ := by
    have h := theta_deg2_evalZ_eq_basis (s₀ := 1) (by norm_num) 2 (Q := 2) (by decide)
      cH_p006 cH_p006_rec 1 0 (by norm_num) isSummableLS_cH_p006_one
    simp only [mul_zero, add_zero, show (2 : ℤ) * 2 = 4 by decide,
      show (2 : ℤ) + 2 = 4 by decide, zC_one, qPow_zero, one_mul,
      jTheta_negOne_2_4, jTheta_negOne_4_4] at h
    rw [h]; ring
  have hB_negOne :
      lsSum (fun k ↦ cH_p006 k * zSignPow (-1) k * qPow (0 * k)) isSummableLS_cH_p006_negOne =
        cH_p006 0 * toLSQ φ₂ - 2 * cH_p006 1 * toLSQ ψ₄ := by
    have h := theta_deg2_evalZ_eq_basis (s₀ := 1) (by norm_num) 2 (Q := 2) (by decide)
      cH_p006 cH_p006_rec (-1) 0 (by norm_num) isSummableLS_cH_p006_negOne
    simp only [mul_zero, add_zero, show (2 : ℤ) * 2 = 4 by decide,
      show (2 : ℤ) + 2 = 4 by decide, zC_neg, zC_one, qPow_zero, mul_one,
      jTheta_negOne_2_4, jTheta_negOne_4_4] at h
    rw [h]; ring
  have hB_negQ :
      qPow 1 * lsSum (fun k ↦ cH_p006 k * zSignPow (-1) k * qPow (1 * k)) isSummableLS_cH_p006_negQ =
        2 * qPow 1 * cH_p006 0 * toLSQ ψ₄ - cH_p006 1 * toLSQ φ₂ := by
    have h := theta_deg2_evalZ_eq_basis (s₀ := 1) (by norm_num) 2 (Q := 2) (by decide)
      cH_p006 cH_p006_rec (-1) 1 (by norm_num) isSummableLS_cH_p006_negQ
    simp only [show (2 : ℤ) * 2 = 4 by decide, show (2 : ℤ) + 2 * 1 = 4 by decide,
      show (2 : ℤ) + 2 + 2 * 1 = 6 by decide, zC_neg, zC_one,
      jTheta_negOne_4_4, jTheta_negOne_6_4] at h
    rw [h]
    have hq : qPow 1 * (qPow 1 * qPow (-2)) = 1 := by
      rw [qPow_mul_qPow, qPow_mul_qPow, show (1 : ℤ) + (1 + -2) = 0 by decide, qPow_zero]
    calc qPow 1 * (cH_p006 0 * (2 * toLSQ ψ₄) + cH_p006 1 * (-1 * qPow 1 * (qPow (-2) * toLSQ φ₂)))
        = 2 * qPow 1 * cH_p006 0 * toLSQ ψ₄ -
            (qPow 1 * (qPow 1 * qPow (-2))) * (cH_p006 1 * toLSQ φ₂) := by ring
      _ = _ := by rw [hq, one_mul]
  -- Step 2: Evaluate `H(-1)` and `q * H(-q)` in terms of `A₀ = ψ₁ φ₆` and `A₁ = 2 q² ψ₁ ψ₁₂`.
  set A₀ : LSQ := toLSQ (ψ₁ * φ₆)
  set A₁ : LSQ := toLSQ (2 * (X : ℤ⟦X⟧) ^ 2 * ψ₁ * ψ₁₂)
  have hID1_2 :
      φ₂ * φ₆ - 4 * (X : ℤ⟦X⟧) ^ 2 * ψ₄ * ψ₁₂ =
        (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
          (negSubst ℤ (ramanujanPhi ℤ)).expand 6 (by decide) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) phi_mul_phi3_sub_four_psi2_psi6
    simp only [map_sub, map_mul, map_ofNat, PowerSeries.expand_X,
      expand_expand_eq] at h
    exact h
  have hNegOne_eq : cH_p006 0 * toLSQ φ₂ - 2 * cH_p006 1 * toLSQ ψ₄ =
      A₀ * toLSQ φ₂ - 2 * A₁ * toLSQ ψ₄ := by
    rw [← hB_negOne, evalZ_cH_p006_negOne]
    have hZ : eulerProdPow ℤ 2 ^ 2 * ramanujanChi ℤ * eulerProd ℤ *
          psSum (fun n ↦ qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n * (X : ℤ⟦X⟧) ^ (n * n) *
            PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * n)) 1) =
        ψ₁ * φ₆ * φ₂ - 2 * (2 * (X : ℤ⟦X⟧) ^ 2 * ψ₁ * ψ₁₂) * ψ₄ := by
      rw [mul_assoc (eulerProdPow ℤ 2 ^ 2 * ramanujanChi ℤ), eulerProd_mul_slaterS1,
        ← psi_mul_phiNeg2_eq_euler2_sq_mul_chi, mul_assoc ψ₁, ← hID1_2]
      ring
    rw [hZ]; simp only [A₀, A₁, map_sub, map_mul, map_ofNat]
  have hNegQ_eq : 2 * qPow 1 * cH_p006 0 * toLSQ ψ₄ - cH_p006 1 * toLSQ φ₂ =
      2 * qPow 1 * A₀ * toLSQ ψ₄ - A₁ * toLSQ φ₂ := by
    rw [← hB_negQ, evalZ_cH_p006_negQ, show qPow 1 = toLSQ (X : ℤ⟦X⟧) by
      rw [← pow_one (X : ℤ⟦X⟧), toLSQ_X_pow]; rfl, ← map_mul]
    have hZ : (X : ℤ⟦X⟧) * (2 * eulerProdPow ℤ 2 ^ 2 * eulerProd ℤ *
          qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) *
          psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1)) =
        2 * (X : ℤ⟦X⟧) * (ψ₁ * φ₆) * ψ₄ - (2 * (X : ℤ⟦X⟧) ^ 2 * ψ₁ * ψ₁₂) * φ₂ := by
      have h1 : eulerProdPow ℤ 2 ^ 2 * eulerProd ℤ * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) *
            psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
              PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1) =
          ψ₁ * (negSubst ℤ (ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide)) := by
        rw [eulerProdPow_two_sq_eq_psi_mul_eulerProd]
        calc ψ₁ * eulerProd ℤ * eulerProd ℤ * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) *
              psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
                PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1)
            = ψ₁ * ((eulerProd ℤ * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2)) *
                (eulerProd ℤ * psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m *
                  (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
                  PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1))) := by ring
          _ = _ := by
              rw [eulerProd_mul_qPochhammerInf_negSq_eq_negSubst_psi, eulerProd_mul_slaterS2]
      calc (X : ℤ⟦X⟧) * (2 * eulerProdPow ℤ 2 ^ 2 * eulerProd ℤ *
            qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) *
            psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
              PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1))
          = 2 * (X : ℤ⟦X⟧) * (eulerProdPow ℤ 2 ^ 2 * eulerProd ℤ *
              qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) *
              psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
                PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1)) := by ring
        _ = 2 * (X : ℤ⟦X⟧) * (ψ₁ * (φ₆ * ψ₄ - (X : ℤ⟦X⟧) * φ₂ * ψ₁₂)) := by
              rw [h1, psiNeg_mul_psiNeg3]
        _ = _ := by ring
    rw [hZ]; simp only [A₀, A₁, map_sub, map_mul, map_ofNat]
  -- Step 3: Solve the 2×2 linear system in the integral domain `LSQ` to get `c₀ = A₀, c₁ = A₁`.
  set d₀ : LSQ := cH_p006 0 - A₀
  set d₁ : LSQ := cH_p006 1 - A₁
  have hd_eq1 : d₀ * toLSQ φ₂ = 2 * d₁ * toLSQ ψ₄ := by linear_combination hNegOne_eq
  have hd_eq2 : d₁ * toLSQ φ₂ = 2 * qPow 1 * d₀ * toLSQ ψ₄ := by linear_combination -hNegQ_eq
  have hdet_mul : d₀ * (toLSQ φ₂ ^ 2 - 4 * qPow 1 * toLSQ ψ₄ ^ 2) = 0 := by
    linear_combination toLSQ φ₂ * hd_eq1 + 2 * toLSQ ψ₄ * hd_eq2
  have hdet_ne : toLSQ φ₂ ^ 2 - 4 * qPow 1 * toLSQ ψ₄ ^ 2 ≠ 0 := by
    intro h0
    have hZ : toLSQ φ₂ ^ 2 - 4 * qPow 1 * toLSQ ψ₄ ^ 2 =
        toLSQ (φ₂ ^ 2 - 4 * (X : ℤ⟦X⟧) * ψ₄ ^ 2) := by
      rw [show qPow 1 = toLSQ (X : ℤ⟦X⟧) by rw [← pow_one (X : ℤ⟦X⟧), toLSQ_X_pow]; rfl]
      simp only [map_sub, map_mul, map_pow, map_ofNat]
    rw [hZ] at h0
    have hc := congrArg (fun f : LSQ ↦ f.coeff 0) h0
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeff_toLSQ_ofNat, HahnSeries.coeff_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
    simp only [φ₂, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPhi, one_pow, mul_zero, zero_mul,
      sub_zero, Int.cast_one, one_ne_zero] at hc
  have hd0 : d₀ = 0 := (mul_eq_zero.mp hdet_mul).resolve_right hdet_ne
  have hphi2_ne : toLSQ φ₂ ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : LSQ ↦ f.coeff 0) h0
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeff_toLSQ_ofNat, HahnSeries.coeff_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
    simp only [φ₂, PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPhi, Int.cast_one,
      one_ne_zero] at hc
  have hd1 : d₁ = 0 := by
    rw [hd0, mul_zero, zero_mul] at hd_eq2
    exact (mul_eq_zero.mp hd_eq2).resolve_right hphi2_ne
  have hc0 : cH_p006 0 = A₀ := sub_eq_zero.mp hd0
  have hc1 : cH_p006 1 = A₁ := sub_eq_zero.mp hd1
  -- Step 4: Substitute `(c₀, c₁)` into `H(1)` and extract the `ℤ⟦X⟧` identity.
  have hH1_LSQ : toLSQ (eulerProdPow ℤ 2 ^ 2 * (phi6 ℤ + 2 * S_p006 ℤ)) =
      toLSQ (ψ₁ * (φ₂ * φ₆ + 4 * (X : ℤ⟦X⟧) ^ 2 * ψ₄ * ψ₁₂)) := by
    rw [← evalZ_cH_p006_one, hB_one, hc0, hc1]
    simp only [A₀, A₁, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hH1_Z : eulerProdPow ℤ 2 ^ 2 * (phi6 ℤ + 2 * S_p006 ℤ) =
      ψ₁ * (φ₂ * φ₆ + 4 * (X : ℤ⟦X⟧) ^ 2 * ψ₄ * ψ₁₂) := by
    ext d
    have hc := congrArg (fun f : LSQ ↦ f.coeff (d : ℤ)) hH1_LSQ
    rw [coeff_toLSQ_ofNat, coeff_toLSQ_ofNat] at hc
    exact Int.cast_injective hc
  -- Step 5: Substitute mod-3 Legendre–Lambert identity (expanded by 2), multiply by `φ(-q²)`,
  -- cancel `(q²; q²)²_∞`, and divide by `φ(-q²)`.
  have hL3_2 : 1 + 6 * (legendreLambert3 ℤ).expand 2 (by decide) =
      φ₂ * φ₆ + 4 * (X : ℤ⟦X⟧) ^ 2 * ψ₄ * ψ₁₂ := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) one_add_six_legendreLambert3_eq
    simp only [map_add, map_one, map_mul, map_ofNat, PowerSeries.expand_X,
      expand_expand_eq] at h
    exact h
  rw [← hL3_2] at hH1_Z
  set φNeg2 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide)
  have hmul_phiNeg2 : eulerProdPow ℤ 2 ^ 2 * (φNeg2 * (phi6 ℤ + 2 * S_p006 ℤ)) =
      eulerProdPow ℤ 2 ^ 2 * (ramanujanChi ℤ * (1 + 6 * (legendreLambert3 ℤ).expand 2 (by decide))) := by
    calc eulerProdPow ℤ 2 ^ 2 * (φNeg2 * (phi6 ℤ + 2 * S_p006 ℤ))
        = φNeg2 * (eulerProdPow ℤ 2 ^ 2 * (phi6 ℤ + 2 * S_p006 ℤ)) := by ring
      _ = (ψ₁ * φNeg2) * (1 + 6 * (legendreLambert3 ℤ).expand 2 (by decide)) := by
            rw [hH1_Z]; ring
      _ = _ := by rw [psi_mul_phiNeg2_eq_euler2_sq_mul_chi]; ring
  have he2_unit : IsUnit (eulerProdPow ℤ 2 ^ 2) :=
    isUnit_of_constantCoeff_eq_one (by
      rw [map_pow, eulerProdPow, constantCoeff_qPochhammerInf_eq_one (by simp), one_pow])
  have hcleared : φNeg2 * (phi6 ℤ + 2 * S_p006 ℤ) =
      ramanujanChi ℤ * (1 + 6 * (legendreLambert3 ℤ).expand 2 (by decide)) :=
    he2_unit.mul_left_cancel hmul_phiNeg2
  have hφNeg2_cc : φNeg2.constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [negSubst]
  unfold LN_p006_mt6_01_statement
  change phi6 ℤ + 2 * S_p006 ℤ =
    ramanujanChi ℤ * PowerSeries.invOfUnit φNeg2 1 *
      (1 + 6 * (legendreLambert3 ℤ).expand 2 (by decide))
  calc phi6 ℤ + 2 * S_p006 ℤ
      = (PowerSeries.invOfUnit φNeg2 1 * φNeg2) * (phi6 ℤ + 2 * S_p006 ℤ) := by
          rw [invOfUnit_mul_of_eq_one hφNeg2_cc, one_mul]
    _ = PowerSeries.invOfUnit φNeg2 1 * (φNeg2 * (phi6 ℤ + 2 * S_p006 ℤ)) := by ring
    _ = PowerSeries.invOfUnit φNeg2 1 *
          (ramanujanChi ℤ * (1 + 6 * (legendreLambert3 ℤ).expand 2 (by decide))) := by
          rw [hcleared]
    _ = _ := by ring

/-- Catalog ID: LN_p006_mt6_01 -/
theorem LN_p006_mt6_01 (R : Type*) [CommRing R] : LN_p006_mt6_01_statement R := by
  let φ : ℤ →+* R := Int.castRingHom R
  have h := congrArg (PowerSeries.map φ) LN_p006_mt6_01_int
  unfold LN_p006_mt6_01_statement at h ⊢
  have hmap_phi6 : PowerSeries.map φ (phi6 ℤ) = phi6 R := by
    unfold phi6
    rw [map_psSum]
    refine psSum_congr fun n ↦ ?_
    simp only [map_mul, map_pow, map_neg, map_one, PowerSeries.map_X, map_qPochhammer]
    rw [map_invOfUnit_of_eq_one φ (constantCoeff_qPochhammer_eq_one (by simp) (2 * n)),
      map_qPochhammer, map_neg, PowerSeries.map_X]
  have hmap_S : PowerSeries.map φ (psSum fun m ↦ (X : ℤ⟦X⟧) ^ (m + 1) *
        qPochhammer (-X : ℤ⟦X⟧) X (2 * m + 1) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (m + 1)) 1) =
      psSum fun m ↦ (X : R⟦X⟧) ^ (m + 1) *
        qPochhammer (-X : R⟦X⟧) X (2 * m + 1) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) 1 := by
    rw [map_psSum]
    refine psSum_congr fun m ↦ ?_
    simp only [map_mul, map_pow, map_neg, PowerSeries.map_X, map_qPochhammer]
    rw [map_invOfUnit_of_eq_one φ (constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (m + 1)),
      map_qPochhammer, map_pow, PowerSeries.map_X]
  have hmap_L3 : PowerSeries.map φ (legendreLambert3 ℤ) = legendreLambert3 R := by
    ext d; simp [legendreLambert3, φ]
  have hφNeg2_cc : ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [negSubst]
  simp only [map_add, map_mul, map_one, map_ofNat, hmap_phi6, hmap_S,
    map_ramanujanChi ℤ φ, map_invOfUnit_of_eq_one φ hφNeg2_cc, map_expand_eq φ,
    map_negSubst_eq φ, map_ramanujanPhi ℤ φ, hmap_L3] at h
  exact h

end LostNotebook.MockTheta.SixthOrder
