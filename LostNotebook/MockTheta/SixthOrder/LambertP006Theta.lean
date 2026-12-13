/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.BilateralTheta
public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra

/-!
# Theta & Product Identities for `LN_p006_mt6_01`

Purely elementary proofs over `ℤ⟦X⟧` of the two 2D theta identities and infinite-product
bridges used in the degree-2 theta proof of Ramanujan's Lost Notebook p. 6 / p. 16
sixth-order mock theta identity `LN_p006_mt6_01`:

1. **(ID1)** `phi_mul_phi3_sub_four_psi2_psi6`:
   `φ(q) φ(q³) - 4 q ψ(q²) ψ(q⁶) = φ(-q) φ(-q³)` (2D lattice parity bijection).
2. **(ID2)** `psiNeg_mul_psiNeg3`:
   `ψ(-q) ψ(-q³) = φ(q⁶) ψ(q⁴) - q φ(q²) ψ(q¹²)` (2D lattice parity bijection).
3. Infinite-product bridges:
   - `(q; q)_∞ * (-q²; q²)_∞ = ψ(-q)`
   - `f(q, q⁵) = (-q; q²)_∞ * ψ(-q³)`
   - `(q²; q²)²_∞ = ψ(q) * (q; q)_∞`
   - `ψ(q) * φ(-q²) = (q²; q²)²_∞ * (-q; q²)_∞`
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook LostNotebook.Core.BilateralTheta

namespace LostNotebook.MockTheta.SixthOrder

/-! ### Section 1: Shared 1D Quadratic-Exponent Helpers & Identity (ID1) -/

section Identity1

lemma bound_mul_qSq {c : ℕ} (hc : 1 ≤ c) (m : ℤ) : m.natAbs ≤ c * qSq m + 1 := by
  have h := bound_qSq m
  nlinarith

lemma bound_mul_qTri {c : ℕ} (hc : 1 ≤ c) (m : ℤ) : m.natAbs ≤ c * qTri m + 1 := by
  have h := bound_qTri m
  nlinarith

private lemma bound_mul_qPsiNeg {c : ℕ} (hc : 1 ≤ c) (m : ℤ) : m.natAbs ≤ c * qPsiNeg m + 1 := by
  have h := bound_qPsiNeg m
  nlinarith

lemma qSq_cast (m : ℤ) : (qSq m : ℤ) = m ^ 2 := by
  unfold qSq
  rw [Nat.cast_mul, Int.natAbs_mul_self', sq]

private lemma qPsiNeg_cast' (m : ℤ) : (qPsiNeg m : ℤ) = 2 * m ^ 2 + m := by
  have h := qPsiNeg_cast m
  linarith [show m * (2 * m + 1) = 2 * m ^ 2 + m by ring]

private lemma sAlt_mul_sAlt_eq (m n : ℤ) :
    sAlt m * sAlt n = if (m + n) % 2 = 0 then (1 : ℤ) else -1 := by
  unfold sAlt
  rw [← Units.val_mul, ← Int.negOnePow_add]
  by_cases h : (m + n) % 2 = 0
  · rw [ite_eq_left h]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, m + n = 2 * k := ⟨(m + n) / 2, by omega⟩
    rw [hk, Int.negOnePow_even _ ⟨k, by omega⟩]
    rfl
  · rw [ite_eq_right h]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, m + n = 2 * k + 1 := ⟨(m + n - 1) / 2, by omega⟩
    rw [hk, Int.negOnePow_odd _ ⟨k, by omega⟩]
    rfl

private lemma qTri_neg_sub_one (n : ℤ) : qTri (-1 - n) = qTri n := by
  have h1 := two_mul_qTri (-1 - n)
  have h2 := two_mul_qTri n
  have h3 : (-1 - n) * (-1 - n + 1) = n * (n + 1) := by ring
  omega

/-- **(ID1)**: `φ(q) φ(q³) - 4 q ψ(q²) ψ(q⁶) = φ(-q) φ(-q³)` in `ℤ⟦X⟧`. -/
theorem phi_mul_phi3_sub_four_psi2_psi6 :
    ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 3 (by decide) -
        4 * (X : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 2 (by decide) *
          (ramanujanPsi ℤ).expand 6 (by decide) =
      negSubst ℤ (ramanujanPhi ℤ) * (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) := by
  have hphi : ramanujanPhi ℤ = theta1D qSq (fun _ ↦ 1) := ramanujanPhi_eq_theta1D
  have hphi3 : (ramanujanPhi ℤ).expand 3 (by decide) = theta1D (fun m ↦ 3 * qSq m) (fun _ ↦ 1) := by
    rw [hphi, expand_theta1D bound_qSq]
  have hnphi : negSubst ℤ (ramanujanPhi ℤ) = theta1D qSq sAlt := negSubst_ramanujanPhi_eq_theta1D
  have hnphi3 : (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) =
      theta1D (fun m ↦ 3 * qSq m) sAlt := by
    rw [hnphi, expand_theta1D bound_qSq]
  have h2psi2 : (2 : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 2 (by decide) =
      theta1D (fun m ↦ 2 * qTri m) (fun _ ↦ 1) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) two_mul_ramanujanPsi_eq_theta1D
    rw [map_mul, map_ofNat, expand_theta1D bound_qTri] at h
    exact h
  have h2psi6 : (2 : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 6 (by decide) =
      theta1D (fun m ↦ 6 * qTri m) (fun _ ↦ 1) := by
    have h := congrArg (PowerSeries.expand 6 (by decide)) two_mul_ramanujanPsi_eq_theta1D
    rw [map_mul, map_ofNat, expand_theta1D bound_qTri] at h
    exact h
  have h4psi : 4 * (X : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 2 (by decide) *
      (ramanujanPsi ℤ).expand 6 (by decide) =
      (X : ℤ⟦X⟧) ^ 1 *
        (theta1D (fun m ↦ 2 * qTri m) (fun _ ↦ 1) *
          theta1D (fun m ↦ 6 * qTri m) (fun _ ↦ 1)) := by
    rw [← h2psi2, ← h2psi6]; ring
  suffices hdiff :
      ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 3 (by decide) -
        negSubst ℤ (ramanujanPhi ℤ) * (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) =
      4 * (X : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 2 (by decide) *
        (ramanujanPsi ℤ).expand 6 (by decide) by
    linear_combination hdiff
  rw [hnphi3, hnphi, hphi3, hphi, h4psi]
  ext d
  rw [map_sub,
    coeff_theta1D_mul_eq_finsum bound_qSq (bound_mul_qSq (by decide)),
    coeff_theta1D_mul_eq_finsum bound_qSq (bound_mul_qSq (by decide)),
    coeff_X_pow_mul_theta1D_mul_eq_finsum (bound_mul_qTri (by decide)) (bound_mul_qTri (by decide))]
  have hfin1 := theta2D_support_finite bound_qSq (bound_mul_qSq (c := 3) (by decide))
    (fun _ ↦ (1 : ℤ)) 0 d
  have hfin2 := theta2D_support_finite bound_qSq (bound_mul_qSq (c := 3) (by decide))
    (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hfinR := theta2D_support_finite (bound_mul_qTri (c := 2) (by decide))
    (bound_mul_qTri (c := 6) (by decide)) (fun _ ↦ (1 : ℤ)) 1 d
  simp only [add_zero] at hfin1 hfin2
  have hLHS :
      (∑ᶠ p : ℤ × ℤ, if qSq p.1 + 3 * qSq p.2 = d then (1 : ℤ) * 1 else 0) -
        (∑ᶠ p : ℤ × ℤ, if qSq p.1 + 3 * qSq p.2 = d then sAlt p.1 * sAlt p.2 else 0) =
      2 * ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 ≠ 0 then
          (if qSq p.1 + 3 * qSq p.2 = d then (1 : ℤ) else 0) else 0 := by
    have hfin_odd : (Function.support fun p : ℤ × ℤ ↦
        if (p.1 + p.2) % 2 ≠ 0 then (if qSq p.1 + 3 * qSq p.2 = d then (1 : ℤ) else 0) else 0).Finite :=
      hfin1.subset fun p hp ↦ by
        simp only [Function.mem_support, ne_eq] at hp ⊢
        intro h0; exact hp (by simp [h0])
    simp only [mul_one]
    rw [← finsum_sub_distrib hfin1 hfin2, two_mul, ← finsum_add_distrib hfin_odd hfin_odd]
    congr 1; ext p
    rw [sAlt_mul_sAlt_eq]
    by_cases hq : qSq p.1 + 3 * qSq p.2 = d <;> by_cases hp : (p.1 + p.2) % 2 = 0 <;> simp [hq, hp]
  have hRHS :
      (∑ᶠ p : ℤ × ℤ, if 2 * qTri p.1 + 6 * qTri p.2 + 1 = d then (1 : ℤ) * 1 else 0) =
      2 * ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          (if 2 * qTri p.1 + 6 * qTri p.2 + 1 = d then (1 : ℤ) else 0) else 0 := by
    simp only [mul_one]
    rw [finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) hfinR]
    have hswap :
        (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
            (if 2 * qTri p.1 + 6 * qTri p.2 + 1 = d then (1 : ℤ) else 0) else 0) =
        ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
            (if 2 * qTri p.1 + 6 * qTri p.2 + 1 = d then (1 : ℤ) else 0) else 0 :=
      finsum_pred_eq_finsum_pred
        (fun p : ℤ × ℤ ↦ (p.1, -1 - p.2)) (fun p : ℤ × ℤ ↦ (p.1, -1 - p.2))
        (fun p hp ↦ by dsimp at hp ⊢; omega) (fun p hp ↦ by dsimp at hp ⊢; omega)
        (fun p _ ↦ Prod.ext rfl (by omega)) (fun p _ ↦ Prod.ext rfl (by omega))
        _ _ (fun p _ ↦ by dsimp; rw [qTri_neg_sub_one])
    rw [hswap]; ring
  rw [hLHS, hRHS]
  congr 1
  refine finsum_pred_eq_finsum_pred
    (fun p : ℤ × ℤ ↦ ((p.1 + 3 * p.2 - 1) / 2, (p.1 - p.2 - 1) / 2))
    (fun q : ℤ × ℤ ↦ ((q.1 + 3 * q.2 + 2) / 2, (q.1 - q.2) / 2))
    (fun p hp ↦ by dsimp at hp ⊢; omega)
    (fun q hq ↦ by dsimp at hq ⊢; omega)
    (fun p hp ↦ Prod.ext (by dsimp at hp ⊢; omega) (by dsimp at hp ⊢; omega))
    (fun q hq ↦ Prod.ext (by dsimp at hq ⊢; omega) (by dsimp at hq ⊢; omega))
    _ _ (fun p hp ↦ ?_)
  dsimp only
  have heq : 2 * qTri ((p.1 + 3 * p.2 - 1) / 2) + 6 * qTri ((p.1 - p.2 - 1) / 2) + 1 =
      qSq p.1 + 3 * qSq p.2 := by
    have h1 := two_mul_qTri ((p.1 + 3 * p.2 - 1) / 2)
    have h2 := two_mul_qTri ((p.1 - p.2 - 1) / 2)
    have hs1 := qSq_cast p.1
    have hs2 := qSq_cast p.2
    have hd1 : 2 * ((p.1 + 3 * p.2 - 1) / 2) = p.1 + 3 * p.2 - 1 := by omega
    have hd2 : 2 * ((p.1 - p.2 - 1) / 2) = p.1 - p.2 - 1 := by omega
    have h4 : 4 * (2 * (qTri ((p.1 + 3 * p.2 - 1) / 2) : ℤ) +
          6 * (qTri ((p.1 - p.2 - 1) / 2) : ℤ) + 1) =
        4 * ((qSq p.1 : ℤ) + 3 * (qSq p.2 : ℤ)) := by
      set r := (p.1 + 3 * p.2 - 1) / 2
      set s := (p.1 - p.2 - 1) / 2
      linear_combination 4 * h1 + 12 * h2 - 4 * hs1 - 12 * hs2 +
        (2 * r + p.1 + 3 * p.2 + 1) * hd1 + 3 * (2 * s + p.1 - p.2 + 1) * hd2
    omega
  rw [heq]

end Identity1

/-! ### Section 2: Identity (ID2) `ψ(-q) ψ(-q³) = φ(q⁶) ψ(q⁴) - q φ(q²) ψ(q¹²)` & Product Bridges -/

section Identity2

/-- **(ID2)**: `ψ(-q) ψ(-q³) = φ(q⁶) ψ(q⁴) - q φ(q²) ψ(q¹²)` in `ℤ⟦X⟧`. -/
theorem psiNeg_mul_psiNeg3 :
    negSubst ℤ (ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide) =
      (ramanujanPhi ℤ).expand 6 (by decide) * (ramanujanPsi ℤ).expand 4 (by decide) -
        (X : ℤ⟦X⟧) * (ramanujanPhi ℤ).expand 2 (by decide) *
          (ramanujanPsi ℤ).expand 12 (by decide) := by
  have hpsi : negSubst ℤ (ramanujanPsi ℤ) = theta1D qPsiNeg sAlt :=
    negSubst_ramanujanPsi_eq_theta1D
  have hpsi3 : (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide) =
      theta1D (fun m ↦ 3 * qPsiNeg m) sAlt := by
    rw [hpsi, expand_theta1D bound_qPsiNeg]
  have hphi6 : (ramanujanPhi ℤ).expand 6 (by decide) =
      theta1D (fun m ↦ 6 * qSq m) (fun _ ↦ 1) := by
    rw [ramanujanPhi_eq_theta1D, expand_theta1D bound_qSq]
  have hphi2 : (ramanujanPhi ℤ).expand 2 (by decide) =
      theta1D (fun m ↦ 2 * qSq m) (fun _ ↦ 1) := by
    rw [ramanujanPhi_eq_theta1D, expand_theta1D bound_qSq]
  have h2psi4 : (2 : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 4 (by decide) =
      theta1D (fun m ↦ 4 * qTri m) (fun _ ↦ 1) := by
    have h := congrArg (PowerSeries.expand 4 (by decide)) two_mul_ramanujanPsi_eq_theta1D
    rw [map_mul, map_ofNat, expand_theta1D bound_qTri] at h
    exact h
  have h2psi12 : (2 : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 12 (by decide) =
      theta1D (fun m ↦ 12 * qTri m) (fun _ ↦ 1) := by
    have h := congrArg (PowerSeries.expand 12 (by decide)) two_mul_ramanujanPsi_eq_theta1D
    rw [map_mul, map_ofNat, expand_theta1D bound_qTri] at h
    exact h
  suffices h2 : (2 : ℤ⟦X⟧) * (negSubst ℤ (ramanujanPsi ℤ) *
        (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide)) =
      theta1D (fun m ↦ 6 * qSq m) (fun _ ↦ 1) * theta1D (fun m ↦ 4 * qTri m) (fun _ ↦ 1) -
        (X : ℤ⟦X⟧) ^ 1 * (theta1D (fun m ↦ 2 * qSq m) (fun _ ↦ 1) *
          theta1D (fun m ↦ 12 * qTri m) (fun _ ↦ 1)) by
    ext d
    have hd := congrArg (PowerSeries.coeff d) h2
    have hmul : (2 : ℤ⟦X⟧) * ((ramanujanPhi ℤ).expand 6 (by decide) *
          (ramanujanPsi ℤ).expand 4 (by decide) -
        (X : ℤ⟦X⟧) * (ramanujanPhi ℤ).expand 2 (by decide) *
          (ramanujanPsi ℤ).expand 12 (by decide)) =
        theta1D (fun m ↦ 6 * qSq m) (fun _ ↦ 1) * theta1D (fun m ↦ 4 * qTri m) (fun _ ↦ 1) -
          (X : ℤ⟦X⟧) ^ 1 * (theta1D (fun m ↦ 2 * qSq m) (fun _ ↦ 1) *
            theta1D (fun m ↦ 12 * qTri m) (fun _ ↦ 1)) := by
      rw [← hphi6, ← hphi2, ← h2psi4, ← h2psi12]; ring
    rw [← hmul] at hd
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul] at hd
    omega
  rw [hpsi3, hpsi]
  ext d
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_sub,
    coeff_theta1D_mul_eq_finsum bound_qPsiNeg (bound_mul_qPsiNeg (by decide)),
    coeff_theta1D_mul_eq_finsum (bound_mul_qSq (by decide)) (bound_mul_qTri (by decide)),
    coeff_X_pow_mul_theta1D_mul_eq_finsum (bound_mul_qSq (by decide)) (bound_mul_qTri (by decide))]
  have hfinL := theta2D_support_finite bound_qPsiNeg (bound_mul_qPsiNeg (c := 3) (by decide))
    (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hfinR1 := theta2D_support_finite (bound_mul_qSq (c := 6) (by decide))
    (bound_mul_qTri (c := 4) (by decide)) (fun _ ↦ (1 : ℤ)) 0 d
  have hfinR2 := theta2D_support_finite (bound_mul_qSq (c := 2) (by decide))
    (bound_mul_qTri (c := 12) (by decide)) (fun _ ↦ (1 : ℤ)) 1 d
  simp only [add_zero] at hfinL hfinR1
  rw [finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) hfinL]
  have hL_even :
      (∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          (if qPsiNeg p.1 + 3 * qPsiNeg p.2 = d then sAlt p.1 * sAlt p.2 else 0) else 0) =
      ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          (if qPsiNeg p.1 + 3 * qPsiNeg p.2 = d then (1 : ℤ) else 0) else 0 := by
    congr 1; ext p
    by_cases hp : (p.1 + p.2) % 2 = 0
    · rw [ite_eq_left hp, ite_eq_left hp, sAlt_mul_sAlt_eq, ite_eq_left hp]
    · simp [hp]
  have hL_odd :
      (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
          (if qPsiNeg p.1 + 3 * qPsiNeg p.2 = d then sAlt p.1 * sAlt p.2 else 0) else 0) =
      -(∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
          (if qPsiNeg p.1 + 3 * qPsiNeg p.2 = d then (1 : ℤ) else 0) else 0) := by
    rw [← finsum_neg_distrib]
    congr 1; ext p
    by_cases hp : (p.1 + p.2) % 2 = 0
    · simp [hp]
    · rw [ite_eq_left hp, ite_eq_left hp, sAlt_mul_sAlt_eq, ite_eq_right hp]
      split_ifs <;> simp
  have hR1 :
      (∑ᶠ q : ℤ × ℤ, if 6 * qSq q.1 + 4 * qTri q.2 = d then (1 : ℤ) * 1 else 0) =
      2 * ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          (if qPsiNeg p.1 + 3 * qPsiNeg p.2 = d then (1 : ℤ) else 0) else 0 := by
    simp only [mul_one]
    rw [finsum_split_pred (fun q : ℤ × ℤ ↦ (q.1 + q.2) % 2 = 0) hfinR1]
    have hswap :
        (∑ᶠ q : ℤ × ℤ, if ¬ (q.1 + q.2) % 2 = 0 then
            (if 6 * qSq q.1 + 4 * qTri q.2 = d then (1 : ℤ) else 0) else 0) =
        ∑ᶠ q : ℤ × ℤ, if (q.1 + q.2) % 2 = 0 then
            (if 6 * qSq q.1 + 4 * qTri q.2 = d then (1 : ℤ) else 0) else 0 :=
      finsum_pred_eq_finsum_pred
        (fun q : ℤ × ℤ ↦ (q.1, -1 - q.2)) (fun q : ℤ × ℤ ↦ (q.1, -1 - q.2))
        (fun q hq ↦ by dsimp at hq ⊢; omega) (fun q hq ↦ by dsimp at hq ⊢; omega)
        (fun q _ ↦ Prod.ext rfl (by omega)) (fun q _ ↦ Prod.ext rfl (by omega))
        _ _ (fun q _ ↦ by dsimp; rw [qTri_neg_sub_one])
    rw [hswap, ← two_mul]
    congr 1
    refine finsum_pred_eq_finsum_pred
      (fun q : ℤ × ℤ ↦ ((q.2 + 3 * q.1) / 2, (q.2 - q.1) / 2))
      (fun p : ℤ × ℤ ↦ ((p.1 - p.2) / 2, (p.1 + 3 * p.2) / 2))
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ Prod.ext (by dsimp at hq ⊢; omega) (by dsimp at hq ⊢; omega))
      (fun p hp ↦ Prod.ext (by dsimp at hp ⊢; omega) (by dsimp at hp ⊢; omega))
      _ _ (fun q hq ↦ ?_)
    dsimp only
    have heq : qPsiNeg ((q.2 + 3 * q.1) / 2) + 3 * qPsiNeg ((q.2 - q.1) / 2) =
        6 * qSq q.1 + 4 * qTri q.2 := by
      have h1 := qPsiNeg_cast' ((q.2 + 3 * q.1) / 2)
      have h2 := qPsiNeg_cast' ((q.2 - q.1) / 2)
      have h3 := qSq_cast q.1
      have h4 := two_mul_qTri q.2
      have hd1 : 2 * ((q.2 + 3 * q.1) / 2) = q.2 + 3 * q.1 := by omega
      have hd2 : 2 * ((q.2 - q.1) / 2) = q.2 - q.1 := by omega
      zify
      nlinarith
    rw [heq]
  have hR2 :
      (∑ᶠ q : ℤ × ℤ, if 2 * qSq q.1 + 12 * qTri q.2 + 1 = d then (1 : ℤ) * 1 else 0) =
      2 * ∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
          (if qPsiNeg p.1 + 3 * qPsiNeg p.2 = d then (1 : ℤ) else 0) else 0 := by
    simp only [mul_one]
    rw [finsum_split_pred (fun q : ℤ × ℤ ↦ ¬ (q.1 + q.2) % 2 = 0) hfinR2]
    have hswap :
        (∑ᶠ q : ℤ × ℤ, if ¬ ¬ (q.1 + q.2) % 2 = 0 then
            (if 2 * qSq q.1 + 12 * qTri q.2 + 1 = d then (1 : ℤ) else 0) else 0) =
        ∑ᶠ q : ℤ × ℤ, if ¬ (q.1 + q.2) % 2 = 0 then
            (if 2 * qSq q.1 + 12 * qTri q.2 + 1 = d then (1 : ℤ) else 0) else 0 :=
      finsum_pred_eq_finsum_pred
        (fun q : ℤ × ℤ ↦ (q.1, -1 - q.2)) (fun q : ℤ × ℤ ↦ (q.1, -1 - q.2))
        (fun q hq ↦ by dsimp at hq ⊢; omega) (fun q hq ↦ by dsimp at hq ⊢; omega)
        (fun q _ ↦ Prod.ext rfl (by omega)) (fun q _ ↦ Prod.ext rfl (by omega))
        _ _ (fun q _ ↦ by dsimp; rw [qTri_neg_sub_one])
    rw [hswap, ← two_mul]
    congr 1
    refine finsum_pred_eq_finsum_pred
      (fun q : ℤ × ℤ ↦ ((q.1 + 3 * q.2 + 1) / 2, (q.1 - q.2 - 1) / 2))
      (fun p : ℤ × ℤ ↦ ((p.1 + 3 * p.2 + 1) / 2, (p.1 - p.2 - 1) / 2))
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ Prod.ext (by dsimp at hq ⊢; omega) (by dsimp at hq ⊢; omega))
      (fun p hp ↦ Prod.ext (by dsimp at hp ⊢; omega) (by dsimp at hp ⊢; omega))
      _ _ (fun q hq ↦ ?_)
    dsimp only
    have heq : qPsiNeg ((q.1 + 3 * q.2 + 1) / 2) + 3 * qPsiNeg ((q.1 - q.2 - 1) / 2) =
        2 * qSq q.1 + 12 * qTri q.2 + 1 := by
      have h1 := qPsiNeg_cast' ((q.1 + 3 * q.2 + 1) / 2)
      have h2 := qPsiNeg_cast' ((q.1 - q.2 - 1) / 2)
      have h3 := qSq_cast q.1
      have h4 := two_mul_qTri q.2
      have hd1 : 2 * ((q.1 + 3 * q.2 + 1) / 2) = q.1 + 3 * q.2 + 1 := by omega
      have hd2 : 2 * ((q.1 - q.2 - 1) / 2) = q.1 - q.2 - 1 := by omega
      zify
      nlinarith
    rw [heq]
  rw [hL_even, hL_odd, hR1, hR2]
  ring

private lemma qPochhammerInf_mul_neg_eq {a q : ℤ⟦X⟧}
    (hq : q.constantCoeff = 0) :
    qPochhammerInf a q * qPochhammerInf (-a) q = qPochhammerInf (a ^ 2) (q ^ 2) := by
  have hfin : ∀ N : ℕ, qPochhammer a q N * qPochhammer (-a) q N = qPochhammer (a ^ 2) (q ^ 2) N := by
    intro N
    induction N with
    | zero => simp [qPochhammer_zero]
    | succ k ih =>
      rw [qPochhammer_succ, qPochhammer_succ, qPochhammer_succ]
      have hfac : (1 - a * q ^ k) * (1 - -a * q ^ k) = 1 - a ^ 2 * (q ^ 2) ^ k := by
        rw [← pow_mul, mul_comm 2 k, pow_mul]; ring
      calc (qPochhammer a q k * (1 - a * q ^ k)) * (qPochhammer (-a) q k * (1 - -a * q ^ k))
          = (qPochhammer a q k * qPochhammer (-a) q k) *
              ((1 - a * q ^ k) * (1 - -a * q ^ k)) := by ring
        _ = qPochhammer (a ^ 2) (q ^ 2) k * (1 - a ^ 2 * (q ^ 2) ^ k) := by rw [ih, hfac]
  ext d
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have h1 : ∀ j ≤ d, (qPochhammerInf a q).coeff j = (qPochhammer a q (d + 1)).coeff j :=
    fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm
  have h2 : ∀ j ≤ d, (qPochhammerInf (-a) q).coeff j = (qPochhammer (-a) q (d + 1)).coeff j :=
    fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm
  rw [coeff_mul_eq_of_forall_coeff_eq h1 h2, hfin (d + 1),
    coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega)]

/-- `(q; q)_∞ * (-q²; q²)_∞ = ψ(-q)` in `ℤ⟦X⟧`. -/
theorem eulerProd_mul_qPochhammerInf_negSq_eq_negSubst_psi :
    eulerProd ℤ * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) =
      negSubst ℤ (ramanujanPsi ℤ) := by
  have hunit : IsUnit (ramanujanChi ℤ) :=
    isUnit_qPochhammerInf (by simp)
  apply hunit.mul_left_cancel
  have hpsi_neg : ramanujanChi ℤ * negSubst ℤ (ramanujanPsi ℤ) = eulerProdPow ℤ 2 := by
    have h := congrArg (negSubst ℤ) (ramanujanPsi_mul_qPochhammerInf ℤ)
    rw [map_mul, negSubst_qPochhammerInf, negSubst_X, map_pow, negSubst_X, neg_sq,
      show eulerProdPow ℤ 2 = qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) from rfl,
      negSubst_qPochhammerInf, map_pow, negSubst_X, neg_sq] at h
    unfold ramanujanChi eulerProdPow
    simpa [mul_comm] using h
  have hsq2 : qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) *
      qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) := by
    have h := qPochhammerInf_mul_neg_eq (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 2) (by simp)
    rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = (X : ℤ⟦X⟧) ^ 4 by ring] at h
    exact h
  have hsq1 : qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 2) =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) := by
    have h := qPochhammerInf_mul_neg_eq (a := (X : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧) ^ 2) (by simp)
    rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = (X : ℤ⟦X⟧) ^ 4 by ring] at h
    exact h
  have hsplit2 : qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
      qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) = eulerProdPow ℤ 2 := by
    have h := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 2)
      (by simp) (m := 2) (by decide)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
      pow_one] at h
    rw [show (X : ℤ⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 by ring,
      show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h
    exact h.symm
  rw [hpsi_neg, eulerProd_split_even_odd ℤ]
  calc ramanujanChi ℤ * (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * eulerProdPow ℤ 2 *
        qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2))
      = (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 2)) *
          (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) *
            qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2)) := by
        unfold ramanujanChi eulerProdPow; ring
    _ = qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) := by
        rw [hsq1, hsq2]
    _ = eulerProdPow ℤ 2 := hsplit2

/-- `f(q, q⁵) = (-q; q²)_∞ * ψ(-q³)` in `ℤ⟦X⟧`. -/
theorem fTheta_X_X5_eq_chi_mul_negSubst_psi3 :
    fTheta (X : ℤ⟦X⟧) (X ^ 5) =
      ramanujanChi ℤ * (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide) := by
  have hmulti := qPochhammerInf_multisection (a := (-X : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧) ^ 2)
    (by simp) (m := 3) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
    pow_one] at hmulti
  rw [show (-X : ℤ⟦X⟧) * X ^ 2 = -(X ^ 3) by ring,
    show (-X : ℤ⟦X⟧) * (X ^ 2) ^ 2 = -(X ^ 5) by ring,
    show ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring] at hmulti
  have hpsi3 : qPochhammerInf (-((X : ℤ⟦X⟧) ^ 3)) (X ^ 6) *
      (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide) = eulerProdPow ℤ 6 := by
    have hpsi_neg : qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 2) * negSubst ℤ (ramanujanPsi ℤ) =
        eulerProdPow ℤ 2 := by
      have h := congrArg (negSubst ℤ) (ramanujanPsi_mul_qPochhammerInf ℤ)
      rw [map_mul, negSubst_qPochhammerInf, negSubst_X, map_pow, negSubst_X, neg_sq,
        show eulerProdPow ℤ 2 = qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) from rfl,
        negSubst_qPochhammerInf, map_pow, negSubst_X, neg_sq] at h
      unfold eulerProdPow
      simpa [mul_comm] using h
    have h3 := congrArg (PowerSeries.expand 3 (by decide)) hpsi_neg
    have he2 : (eulerProdPow ℤ 2).expand 3 (by decide) = eulerProdPow ℤ 6 := by
      unfold eulerProdPow
      rw [expand_qPochhammerInf' 3 (by decide) (by simp)]
      simp [map_pow, ← pow_mul]
    rw [map_mul, expand_qPochhammerInf' 3 (by decide) (by simp), he2] at h3
    simpa [map_neg, map_pow, PowerSeries.expand_X, ← pow_mul] using h3
  unfold fTheta ramanujanChi
  rw [show (X : ℤ⟦X⟧) * X ^ 5 = X ^ 6 by ring, hmulti]
  calc qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 6) * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 5)) (X ^ 6) *
        qPochhammerInf ((X : ℤ⟦X⟧) ^ 6) (X ^ 6)
      = qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 6) * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 5)) (X ^ 6) *
          (qPochhammerInf (-((X : ℤ⟦X⟧) ^ 3)) (X ^ 6) *
            (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide)) := by
        rw [hpsi3]; rfl
    _ = _ := by ring

/-- `(q²; q²)²_∞ = ψ(q) * (q; q)_∞` in `ℤ⟦X⟧`. -/
theorem eulerProdPow_two_sq_eq_psi_mul_eulerProd :
    eulerProdPow ℤ 2 ^ 2 = ramanujanPsi ℤ * eulerProd ℤ := by
  rw [eulerProd_split_even_odd ℤ, sq, ← ramanujanPsi_mul_qPochhammerInf ℤ]
  ring

/-- `ψ(q) * φ(-q²) = (q²; q²)²_∞ * (-q; q²)_∞` in `ℤ⟦X⟧`. -/
theorem psi_mul_phiNeg2_eq_euler2_sq_mul_chi :
    ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) =
      eulerProdPow ℤ 2 ^ 2 * ramanujanChi ℤ := by
  rw [← ramanujanChi_mul_eulerProd_eq_phiNeg_expand_two ℤ,
    eulerProdPow_two_sq_eq_psi_mul_eulerProd]
  ring

end Identity2

end LostNotebook.MockTheta.SixthOrder
