/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.LSNeg

/-!
# Second-Half Level-5 Theta Identities (`piece5B_lsq`, `piece6B_lsq`) for 10th-Order (5)–(6)

Derives `piece5B_lsq` and `piece6B_lsq` from Ramanujan's degree-2 continued-fraction modular
equation `LN_p365_eq10a_cleared` (`RogersRamanujanCF/Modular.lean`), cubic `G`/`H` product
identities (`jTheta_neg_mul`), and Watson's level-5 identities (`LSNeg.lean`).
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.HickersonG
open LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.MockTheta.TenthOrder

private lemma rogersG_cube_prod :
    eulerProdPow ℤ 20 * (eulerProdPow ℤ 2) ^ 2 *
        rogersG ℤ * negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 2 (by decide) =
      (eulerProdPow ℤ 10) ^ 2 * eulerProdPow ℤ 4 * (rogersG ℤ).expand 4 (by decide) := by
  refine toLSQ_injective ?_
  have hnm := jTheta_neg_mul (by norm_num : (1 : ℤ) ^ 2 = 1) 4 (by omega : (0 : ℤ) < 10)
  norm_num at hnm
  have hj4 := (jTheta_GH_expand 2 (by decide)).2
  have hj8 := (jTheta_GH_expand 4 (by decide)).2
  norm_num at hj4 hj8
  have hjm4 : jTheta (-1) 4 10 (by omega) =
      toLSQ (eulerProdPow ℤ 2 * rogersG ℤ * negSubst ℤ (rogersG ℤ)) := by
    have hj := jTheta_neg_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
    simpa [eulerProdPow_two_mul_rogersG_mul_negSubst ℤ] using hj
  rw [hj4, hj8, hjm4] at hnm
  simp only [map_mul, map_pow] at hnm ⊢
  linear_combination hnm

private lemma rogersH_cube_prod :
    eulerProdPow ℤ 20 * (eulerProdPow ℤ 2) ^ 2 *
        rogersH ℤ * negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 2 (by decide) =
      (eulerProdPow ℤ 10) ^ 2 * eulerProdPow ℤ 4 * (rogersH ℤ).expand 4 (by decide) := by
  refine toLSQ_injective ?_
  have hnm := jTheta_neg_mul (by norm_num : (1 : ℤ) ^ 2 = 1) 2 (by omega : (0 : ℤ) < 10)
  norm_num at hnm
  have hj2 := (jTheta_GH_expand 2 (by decide)).1
  have hj4 := (jTheta_GH_expand 4 (by decide)).1
  norm_num at hj2 hj4
  have hjm2 : jTheta (-1) 2 10 (by omega) =
      toLSQ (eulerProdPow ℤ 2 * rogersH ℤ * negSubst ℤ (rogersH ℤ)) := by
    have hj := jTheta_neg_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
    simpa [eulerProdPow_two_mul_rogersH_mul_negSubst ℤ] using hj
  rw [hj2, hj4, hjm2] at hnm
  simp only [map_mul, map_pow] at hnm ⊢
  linear_combination hnm

private lemma rogersG_cube_prod_phi :
    (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
        rogersG ℤ * negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) * (rogersG ℤ).expand 4 (by decide) := by
  have hphi2 := negSubst_phi_mul_euler_expand 2 (by decide)
  have hphi10 := negSubst_phi_mul_euler_expand 10 (by decide)
  apply ((isUnit_eulerProdPow ℤ (k := 4) (by decide)).mul
    (isUnit_eulerProdPow ℤ (k := 20) (by decide))).mul_left_cancel
  calc eulerProdPow ℤ 4 * eulerProdPow ℤ 20 *
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
            rogersG ℤ * negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 2 (by decide))
      = eulerProdPow ℤ 20 * ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4) *
          rogersG ℤ * negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 2 (by decide) := by ring
    _ = eulerProdPow ℤ 20 * (eulerProdPow ℤ 2) ^ 2 *
          rogersG ℤ * negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 2 (by decide) := by rw [hphi2]
    _ = (eulerProdPow ℤ 10) ^ 2 * eulerProdPow ℤ 4 * (rogersG ℤ).expand 4 (by decide) :=
          rogersG_cube_prod
    _ = ((negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) * eulerProdPow ℤ 20) *
          eulerProdPow ℤ 4 * (rogersG ℤ).expand 4 (by decide) := by rw [← hphi10]
    _ = _ := by ring

private lemma rogersH_cube_prod_phi :
    (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
        rogersH ℤ * negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) * (rogersH ℤ).expand 4 (by decide) := by
  have hphi2 := negSubst_phi_mul_euler_expand 2 (by decide)
  have hphi10 := negSubst_phi_mul_euler_expand 10 (by decide)
  apply ((isUnit_eulerProdPow ℤ (k := 4) (by decide)).mul
    (isUnit_eulerProdPow ℤ (k := 20) (by decide))).mul_left_cancel
  calc eulerProdPow ℤ 4 * eulerProdPow ℤ 20 *
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
            rogersH ℤ * negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 2 (by decide))
      = eulerProdPow ℤ 20 * ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4) *
          rogersH ℤ * negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 2 (by decide) := by ring
    _ = eulerProdPow ℤ 20 * (eulerProdPow ℤ 2) ^ 2 *
          rogersH ℤ * negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 2 (by decide) := by rw [hphi2]
    _ = (eulerProdPow ℤ 10) ^ 2 * eulerProdPow ℤ 4 * (rogersH ℤ).expand 4 (by decide) :=
          rogersH_cube_prod
    _ = ((negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) * eulerProdPow ℤ 20) *
          eulerProdPow ℤ 4 * (rogersH ℤ).expand 4 (by decide) := by rw [← hphi10]
    _ = _ := by ring

private lemma rogersCF_master_rels :
    let a : ℤ⟦X⟧ := rogersCF ℤ
    let b : ℤ⟦X⟧ := negSubst ℤ (rogersCF ℤ)
    let c : ℤ⟦X⟧ := (rogersCF ℤ).expand 2 (by decide)
    (2 * a * b - a ^ 2 - c = X * a * b ^ 2 * c * (a ^ 2 + c)) ∧
    ((1 - 2 * X * a ^ 2 * b * c + X * a * b ^ 2 * c) * c = (1 + X * a * b ^ 2 * c) * a ^ 2) := by
  intro a b c
  have he1 : c - a ^ 2 = X * a * c ^ 2 * (c + a ^ 2) := LN_p365_eq10a_cleared ℤ
  have he2 : c - b ^ 2 = -(X * b * c ^ 2 * (c + b ^ 2)) := by
    have h := congrArg (negSubst ℤ) he1
    have hc : negSubst ℤ c = c := negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩ _
    simp only [map_sub, map_add, map_mul, map_pow, negSubst_X, hc] at h
    linear_combination h
  have hmid : c ^ 2 + c * (a - b) ^ 2 - a ^ 2 * b ^ 2 = 0 := by
    have hfac : (a + b) * (c ^ 2 + c * (a - b) ^ 2 - a ^ 2 * b ^ 2) = 0 := by
      have h1 : c - a ^ 2 - X * a * c ^ 2 * (c + a ^ 2) = 0 := sub_eq_zero.mpr he1
      have h2 : c - b ^ 2 + X * b * c ^ 2 * (c + b ^ 2) = 0 := by linear_combination he2
      linear_combination b * (c + b ^ 2) * h1 + a * (c + a ^ 2) * h2
    have hab0 : (a + b).constantCoeff ≠ 0 := by simp [a, b]
    exact mul_left_cancel_of_constantCoeff_ne_zero hab0 (by simpa using hfac)
  constructor
  · have hc0 : c.constantCoeff ≠ 0 := by simp [c]
    refine mul_left_cancel_of_constantCoeff_ne_zero hc0 ?_
    linear_combination -hmid + b ^ 2 * he1
  · linear_combination he1 + X * a * c * hmid

private lemma base5_four_identities :
    let G1 := rogersG ℤ
    let H1 := rogersH ℤ
    let G2 := G1.expand 2 (by decide)
    let H2 := H1.expand 2 (by decide)
    let φ1 := ramanujanPhi ℤ
    let φ5 := φ1.expand 5 (by decide)
    let φm1 := negSubst ℤ φ1
    let φm5 := φm1.expand 5 (by decide)
    let ψ2 := (ramanujanPsi ℤ).expand 2 (by decide)
    let ψ10 := (ramanujanPsi ℤ).expand 10 (by decide)
    ((φm1 * (φ1 + φ5) - 2 * φm5 * φ5) * (H1 ^ 2 * G2) = φm5 * (φ5 - φ1) * (G1 ^ 2 * H2)) ∧
    ((φm1 * (ψ2 + X * ψ10) + 2 * X * φm5 * ψ10) * (H1 ^ 2 * G2) =
      φm5 * (ψ2 - X * ψ10) * (G1 ^ 2 * H2)) ∧
    ((2 * φm5 * φ5 - φm1 * (φ1 - φ5)) * (G1 ^ 2 * H2) = φm5 * (φ1 + φ5) * (H1 ^ 2 * G2)) ∧
    ((φm1 * (ψ2 - X * ψ10) + 2 * X * φm5 * ψ10) * (G1 ^ 2 * H2) =
      φm5 * (ψ2 + X * ψ10) * (H1 ^ 2 * G2)) := by
  intro G1 H1 G2 H2 φ1 φ5 φm1 φm5 ψ2 ψ10
  set Gn1 := negSubst ℤ G1; set Hn1 := negSubst ℤ H1
  set G4 := G1.expand 4 (by decide); set H4 := H1.expand 4 (by decide)
  set f2 := eulerProdPow ℤ 2
  set a := rogersCF ℤ; set b := negSubst ℤ a; set c := a.expand 2 (by decide)
  have ha : a * G1 = H1 := rogersCF_eq_rogersH_div_rogersG ℤ
  have hb : b * Gn1 = Hn1 := by simpa only [map_mul] using congrArg (negSubst ℤ) ha
  have hc : c * G2 = H2 := by simpa only [map_mul] using congrArg (PowerSeries.expand 2 (by decide)) ha
  have hH4_abc : H4 = a * b * c * G4 := by
    have hH4G4 : H4 * (G1 * Gn1 * G2) = G4 * (H1 * Hn1 * H2) := by
      have hG := rogersG_cube_prod; have hH := rogersH_cube_prod
      have hu : IsUnit ((eulerProdPow ℤ 10) ^ 2 * eulerProdPow ℤ 4) :=
        ((isUnit_eulerProdPow ℤ (k := 10) (by decide)).pow 2).mul
          (isUnit_eulerProdPow ℤ (k := 4) (by decide))
      apply hu.mul_left_cancel
      calc (eulerProdPow ℤ 10) ^ 2 * eulerProdPow ℤ 4 * (H4 * (G1 * Gn1 * G2))
          = ((eulerProdPow ℤ 10) ^ 2 * eulerProdPow ℤ 4 * H4) * (G1 * Gn1 * G2) := by ring
        _ = (eulerProdPow ℤ 20 * (eulerProdPow ℤ 2) ^ 2 * H1 * Hn1 * H2) * (G1 * Gn1 * G2) := by rw [← hH]
        _ = (eulerProdPow ℤ 20 * (eulerProdPow ℤ 2) ^ 2 * G1 * Gn1 * G2) * (H1 * Hn1 * H2) := by ring
        _ = ((eulerProdPow ℤ 10) ^ 2 * eulerProdPow ℤ 4 * G4) * (H1 * Hn1 * H2) := by rw [hG]
        _ = _ := by ring
    have hu : IsUnit (G1 * Gn1 * G2) :=
      ((isUnit_rogersG ℤ).mul ((isUnit_negSubst_iff ℤ).mpr (isUnit_rogersG ℤ))).mul
        ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersG ℤ))
    apply hu.mul_right_cancel
    calc H4 * (G1 * Gn1 * G2) = G4 * (H1 * Hn1 * H2) := hH4G4
      _ = G4 * ((a * G1) * (b * Gn1) * (c * G2)) := by rw [← ha, ← hb, ← hc]
      _ = _ := by ring
  set x : ℤ⟦X⟧ := X * a ^ 2 * b * c
  set y : ℤ⟦X⟧ := X * a * b ^ 2 * c
  have hH_x : X * f2 * H1 * H4 = f2 * G1 * G4 * x := by
    rw [← ha, hH4_abc]; dsimp only [x]; ring
  have hφ1 : φ1 = f2 * G1 * G4 * (1 + x) := by
    refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
    have hsum : 2 * f2 * G1 * G4 = φ1 + φ5 := watson_G_G4_sum
    have hdiff : 2 * X * f2 * H1 * H4 = φ1 - φ5 := watson_H_H4_diff
    simp only [Int.cast_ofNat]; linear_combination -hsum - hdiff + 2 * hH_x
  have hφ5 : φ5 = f2 * G1 * G4 * (1 - x) := by
    refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
    have hsum : 2 * f2 * G1 * G4 = φ1 + φ5 := watson_G_G4_sum
    have hdiff : 2 * X * f2 * H1 * H4 = φ1 - φ5 := watson_H_H4_diff
    simp only [Int.cast_ofNat]; linear_combination -hsum + hdiff - 2 * hH_x
  have hf2n : negSubst ℤ f2 = f2 := negSubst_eulerProdPow_even 2 (by decide) ⟨1, rfl⟩
  have hG4n : negSubst ℤ G4 = G4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
  have hxn : negSubst ℤ x = -y := by
    have hcn : negSubst ℤ c = c := negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩ _
    have hbn : negSubst ℤ b = a := negSubst_negSubst ℤ _
    simp only [x, y, map_mul, map_pow, negSubst_X, hcn, hbn]; ring
  have hφm1 : φm1 = f2 * Gn1 * G4 * (1 - y) := by
    have hn := congrArg (negSubst ℤ) hφ1
    simp only [map_mul, map_add, map_one, hf2n, hG4n, hxn] at hn
    linear_combination hn
  have hφm5 : φm5 = f2 * Gn1 * G4 * (1 + y) := by
    have hn := congrArg (negSubst ℤ) hφ5
    have hφ5n : negSubst ℤ φ5 = φm5 := negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩ _
    simp only [hφ5n, map_mul, map_sub, map_one, hf2n, hG4n, hxn] at hn
    linear_combination hn
  have hψp : ψ2 + X * ψ10 = f2 * G1 * Gn1 * b := by
    have h : f2 * G1 * Hn1 = ψ2 + X * ψ10 := watson_G_Hm
    rw [← h, ← hb]; ring
  have hψm : ψ2 - X * ψ10 = f2 * G1 * Gn1 * a := by
    have h : f2 * Gn1 * H1 = ψ2 - X * ψ10 := watson_Gm_H
    rw [← h, ← ha]; ring
  have h2ψ10 : 2 * (X * ψ10) = f2 * G1 * Gn1 * (b - a) := by linear_combination hψp - hψm
  obtain ⟨hrel5, hrel6⟩ := rogersCF_master_rels
  have h5_core : (2 * y - x - x * y) * a ^ 2 = x * (1 + y) * c := by
    have h1 : (2 * a * b - a ^ 2 - c) - X * a * b ^ 2 * c * (a ^ 2 + c) = 0 :=
      sub_eq_zero.mpr hrel5
    dsimp only [x, y]; linear_combination X * a ^ 2 * b * c * h1
  have h6_core : (1 - 2 * x + y) * c = (1 + y) * a ^ 2 := by
    dsimp only [x, y]; linear_combination hrel6
  have h5_odd_core : ((1 - y) * b + (1 + y) * (b - a)) * a ^ 2 = (1 + y) * a * c := by
    have h1 : (2 * a * b - a ^ 2 - c) - X * a * b ^ 2 * c * (a ^ 2 + c) = 0 :=
      sub_eq_zero.mpr hrel5
    dsimp only [y]; linear_combination a * h1
  have h6_odd_core : ((1 - y) * a + (1 + y) * (b - a)) * c = (1 + y) * b * a ^ 2 := by
    have h1 : (1 - 2 * X * a ^ 2 * b * c + X * a * b ^ 2 * c) * c -
        (1 + X * a * b ^ 2 * c) * a ^ 2 = 0 := sub_eq_zero.mpr hrel6
    dsimp only [y]; linear_combination b * h1
  have hHG : H1 ^ 2 * G2 = a ^ 2 * (G1 ^ 2 * G2) := by rw [← ha]; ring
  have hGH : G1 ^ 2 * H2 = c * (G1 ^ 2 * G2) := by rw [← hc]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hφ1, hφ5, hφm1, hφm5, hHG, hGH]
    linear_combination -2 * f2 ^ 2 * G1 * Gn1 * G4 ^ 2 * (G1 ^ 2 * G2) * h5_core
  · rw [hφm1, hφm5, hψp, hψm, hHG, hGH]
    have hL : f2 * Gn1 * G4 * (1 - y) * (f2 * G1 * Gn1 * b) +
        2 * X * (f2 * Gn1 * G4 * (1 + y)) * ψ10 =
        f2 ^ 2 * G1 * Gn1 ^ 2 * G4 * ((1 - y) * b + (1 + y) * (b - a)) := by
      linear_combination f2 * Gn1 * G4 * (1 + y) * h2ψ10
    rw [hL]
    linear_combination f2 ^ 2 * G1 * Gn1 ^ 2 * G4 * (G1 ^ 2 * G2) * h5_odd_core
  · rw [hφ1, hφ5, hφm1, hφm5, hHG, hGH]
    linear_combination 2 * f2 ^ 2 * G1 * Gn1 * G4 ^ 2 * (G1 ^ 2 * G2) * h6_core
  · rw [hφm1, hφm5, hψp, hψm, hHG, hGH]
    have hL : f2 * Gn1 * G4 * (1 - y) * (f2 * G1 * Gn1 * a) +
        2 * X * (f2 * Gn1 * G4 * (1 + y)) * ψ10 =
        f2 ^ 2 * G1 * Gn1 ^ 2 * G4 * ((1 - y) * a + (1 + y) * (b - a)) := by
      linear_combination f2 * Gn1 * G4 * (1 + y) * h2ψ10
    rw [hL]
    linear_combination f2 ^ 2 * G1 * Gn1 ^ 2 * G4 * (G1 ^ 2 * G2) * h6_odd_core

private lemma phi_even_odd_helpers :
    let φ1 := ramanujanPhi ℤ
    let φ4 := φ1.expand 4 (by decide)
    let φ5 := φ1.expand 5 (by decide)
    let φ20 := φ1.expand 20 (by decide)
    let φm1 := negSubst ℤ φ1
    let φm5 := φm1.expand 5 (by decide)
    let ψ8 := (ramanujanPsi ℤ).expand 8 (by decide)
    let ψ40 := (ramanujanPsi ℤ).expand 40 (by decide)
    (φ1 + φm1 = 2 * φ4) ∧ (φ1 - φm1 = 4 * X * ψ8) ∧
    (φ5 + φm5 = 2 * φ20) ∧ (φ5 - φm5 = 4 * X ^ 5 * ψ40) ∧
    (2 * eulerProdPow ℤ 2 * negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 4 (by decide) = φm1 + φm5) ∧
    (-(2 * X * eulerProdPow ℤ 2 * negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 4 (by decide)) = φm1 - φm5) := by
  intro φ1 φ4 φ5 φ20 φm1 φm5 ψ8 ψ40
  have h1 : φ1 = φ4 + 2 * X * ψ8 := by
    have h := ramanujanPhi_dissect_two ℤ
    rw [Algebra.smul_def, map_ofNat] at h
    dsimp only [φ1, φ4, ψ8]; linear_combination h
  have h2 : φm1 = φ4 - 2 * X * ψ8 := by
    have h := congrArg (negSubst ℤ) h1
    rw [map_add, map_mul, map_mul, map_ofNat, negSubst_X,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      negSubst_expand_even ℤ (by decide) ⟨4, rfl⟩] at h
    linear_combination h
  have hs1 : φ1 + φm1 = 2 * φ4 := by linear_combination h1 + h2
  have hd1 : φ1 - φm1 = 4 * X * ψ8 := by linear_combination h1 - h2
  have hs5 : φ5 + φm5 = 2 * φ20 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hs1
    rw [map_add, map_mul, map_ofNat, expand_expand_eq ℤ (by decide) (by decide)] at h
    exact h
  have hd5 : φ5 - φm5 = 4 * X ^ 5 * ψ40 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hd1
    rw [map_sub, map_mul, map_mul, map_ofNat, PowerSeries.expand_X,
      expand_expand_eq ℤ (by decide) (by decide)] at h
    exact h
  have hf2n : negSubst ℤ (eulerProdPow ℤ 2) = eulerProdPow ℤ 2 :=
    negSubst_eulerProdPow_even 2 (by decide) ⟨1, rfl⟩
  have hφ5n : negSubst ℤ φ5 = φm5 := negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩ _
  have hGGn : 2 * eulerProdPow ℤ 2 * negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 4 (by decide) =
      φm1 + φm5 := by
    have h := congrArg (negSubst ℤ) watson_G_G4_sum
    rw [map_mul, map_mul, map_mul, map_ofNat, map_add, hf2n,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩, hφ5n] at h
    exact h
  have hHHn : -(2 * X * eulerProdPow ℤ 2 * negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 4 (by decide)) =
      φm1 - φm5 := by
    have h := congrArg (negSubst ℤ) watson_H_H4_diff
    rw [map_mul, map_mul, map_mul, map_mul, map_ofNat, map_sub, negSubst_X, hf2n,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩, hφ5n] at h
    linear_combination h
  exact ⟨hs1, hd1, hs5, hd5, hGGn, hHHn⟩

private lemma gh_swap_q2 :
    ((rogersG ℤ).expand 2 (by decide)) ^ 2 * (rogersH ℤ).expand 4 (by decide) *
        (rogersG ℤ * negSubst ℤ (rogersG ℤ) * (rogersH ℤ).expand 2 (by decide)) =
      ((rogersH ℤ).expand 2 (by decide)) ^ 2 * (rogersG ℤ).expand 4 (by decide) *
        (rogersH ℤ * negSubst ℤ (rogersH ℤ) * (rogersG ℤ).expand 2 (by decide)) := by
  have hG := rogersG_cube_prod_phi; have hH := rogersH_cube_prod_phi
  have hu : IsUnit ((negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide)) :=
    (isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanPhi ℤ))
  apply hu.mul_left_cancel
  calc (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) *
          (((rogersG ℤ).expand 2 (by decide)) ^ 2 * (rogersH ℤ).expand 4 (by decide) *
            (rogersG ℤ * negSubst ℤ (rogersG ℤ) * (rogersH ℤ).expand 2 (by decide)))
      = ((rogersG ℤ).expand 2 (by decide)) ^ 2 *
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) * (rogersH ℤ).expand 4 (by decide)) *
          (rogersG ℤ * negSubst ℤ (rogersG ℤ) * (rogersH ℤ).expand 2 (by decide)) := by ring
    _ = ((rogersG ℤ).expand 2 (by decide)) ^ 2 *
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
            rogersH ℤ * negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 2 (by decide)) *
          (rogersG ℤ * negSubst ℤ (rogersG ℤ) * (rogersH ℤ).expand 2 (by decide)) := by rw [← hH]
    _ = ((rogersH ℤ).expand 2 (by decide)) ^ 2 *
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
            rogersG ℤ * negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 2 (by decide)) *
          (rogersH ℤ * negSubst ℤ (rogersH ℤ) * (rogersG ℤ).expand 2 (by decide)) := by ring
    _ = ((rogersH ℤ).expand 2 (by decide)) ^ 2 *
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) * (rogersG ℤ).expand 4 (by decide)) *
          (rogersH ℤ * negSubst ℤ (rogersH ℤ) * (rogersG ℤ).expand 2 (by decide)) := by rw [hG]
    _ = _ := by ring

private lemma numD5_clean_int :
    (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) *
        (rogersG ℤ).expand 2 (by decide) * (negSubst ℤ (rogersG ℤ)).expand 2 (by decide) +
      X * eulerProdPow ℤ 2 * negSubst ℤ (rogersH ℤ) * (rogersG ℤ).expand 4 (by decide) *
        (rogersH ℤ).expand 2 (by decide) * (negSubst ℤ (rogersH ℤ)).expand 2 (by decide) =
      eulerProdPow ℤ 2 * rogersG ℤ * (rogersG ℤ).expand 8 (by decide) := by
  set G1 := rogersG ℤ; set H1 := rogersH ℤ
  set Gn1 := negSubst ℤ G1; set Hn1 := negSubst ℤ H1
  set G2 := G1.expand 2 (by decide); set H2 := H1.expand 2 (by decide)
  set Gn2 := Gn1.expand 2 (by decide); set Hn2 := Hn1.expand 2 (by decide)
  set G4 := G1.expand 4 (by decide); set H4 := H1.expand 4 (by decide)
  set G8 := G1.expand 8 (by decide); set f2 := eulerProdPow ℤ 2
  set φ1 := ramanujanPhi ℤ; set φ2 := φ1.expand 2 (by decide)
  set φ4 := φ1.expand 4 (by decide); set φ5 := φ1.expand 5 (by decide)
  set φ10 := φ1.expand 10 (by decide); set φ20 := φ1.expand 20 (by decide)
  set φm1 := negSubst ℤ φ1; set φm2 := φm1.expand 2 (by decide)
  set φm4 := φm1.expand 4 (by decide); set φm5 := φm1.expand 5 (by decide)
  set φm10 := φm1.expand 10 (by decide); set φm20 := φm1.expand 20 (by decide)
  set ψ4 := (ramanujanPsi ℤ).expand 4 (by decide); set ψ8 := (ramanujanPsi ℤ).expand 8 (by decide)
  set ψ20 := (ramanujanPsi ℤ).expand 20 (by decide); set ψ40 := (ramanujanPsi ℤ).expand 40 (by decide)
  obtain ⟨hφ_sum, hφ_diff, hφ5_sum, hφ5_diff, _, hHH_n⟩ := phi_even_odd_helpers
  have h2_G1 : 2 * (f2 * G4 * G1) = (φ4 + φ20) + 2 * X * (ψ8 + X ^ 4 * ψ40) := by
    refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
    have h1 : 2 * f2 * G1 * G4 = φ1 + φ5 := watson_G_G4_sum
    simp only [Int.cast_ofNat]
    dsimp only [φ1, φ4, φ5, φ20, φm1, φm5, ψ8, ψ40] at h1 ⊢
    linear_combination 2 * h1 + hφ_sum + hφ_diff + hφ5_sum + hφ5_diff
  have h2_Hn1 : 2 * (X * f2 * H4 * Hn1) = (φ20 - φ4) + 2 * X * (ψ8 - X ^ 4 * ψ40) := by
    refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
    simp only [Int.cast_ofNat]
    dsimp only [φ1, φ4, φ5, φ20, φm1, φm5, ψ8, ψ40, f2, H4, Hn1]
    linear_combination -2 * hHH_n - hφ_sum + hφ_diff + hφ5_sum - hφ5_diff
  have h2_φm5 : 2 * φm5 = 2 * φ20 - 4 * X ^ 5 * ψ40 := by
    dsimp only [φ20, φm5, ψ40]; linear_combination hφ5_sum - hφ5_diff
  obtain ⟨h5E, h5O, _, _⟩ := base5_four_identities
  have hsw : G2 ^ 2 * H4 * (G1 * Gn1 * H2) = H2 ^ 2 * G4 * (H1 * Hn1 * G2) := gh_swap_q2
  have hu2 : IsUnit (H2 ^ 2 * G4) :=
    (((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersH ℤ)).pow 2).mul
      ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersG ℤ))
  have h5E_q2 : (φm2 * (φ2 + φ10) - 2 * φm10 * φ10) * (G1 * Gn1 * H2) =
      φm10 * (φ10 - φ2) * (H1 * Hn1 * G2) := by
    have he := congrArg (PowerSeries.expand 2 (by decide)) h5E
    rw [map_mul, map_mul, map_sub, map_mul, map_add, map_mul, map_mul, map_ofNat,
      map_mul, map_pow, map_mul, map_sub, map_mul, map_pow,
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide)] at he
    apply hu2.mul_left_cancel
    calc H2 ^ 2 * G4 * ((φm2 * (φ2 + φ10) - 2 * φm10 * φ10) * (G1 * Gn1 * H2))
        = ((φm2 * (φ2 + φ10) - 2 * φm10 * φ10) * (H2 ^ 2 * G4)) * (G1 * Gn1 * H2) := by ring
      _ = (φm10 * (φ10 - φ2) * (G2 ^ 2 * H4)) * (G1 * Gn1 * H2) := by rw [he]
      _ = φm10 * (φ10 - φ2) * (G2 ^ 2 * H4 * (G1 * Gn1 * H2)) := by ring
      _ = φm10 * (φ10 - φ2) * (H2 ^ 2 * G4 * (H1 * Hn1 * G2)) := by rw [hsw]
      _ = _ := by ring
  have h5O_q2 : (φm2 * (ψ4 + X ^ 2 * ψ20) + 2 * X ^ 2 * φm10 * ψ20) * (G1 * Gn1 * H2) =
      φm10 * (ψ4 - X ^ 2 * ψ20) * (H1 * Hn1 * G2) := by
    have he := congrArg (PowerSeries.expand 2 (by decide)) h5O
    rw [map_mul, map_mul, map_add, map_mul, map_add, map_mul, PowerSeries.expand_X,
      map_mul, map_mul, map_mul, map_ofNat, PowerSeries.expand_X,
      map_mul, map_pow, map_mul, map_sub, map_mul, PowerSeries.expand_X, map_mul, map_pow,
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide)] at he
    apply hu2.mul_left_cancel
    calc H2 ^ 2 * G4 * ((φm2 * (ψ4 + X ^ 2 * ψ20) + 2 * X ^ 2 * φm10 * ψ20) * (G1 * Gn1 * H2))
        = ((φm2 * (ψ4 + X ^ 2 * ψ20) + 2 * X ^ 2 * φm10 * ψ20) * (H2 ^ 2 * G4)) * (G1 * Gn1 * H2) := by ring
      _ = (φm10 * (ψ4 - X ^ 2 * ψ20) * (G2 ^ 2 * H4)) * (G1 * Gn1 * H2) := by rw [he]
      _ = φm10 * (ψ4 - X ^ 2 * ψ20) * (G2 ^ 2 * H4 * (G1 * Gn1 * H2)) := by ring
      _ = φm10 * (ψ4 - X ^ 2 * ψ20) * (H2 ^ 2 * G4 * (H1 * Hn1 * G2)) := by rw [hsw]
      _ = _ := by ring
  have hG8 : φm4 * G2 * Gn2 * G4 = φm20 * G8 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) rogersG_cube_prod_phi
    rw [map_mul, map_mul, map_mul, map_mul,
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide)] at h
    exact h
  have h5E_q4 : (φm4 * (φ4 + φ20) - 2 * φm20 * φ20) * (G2 * Gn2 * H4) =
      φm20 * (φ20 - φ4) * (H2 * Hn2 * G4) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) h5E_q2
    rw [map_mul, map_sub, map_mul, map_add, map_mul, map_mul, map_ofNat,
      map_mul, map_mul, map_mul, map_mul, map_sub, map_mul, map_mul,
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide)] at h
    exact h
  have h5O_q4 : (φm4 * (ψ8 + X ^ 4 * ψ40) + 2 * X ^ 4 * φm20 * ψ40) * (G2 * Gn2 * H4) =
      φm20 * (ψ8 - X ^ 4 * ψ40) * (H2 * Hn2 * G4) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) h5O_q2
    rw [map_mul, map_add, map_mul, map_add, map_mul, map_pow, PowerSeries.expand_X,
      map_mul, map_mul, map_mul, map_ofNat, map_pow, PowerSeries.expand_X,
      map_mul, map_mul, map_mul, map_mul, map_sub, map_mul, map_pow, PowerSeries.expand_X,
      map_mul, map_mul,
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide)] at h
    have hp4 : ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 := by ring
    rw [hp4] at h; exact h
  have hu_fin : IsUnit (φm20 * G4 * H4) :=
    (((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanPhi ℤ))).mul
      ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersG ℤ))).mul
      ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersH ℤ))
  apply hu_fin.mul_left_cancel
  refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
  simp only [Int.cast_ofNat]
  calc (2 : ℤ⟦X⟧) * (φm20 * G4 * H4 * (φm5 * G2 * Gn2 + X * f2 * Hn1 * G4 * H2 * Hn2))
      = φm20 * G4 * H4 * (2 * φm5) * G2 * Gn2 +
          φm20 * G4 ^ 2 * (2 * (X * f2 * H4 * Hn1)) * H2 * Hn2 := by ring
    _ = φm20 * G4 * H4 * (2 * φ20 - 4 * X ^ 5 * ψ40) * G2 * Gn2 +
          φm20 * G4 ^ 2 * ((φ20 - φ4) + 2 * X * (ψ8 - X ^ 4 * ψ40)) * H2 * Hn2 := by
          rw [h2_φm5, h2_Hn1]
    _ = G4 * (2 * φm20 * φ20 * (G2 * Gn2 * H4) + φm20 * (φ20 - φ4) * (H2 * Hn2 * G4)) +
          2 * X * G4 * (-2 * X ^ 4 * φm20 * ψ40 * (G2 * Gn2 * H4) +
            φm20 * (ψ8 - X ^ 4 * ψ40) * (H2 * Hn2 * G4)) := by ring
    _ = G4 * (φm4 * (φ4 + φ20) * (G2 * Gn2 * H4)) +
          2 * X * G4 * (φm4 * (ψ8 + X ^ 4 * ψ40) * (G2 * Gn2 * H4)) := by
          have hE' : 2 * φm20 * φ20 * (G2 * Gn2 * H4) + φm20 * (φ20 - φ4) * (H2 * Hn2 * G4) =
              φm4 * (φ4 + φ20) * (G2 * Gn2 * H4) := by linear_combination -h5E_q4
          have hO' : -2 * X ^ 4 * φm20 * ψ40 * (G2 * Gn2 * H4) +
              φm20 * (ψ8 - X ^ 4 * ψ40) * (H2 * Hn2 * G4) =
              φm4 * (ψ8 + X ^ 4 * ψ40) * (G2 * Gn2 * H4) := by linear_combination -h5O_q4
          rw [hE', hO']
    _ = (φm4 * G2 * Gn2 * G4) * H4 * ((φ4 + φ20) + 2 * X * (ψ8 + X ^ 4 * ψ40)) := by ring
    _ = (φm20 * G8) * H4 * (2 * (f2 * G4 * G1)) := by rw [hG8, ← h2_G1]
    _ = _ := by ring

private lemma numD6_clean_int :
    (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) *
        (rogersH ℤ).expand 2 (by decide) * (negSubst ℤ (rogersH ℤ)).expand 2 (by decide) -
      eulerProdPow ℤ 2 * negSubst ℤ (rogersG ℤ) * (rogersH ℤ).expand 4 (by decide) *
        (rogersG ℤ).expand 2 (by decide) * (negSubst ℤ (rogersG ℤ)).expand 2 (by decide) =
      X * eulerProdPow ℤ 2 * rogersH ℤ * (rogersH ℤ).expand 8 (by decide) := by
  set G1 := rogersG ℤ; set H1 := rogersH ℤ
  set Gn1 := negSubst ℤ G1; set Hn1 := negSubst ℤ H1
  set G2 := G1.expand 2 (by decide); set H2 := H1.expand 2 (by decide)
  set Gn2 := Gn1.expand 2 (by decide); set Hn2 := Hn1.expand 2 (by decide)
  set G4 := G1.expand 4 (by decide); set H4 := H1.expand 4 (by decide)
  set H8 := H1.expand 8 (by decide); set f2 := eulerProdPow ℤ 2
  set φ1 := ramanujanPhi ℤ; set φ2 := φ1.expand 2 (by decide)
  set φ4 := φ1.expand 4 (by decide); set φ5 := φ1.expand 5 (by decide)
  set φ10 := φ1.expand 10 (by decide); set φ20 := φ1.expand 20 (by decide)
  set φm1 := negSubst ℤ φ1; set φm2 := φm1.expand 2 (by decide)
  set φm4 := φm1.expand 4 (by decide); set φm5 := φm1.expand 5 (by decide)
  set φm10 := φm1.expand 10 (by decide); set φm20 := φm1.expand 20 (by decide)
  set ψ4 := (ramanujanPsi ℤ).expand 4 (by decide); set ψ8 := (ramanujanPsi ℤ).expand 8 (by decide)
  set ψ20 := (ramanujanPsi ℤ).expand 20 (by decide); set ψ40 := (ramanujanPsi ℤ).expand 40 (by decide)
  obtain ⟨hφ_sum, hφ_diff, hφ5_sum, hφ5_diff, hGG_n, _⟩ := phi_even_odd_helpers
  have h2_Gn1 : 2 * (f2 * G4 * Gn1) = (φ4 + φ20) - 2 * X * (ψ8 + X ^ 4 * ψ40) := by
    refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
    simp only [Int.cast_ofNat]
    dsimp only [φ1, φ4, φ5, φ20, φm1, φm5, ψ8, ψ40, f2, G4, Gn1]
    linear_combination 2 * hGG_n + hφ_sum - hφ_diff + hφ5_sum - hφ5_diff
  have h2_H1 : 2 * (X * f2 * H4 * H1) = (φ4 - φ20) + 2 * X * (ψ8 - X ^ 4 * ψ40) := by
    refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
    have h1 : 2 * X * f2 * H1 * H4 = φ1 - φ5 := watson_H_H4_diff
    simp only [Int.cast_ofNat]
    dsimp only [φ1, φ4, φ5, φ20, φm1, φm5, ψ8, ψ40] at h1 ⊢
    linear_combination 2 * h1 + hφ_sum + hφ_diff - hφ5_sum - hφ5_diff
  have h2_φm5 : 2 * φm5 = 2 * φ20 - 4 * X ^ 5 * ψ40 := by
    dsimp only [φ20, φm5, ψ40]; linear_combination hφ5_sum - hφ5_diff
  obtain ⟨_, _, h6E, h6O⟩ := base5_four_identities
  have hsw : G2 ^ 2 * H4 * (G1 * Gn1 * H2) = H2 ^ 2 * G4 * (H1 * Hn1 * G2) := gh_swap_q2
  have hu2 : IsUnit (G2 ^ 2 * H4) :=
    (((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersG ℤ)).pow 2).mul
      ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersH ℤ))
  have h6E_q2 : (2 * φm10 * φ10 - φm2 * (φ2 - φ10)) * (H1 * Hn1 * G2) =
      φm10 * (φ2 + φ10) * (G1 * Gn1 * H2) := by
    have he := congrArg (PowerSeries.expand 2 (by decide)) h6E
    rw [map_mul, map_mul, map_sub, map_mul, map_mul, map_ofNat, map_mul, map_sub,
      map_mul, map_pow, map_mul, map_add, map_mul, map_pow,
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide)] at he
    apply hu2.mul_left_cancel
    calc G2 ^ 2 * H4 * ((2 * φm10 * φ10 - φm2 * (φ2 - φ10)) * (H1 * Hn1 * G2))
        = ((2 * φm10 * φ10 - φm2 * (φ2 - φ10)) * (G2 ^ 2 * H4)) * (H1 * Hn1 * G2) := by ring
      _ = (φm10 * (φ2 + φ10) * (H2 ^ 2 * G4)) * (H1 * Hn1 * G2) := by rw [he]
      _ = φm10 * (φ2 + φ10) * (H2 ^ 2 * G4 * (H1 * Hn1 * G2)) := by ring
      _ = φm10 * (φ2 + φ10) * (G2 ^ 2 * H4 * (G1 * Gn1 * H2)) := by rw [← hsw]
      _ = _ := by ring
  have h6O_q2 : (φm2 * (ψ4 - X ^ 2 * ψ20) + 2 * X ^ 2 * φm10 * ψ20) * (H1 * Hn1 * G2) =
      φm10 * (ψ4 + X ^ 2 * ψ20) * (G1 * Gn1 * H2) := by
    have he := congrArg (PowerSeries.expand 2 (by decide)) h6O
    rw [map_mul, map_mul, map_add, map_mul, map_sub, map_mul, PowerSeries.expand_X,
      map_mul, map_mul, map_mul, map_ofNat, PowerSeries.expand_X,
      map_mul, map_pow, map_mul, map_add, map_mul, PowerSeries.expand_X, map_mul, map_pow,
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide)] at he
    apply hu2.mul_left_cancel
    calc G2 ^ 2 * H4 * ((φm2 * (ψ4 - X ^ 2 * ψ20) + 2 * X ^ 2 * φm10 * ψ20) * (H1 * Hn1 * G2))
        = ((φm2 * (ψ4 - X ^ 2 * ψ20) + 2 * X ^ 2 * φm10 * ψ20) * (G2 ^ 2 * H4)) * (H1 * Hn1 * G2) := by ring
      _ = (φm10 * (ψ4 + X ^ 2 * ψ20) * (H2 ^ 2 * G4)) * (H1 * Hn1 * G2) := by rw [he]
      _ = φm10 * (ψ4 + X ^ 2 * ψ20) * (H2 ^ 2 * G4 * (H1 * Hn1 * G2)) := by ring
      _ = φm10 * (ψ4 + X ^ 2 * ψ20) * (G2 ^ 2 * H4 * (G1 * Gn1 * H2)) := by rw [← hsw]
      _ = _ := by ring
  have hH8 : φm4 * H2 * Hn2 * H4 = φm20 * H8 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) rogersH_cube_prod_phi
    rw [map_mul, map_mul, map_mul, map_mul,
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide)] at h
    exact h
  have h6E_q4 : (2 * φm20 * φ20 - φm4 * (φ4 - φ20)) * (H2 * Hn2 * G4) =
      φm20 * (φ4 + φ20) * (G2 * Gn2 * H4) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) h6E_q2
    rw [map_mul, map_sub, map_mul, map_mul, map_ofNat, map_mul, map_sub,
      map_mul, map_mul, map_mul, map_mul, map_add, map_mul, map_mul,
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide)] at h
    exact h
  have h6O_q4 : (φm4 * (ψ8 - X ^ 4 * ψ40) + 2 * X ^ 4 * φm20 * ψ40) * (H2 * Hn2 * G4) =
      φm20 * (ψ8 + X ^ 4 * ψ40) * (G2 * Gn2 * H4) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) h6O_q2
    rw [map_mul, map_add, map_mul, map_sub, map_mul, map_pow, PowerSeries.expand_X,
      map_mul, map_mul, map_mul, map_ofNat, map_pow, PowerSeries.expand_X,
      map_mul, map_mul, map_mul, map_mul, map_add, map_mul, map_pow, PowerSeries.expand_X,
      map_mul, map_mul,
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
      expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide)] at h
    have hp4 : ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 := by ring
    rw [hp4] at h; exact h
  have hu_fin : IsUnit (φm20 * G4 * H4) :=
    (((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanPhi ℤ))).mul
      ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersG ℤ))).mul
      ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersH ℤ))
  apply hu_fin.mul_left_cancel
  refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
  simp only [Int.cast_ofNat]
  calc (2 : ℤ⟦X⟧) * (φm20 * G4 * H4 * (φm5 * H2 * Hn2 - f2 * Gn1 * H4 * G2 * Gn2))
      = φm20 * G4 * H4 * (2 * φm5) * H2 * Hn2 -
          φm20 * H4 ^ 2 * (2 * (f2 * G4 * Gn1)) * G2 * Gn2 := by ring
    _ = φm20 * G4 * H4 * (2 * φ20 - 4 * X ^ 5 * ψ40) * H2 * Hn2 -
          φm20 * H4 ^ 2 * ((φ4 + φ20) - 2 * X * (ψ8 + X ^ 4 * ψ40)) * G2 * Gn2 := by
          rw [h2_φm5, h2_Gn1]
    _ = H4 * (2 * φm20 * φ20 * (H2 * Hn2 * G4) - φm20 * (φ4 + φ20) * (G2 * Gn2 * H4)) +
          2 * X * H4 * (-2 * X ^ 4 * φm20 * ψ40 * (H2 * Hn2 * G4) +
            φm20 * (ψ8 + X ^ 4 * ψ40) * (G2 * Gn2 * H4)) := by ring
    _ = H4 * (φm4 * (φ4 - φ20) * (H2 * Hn2 * G4)) +
          2 * X * H4 * (φm4 * (ψ8 - X ^ 4 * ψ40) * (H2 * Hn2 * G4)) := by
          have hE' : 2 * φm20 * φ20 * (H2 * Hn2 * G4) - φm20 * (φ4 + φ20) * (G2 * Gn2 * H4) =
              φm4 * (φ4 - φ20) * (H2 * Hn2 * G4) := by linear_combination h6E_q4
          have hO' : -2 * X ^ 4 * φm20 * ψ40 * (H2 * Hn2 * G4) +
              φm20 * (ψ8 + X ^ 4 * ψ40) * (G2 * Gn2 * H4) =
              φm4 * (ψ8 - X ^ 4 * ψ40) * (H2 * Hn2 * G4) := by linear_combination -h6O_q4
          rw [hE', hO']
    _ = (φm4 * H2 * Hn2 * H4) * G4 * ((φ4 - φ20) + 2 * X * (ψ8 - X ^ 4 * ψ40)) := by ring
    _ = (φm20 * H8) * G4 * (2 * (X * f2 * H4 * H1)) := by rw [hH8, ← h2_H1]
    _ = _ := by ring

private lemma jTheta_base10_20_GH :
    jTheta 1 1 10 (by omega) =
      toLSQ (eulerProdPow ℤ 2 * negSubst ℤ (rogersG ℤ) * (rogersH ℤ).expand 4 (by decide)) ∧
    jTheta (-1) 1 10 (by omega) =
      toLSQ (eulerProdPow ℤ 2 * rogersG ℤ * (rogersH ℤ).expand 4 (by decide)) ∧
    jTheta 1 3 10 (by omega) =
      toLSQ (eulerProdPow ℤ 2 * negSubst ℤ (rogersH ℤ) * (rogersG ℤ).expand 4 (by decide)) ∧
    jTheta (-1) 3 10 (by omega) =
      toLSQ (eulerProdPow ℤ 2 * rogersH ℤ * (rogersG ℤ).expand 4 (by decide)) ∧
    jTheta (-1) 8 20 (by omega) =
      toLSQ (eulerProdPow ℤ 4 * (rogersG ℤ).expand 2 (by decide) *
        (negSubst ℤ (rogersG ℤ)).expand 2 (by decide)) ∧
    jTheta (-1) 4 20 (by omega) =
      toLSQ (eulerProdPow ℤ 4 * (rogersH ℤ).expand 2 (by decide) *
        (negSubst ℤ (rogersH ℤ)).expand 2 (by decide)) := by
  have hj1 : jTheta 1 1 10 (by omega) =
      toLSQ (eulerProdPow ℤ 2 * negSubst ℤ (rogersG ℤ) * (rogersH ℤ).expand 4 (by decide)) := by
    have hj := jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 10) (by decide) (by decide)
    simpa [fTheta_neg_one_nine ℤ] using hj
  have hj3 : jTheta 1 3 10 (by omega) =
      toLSQ (eulerProdPow ℤ 2 * negSubst ℤ (rogersH ℤ) * (rogersG ℤ).expand 4 (by decide)) := by
    have hj := jTheta_one_eq_toLSQ_fTheta (a := 3) (Q := 10) (by decide) (by decide)
    simpa [fTheta_neg_three_seven ℤ] using hj
  have hf2n : negSubst ℤ (eulerProdPow ℤ 2) = eulerProdPow ℤ 2 :=
    negSubst_eulerProdPow_even 2 (by decide) ⟨1, rfl⟩
  have hjm1 : jTheta (-1) 1 10 (by omega) =
      toLSQ (eulerProdPow ℤ 2 * rogersG ℤ * (rogersH ℤ).expand 4 (by decide)) := by
    have h := congrArg lsNeg hj1
    rw [lsNeg_jTheta (by norm_num) 1 10 (by omega) ⟨5, rfl⟩, lsNeg_toLSQ,
      ite_eq_right (by decide : ¬ Even (1 : ℤ))] at h
    have harg : negSubst ℤ (eulerProdPow ℤ 2 * negSubst ℤ (rogersG ℤ) * (rogersH ℤ).expand 4 (by decide)) =
        eulerProdPow ℤ 2 * rogersG ℤ * (rogersH ℤ).expand 4 (by decide) := by
      rw [map_mul, map_mul, hf2n, negSubst_negSubst, negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩]
    rw [harg] at h
    exact h
  have hjm3 : jTheta (-1) 3 10 (by omega) =
      toLSQ (eulerProdPow ℤ 2 * rogersH ℤ * (rogersG ℤ).expand 4 (by decide)) := by
    have h := congrArg lsNeg hj3
    rw [lsNeg_jTheta (by norm_num) 3 10 (by omega) ⟨5, rfl⟩, lsNeg_toLSQ,
      ite_eq_right (by decide : ¬ Even (3 : ℤ))] at h
    have harg : negSubst ℤ (eulerProdPow ℤ 2 * negSubst ℤ (rogersH ℤ) * (rogersG ℤ).expand 4 (by decide)) =
        eulerProdPow ℤ 2 * rogersH ℤ * (rogersG ℤ).expand 4 (by decide) := by
      rw [map_mul, map_mul, hf2n, negSubst_negSubst, negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩]
    rw [harg] at h
    exact h
  have hcc46 : (((X : ℤ⟦X⟧) ^ 4) * ((X : ℤ⟦X⟧) ^ 6)).constantCoeff = 0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by decide), zero_mul]
  have hcc28 : (((X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 8)).constantCoeff = 0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by decide), zero_mul]
  have hjm8 : jTheta (-1) 8 20 (by omega) =
      toLSQ (eulerProdPow ℤ 4 * (rogersG ℤ).expand 2 (by decide) *
        (negSubst ℤ (rogersG ℤ)).expand 2 (by decide)) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (eulerProdPow_two_mul_rogersG_mul_negSubst ℤ)
    rw [map_mul, map_mul, expand_fTheta ℤ (by decide) hcc46,
      expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      map_pow, map_pow, PowerSeries.expand_X] at h
    have hpow : fTheta (((X : ℤ⟦X⟧) ^ 2) ^ 4) (((X : ℤ⟦X⟧) ^ 2) ^ 6) =
        fTheta ((X : ℤ⟦X⟧) ^ 8) ((X : ℤ⟦X⟧) ^ 12) := by
      rw [← pow_mul, ← pow_mul]
    rw [hpow, show 2 * 2 = 4 by decide] at h
    have hj := jTheta_neg_one_eq_toLSQ_fTheta (a := 8) (Q := 20) (by decide) (by decide)
    simpa only [Nat.cast_ofNat, show 20 - 8 = 12 by decide, ← h] using hj
  have hjm4 : jTheta (-1) 4 20 (by omega) =
      toLSQ (eulerProdPow ℤ 4 * (rogersH ℤ).expand 2 (by decide) *
        (negSubst ℤ (rogersH ℤ)).expand 2 (by decide)) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (eulerProdPow_two_mul_rogersH_mul_negSubst ℤ)
    rw [map_mul, map_mul, expand_fTheta ℤ (by decide) hcc28,
      expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      map_pow, map_pow, PowerSeries.expand_X] at h
    have hpow : fTheta (((X : ℤ⟦X⟧) ^ 2) ^ 2) (((X : ℤ⟦X⟧) ^ 2) ^ 8) =
        fTheta ((X : ℤ⟦X⟧) ^ 4) ((X : ℤ⟦X⟧) ^ 16) := by
      rw [← pow_mul, ← pow_mul]
    rw [hpow, show 2 * 2 = 4 by decide] at h
    have hj := jTheta_neg_one_eq_toLSQ_fTheta (a := 4) (Q := 20) (by decide) (by decide)
    simpa only [Nat.cast_ofNat, show 20 - 4 = 16 by decide, ← h] using hj
  exact ⟨hj1, hjm1, hj3, hjm3, hjm8, hjm4⟩

private lemma numD5_lsq :
    jTheta 1 4 20 (by omega) *
        (jTheta 1 5 10 (by omega) * jTheta (-1) 8 20 (by omega) +
          qPow 1 * jTheta 1 3 10 (by omega) * jTheta (-1) 4 20 (by omega)) =
      jTheta (-1) 1 10 (by omega) *
        toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
        jTheta 1 16 40 (by omega) := by
  obtain ⟨_, hjm1, hj3, _, hjm8, hjm4⟩ := jTheta_base10_20_GH
  have hj4_20 := (jTheta_GH_expand 4 (by decide)).1
  have hj16_40 := (jTheta_GH_expand 8 (by decide)).2
  have hj5 : jTheta 1 5 10 (by omega) =
      toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) :=
    jTheta_phi_neg (k := 5) (by decide)
  norm_num at hj4_20 hj16_40
  have hphi4 : toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
      toLSQ (eulerProdPow ℤ 8) = (toLSQ (eulerProdPow ℤ 4)) ^ 2 := by
    rw [← map_mul, ← map_pow, negSubst_phi_mul_euler_expand 4 (by decide)]
  have hclean := congrArg toLSQ numD5_clean_int
  simp only [map_add, map_mul, toLSQ_X] at hclean
  rw [hj4_20, hj5, hjm8, hj3, hjm4, hjm1, hj16_40]
  simp only [map_mul]
  calc toLSQ (eulerProdPow ℤ 4) * toLSQ ((rogersH ℤ).expand 4 (by decide)) *
          (toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) *
            (toLSQ (eulerProdPow ℤ 4) * toLSQ ((rogersG ℤ).expand 2 (by decide)) *
              toLSQ ((negSubst ℤ (rogersG ℤ)).expand 2 (by decide))) +
           qPow 1 * (toLSQ (eulerProdPow ℤ 2) * toLSQ (negSubst ℤ (rogersH ℤ)) *
              toLSQ ((rogersG ℤ).expand 4 (by decide))) *
            (toLSQ (eulerProdPow ℤ 4) * toLSQ ((rogersH ℤ).expand 2 (by decide)) *
              toLSQ ((negSubst ℤ (rogersH ℤ)).expand 2 (by decide))))
      = (toLSQ (eulerProdPow ℤ 4)) ^ 2 * toLSQ ((rogersH ℤ).expand 4 (by decide)) *
          (toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) *
            toLSQ ((rogersG ℤ).expand 2 (by decide)) *
            toLSQ ((negSubst ℤ (rogersG ℤ)).expand 2 (by decide)) +
           qPow 1 * toLSQ (eulerProdPow ℤ 2) * toLSQ (negSubst ℤ (rogersH ℤ)) *
            toLSQ ((rogersG ℤ).expand 4 (by decide)) * toLSQ ((rogersH ℤ).expand 2 (by decide)) *
            toLSQ ((negSubst ℤ (rogersH ℤ)).expand 2 (by decide))) := by ring
    _ = (toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) * toLSQ (eulerProdPow ℤ 8)) *
          toLSQ ((rogersH ℤ).expand 4 (by decide)) *
          (toLSQ (eulerProdPow ℤ 2) * toLSQ (rogersG ℤ) *
            toLSQ ((rogersG ℤ).expand 8 (by decide))) := by rw [← hphi4, hclean]
    _ = _ := by ring

private lemma numD6_lsq :
    jTheta 1 8 20 (by omega) *
        (jTheta 1 5 10 (by omega) * jTheta (-1) 4 20 (by omega) -
          jTheta 1 1 10 (by omega) * jTheta (-1) 8 20 (by omega)) =
      qPow 1 * jTheta (-1) 3 10 (by omega) *
        toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
        jTheta 1 8 40 (by omega) := by
  obtain ⟨hj1, _, _, hjm3, hjm8, hjm4⟩ := jTheta_base10_20_GH
  have hj8_20 := (jTheta_GH_expand 4 (by decide)).2
  have hj8_40 := (jTheta_GH_expand 8 (by decide)).1
  have hj5 : jTheta 1 5 10 (by omega) =
      toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) :=
    jTheta_phi_neg (k := 5) (by decide)
  norm_num at hj8_20 hj8_40
  have hphi4 : toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
      toLSQ (eulerProdPow ℤ 8) = (toLSQ (eulerProdPow ℤ 4)) ^ 2 := by
    rw [← map_mul, ← map_pow, negSubst_phi_mul_euler_expand 4 (by decide)]
  have hclean := congrArg toLSQ numD6_clean_int
  simp only [map_sub, map_mul, toLSQ_X] at hclean
  rw [hj8_20, hj5, hjm4, hj1, hjm8, hjm3, hj8_40]
  simp only [map_mul]
  calc toLSQ (eulerProdPow ℤ 4) * toLSQ ((rogersG ℤ).expand 4 (by decide)) *
          (toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) *
            (toLSQ (eulerProdPow ℤ 4) * toLSQ ((rogersH ℤ).expand 2 (by decide)) *
              toLSQ ((negSubst ℤ (rogersH ℤ)).expand 2 (by decide))) -
           (toLSQ (eulerProdPow ℤ 2) * toLSQ (negSubst ℤ (rogersG ℤ)) *
              toLSQ ((rogersH ℤ).expand 4 (by decide))) *
            (toLSQ (eulerProdPow ℤ 4) * toLSQ ((rogersG ℤ).expand 2 (by decide)) *
              toLSQ ((negSubst ℤ (rogersG ℤ)).expand 2 (by decide))))
      = (toLSQ (eulerProdPow ℤ 4)) ^ 2 * toLSQ ((rogersG ℤ).expand 4 (by decide)) *
          (toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) *
            toLSQ ((rogersH ℤ).expand 2 (by decide)) *
            toLSQ ((negSubst ℤ (rogersH ℤ)).expand 2 (by decide)) -
           toLSQ (eulerProdPow ℤ 2) * toLSQ (negSubst ℤ (rogersG ℤ)) *
            toLSQ ((rogersH ℤ).expand 4 (by decide)) * toLSQ ((rogersG ℤ).expand 2 (by decide)) *
            toLSQ ((negSubst ℤ (rogersG ℤ)).expand 2 (by decide))) := by ring
    _ = (toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) * toLSQ (eulerProdPow ℤ 8)) *
          toLSQ ((rogersG ℤ).expand 4 (by decide)) *
          (qPow 1 * toLSQ (eulerProdPow ℤ 2) * toLSQ (rogersH ℤ) *
            toLSQ ((rogersH ℤ).expand 8 (by decide))) := by rw [← hphi4, hclean]
    _ = _ := by ring

private lemma Gn2_Hn2_euler :
    (negSubst ℤ (rogersG ℤ)).expand 2 (by decide) *
        (negSubst ℤ (rogersH ℤ)).expand 2 (by decide) *
        eulerProdPow ℤ 10 * eulerProdPow ℤ 40 * (eulerProdPow ℤ 4) ^ 3 =
      (eulerProdPow ℤ 20) ^ 3 * eulerProdPow ℤ 2 * eulerProdPow ℤ 8 := by
  have h1 : negSubst ℤ (rogersG ℤ) * negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ) =
      negSubst ℤ (eulerProdPow ℤ 5) := by
    simpa only [map_mul] using congrArg (negSubst ℤ) (rogersG_mul_rogersH_mul_eulerProd ℤ)
  have h2 := congrArg (PowerSeries.expand 2 (by decide)) h1
  simp only [map_mul] at h2
  have hf2 : eulerProdPow ℤ 2 * (negSubst ℤ (eulerProd ℤ)).expand 2 (by decide) * eulerProdPow ℤ 8 =
      (eulerProdPow ℤ 4) ^ 3 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (eulerProd_mul_negSubst_eulerProd ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 4) (n := 2) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hf10 : eulerProdPow ℤ 10 * (negSubst ℤ (eulerProdPow ℤ 5)).expand 2 (by decide) *
      eulerProdPow ℤ 40 = (eulerProdPow ℤ 20) ^ 3 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) (eulerProd_mul_negSubst_eulerProd ℤ)
    have h52 : (negSubst ℤ (eulerProdPow ℤ 5)).expand 2 (by decide) =
        (negSubst ℤ (eulerProd ℤ)).expand 10 (by decide) := by
      have h5 : negSubst ℤ (eulerProdPow ℤ 5) = (negSubst ℤ (eulerProd ℤ)).expand 5 (by decide) := by
        rw [eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
        exact negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩ _
      rw [h5, expand_expand_eq ℤ (by decide) (by decide)]
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 4) (n := 10) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 10) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 10) (by decide), ← h52] using h
  have hu : IsUnit ((negSubst ℤ (eulerProd ℤ)).expand 2 (by decide)) :=
    (isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_eulerProd ℤ))
  apply hu.mul_left_cancel
  calc (negSubst ℤ (eulerProd ℤ)).expand 2 (by decide) *
          ((negSubst ℤ (rogersG ℤ)).expand 2 (by decide) *
            (negSubst ℤ (rogersH ℤ)).expand 2 (by decide) *
            eulerProdPow ℤ 10 * eulerProdPow ℤ 40 * (eulerProdPow ℤ 4) ^ 3)
      = ((negSubst ℤ (rogersG ℤ)).expand 2 (by decide) *
            (negSubst ℤ (rogersH ℤ)).expand 2 (by decide) *
            (negSubst ℤ (eulerProd ℤ)).expand 2 (by decide)) *
          eulerProdPow ℤ 10 * eulerProdPow ℤ 40 * (eulerProdPow ℤ 4) ^ 3 := by ring
    _ = (eulerProdPow ℤ 10 * (negSubst ℤ (eulerProdPow ℤ 5)).expand 2 (by decide) *
            eulerProdPow ℤ 40) * (eulerProdPow ℤ 4) ^ 3 := by rw [h2]; ring
    _ = (eulerProdPow ℤ 20) ^ 3 *
          (eulerProdPow ℤ 2 * (negSubst ℤ (eulerProd ℤ)).expand 2 (by decide) * eulerProdPow ℤ 8) := by
          rw [hf10, ← hf2]
    _ = _ := by ring

lemma piece5B_lsq :
    toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
        jTheta (-1) 1 10 (by omega) * jTheta (-1) 3 10 (by omega) *
        jTheta 1 2 8 (by omega) * jTheta 1 4 10 (by omega) *
        (qPow 1 * jTheta 1 3 10 (by omega) * jTheta (-1) 4 20 (by omega) +
          jTheta 1 5 10 (by omega) * jTheta (-1) 8 20 (by omega)) =
      toLSQ (ramanujanPhi ℤ) * toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
        toLSQ ((ramanujanPsi ℤ).expand 20 (by decide)) *
        jTheta 1 16 40 (by omega) * jTheta 1 5 10 (by omega) * jTheta 1 3 10 (by omega) *
        jTheta (-1) 8 20 (by omega) * jTheta (-1) 4 20 (by omega) := by
  have hcof : toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
      (jTheta (-1) 1 10 (by omega)) ^ 2 * jTheta (-1) 3 10 (by omega) *
      jTheta 1 2 8 (by omega) * jTheta 1 4 10 (by omega) =
      toLSQ (ramanujanPhi ℤ) * toLSQ ((ramanujanPsi ℤ).expand 20 (by decide)) *
      jTheta 1 4 20 (by omega) * jTheta 1 5 10 (by omega) * jTheta 1 3 10 (by omega) *
      jTheta (-1) 8 20 (by omega) * jTheta (-1) 4 20 (by omega) := by
    obtain ⟨_, hjm1, hj3, hjm3, hjm8, hjm4⟩ := jTheta_base10_20_GH
    have hj4_10 := (jTheta_GH_expand 2 (by decide)).2
    have hj4_20 := (jTheta_GH_expand 4 (by decide)).1
    norm_num at hj4_10 hj4_20
    have hpsi20 : toLSQ (eulerProdPow ℤ 20) * toLSQ ((ramanujanPsi ℤ).expand 20 (by decide)) =
        (toLSQ (eulerProdPow ℤ 40)) ^ 2 := by
      rw [← map_mul, ← map_pow, psi_mul_euler_expand 20 (by decide)]
    have hj5 : jTheta 1 5 10 (by omega) * toLSQ (eulerProdPow ℤ 10) =
        (toLSQ (eulerProdPow ℤ 5)) ^ 2 := by
      have h5 : jTheta 1 5 10 (by omega) =
          toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) :=
        jTheta_phi_neg (k := 5) (by decide)
      rw [h5, ← map_mul, ← map_pow, negSubst_phi_mul_euler_expand 5 (by decide)]
    have hphi1 : toLSQ (ramanujanPhi ℤ) * (toLSQ (eulerProd ℤ)) ^ 2 *
        (toLSQ (eulerProdPow ℤ 4)) ^ 2 = (toLSQ (eulerProdPow ℤ 2)) ^ 5 := by
      simpa only [map_mul, map_pow] using congrArg toLSQ euler_phi_rel
    have hGH1 : toLSQ (rogersG ℤ) * toLSQ (rogersH ℤ) * toLSQ (eulerProd ℤ) =
        toLSQ (eulerProdPow ℤ 5) := by
      simpa only [map_mul] using congrArg toLSQ (rogersG_mul_rogersH_mul_eulerProd ℤ)
    have hHcube : toLSQ (eulerProdPow ℤ 20) * (toLSQ (eulerProdPow ℤ 2)) ^ 2 *
        toLSQ (rogersH ℤ) * toLSQ (negSubst ℤ (rogersH ℤ)) * toLSQ ((rogersH ℤ).expand 2 (by decide)) =
        (toLSQ (eulerProdPow ℤ 10)) ^ 2 * toLSQ (eulerProdPow ℤ 4) * toLSQ ((rogersH ℤ).expand 4 (by decide)) := by
      simpa only [map_mul, map_pow] using congrArg toLSQ rogersH_cube_prod
    have hGn2Hn2 : toLSQ ((negSubst ℤ (rogersG ℤ)).expand 2 (by decide)) *
        toLSQ ((negSubst ℤ (rogersH ℤ)).expand 2 (by decide)) *
        toLSQ (eulerProdPow ℤ 10) * toLSQ (eulerProdPow ℤ 40) * (toLSQ (eulerProdPow ℤ 4)) ^ 3 =
        (toLSQ (eulerProdPow ℤ 20)) ^ 3 * toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 8) := by
      simpa only [map_mul, map_pow] using congrArg toLSQ Gn2_Hn2_euler
    have hne : (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 4)) ^ 2 *
        (toLSQ (eulerProdPow ℤ 10)) ^ 2 * toLSQ (eulerProdPow ℤ 20) *
        toLSQ (eulerProdPow ℤ 40) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
      · exact pow_ne_zero 2 toLSQ_eulerProd_ne_zero
      · exact pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 4 (by decide))
      · exact pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 10 (by decide))
      · exact toLSQ_eulerProdPow_ne_zero 20 (by decide)
      · exact toLSQ_eulerProdPow_ne_zero 40 (by decide)
    apply mul_left_cancel₀ hne
    rw [hjm1, hjm3, hj4_10, hj4_20, hj3, hjm8, hjm4]
    simp only [map_mul]
    calc (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 4)) ^ 2 *
            (toLSQ (eulerProdPow ℤ 10)) ^ 2 * toLSQ (eulerProdPow ℤ 20) *
            toLSQ (eulerProdPow ℤ 40) *
            (toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
              (toLSQ (eulerProdPow ℤ 2) * toLSQ (rogersG ℤ) * toLSQ ((rogersH ℤ).expand 4 (by decide))) ^ 2 *
              (toLSQ (eulerProdPow ℤ 2) * toLSQ (rogersH ℤ) * toLSQ ((rogersG ℤ).expand 4 (by decide))) *
              jTheta 1 2 8 (by omega) *
              (toLSQ (eulerProdPow ℤ 2) * toLSQ ((rogersG ℤ).expand 2 (by decide))))
        = (toLSQ (eulerProdPow ℤ 40)) ^ 2 * (toLSQ (eulerProdPow ℤ 20)) ^ 2 *
            (toLSQ (eulerProdPow ℤ 2)) ^ 4 * (jTheta 1 2 8 (by omega) * toLSQ (eulerProdPow ℤ 4)) *
            (toLSQ (rogersG ℤ) * toLSQ (rogersH ℤ) * toLSQ (eulerProd ℤ)) *
            toLSQ (eulerProd ℤ) * toLSQ (rogersG ℤ) *
            ((toLSQ (eulerProdPow ℤ 10)) ^ 2 * toLSQ (eulerProdPow ℤ 4) *
              toLSQ ((rogersH ℤ).expand 4 (by decide))) *
            toLSQ ((rogersH ℤ).expand 4 (by decide)) *
            toLSQ ((rogersG ℤ).expand 4 (by decide)) *
            toLSQ ((rogersG ℤ).expand 2 (by decide)) := by ring
      _ = (toLSQ (eulerProdPow ℤ 40)) ^ 2 * (toLSQ (eulerProdPow ℤ 20)) ^ 2 *
            (toLSQ (eulerProdPow ℤ 2)) ^ 4 *
            (toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 8)) *
            toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProd ℤ) * toLSQ (rogersG ℤ) *
            (toLSQ (eulerProdPow ℤ 20) * (toLSQ (eulerProdPow ℤ 2)) ^ 2 *
              toLSQ (rogersH ℤ) * toLSQ (negSubst ℤ (rogersH ℤ)) *
              toLSQ ((rogersH ℤ).expand 2 (by decide))) *
            toLSQ ((rogersH ℤ).expand 4 (by decide)) *
            toLSQ ((rogersG ℤ).expand 4 (by decide)) *
            toLSQ ((rogersG ℤ).expand 2 (by decide)) := by rw [toLSQ_jTheta_2_8, hGH1, ← hHcube]
      _ = (toLSQ (eulerProdPow ℤ 40)) ^ 2 * (toLSQ (eulerProdPow ℤ 2)) ^ 5 *
            ((toLSQ (eulerProdPow ℤ 20)) ^ 3 * toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 8)) *
            toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) *
            (toLSQ (rogersG ℤ) * toLSQ (rogersH ℤ) * toLSQ (eulerProd ℤ)) *
            toLSQ (negSubst ℤ (rogersH ℤ)) * toLSQ ((rogersH ℤ).expand 2 (by decide)) *
            toLSQ ((rogersH ℤ).expand 4 (by decide)) * toLSQ ((rogersG ℤ).expand 4 (by decide)) *
            toLSQ ((rogersG ℤ).expand 2 (by decide)) := by ring
      _ = (toLSQ (eulerProdPow ℤ 20) * toLSQ ((ramanujanPsi ℤ).expand 20 (by decide))) *
            (toLSQ (ramanujanPhi ℤ) * (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 4)) ^ 2) *
            (toLSQ ((negSubst ℤ (rogersG ℤ)).expand 2 (by decide)) *
              toLSQ ((negSubst ℤ (rogersH ℤ)).expand 2 (by decide)) *
              toLSQ (eulerProdPow ℤ 10) * toLSQ (eulerProdPow ℤ 40) *
              (toLSQ (eulerProdPow ℤ 4)) ^ 3) *
            toLSQ (eulerProdPow ℤ 2) *
            (jTheta 1 5 10 (by omega) * toLSQ (eulerProdPow ℤ 10)) *
            toLSQ (negSubst ℤ (rogersH ℤ)) * toLSQ ((rogersH ℤ).expand 2 (by decide)) *
            toLSQ ((rogersH ℤ).expand 4 (by decide)) * toLSQ ((rogersG ℤ).expand 4 (by decide)) *
            toLSQ ((rogersG ℤ).expand 2 (by decide)) := by
            rw [hGH1, ← hpsi20, ← hphi1, ← hGn2Hn2, ← show (toLSQ (eulerProdPow ℤ 5)) ^ 2 =
              jTheta 1 5 10 (by omega) * toLSQ (eulerProdPow ℤ 10) from hj5.symm]; ring
      _ = _ := by ring
  have hne : jTheta (-1) 1 10 (by omega) * jTheta 1 4 20 (by omega) ≠ 0 :=
    mul_ne_zero (jTheta_ne_zero (by norm_num) 1 (by omega) (by omega))
      (jTheta_ne_zero (by norm_num) 4 (by omega) (by omega))
  apply mul_left_cancel₀ hne
  calc jTheta (-1) 1 10 (by omega) * jTheta 1 4 20 (by omega) *
          (toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
            jTheta (-1) 1 10 (by omega) * jTheta (-1) 3 10 (by omega) *
            jTheta 1 2 8 (by omega) * jTheta 1 4 10 (by omega) *
            (qPow 1 * jTheta 1 3 10 (by omega) * jTheta (-1) 4 20 (by omega) +
              jTheta 1 5 10 (by omega) * jTheta (-1) 8 20 (by omega)))
      = (toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
            (jTheta (-1) 1 10 (by omega)) ^ 2 * jTheta (-1) 3 10 (by omega) *
            jTheta 1 2 8 (by omega) * jTheta 1 4 10 (by omega)) *
          (jTheta 1 4 20 (by omega) *
            (jTheta 1 5 10 (by omega) * jTheta (-1) 8 20 (by omega) +
              qPow 1 * jTheta 1 3 10 (by omega) * jTheta (-1) 4 20 (by omega))) := by ring
    _ = (toLSQ (ramanujanPhi ℤ) * toLSQ ((ramanujanPsi ℤ).expand 20 (by decide)) *
            jTheta 1 4 20 (by omega) * jTheta 1 5 10 (by omega) * jTheta 1 3 10 (by omega) *
            jTheta (-1) 8 20 (by omega) * jTheta (-1) 4 20 (by omega)) *
          (jTheta (-1) 1 10 (by omega) *
            toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
            jTheta 1 16 40 (by omega)) := by rw [hcof, numD5_lsq]
    _ = _ := by ring

lemma piece6B_lsq :
    toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
        jTheta (-1) 1 10 (by omega) * jTheta (-1) 3 10 (by omega) *
        jTheta 1 2 8 (by omega) * jTheta 1 2 10 (by omega) *
        (jTheta 1 5 10 (by omega) * jTheta (-1) 4 20 (by omega) -
          jTheta 1 1 10 (by omega) * jTheta (-1) 8 20 (by omega)) =
      qPow 1 * toLSQ (ramanujanPhi ℤ) *
        toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
        toLSQ ((ramanujanPsi ℤ).expand 20 (by decide)) *
        jTheta 1 8 40 (by omega) * jTheta 1 5 10 (by omega) * jTheta 1 1 10 (by omega) *
        jTheta (-1) 8 20 (by omega) * jTheta (-1) 4 20 (by omega) := by
  have hcof : toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
      jTheta (-1) 1 10 (by omega) * (jTheta (-1) 3 10 (by omega)) ^ 2 *
      jTheta 1 2 8 (by omega) * jTheta 1 2 10 (by omega) =
      toLSQ (ramanujanPhi ℤ) * toLSQ ((ramanujanPsi ℤ).expand 20 (by decide)) *
      jTheta 1 8 20 (by omega) * jTheta 1 5 10 (by omega) * jTheta 1 1 10 (by omega) *
      jTheta (-1) 8 20 (by omega) * jTheta (-1) 4 20 (by omega) := by
    obtain ⟨hj1, hjm1, _, hjm3, hjm8, hjm4⟩ := jTheta_base10_20_GH
    have hj2_10 := (jTheta_GH_expand 2 (by decide)).1
    have hj8_20 := (jTheta_GH_expand 4 (by decide)).2
    norm_num at hj2_10 hj8_20
    have hpsi20 : toLSQ (eulerProdPow ℤ 20) * toLSQ ((ramanujanPsi ℤ).expand 20 (by decide)) =
        (toLSQ (eulerProdPow ℤ 40)) ^ 2 := by
      rw [← map_mul, ← map_pow, psi_mul_euler_expand 20 (by decide)]
    have hj5 : jTheta 1 5 10 (by omega) * toLSQ (eulerProdPow ℤ 10) =
        (toLSQ (eulerProdPow ℤ 5)) ^ 2 := by
      have h5 : jTheta 1 5 10 (by omega) =
          toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) :=
        jTheta_phi_neg (k := 5) (by decide)
      rw [h5, ← map_mul, ← map_pow, negSubst_phi_mul_euler_expand 5 (by decide)]
    have hphi1 : toLSQ (ramanujanPhi ℤ) * (toLSQ (eulerProd ℤ)) ^ 2 *
        (toLSQ (eulerProdPow ℤ 4)) ^ 2 = (toLSQ (eulerProdPow ℤ 2)) ^ 5 := by
      simpa only [map_mul, map_pow] using congrArg toLSQ euler_phi_rel
    have hGH1 : toLSQ (rogersG ℤ) * toLSQ (rogersH ℤ) * toLSQ (eulerProd ℤ) =
        toLSQ (eulerProdPow ℤ 5) := by
      simpa only [map_mul] using congrArg toLSQ (rogersG_mul_rogersH_mul_eulerProd ℤ)
    have hGcube : toLSQ (eulerProdPow ℤ 20) * (toLSQ (eulerProdPow ℤ 2)) ^ 2 *
        toLSQ (rogersG ℤ) * toLSQ (negSubst ℤ (rogersG ℤ)) * toLSQ ((rogersG ℤ).expand 2 (by decide)) =
        (toLSQ (eulerProdPow ℤ 10)) ^ 2 * toLSQ (eulerProdPow ℤ 4) * toLSQ ((rogersG ℤ).expand 4 (by decide)) := by
      simpa only [map_mul, map_pow] using congrArg toLSQ rogersG_cube_prod
    have hGn2Hn2 : toLSQ ((negSubst ℤ (rogersG ℤ)).expand 2 (by decide)) *
        toLSQ ((negSubst ℤ (rogersH ℤ)).expand 2 (by decide)) *
        toLSQ (eulerProdPow ℤ 10) * toLSQ (eulerProdPow ℤ 40) * (toLSQ (eulerProdPow ℤ 4)) ^ 3 =
        (toLSQ (eulerProdPow ℤ 20)) ^ 3 * toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 8) := by
      simpa only [map_mul, map_pow] using congrArg toLSQ Gn2_Hn2_euler
    have hne : (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 4)) ^ 2 *
        (toLSQ (eulerProdPow ℤ 10)) ^ 2 * toLSQ (eulerProdPow ℤ 20) *
        toLSQ (eulerProdPow ℤ 40) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
      · exact pow_ne_zero 2 toLSQ_eulerProd_ne_zero
      · exact pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 4 (by decide))
      · exact pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 10 (by decide))
      · exact toLSQ_eulerProdPow_ne_zero 20 (by decide)
      · exact toLSQ_eulerProdPow_ne_zero 40 (by decide)
    apply mul_left_cancel₀ hne
    rw [hjm1, hjm3, hj2_10, hj8_20, hj1, hjm8, hjm4]
    simp only [map_mul]
    calc (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 4)) ^ 2 *
            (toLSQ (eulerProdPow ℤ 10)) ^ 2 * toLSQ (eulerProdPow ℤ 20) *
            toLSQ (eulerProdPow ℤ 40) *
            (toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
              (toLSQ (eulerProdPow ℤ 2) * toLSQ (rogersG ℤ) * toLSQ ((rogersH ℤ).expand 4 (by decide))) *
              (toLSQ (eulerProdPow ℤ 2) * toLSQ (rogersH ℤ) * toLSQ ((rogersG ℤ).expand 4 (by decide))) ^ 2 *
              jTheta 1 2 8 (by omega) *
              (toLSQ (eulerProdPow ℤ 2) * toLSQ ((rogersH ℤ).expand 2 (by decide))))
        = (toLSQ (eulerProdPow ℤ 40)) ^ 2 * (toLSQ (eulerProdPow ℤ 20)) ^ 2 *
            (toLSQ (eulerProdPow ℤ 2)) ^ 4 * (jTheta 1 2 8 (by omega) * toLSQ (eulerProdPow ℤ 4)) *
            (toLSQ (rogersG ℤ) * toLSQ (rogersH ℤ) * toLSQ (eulerProd ℤ)) *
            toLSQ (eulerProd ℤ) * toLSQ (rogersH ℤ) *
            ((toLSQ (eulerProdPow ℤ 10)) ^ 2 * toLSQ (eulerProdPow ℤ 4) *
              toLSQ ((rogersG ℤ).expand 4 (by decide))) *
            toLSQ ((rogersG ℤ).expand 4 (by decide)) *
            toLSQ ((rogersH ℤ).expand 4 (by decide)) *
            toLSQ ((rogersH ℤ).expand 2 (by decide)) := by ring
      _ = (toLSQ (eulerProdPow ℤ 40)) ^ 2 * (toLSQ (eulerProdPow ℤ 20)) ^ 2 *
            (toLSQ (eulerProdPow ℤ 2)) ^ 4 *
            (toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 8)) *
            toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProd ℤ) * toLSQ (rogersH ℤ) *
            (toLSQ (eulerProdPow ℤ 20) * (toLSQ (eulerProdPow ℤ 2)) ^ 2 *
              toLSQ (rogersG ℤ) * toLSQ (negSubst ℤ (rogersG ℤ)) *
              toLSQ ((rogersG ℤ).expand 2 (by decide))) *
            toLSQ ((rogersG ℤ).expand 4 (by decide)) *
            toLSQ ((rogersH ℤ).expand 4 (by decide)) *
            toLSQ ((rogersH ℤ).expand 2 (by decide)) := by rw [toLSQ_jTheta_2_8, hGH1, ← hGcube]
      _ = (toLSQ (eulerProdPow ℤ 40)) ^ 2 * (toLSQ (eulerProdPow ℤ 2)) ^ 5 *
            ((toLSQ (eulerProdPow ℤ 20)) ^ 3 * toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 8)) *
            toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) *
            (toLSQ (rogersG ℤ) * toLSQ (rogersH ℤ) * toLSQ (eulerProd ℤ)) *
            toLSQ (negSubst ℤ (rogersG ℤ)) * toLSQ ((rogersG ℤ).expand 2 (by decide)) *
            toLSQ ((rogersG ℤ).expand 4 (by decide)) * toLSQ ((rogersH ℤ).expand 4 (by decide)) *
            toLSQ ((rogersH ℤ).expand 2 (by decide)) := by ring
      _ = (toLSQ (eulerProdPow ℤ 20) * toLSQ ((ramanujanPsi ℤ).expand 20 (by decide))) *
            (toLSQ (ramanujanPhi ℤ) * (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 4)) ^ 2) *
            (toLSQ ((negSubst ℤ (rogersG ℤ)).expand 2 (by decide)) *
              toLSQ ((negSubst ℤ (rogersH ℤ)).expand 2 (by decide)) *
              toLSQ (eulerProdPow ℤ 10) * toLSQ (eulerProdPow ℤ 40) *
              (toLSQ (eulerProdPow ℤ 4)) ^ 3) *
            toLSQ (eulerProdPow ℤ 2) *
            (jTheta 1 5 10 (by omega) * toLSQ (eulerProdPow ℤ 10)) *
            toLSQ (negSubst ℤ (rogersG ℤ)) * toLSQ ((rogersG ℤ).expand 2 (by decide)) *
            toLSQ ((rogersG ℤ).expand 4 (by decide)) * toLSQ ((rogersH ℤ).expand 4 (by decide)) *
            toLSQ ((rogersH ℤ).expand 2 (by decide)) := by
            rw [hGH1, ← hpsi20, ← hphi1, ← hGn2Hn2, ← show (toLSQ (eulerProdPow ℤ 5)) ^ 2 =
              jTheta 1 5 10 (by omega) * toLSQ (eulerProdPow ℤ 10) from hj5.symm]; ring
      _ = _ := by ring
  have hne : jTheta (-1) 3 10 (by omega) * jTheta 1 8 20 (by omega) ≠ 0 :=
    mul_ne_zero (jTheta_ne_zero (by norm_num) 3 (by omega) (by omega))
      (jTheta_ne_zero (by norm_num) 8 (by omega) (by omega))
  apply mul_left_cancel₀ hne
  calc jTheta (-1) 3 10 (by omega) * jTheta 1 8 20 (by omega) *
          (toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
            jTheta (-1) 1 10 (by omega) * jTheta (-1) 3 10 (by omega) *
            jTheta 1 2 8 (by omega) * jTheta 1 2 10 (by omega) *
            (jTheta 1 5 10 (by omega) * jTheta (-1) 4 20 (by omega) -
              jTheta 1 1 10 (by omega) * jTheta (-1) 8 20 (by omega)))
      = (toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
            jTheta (-1) 1 10 (by omega) * (jTheta (-1) 3 10 (by omega)) ^ 2 *
            jTheta 1 2 8 (by omega) * jTheta 1 2 10 (by omega)) *
          (jTheta 1 8 20 (by omega) *
            (jTheta 1 5 10 (by omega) * jTheta (-1) 4 20 (by omega) -
              jTheta 1 1 10 (by omega) * jTheta (-1) 8 20 (by omega))) := by ring
    _ = (toLSQ (ramanujanPhi ℤ) * toLSQ ((ramanujanPsi ℤ).expand 20 (by decide)) *
            jTheta 1 8 20 (by omega) * jTheta 1 5 10 (by omega) * jTheta 1 1 10 (by omega) *
            jTheta (-1) 8 20 (by omega) * jTheta (-1) 4 20 (by omega)) *
          (qPow 1 * jTheta (-1) 3 10 (by omega) *
            toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
            jTheta 1 8 40 (by omega)) := by rw [hcof, numD6_lsq]
    _ = _ := by ring

end LostNotebook.MockTheta.TenthOrder
