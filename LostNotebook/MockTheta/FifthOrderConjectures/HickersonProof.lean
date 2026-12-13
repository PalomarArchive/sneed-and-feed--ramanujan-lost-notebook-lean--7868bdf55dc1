/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.FifthOrderConjectures.Equivalences
public import LostNotebook.MockTheta.FifthOrderConjectures.HickersonProofEvalP

/-!
# Complete Formal Proof of Ramanujan's Ten Fifth-Order Mock Theta Conjectures

Proves **all 10/10** Mock Theta Conjectures (`LN_p019_mtc_01`..`LN_p019_mtc_06`,
`LN_p020_mtc_07`..`LN_p020_mtc_10`) over every commutative ring `R`, following Hickerson (1988)
and Andrews–Garvan (1989) completely algebraically over `LSQ = HahnSeries ℤ ℚ`:
1. Combines `master_eval_eq` and `pSum_dissect5` (from `HickersonProofEvalP`) with
   `toLSQ_Phi5_expand2_eq_appellM`, `toLSQ_Psi5_expand2_eq_appellM`, and `appellM_change_z`
   (from `LostNotebook.Core.HickersonG`) to eliminate all level-30 Appell–Lerch sums at `z = ±q`.
2. Proves the two resulting pure theta identities at `z = -q` (via `quintuple_product_jTheta`,
   `jTheta_sign_sub`, `jTheta_neg_mul`, `jTheta_split2`, `jTheta_split3`) and at `z = q`
   (via `kronecker_appell` and `psi_sq_sub_X_psi5_sq` from `HickersonProofBailey`).
3. Obtains a homogeneous 2×2 linear system in `LSQ` for the errors of `MTC05 ℤ` and `MTC06 ℤ`,
   whose determinant has `[q²] det = -2 ≠ 0`, hence proves `MTC05 ℤ` and `MTC06 ℤ` by `toLSQ`
   injectivity.
4. Applies `andrews_garvan_group0_equiv` and `andrews_garvan_group1_equiv` to export all 10
   catalog theorems over an arbitrary commutative ring `R`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.HickersonG
  LostNotebook.MockTheta LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof

/-! ### Section 1: Elementary `jTheta` / `eulerProdPow` / `rogersG`/`rogersH` / `appellM` Bridges -/

private lemma toLSQ_eulerProdPow_ne_zero {k : ℕ} (hk : k ≠ 0) : toLSQ (eulerProdPow ℤ k) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : LSQ ↦ x.coeff 0) h
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeff_toLSQ_ofNat, HahnSeries.coeff_zero,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProdPow ℤ hk] at h0
  norm_num at h0

private lemma toLSQ_eulerProd_ne_zero : toLSQ (eulerProd ℤ) ≠ 0 := by
  simpa [eulerProdPow_one] using toLSQ_eulerProdPow_ne_zero (k := 1) (by decide)

private lemma expand_eulerProdPow_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (eulerProdPow ℤ m).expand n hn = eulerProdPow ℤ (m * n) := by
  unfold eulerProdPow
  rw [expand_qPochhammerInf hn (by simp [hm]), map_pow, PowerSeries.expand_X, ← pow_mul,
    mul_comm n m]

/-- `j(q^k; q^{2k}) · (q^{2k}; q^{2k})_∞ = (q^k; q^k)_∞²` for all `k > 0`. -/
private lemma jTheta_one_half_mul_eulerProdPow {k : ℕ} (hk : 0 < k) :
    jTheta 1 (k : ℤ) (2 * (k : ℤ)) (by omega) * toLSQ (eulerProdPow ℤ (2 * k)) =
      (toLSQ (eulerProdPow ℤ k)) ^ 2 := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hj : jTheta 1 (k : ℤ) (2 * (k : ℤ)) (by omega) =
      toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ k)) (-((X : ℤ⟦X⟧) ^ k))) := by
    have h := jTheta_one_eq_toLSQ_fTheta (a := k) (Q := 2 * k) hk (by omega)
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at h
    convert h using 1
    congr 1
  rw [hj, ← map_mul, ← map_pow]
  congr 1
  unfold fTheta
  have hsplit : eulerProdPow ℤ k =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ k) ((X : ℤ⟦X⟧) ^ (2 * k)) * eulerProdPow ℤ (2 * k) := by
    have h1 := congrArg (PowerSeries.expand k hk0) (eulerProd_split_even_odd ℤ)
    rw [map_mul, ← eulerProdPow_eq_expand ℤ hk0,
      expand_qPochhammerInf hk0 (by simp : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0),
      expand_eulerProdPow_eq (by decide) hk0, PowerSeries.expand_X, map_pow, PowerSeries.expand_X,
      ← pow_mul, mul_comm k 2] at h1
    exact h1
  have hneg : (-((X : ℤ⟦X⟧) ^ k)) * (-((X : ℤ⟦X⟧) ^ k)) = (X : ℤ⟦X⟧) ^ (2 * k) := by
    rw [neg_mul_neg, ← pow_add, two_mul]
  rw [neg_neg, hneg]
  have heul : qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * k)) ((X : ℤ⟦X⟧) ^ (2 * k)) = eulerProdPow ℤ (2 * k) := rfl
  rw [heul, hsplit]; ring

/-- `φ(-q⁵) = j(q⁵; q¹⁰)` in `LSQ`. -/
private lemma toLSQ_negSubst_ramanujanPhi_expand5 :
    toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) = jTheta 1 5 10 (by omega) := by
  have hmul : (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * eulerProdPow ℤ 10 =
      (eulerProdPow ℤ 5) ^ 2 := by
    have h1 : negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2 = (eulerProd ℤ) ^ 2 := by
      rw [negSubst_ramanujanPhi_eq_prod]
      have hs := eulerProd_split_even_odd ℤ
      calc eulerProd ℤ * qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * eulerProdPow ℤ 2
          = eulerProd ℤ * (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * eulerProdPow ℤ 2) := by ring
        _ = (eulerProd ℤ) ^ 2 := by rw [← hs, sq]
    have h5 := congrArg (PowerSeries.expand 5 (by decide)) h1
    simp only [map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide : (5 : ℕ) ≠ 0),
      expand_eulerProdPow_eq (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0)] at h5
    exact h5
  have hL : toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) * toLSQ (eulerProdPow ℤ 10) =
      jTheta 1 5 10 (by omega) * toLSQ (eulerProdPow ℤ 10) := by
    rw [← map_mul, hmul, map_pow]
    exact (jTheta_one_half_mul_eulerProdPow (k := 5) (by decide)).symm
  exact mul_right_cancel₀ (toLSQ_eulerProdPow_ne_zero (k := 10) (by decide)) hL

private lemma jTheta_one_five_eq :
    jTheta 1 1 5 (by omega) = toLSQ (rogersGDenom ℤ * eulerProdPow ℤ 5) := by
  have h := jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  rw [show (5 - 1 : ℕ) = 4 from rfl] at h
  rw [h]
  refine congrArg toLSQ ?_
  unfold fTheta rogersGDenom eulerProdPow
  rw [pow_one, neg_neg, neg_neg, show (-X : ℤ⟦X⟧) * -(X ^ 4) = X ^ 5 by ring]

private lemma jTheta_two_five_eq :
    jTheta 1 2 5 (by omega) = toLSQ (rogersHDenom ℤ * eulerProdPow ℤ 5) := by
  have h := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
  simp only [Nat.cast_ofNat] at h
  rw [show (5 - 2 : ℕ) = 3 from rfl] at h
  rw [h]
  refine congrArg toLSQ ?_
  unfold fTheta rogersHDenom eulerProdPow
  rw [neg_neg, neg_neg, show (-((X : ℤ⟦X⟧) ^ 2)) * -(X ^ 3) = X ^ 5 by ring]

private lemma jTheta_one_five_mul_rogersG :
    jTheta 1 1 5 (by omega) * toLSQ (rogersG ℤ) = toLSQ (eulerProdPow ℤ 5) := by
  rw [jTheta_one_five_eq, ← map_mul, mul_right_comm, denom_mul_rogersG, one_mul]

private lemma jTheta_two_five_mul_rogersH :
    jTheta 1 2 5 (by omega) * toLSQ (rogersH ℤ) = toLSQ (eulerProdPow ℤ 5) := by
  rw [jTheta_two_five_eq, ← map_mul, mul_right_comm, denom_mul_rogersH, one_mul]

private lemma jTheta_one_five_mul_two_five :
    jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) =
      toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 5) := by
  rw [jTheta_one_five_eq, jTheta_two_five_eq, ← map_mul, ← map_mul]
  congr 1
  have h := rogersGDenom_mul_rogersHDenom_mul_eulerProdPow_five ℤ
  calc rogersGDenom ℤ * eulerProdPow ℤ 5 * (rogersHDenom ℤ * eulerProdPow ℤ 5)
      = (rogersGDenom ℤ * rogersHDenom ℤ * eulerProdPow ℤ 5) * eulerProdPow ℤ 5 := by ring
    _ = eulerProd ℤ * eulerProdPow ℤ 5 := by rw [h]

private lemma jTheta_two_ten_mul_four_ten :
    jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) =
      toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 10) := by
  have h2 := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
  have h4 := jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
  simp only [Nat.cast_ofNat] at h2 h4
  rw [show (10 - 2 : ℕ) = 8 from rfl] at h2
  rw [show (10 - 4 : ℕ) = 6 from rfl] at h4
  rw [h2, h4, ← map_mul, ← map_mul]
  congr 1
  have hexp := congrArg (PowerSeries.expand 2 (by decide))
    (rogersGDenom_mul_rogersHDenom_mul_eulerProdPow_five ℤ)
  have h10 : (eulerProdPow ℤ 5).expand 2 (by decide) = eulerProdPow ℤ 10 :=
    expand_eulerProdPow_eq (by decide) (by decide)
  have hG2 : (rogersGDenom ℤ).expand 2 (by decide) =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 8) (X ^ 10) := by
    unfold rogersGDenom
    rw [map_mul,
      expand_qPochhammerInf (by decide : (2 : ℕ) ≠ 0) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0),
      expand_qPochhammerInf (by decide : (2 : ℕ) ≠ 0) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0)]
    simp only [map_pow, PowerSeries.expand_X, ← pow_mul]
  have hH2 : (rogersHDenom ℤ).expand 2 (by decide) =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 6) (X ^ 10) := by
    unfold rogersHDenom
    rw [map_mul,
      expand_qPochhammerInf (by decide : (2 : ℕ) ≠ 0) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0),
      expand_qPochhammerInf (by decide : (2 : ℕ) ≠ 0) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0)]
    simp only [map_pow, PowerSeries.expand_X, ← pow_mul]
  simp only [map_mul, ← eulerProdPow_eq_expand ℤ (by decide : (2 : ℕ) ≠ 0), h10, hG2, hH2] at hexp
  unfold fTheta
  rw [neg_neg, neg_neg, neg_neg, neg_neg,
    show (-((X : ℤ⟦X⟧) ^ 2)) * -(X ^ 8) = X ^ 10 by ring,
    show (-((X : ℤ⟦X⟧) ^ 4)) * -(X ^ 6) = X ^ 10 by ring]
  have heul10 : qPochhammerInf ((X : ℤ⟦X⟧) ^ 10) ((X : ℤ⟦X⟧) ^ 10) = eulerProdPow ℤ 10 := rfl
  rw [heul10]
  calc qPochhammerInf (X ^ 2) (X ^ 10) * qPochhammerInf (X ^ 8) (X ^ 10) * eulerProdPow ℤ 10 *
        (qPochhammerInf (X ^ 4) (X ^ 10) * qPochhammerInf (X ^ 6) (X ^ 10) * eulerProdPow ℤ 10)
      = (qPochhammerInf (X ^ 2) (X ^ 10) * qPochhammerInf (X ^ 8) (X ^ 10) *
          (qPochhammerInf (X ^ 4) (X ^ 10) * qPochhammerInf (X ^ 6) (X ^ 10)) * eulerProdPow ℤ 10) *
        eulerProdPow ℤ 10 := by ring
    _ = eulerProdPow ℤ 2 * eulerProdPow ℤ 10 := by rw [hexp]

private lemma jTheta_one_ten_mul_three_ten :
    jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) *
        toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) =
      toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 3 := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hs1 := jTheta_split2 h1 1 (Q := 5) (by omega)
  have hs2 := jTheta_split2 h1 2 (Q := 5) (by omega)
  have hj6 : jTheta 1 6 10 (by omega) = jTheta 1 4 10 (by omega) := by
    simpa using jTheta_sub h1 4 (Q := 10) (by omega)
  have hj7 : jTheta 1 7 10 (by omega) = jTheta 1 3 10 (by omega) := by
    simpa using jTheta_sub h1 3 (Q := 10) (by omega)
  norm_num only at hs1 hs2
  rw [show Int.toNat 10 = 10 from rfl, show Int.toNat 5 = 5 from rfl] at hs1 hs2
  rw [hj6] at hs1
  rw [hj7] at hs2
  have hprod : (toLSQ (eulerProdPow ℤ 10)) ^ 4 * (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega)) =
      (toLSQ (eulerProdPow ℤ 5)) ^ 2 *
        (jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega)) *
        (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega)) := by
    calc (toLSQ (eulerProdPow ℤ 10)) ^ 4 * (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega))
        = ((toLSQ (eulerProdPow ℤ 10)) ^ 2 * jTheta 1 1 5 (by omega)) *
          ((toLSQ (eulerProdPow ℤ 10)) ^ 2 * jTheta 1 2 5 (by omega)) := by ring
      _ = _ := by rw [hs1, hs2]; ring
  rw [jTheta_one_five_mul_two_five, jTheta_two_ten_mul_four_ten] at hprod
  have hcancel : (toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10)) *
      (jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) *
        toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5)) =
      (toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10)) *
      (toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 3) := by
    linear_combination -hprod
  exact mul_left_cancel₀
    (mul_ne_zero (toLSQ_eulerProdPow_ne_zero (k := 5) (by decide))
      (toLSQ_eulerProdPow_ne_zero (k := 10) (by decide))) hcancel

private lemma jTheta_neg_five_ten :
    jTheta (-1) 5 10 (by omega) * (toLSQ (eulerProdPow ℤ 5)) ^ 2 *
        (toLSQ (eulerProdPow ℤ 20)) ^ 2 =
      (toLSQ (eulerProdPow ℤ 10)) ^ 5 := by
  have hnm := jTheta_neg_mul (by norm_num : (1 : ℤ) ^ 2 = 1) 5 (Q := 10) (by omega)
  norm_num only at hnm
  rw [show Int.toNat 20 = 20 from rfl, show Int.toNat 10 = 10 from rfl] at hnm
  have h5 := jTheta_one_half_mul_eulerProdPow (k := 5) (by decide)
  have h10 := jTheta_one_half_mul_eulerProdPow (k := 10) (by decide)
  norm_num only at h5 h10
  have hcomb : toLSQ (eulerProdPow ℤ 10) *
      (jTheta (-1) 5 10 (by omega) * (toLSQ (eulerProdPow ℤ 5)) ^ 2 *
        (toLSQ (eulerProdPow ℤ 20)) ^ 2) =
      toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 10)) ^ 5 := by
    calc toLSQ (eulerProdPow ℤ 10) *
          (jTheta (-1) 5 10 (by omega) * (toLSQ (eulerProdPow ℤ 5)) ^ 2 *
            (toLSQ (eulerProdPow ℤ 20)) ^ 2)
        = (toLSQ (eulerProdPow ℤ 20) * jTheta 1 5 10 (by omega) * jTheta (-1) 5 10 (by omega)) *
          toLSQ (eulerProdPow ℤ 20) * (toLSQ (eulerProdPow ℤ 10)) ^ 2 := by
            rw [← h5]; ring
      _ = (toLSQ (eulerProdPow ℤ 10)) ^ 2 *
          (jTheta 1 10 20 (by omega) * toLSQ (eulerProdPow ℤ 20)) *
          (toLSQ (eulerProdPow ℤ 10)) ^ 2 := by rw [hnm]; ring
      _ = toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 10)) ^ 5 := by rw [h10]; ring
  exact mul_left_cancel₀ (toLSQ_eulerProdPow_ne_zero (k := 10) (by decide)) hcomb

/-- Reflection identity `M(-x, Q, q^Q z⁻¹) = x · M(x, Q, z)` from `appellM_shift_z` + `appellM_inv`. -/
private lemma appellM_refl {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    appellM hsx (-ax) Q hsz (Q - az) hQ =
      zC sx * qPow ax * appellM hsx ax Q hsz az hQ := by
  have hsz2 : zC sz * zC sz = 1 := by rw [← zC_mul, ← sq, hsz, zC_one]
  have h1 := appellM_shift_z hsx (-ax) hsz (-az) hQ
  rw [show -az + Q = Q - az by ring, neg_neg, appellM_inv hsx ax hsz az hQ] at h1
  rw [h1, zC_mul]
  have hq : qPow az * qPow (ax - az) = qPow ax := by rw [qPow_mul_qPow]; congr 1; ring
  calc -zC sz * qPow az * (-(zC sx * zC sz) * qPow (ax - az) * appellM hsx ax Q hsz az hQ)
      = zC sx * (zC sz * zC sz) * (qPow az * qPow (ax - az)) * appellM hsx ax Q hsz az hQ := by ring
    _ = zC sx * qPow ax * appellM hsx ax Q hsz az hQ := by rw [hsz2, hq, mul_one]

/-! ### Section 2: Level-30 Appell–Lerch Elimination (`j = 0, 1, 2, 3, 4`) -/

private lemma pSum_pair_j0 {s : ℤ} (hs : s ^ 2 = 1) :
    jTheta s 5 30 (by omega) ^ 2 * jTheta s 15 30 (by omega) *
      (appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 20 30 hs 5 (by omega) +
       appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 10 30 hs 5 (by omega) -
       jTheta s 5 30 (by omega)) =
    -(toLSQ (eulerProdPow ℤ 30)) ^ 3 * (toLSQ (eulerProdPow ℤ 10)) ^ 2 := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h30 : (0 : ℤ) < 30 := by omega
  have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
  have hj25 : jTheta s 25 30 h30 = jTheta s 5 30 h30 := by simpa using jTheta_sub hs 5 h30
  have hm10 : appellM h1 10 30 hs 5 h30 =
      jTheta s 5 30 h30 - appellM h1 20 30 hs 25 h30 := by
    have href := appellM_refl h1 10 hs 5 h30
    rw [show (30 : ℤ) - 5 = 25 by norm_num, zC_one, one_mul] at href
    have hsh := appellM_shift_x_neg h1 20 hs 25 h30 (fun ⟨_, hd⟩ ↦ by omega)
    rw [show (20 : ℤ) - 30 = -10 by norm_num, show (30 : ℤ) - 20 = 10 by norm_num,
      zC_one, one_mul, hj25] at hsh
    rw [hsh] at href
    exact mul_left_cancel₀ (qPow_ne_zero 10) href.symm
  have hcz := appellM_change_z h1 20 hs hs 5 25 h30
    (fun ⟨_, hd⟩ ↦ by omega) (fun ⟨_, hd⟩ ↦ by omega) (fun ⟨_, hd⟩ ↦ by omega)
  norm_num only at hcz
  rw [show Int.toNat 30 = 30 from rfl, one_mul, show s * s = 1 by rw [← sq]; exact hs, hj25] at hcz
  have hj45 : jTheta s 45 30 h30 = -zC s * qPow (-15) * jTheta s 15 30 h30 := by
    have h := jTheta_shift hs 15 h30
    rw [show (15 : ℤ) + 30 = 45 by norm_num] at h; exact h
  have hj_m20 : jTheta 1 (-20) 30 h30 = -qPow (-20) * toLSQ (eulerProdPow ℤ 10) := by
    have h := jTheta_neg h1 20 h30
    have h20 : jTheta 1 20 30 h30 = toLSQ (eulerProdPow ℤ 10) := by
      rw [show (20 : ℤ) = 30 - 10 by norm_num, jTheta_sub h1 10 h30]
      exact jTheta_euler (k := 10) (by decide)
    rw [zC_one, h20] at h; simpa using h
  have hj50 : jTheta 1 50 30 h30 = -qPow (-20) * toLSQ (eulerProdPow ℤ 10) := by
    have h := jTheta_shift h1 20 h30
    rw [show (20 : ℤ) + 30 = 50 by norm_num, zC_one] at h
    have h20 : jTheta 1 20 30 h30 = toLSQ (eulerProdPow ℤ 10) := by
      rw [show (20 : ℤ) = 30 - 10 by norm_num, jTheta_sub h1 10 h30]
      exact jTheta_euler (k := 10) (by decide)
    rw [h20] at h; simpa using h
  rw [hj45, hj_m20, hj50] at hcz
  have hmul_cancel : (-zC s * qPow (-15)) *
      (jTheta s 5 30 h30 ^ 2 * jTheta s 15 30 h30 *
        (appellM h1 20 30 hs 5 h30 + appellM h1 10 30 hs 5 h30 - jTheta s 5 30 h30)) =
      (-zC s * qPow (-15)) * (-(toLSQ (eulerProdPow ℤ 30)) ^ 3 * (toLSQ (eulerProdPow ℤ 10)) ^ 2) := by
    rw [hm10]
    have hq : qPow 25 * qPow (-20) * qPow (-20) = qPow (-15) := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
    have hcz' : (-zC s * qPow (-15)) *
        (jTheta s 5 30 h30 ^ 2 * jTheta s 15 30 h30 *
          (appellM h1 20 30 hs 5 h30 - appellM h1 20 30 hs 25 h30)) =
        zC s * (qPow 25 * qPow (-20) * qPow (-20)) *
          (toLSQ (eulerProdPow ℤ 30)) ^ 3 * (toLSQ (eulerProdPow ℤ 10)) ^ 2 := by
      linear_combination hcz
    rw [hq] at hcz'
    linear_combination hcz'
  have hne : -zC s * qPow (-15) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr ?_) (qPow_ne_zero _)
    intro hz
    have := congrArg (zC s * ·) hz
    rw [hs2, mul_zero] at this
    exact one_ne_zero this
  exact mul_left_cancel₀ hne hmul_cancel

private lemma pSum_pair_j1_j4 {s : ℤ} (hs : s ^ 2 = 1) :
    (zC s * qPow (-1) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 14 30 hs 11 (by omega) +
      zC s * qPow (-3) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 4 30 hs 11 (by omega)) +
    (qPow (-4) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (-4) 30 hs 29 (by omega) +
      qPow (-12) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (-14) 30 hs 29 (by omega)) +
    (zC s * qPow (-1) * jTheta s 11 30 (by omega) + qPow 2 * jTheta s 29 30 (by omega)) *
      toLSQ ((Phi5 ℤ).expand 2 (by decide)) = 0 := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h30 : (0 : ℤ) < 30 := by omega
  have h10 : (0 : ℤ) < 10 := by omega
  have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
  have hj25 : jTheta s 25 30 h30 = jTheta s 5 30 h30 := by simpa using jTheta_sub hs 5 h30
  have hj29 : jTheta s 29 30 h30 = jTheta s 1 30 h30 := by simpa using jTheta_sub hs 1 h30
  have hj_m3 : jTheta s (-3) 10 h10 = -zC s * qPow (-3) * jTheta s 7 10 h10 := by
    have h := jTheta_shift hs (-3) h10
    rw [show (-3 : ℤ) + 10 = 7 by norm_num, neg_neg] at h
    have hq : qPow (-3) * qPow 3 = 1 := by rw [qPow_mul_qPow, neg_add_cancel, qPow_zero]
    calc jTheta s (-3) 10 h10
        = (zC s * zC s) * (qPow (-3) * qPow 3) * jTheta s (-3) 10 h10 := by
            rw [hs2, hq, one_mul, one_mul]
      _ = -zC s * qPow (-3) * (-zC s * qPow 3 * jTheta s (-3) 10 h10) := by ring
      _ = -zC s * qPow (-3) * jTheta s 7 10 h10 := by rw [← h]
  have hphi11 := toLSQ_Phi5_expand2_eq_appellM hs 11 (fun ⟨_, hd⟩ ↦ by omega) (fun ⟨_, hd⟩ ↦ by omega)
  have hphi1 := toLSQ_Phi5_expand2_eq_appellM hs 1 (fun ⟨_, hd⟩ ↦ by omega) (fun ⟨_, hd⟩ ↦ by omega)
  norm_num only at hphi11 hphi1
  rw [hj25] at hphi11
  rw [hj_m3] at hphi1
  have hm4 : appellM h1 (-4) 30 hs 29 h30 = qPow 4 * appellM h1 4 30 hs 1 h30 := by
    simpa [zC_one] using appellM_refl h1 4 hs 1 h30
  have hm14 : appellM h1 (-14) 30 hs 29 h30 = qPow 14 * appellM h1 14 30 hs 1 h30 := by
    simpa [zC_one] using appellM_refl h1 14 hs 1 h30
  have hq1 : qPow (-1) * qPow (-2) = qPow (-3) := by rw [qPow_mul_qPow]; norm_num
  have hq2 : qPow (-4) * qPow 4 = qPow 2 * qPow (-2) := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
  have hq3 : qPow (-12) * qPow 14 = qPow 2 := by rw [qPow_mul_qPow]; norm_num
  have hq4 : qPow (-1) * qPow 2 = qPow 1 := by rw [qPow_mul_qPow]; norm_num
  have hq5 : qPow 2 * qPow 2 * qPow (-3) = qPow 1 := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
  have hclear : (jTheta 1 2 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30) *
      ((zC s * qPow (-1) * appellM h1 14 30 hs 11 h30 +
        zC s * qPow (-3) * appellM h1 4 30 hs 11 h30) +
       (qPow (-4) * appellM h1 (-4) 30 hs 29 h30 +
        qPow (-12) * appellM h1 (-14) 30 hs 29 h30) +
       (zC s * qPow (-1) * jTheta s 11 30 h30 + qPow 2 * jTheta s 29 30 h30) *
        toLSQ ((Phi5 ℤ).expand 2 (by decide))) = 0 := by
    rw [hm4, hm14, hj29]
    calc _ = zC s * qPow (-1) *
              (jTheta 1 2 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 *
                (jTheta s 11 30 h30 * toLSQ ((Phi5 ℤ).expand 2 (by decide)) +
                  appellM h1 14 30 hs 11 h30 + qPow (-2) * appellM h1 4 30 hs 11 h30)) +
            qPow 2 *
              (jTheta 1 2 10 h10 * jTheta s 15 30 h30 * jTheta s 5 30 h30 *
                (jTheta s 1 30 h30 * toLSQ ((Phi5 ℤ).expand 2 (by decide)) +
                  appellM h1 14 30 hs 1 h30 + qPow (-2) * appellM h1 4 30 hs 1 h30)) := by
              linear_combination
                -jTheta 1 2 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 *
                  zC s * appellM h1 4 30 hs 11 h30 * hq1 +
                jTheta 1 2 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 *
                  appellM h1 4 30 hs 1 h30 * hq2 +
                jTheta 1 2 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 *
                  appellM h1 14 30 hs 1 h30 * hq3
      _ = zC s * (qPow (-1) * qPow 2) * toLSQ (eulerProdPow ℤ 10) *
            (toLSQ (eulerProdPow ℤ 30)) ^ 3 * jTheta s 7 10 h10 -
          zC s * (qPow 2 * qPow 2 * qPow (-3)) * toLSQ (eulerProdPow ℤ 10) *
            (toLSQ (eulerProdPow ℤ 30)) ^ 3 * jTheta s 7 10 h10 := by
            rw [hphi11, hphi1]; ring
      _ = 0 := by rw [hq4, hq5]; ring
  have hne : jTheta 1 2 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (jTheta_ne_zero h1 2 h10 (fun ⟨_, hd⟩ ↦ by omega))
      (jTheta_ne_zero hs 5 h30 (fun ⟨_, hd⟩ ↦ by omega)))
      (jTheta_ne_zero hs 15 h30 (fun ⟨_, hd⟩ ↦ by omega))
  exact (mul_eq_zero.mp hclear).resolve_left hne

private lemma pSum_pair_j2_j3 {s : ℤ} (hs : s ^ 2 = 1) :
    (qPow (-2) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 8 30 hs 17 (by omega) +
      qPow (-6) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (-2) 30 hs 17 (by omega)) +
    (zC s * qPow (-3) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 2 30 hs 23 (by omega) +
      zC s * qPow (-9) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (-8) 30 hs 23 (by omega)) +
    (qPow (-2) * jTheta s 17 30 (by omega) + zC s * qPow (-1) * jTheta s 23 30 (by omega)) *
      toLSQ ((Psi5 ℤ).expand 2 (by decide)) = 0 := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h30 : (0 : ℤ) < 30 := by omega
  have h10 : (0 : ℤ) < 10 := by omega
  have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
  have hj25 : jTheta s 25 30 h30 = jTheta s 5 30 h30 := by simpa using jTheta_sub hs 5 h30
  have hj23 : jTheta s 23 30 h30 = jTheta s 7 30 h30 := by simpa using jTheta_sub hs 7 h30
  have hj_m1 : jTheta s (-1) 10 h10 = -zC s * qPow (-1) * jTheta s 9 10 h10 := by
    have h := jTheta_shift hs (-1) h10
    rw [show (-1 : ℤ) + 10 = 9 by norm_num, neg_neg] at h
    have hq : qPow (-1) * qPow 1 = 1 := by rw [qPow_mul_qPow, neg_add_cancel, qPow_zero]
    calc jTheta s (-1) 10 h10
        = (zC s * zC s) * (qPow (-1) * qPow 1) * jTheta s (-1) 10 h10 := by
            rw [hs2, hq, one_mul, one_mul]
      _ = -zC s * qPow (-1) * (-zC s * qPow 1 * jTheta s (-1) 10 h10) := by ring
      _ = -zC s * qPow (-1) * jTheta s 9 10 h10 := by rw [← h]
  have hpsi17 := toLSQ_Psi5_expand2_eq_appellM hs 17 (fun ⟨_, hd⟩ ↦ by omega) (fun ⟨_, hd⟩ ↦ by omega)
  have hpsi7 := toLSQ_Psi5_expand2_eq_appellM hs 7 (fun ⟨_, hd⟩ ↦ by omega) (fun ⟨_, hd⟩ ↦ by omega)
  norm_num only at hpsi17 hpsi7
  rw [hj25] at hpsi17
  rw [hj_m1] at hpsi7
  have hm2 : appellM h1 2 30 hs 23 h30 = qPow (-2) * appellM h1 (-2) 30 hs 7 h30 := by
    simpa [zC_one] using appellM_refl h1 (-2) hs 7 h30
  have hm8 : appellM h1 (-8) 30 hs 23 h30 = qPow 8 * appellM h1 8 30 hs 7 h30 := by
    simpa [zC_one] using appellM_refl h1 8 hs 7 h30
  have hq1 : qPow (-2) * qPow (-4) = qPow (-6) := by rw [qPow_mul_qPow]; norm_num
  have hq2 : qPow (-3) * qPow (-2) = qPow (-1) * qPow (-4) := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
  have hq3 : qPow (-9) * qPow 8 = qPow (-1) := by rw [qPow_mul_qPow]; norm_num
  have hq4 : qPow (-2) * qPow 4 = qPow 2 := by rw [qPow_mul_qPow]; norm_num
  have hq5 : qPow (-1) * qPow 4 * qPow (-1) = qPow 2 := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
  have hclear : (jTheta 1 4 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30) *
      ((qPow (-2) * appellM h1 8 30 hs 17 h30 +
        qPow (-6) * appellM h1 (-2) 30 hs 17 h30) +
       (zC s * qPow (-3) * appellM h1 2 30 hs 23 h30 +
        zC s * qPow (-9) * appellM h1 (-8) 30 hs 23 h30) +
       (qPow (-2) * jTheta s 17 30 h30 + zC s * qPow (-1) * jTheta s 23 30 h30) *
        toLSQ ((Psi5 ℤ).expand 2 (by decide))) = 0 := by
    rw [hm2, hm8, hj23]
    calc _ = qPow (-2) *
              (jTheta 1 4 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 *
                (jTheta s 17 30 h30 * toLSQ ((Psi5 ℤ).expand 2 (by decide)) +
                  appellM h1 8 30 hs 17 h30 + qPow (-4) * appellM h1 (-2) 30 hs 17 h30)) +
            zC s * qPow (-1) *
              (jTheta 1 4 10 h10 * jTheta s 15 30 h30 * jTheta s 5 30 h30 *
                (jTheta s 7 30 h30 * toLSQ ((Psi5 ℤ).expand 2 (by decide)) +
                  appellM h1 8 30 hs 7 h30 + qPow (-4) * appellM h1 (-2) 30 hs 7 h30)) := by
              linear_combination
                -jTheta 1 4 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 *
                  appellM h1 (-2) 30 hs 17 h30 * hq1 +
                zC s * jTheta 1 4 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 *
                  appellM h1 (-2) 30 hs 7 h30 * hq2 +
                zC s * jTheta 1 4 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 *
                  appellM h1 8 30 hs 7 h30 * hq3
      _ = (qPow (-2) * qPow 4) * toLSQ (eulerProdPow ℤ 10) *
            (toLSQ (eulerProdPow ℤ 30)) ^ 3 * jTheta s 9 10 h10 -
          (zC s * zC s) * (qPow (-1) * qPow 4 * qPow (-1)) * toLSQ (eulerProdPow ℤ 10) *
            (toLSQ (eulerProdPow ℤ 30)) ^ 3 * jTheta s 9 10 h10 := by
            rw [hpsi17, hpsi7]; ring
      _ = 0 := by rw [hq4, hq5, hs2]; ring
  have hne : jTheta 1 4 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (jTheta_ne_zero h1 4 h10 (fun ⟨_, hd⟩ ↦ by omega))
      (jTheta_ne_zero hs 5 h30 (fun ⟨_, hd⟩ ↦ by omega)))
      (jTheta_ne_zero hs 15 h30 (fun ⟨_, hd⟩ ↦ by omega))
  exact (mul_eq_zero.mp hclear).resolve_left hne

/-- The two level-30 theta multipliers appearing in `master_eval_eq`:
`C0 s = s q j(s q¹¹; q³⁰) + q⁴ j(s q²⁹; q³⁰)` and `C1 s = q j(s q¹⁷; q³⁰) + s q² j(s q²³; q³⁰)`. -/
private noncomputable def C0 (s : ℤ) : LSQ :=
  zC s * qPow 1 * jTheta s 11 30 (by omega) + qPow 4 * jTheta s 29 30 (by omega)

private noncomputable def C1 (s : ℤ) : LSQ :=
  qPow 1 * jTheta s 17 30 (by omega) + zC s * qPow 2 * jTheta s 23 30 (by omega)

/-- **Collapsed Master Identity** at `z = s q` (`s² = 1`), with ALL Appell–Lerch sums
eliminated and `J₃₀³` cancelled via `jTheta_split3`. -/
private lemma master_collapsed {s : ℤ} (hs : s ^ 2 = 1) :
    jTheta s 5 10 (by omega) *
      (lsSum (fun k : ℤ ↦ J1b k * zSignPow s k * qPow k) (isSummableLS_J1b_eval s) -
        qPow 1 * toLSQ (eulerProd ℤ) *
          (toLSQ (f0_5 ℤ) + 2 * toLSQ ((Phi5 ℤ).expand 2 (by decide))) * C0 s -
        toLSQ (eulerProd ℤ) *
          (qPow 1 * toLSQ (f1_5 ℤ) + 2 * toLSQ ((Psi5 ℤ).expand 2 (by decide))) * C1 s) =
    2 * qPow 3 * toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 3 := by
  have h30 : (0 : ℤ) < 30 := by omega
  have h10 : (0 : ℤ) < 10 := by omega
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hs2 : zSignPow s 2 = 1 := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, zSignPow_add hs, zSignPow_one, ← zC_mul, ← sq, hs, zC_one]
  have hs3 : zSignPow s 3 = zC s := by
    rw [show (3 : ℤ) = 2 + 1 by norm_num, zSignPow_add hs, hs2, zSignPow_one, one_mul]
  have hs4 : zSignPow s 4 = 1 := by
    rw [show (4 : ℤ) = 2 + 2 by norm_num, zSignPow_add hs, hs2, mul_one]
  have hp2 := pSum_dissect5 (a := 2) hs
  have hp4 := pSum_dissect5 (a := 4) hs
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hp2 hp4
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hp2 hp4
  rw [zSignPow_zero, zSignPow_one, hs2, hs3, hs4, qPow_zero] at hp2 hp4
  have hj14 := pSum_pair_j1_j4 hs
  have hj23 := pSum_pair_j2_j3 hs
  have hpsum : pSum 2 s hs + pSum 4 s hs - jTheta s 5 30 h30 =
      (appellM h1 20 30 hs 5 h30 + appellM h1 10 30 hs 5 h30 - jTheta s 5 30 h30) -
      (zC s * qPow (-1) * jTheta s 11 30 h30 + qPow 2 * jTheta s 29 30 h30) *
        toLSQ ((Phi5 ℤ).expand 2 (by decide)) -
      (qPow (-2) * jTheta s 17 30 h30 + zC s * qPow (-1) * jTheta s 23 30 h30) *
        toLSQ ((Psi5 ℤ).expand 2 (by decide)) := by
    linear_combination hp2 + hp4 + hj14 + hj23
  have hme := master_eval_eq hs
  have hq3_m1 : qPow 3 * qPow (-1) = qPow 1 * qPow 1 := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
  have hq3_2 : qPow 3 * qPow 2 = qPow 1 * qPow 4 := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
  have hq3_m2 : qPow 3 * qPow (-2) = qPow 1 := by rw [qPow_mul_qPow]; norm_num
  have hq1_1 : qPow 1 * qPow 1 = qPow 2 := by rw [qPow_mul_qPow]; norm_num
  have hq1_2 : qPow 1 * qPow 2 = qPow 3 := by rw [qPow_mul_qPow]; norm_num
  have hcore : lsSum (fun k : ℤ ↦ J1b k * zSignPow s k * qPow k) (isSummableLS_J1b_eval s) -
      qPow 1 * toLSQ (eulerProd ℤ) *
        (toLSQ (f0_5 ℤ) + 2 * toLSQ ((Phi5 ℤ).expand 2 (by decide))) * C0 s -
      toLSQ (eulerProd ℤ) *
        (qPow 1 * toLSQ (f1_5 ℤ) + 2 * toLSQ ((Psi5 ℤ).expand 2 (by decide))) * C1 s =
    -2 * qPow 3 * toLSQ (eulerProd ℤ) *
      (appellM h1 20 30 hs 5 h30 + appellM h1 10 30 hs 5 h30 - jTheta s 5 30 h30) := by
    unfold C0 C1
    rw [map_mul, map_mul] at hme
    have hphi_match : 2 * qPow 3 * toLSQ (eulerProd ℤ) *
        ((zC s * qPow (-1) * jTheta s 11 30 h30 + qPow 2 * jTheta s 29 30 h30) *
          toLSQ ((Phi5 ℤ).expand 2 (by decide))) =
        2 * qPow 1 * toLSQ (eulerProd ℤ) * toLSQ ((Phi5 ℤ).expand 2 (by decide)) *
          (zC s * qPow 1 * jTheta s 11 30 h30 + qPow 4 * jTheta s 29 30 h30) := by
      calc _ = 2 * toLSQ (eulerProd ℤ) * toLSQ ((Phi5 ℤ).expand 2 (by decide)) *
                (zC s * (qPow 3 * qPow (-1)) * jTheta s 11 30 h30 +
                 (qPow 3 * qPow 2) * jTheta s 29 30 h30) := by ring
        _ = _ := by rw [hq3_m1, hq3_2]; ring
    have hpsi_match : 2 * qPow 3 * toLSQ (eulerProd ℤ) *
        ((qPow (-2) * jTheta s 17 30 h30 + zC s * qPow (-1) * jTheta s 23 30 h30) *
          toLSQ ((Psi5 ℤ).expand 2 (by decide))) =
        2 * toLSQ (eulerProd ℤ) * toLSQ ((Psi5 ℤ).expand 2 (by decide)) *
          (qPow 1 * jTheta s 17 30 h30 + zC s * qPow 2 * jTheta s 23 30 h30) := by
      calc _ = 2 * toLSQ (eulerProd ℤ) * toLSQ ((Psi5 ℤ).expand 2 (by decide)) *
                ((qPow 3 * qPow (-2)) * jTheta s 17 30 h30 +
                 zC s * (qPow 3 * qPow (-1)) * jTheta s 23 30 h30) := by ring
        _ = _ := by rw [hq3_m2, hq3_m1, hq1_1]
    have hf1_match : toLSQ (eulerProd ℤ) * toLSQ (f1_5 ℤ) *
        (qPow 2 * jTheta s 17 30 h30 + zC s * qPow 3 * jTheta s 23 30 h30) =
        toLSQ (eulerProd ℤ) * (qPow 1 * toLSQ (f1_5 ℤ)) *
          (qPow 1 * jTheta s 17 30 h30 + zC s * qPow 2 * jTheta s 23 30 h30) := by
      rw [← hq1_2, ← hq1_1]; ring
    linear_combination hme - 2 * qPow 3 * toLSQ (eulerProd ℤ) * hpsum +
      hphi_match + hpsi_match + hf1_match
  have hsp3 := jTheta_split3 hs 5 h10
  norm_num only at hsp3
  rw [show Int.toNat 30 = 30 from rfl, show Int.toNat 10 = 10 from rfl] at hsp3
  rw [show jTheta s 25 30 h30 = jTheta s 5 30 h30 by simpa using jTheta_sub hs 5 h30] at hsp3
  have hj0 := pSum_pair_j0 hs
  have hmul30 : (toLSQ (eulerProdPow ℤ 30)) ^ 3 *
      (jTheta s 5 10 h10 *
        (lsSum (fun k : ℤ ↦ J1b k * zSignPow s k * qPow k) (isSummableLS_J1b_eval s) -
          qPow 1 * toLSQ (eulerProd ℤ) *
            (toLSQ (f0_5 ℤ) + 2 * toLSQ ((Phi5 ℤ).expand 2 (by decide))) * C0 s -
          toLSQ (eulerProd ℤ) *
            (qPow 1 * toLSQ (f1_5 ℤ) + 2 * toLSQ ((Psi5 ℤ).expand 2 (by decide))) * C1 s)) =
      (toLSQ (eulerProdPow ℤ 30)) ^ 3 *
      (2 * qPow 3 * toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 3) := by
    rw [hcore]
    calc (toLSQ (eulerProdPow ℤ 30)) ^ 3 * (jTheta s 5 10 h10 * _)
        = ((toLSQ (eulerProdPow ℤ 30)) ^ 3 * jTheta s 5 10 h10) *
            (-2 * qPow 3 * toLSQ (eulerProd ℤ) *
              (appellM h1 20 30 hs 5 h30 + appellM h1 10 30 hs 5 h30 - jTheta s 5 30 h30)) := by ring
      _ = -2 * qPow 3 * toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 10) *
            (jTheta s 5 30 h30 ^ 2 * jTheta s 15 30 h30 *
              (appellM h1 20 30 hs 5 h30 + appellM h1 10 30 hs 5 h30 - jTheta s 5 30 h30)) := by
            rw [hsp3]; ring
      _ = _ := by rw [hj0]; ring
  exact mul_left_cancel₀ (pow_ne_zero 3 (toLSQ_eulerProdPow_ne_zero (k := 30) (by decide))) hmul30

/-! ### Section 3: The Two Pure Theta Identities (Identity A at `s = -1`, Identity B at `s = 1`) -/

private lemma quintuple_C0 {s : ℤ} (hs : s ^ 2 = 1) :
    jTheta s 3 10 (by omega) * C0 s =
      zC s * qPow 1 * toLSQ (eulerProdPow ℤ 10) * jTheta 1 4 10 (by omega) := by
  have h10 : (0 : ℤ) < 10 := by omega
  have h30 : (0 : ℤ) < 30 := by omega
  have hqp := quintuple_product_jTheta hs 3 h10
  norm_num only at hqp
  rw [show Int.toNat 10 = 10 from rfl] at hqp
  have hj19 : jTheta s 19 30 h30 = jTheta s 11 30 h30 := by simpa using jTheta_sub hs 11 h30
  have hj6 : jTheta 1 6 10 h10 = jTheta 1 4 10 h10 := by
    simpa using jTheta_sub (by norm_num : (1 : ℤ) ^ 2 = 1) 4 h10
  rw [hj19, hj6] at hqp
  have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
  have hq : qPow 1 * qPow 3 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
  unfold C0
  calc jTheta s 3 10 h10 * (zC s * qPow 1 * jTheta s 11 30 h30 + qPow 4 * jTheta s 29 30 h30)
      = zC s * qPow 1 * (jTheta s 3 10 h10 *
          (jTheta s 11 30 h30 + zC s * qPow 3 * jTheta s 29 30 h30)) := by
          rw [← hq]; linear_combination
            -jTheta s 3 10 h10 * qPow 1 * qPow 3 * jTheta s 29 30 h30 * hs2
    _ = zC s * qPow 1 * toLSQ (eulerProdPow ℤ 10) * jTheta 1 4 10 h10 := by rw [hqp]; ring

private lemma quintuple_C1 {s : ℤ} (hs : s ^ 2 = 1) :
    jTheta s 1 10 (by omega) * C1 s =
      qPow 1 * toLSQ (eulerProdPow ℤ 10) * jTheta 1 2 10 (by omega) := by
  have h10 : (0 : ℤ) < 10 := by omega
  have h30 : (0 : ℤ) < 30 := by omega
  have hqp := quintuple_product_jTheta hs 1 h10
  norm_num only at hqp
  rw [show Int.toNat 10 = 10 from rfl] at hqp
  have hj13 : jTheta s 13 30 h30 = jTheta s 17 30 h30 := by simpa using (jTheta_sub hs 13 h30).symm
  rw [hj13] at hqp
  have hq : qPow 1 * qPow 1 = qPow 2 := by rw [qPow_mul_qPow]; norm_num
  unfold C1
  calc jTheta s 1 10 h10 * (qPow 1 * jTheta s 17 30 h30 + zC s * qPow 2 * jTheta s 23 30 h30)
      = qPow 1 * (jTheta s 1 10 h10 *
          (jTheta s 17 30 h30 + zC s * qPow 1 * jTheta s 23 30 h30)) := by rw [← hq]; ring
    _ = qPow 1 * toLSQ (eulerProdPow ℤ 10) * jTheta 1 2 10 h10 := by rw [hqp]; ring

/-- Factorization of `G(q) C0(s) + H(q) C1(s)` via `quintuple_C0`, `quintuple_C1`, and `jTheta_split2`. -/
private lemma rogers_C_comb {s : ℤ} (hs : s ^ 2 = 1) :
    toLSQ (eulerProd ℤ) * jTheta s 1 10 (by omega) * jTheta s 3 10 (by omega) *
        (toLSQ (rogersG ℤ) * C0 s + toLSQ (rogersH ℤ) * C1 s) =
      qPow 1 * toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) *
        (jTheta 1 1 10 (by omega) * jTheta s 3 10 (by omega) +
         zC s * jTheta 1 3 10 (by omega) * jTheta s 1 10 (by omega)) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h10 : (0 : ℤ) < 10 := by omega
  have h5 : (0 : ℤ) < 5 := by omega
  have hs1 := jTheta_split2 h1 1 h5
  have hs2 := jTheta_split2 h1 2 h5
  norm_num only at hs1 hs2
  rw [show Int.toNat 10 = 10 from rfl, show Int.toNat 5 = 5 from rfl] at hs1 hs2
  rw [show jTheta 1 6 10 h10 = jTheta 1 4 10 h10 by simpa using jTheta_sub h1 4 h10] at hs1
  rw [show jTheta 1 7 10 h10 = jTheta 1 3 10 h10 by simpa using jTheta_sub h1 3 h10] at hs2
  have hmul : (toLSQ (eulerProdPow ℤ 5) * (toLSQ (eulerProdPow ℤ 10)) ^ 2) *
      (toLSQ (eulerProd ℤ) * jTheta s 1 10 h10 * jTheta s 3 10 h10 *
        (toLSQ (rogersG ℤ) * C0 s + toLSQ (rogersH ℤ) * C1 s)) =
      (toLSQ (eulerProdPow ℤ 5) * (toLSQ (eulerProdPow ℤ 10)) ^ 2) *
      (qPow 1 * toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) *
        (jTheta 1 1 10 h10 * jTheta s 3 10 h10 +
         zC s * jTheta 1 3 10 h10 * jTheta s 1 10 h10)) := by
    calc _ = (toLSQ (eulerProdPow ℤ 10)) ^ 2 *
              (jTheta 1 1 5 h5 * jTheta 1 2 5 h5) *
              jTheta s 1 10 h10 * jTheta s 3 10 h10 *
              (toLSQ (rogersG ℤ) * C0 s + toLSQ (rogersH ℤ) * C1 s) := by
              rw [jTheta_one_five_mul_two_five]; ring
      _ = (toLSQ (eulerProdPow ℤ 10)) ^ 2 * jTheta 1 2 5 h5 *
            (jTheta 1 1 5 h5 * toLSQ (rogersG ℤ)) *
            jTheta s 1 10 h10 * (jTheta s 3 10 h10 * C0 s) +
          (toLSQ (eulerProdPow ℤ 10)) ^ 2 * jTheta 1 1 5 h5 *
            (jTheta 1 2 5 h5 * toLSQ (rogersH ℤ)) *
            jTheta s 3 10 h10 * (jTheta s 1 10 h10 * C1 s) := by ring
      _ = (toLSQ (eulerProdPow ℤ 5) * jTheta 1 2 10 h10 * jTheta 1 3 10 h10) *
            toLSQ (eulerProdPow ℤ 5) * jTheta s 1 10 h10 *
            (zC s * qPow 1 * toLSQ (eulerProdPow ℤ 10) * jTheta 1 4 10 h10) +
          (toLSQ (eulerProdPow ℤ 5) * jTheta 1 1 10 h10 * jTheta 1 4 10 h10) *
            toLSQ (eulerProdPow ℤ 5) * jTheta s 3 10 h10 *
            (qPow 1 * toLSQ (eulerProdPow ℤ 10) * jTheta 1 2 10 h10) := by
            rw [jTheta_one_five_mul_rogersG, jTheta_two_five_mul_rogersH,
              quintuple_C0 hs, quintuple_C1 hs, hs1, hs2]
      _ = qPow 1 * (toLSQ (eulerProdPow ℤ 5)) ^ 2 * toLSQ (eulerProdPow ℤ 10) *
            (jTheta 1 2 10 h10 * jTheta 1 4 10 h10) *
            (jTheta 1 1 10 h10 * jTheta s 3 10 h10 +
             zC s * jTheta 1 3 10 h10 * jTheta s 1 10 h10) := by ring
      _ = _ := by rw [jTheta_two_ten_mul_four_ten]; ring
  exact mul_left_cancel₀
    (mul_ne_zero (toLSQ_eulerProdPow_ne_zero (k := 5) (by decide))
      (pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero (k := 10) (by decide)))) hmul

/-- **Pure Theta Identity A (`z = -q`)**: proved purely from `rogers_C_comb`, `jTheta_sign_sub`,
`jTheta_neg_mul`, `jTheta_one_ten_mul_three_ten`, and `jTheta_neg_five_ten`. -/
private lemma pure_theta_id_A :
    jTheta (-1) 5 10 (by omega) *
      (-qPow 1 * toLSQ (eulerProd ℤ) *
        toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) *
        (toLSQ (rogersG ℤ) * C0 (-1) + toLSQ (rogersH ℤ) * C1 (-1))) =
    2 * qPow 3 * toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 3 := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h10 : (0 : ℤ) < 10 := by omega
  have h20 : (0 : ℤ) < 20 := by omega
  have hcomb := rogers_C_comb hm1
  rw [zC_neg, zC_one] at hcomb
  have hss := jTheta_sign_sub h1 h1 1 3 h10
  norm_num only at hss
  rw [zC_one, show jTheta 1 14 20 h20 = jTheta 1 6 20 h20 by simpa using jTheta_sub h1 6 h20] at hss
  have hnm1 := jTheta_neg_mul h1 1 h10
  have hnm3 := jTheta_neg_mul h1 3 h10
  norm_num only at hnm1 hnm3
  rw [show Int.toNat 20 = 20 from rfl, show Int.toNat 10 = 10 from rfl] at hnm1 hnm3
  have hq3 : qPow 1 * qPow 1 * qPow 1 = qPow 3 := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
  have hphi5 := jTheta_one_half_mul_eulerProdPow (k := 5) (by decide)
  norm_num only at hphi5
  have hmul : ((toLSQ (eulerProdPow ℤ 10)) ^ 5 * jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10) *
      (jTheta (-1) 5 10 h10 *
        (-qPow 1 * toLSQ (eulerProd ℤ) *
          toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) *
          (toLSQ (rogersG ℤ) * C0 (-1) + toLSQ (rogersH ℤ) * C1 (-1)))) =
      ((toLSQ (eulerProdPow ℤ 10)) ^ 5 * jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10) *
      (2 * qPow 3 * toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 3) := by
    rw [toLSQ_negSubst_ramanujanPhi_expand5]
    calc _ = -(toLSQ (eulerProdPow ℤ 10)) ^ 4 * qPow 1 *
              jTheta (-1) 5 10 h10 * (jTheta 1 5 10 h10 * toLSQ (eulerProdPow ℤ 10)) *
              (toLSQ (eulerProd ℤ) * jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10 *
                (toLSQ (rogersG ℤ) * C0 (-1) + toLSQ (rogersH ℤ) * C1 (-1))) := by ring
      _ = (toLSQ (eulerProdPow ℤ 10)) ^ 4 * qPow 1 * qPow 1 *
            jTheta (-1) 5 10 h10 * (toLSQ (eulerProdPow ℤ 5)) ^ 3 *
            toLSQ (eulerProdPow ℤ 2) *
            (jTheta (-1) 1 10 h10 * jTheta 1 3 10 h10 -
             jTheta 1 1 10 h10 * jTheta (-1) 3 10 h10) := by
            rw [hphi5, hcomb]; ring
      _ = 2 * (qPow 1 * qPow 1 * qPow 1) * jTheta (-1) 5 10 h10 *
            (toLSQ (eulerProdPow ℤ 5)) ^ 3 * toLSQ (eulerProdPow ℤ 2) *
            ((toLSQ (eulerProdPow ℤ 10)) ^ 2 * jTheta 1 2 20 h20) *
            ((toLSQ (eulerProdPow ℤ 10)) ^ 2 * jTheta 1 6 20 h20) := by rw [hss]; ring
      _ = 2 * qPow 3 *
            (jTheta (-1) 5 10 h10 * (toLSQ (eulerProdPow ℤ 5)) ^ 2 * (toLSQ (eulerProdPow ℤ 20)) ^ 2) *
            (jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
              toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5)) *
            jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10 := by
            rw [hq3, ← hnm1, ← hnm3]; ring
      _ = 2 * qPow 3 * (toLSQ (eulerProdPow ℤ 10)) ^ 5 *
            (toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 3) *
            jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10 := by
            rw [jTheta_neg_five_ten, jTheta_one_ten_mul_three_ten]
      _ = _ := by ring
  have hne : (toLSQ (eulerProdPow ℤ 10)) ^ 5 * jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10 ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (pow_ne_zero 5 (toLSQ_eulerProdPow_ne_zero (k := 10) (by decide)))
      (jTheta_ne_zero hm1 1 h10 (fun ⟨h, _⟩ ↦ by omega)))
      (jTheta_ne_zero hm1 3 h10 (fun ⟨h, _⟩ ↦ by omega))
  exact mul_left_cancel₀ hne hmul

/-- **Pure Theta Identity B (`z = q`)**: proved purely from `rogers_C_comb`, `kronecker_appell`,
`jTheta_one_half_mul_eulerProdPow`, and `psi_sq_sub_X_psi5_sq` (from `HickersonProofBailey`). -/
private lemma pure_theta_id_B :
    jTheta 1 5 10 (by omega) *
      (2 * qPow 2 * toLSQ (eulerProd ℤ) *
          kroneckerSum (by norm_num : (1 : ℤ) ^ 2 = 1) 1 2 (by omega) -
        qPow 1 * toLSQ (eulerProd ℤ) *
          toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) *
          (toLSQ (rogersG ℤ) * C0 1 + toLSQ (rogersH ℤ) * C1 1)) =
    2 * qPow 3 * toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 3 := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h10 : (0 : ℤ) < 10 := by omega
  have h2 : (0 : ℤ) < 2 := by omega
  have hcomb := rogers_C_comb h1
  rw [zC_one, one_mul] at hcomb
  have hkr := kronecker_appell h1 (a := 1) (Q := 2) h2 (by omega)
  rw [show Int.toNat 2 = 2 from rfl] at hkr
  have hj12 := jTheta_one_half_mul_eulerProdPow (k := 1) (by decide)
  have hj510 := jTheta_one_half_mul_eulerProdPow (k := 5) (by decide)
  norm_num only at hj12 hj510
  rw [eulerProdPow_one] at hj12
  have hpsi1 : ramanujanPsi ℤ * eulerProd ℤ = (eulerProdPow ℤ 2) ^ 2 := by
    rw [mul_comm]; exact ramanujanPsi_mul_eulerProd ℤ
  have hpsi5 : (ramanujanPsi ℤ).expand 5 (by decide) * eulerProdPow ℤ 5 = (eulerProdPow ℤ 10) ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hpsi1
    simp only [map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide : (5 : ℕ) ≠ 0),
      expand_eulerProdPow_eq (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0)] at h
    exact h
  have hmod : (toLSQ (eulerProdPow ℤ 5)) ^ 2 * toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 2)) ^ 4 -
      toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 5)) ^ 5 =
      qPow 1 * (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 10)) ^ 5 := by
    have hbase := congrArg toLSQ psi_sq_sub_X_psi5_sq_int
    simp only [map_mul, map_sub, map_pow] at hbase
    have hp1 := congrArg toLSQ hpsi1
    have hp5 := congrArg toLSQ hpsi5
    simp only [map_mul, map_pow] at hp1 hp5
    have hX : toLSQ (X : ℤ⟦X⟧) = qPow 1 := by simp
    rw [hX] at hbase
    have hp1_sq : (toLSQ (eulerProdPow ℤ 2)) ^ 4 =
        (toLSQ (ramanujanPsi ℤ)) ^ 2 * (toLSQ (eulerProd ℤ)) ^ 2 := by
      calc (toLSQ (eulerProdPow ℤ 2)) ^ 4 = ((toLSQ (eulerProdPow ℤ 2)) ^ 2) ^ 2 := by ring
        _ = (toLSQ (ramanujanPsi ℤ) * toLSQ (eulerProd ℤ)) ^ 2 := by rw [← hp1]
        _ = _ := by ring
    have hp5_sq : (toLSQ (eulerProdPow ℤ 10)) ^ 4 =
        (toLSQ ((ramanujanPsi ℤ).expand 5 (by decide))) ^ 2 * (toLSQ (eulerProdPow ℤ 5)) ^ 2 := by
      calc (toLSQ (eulerProdPow ℤ 10)) ^ 4 = ((toLSQ (eulerProdPow ℤ 10)) ^ 2) ^ 2 := by ring
        _ = (toLSQ ((ramanujanPsi ℤ).expand 5 (by decide)) * toLSQ (eulerProdPow ℤ 5)) ^ 2 := by rw [← hp5]
        _ = _ := by ring
    have hsub : (toLSQ (eulerProdPow ℤ 5)) ^ 2 * toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 2)) ^ 4 -
        qPow 1 * (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 10)) ^ 5 =
        toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 5)) ^ 5 := by
      calc _ = (toLSQ (eulerProdPow ℤ 5)) ^ 2 * toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 2)) ^ 4 -
                qPow 1 * (toLSQ (eulerProd ℤ)) ^ 2 * toLSQ (eulerProdPow ℤ 10) *
                  (toLSQ (eulerProdPow ℤ 10)) ^ 4 := by ring
        _ = toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 5)) ^ 2 *
                (toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 10) *
                  ((toLSQ (ramanujanPsi ℤ)) ^ 2 -
                    qPow 1 * (toLSQ ((ramanujanPsi ℤ).expand 5 (by decide))) ^ 2)) := by
                rw [hp1_sq, hp5_sq]; ring
        _ = toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 5)) ^ 2 *
              (toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 5)) ^ 3) := by rw [hbase]
        _ = _ := by ring
    linear_combination hsub
  have hq2_1 : qPow 2 * qPow 1 = qPow 3 := by rw [qPow_mul_qPow]; norm_num
  have hq1_1 : qPow 1 * qPow 1 = qPow 2 := by rw [qPow_mul_qPow]; norm_num
  have hclear : (jTheta 1 1 2 h2 * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 10)) ^ 2 *
        jTheta 1 1 10 h10 * jTheta 1 3 10 h10) *
      (jTheta 1 5 10 h10 *
        (2 * qPow 2 * toLSQ (eulerProd ℤ) * kroneckerSum h1 1 2 h2 -
          qPow 1 * toLSQ (eulerProd ℤ) *
            toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) *
            (toLSQ (rogersG ℤ) * C0 1 + toLSQ (rogersH ℤ) * C1 1))) =
      (jTheta 1 1 2 h2 * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 10)) ^ 2 *
        jTheta 1 1 10 h10 * jTheta 1 3 10 h10) *
      (2 * qPow 3 * toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 3) := by
    rw [toLSQ_negSubst_ramanujanPhi_expand5]
    calc _ = 2 * qPow 2 * toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 2) *
              toLSQ (eulerProdPow ℤ 10) * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
              (jTheta 1 5 10 h10 * toLSQ (eulerProdPow ℤ 10)) *
              (jTheta 1 1 2 h2 * kroneckerSum h1 1 2 h2) -
            qPow 1 * (jTheta 1 1 2 h2 * toLSQ (eulerProdPow ℤ 2)) *
              (jTheta 1 5 10 h10 * toLSQ (eulerProdPow ℤ 10)) ^ 2 *
              (toLSQ (eulerProd ℤ) * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
                (toLSQ (rogersG ℤ) * C0 1 + toLSQ (rogersH ℤ) * C1 1)) := by ring
      _ = 2 * qPow 2 * toLSQ (eulerProd ℤ) * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
            ((toLSQ (eulerProdPow ℤ 5)) ^ 2 * toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 2)) ^ 4) -
          2 * (qPow 1 * qPow 1) * toLSQ (eulerProd ℤ) * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
            (toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 5)) ^ 5) := by
            rw [hkr, hj12, hj510, hcomb]; ring
      _ = 2 * qPow 2 * toLSQ (eulerProd ℤ) * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
            ((toLSQ (eulerProdPow ℤ 5)) ^ 2 * toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 2)) ^ 4 -
             toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 5)) ^ 5) := by
            rw [hq1_1]; ring
      _ = 2 * (qPow 2 * qPow 1) * toLSQ (eulerProd ℤ) * (toLSQ (eulerProd ℤ)) ^ 2 *
            (toLSQ (eulerProdPow ℤ 10)) ^ 5 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 := by
            rw [hmod]; ring
      _ = 2 * qPow 3 * toLSQ (eulerProd ℤ) * (jTheta 1 1 2 h2 * toLSQ (eulerProdPow ℤ 2)) *
            (toLSQ (eulerProdPow ℤ 10)) ^ 5 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 := by
            rw [hq2_1, hj12]
      _ = _ := by ring
  have hne : jTheta 1 1 2 h2 * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 10)) ^ 2 *
      jTheta 1 1 10 h10 * jTheta 1 3 10 h10 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (jTheta_ne_zero h1 1 h2 (fun ⟨_, hd⟩ ↦ by omega))
      (toLSQ_eulerProdPow_ne_zero (k := 2) (by decide)))
      (pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero (k := 10) (by decide))))
      (jTheta_ne_zero h1 1 h10 (fun ⟨_, hd⟩ ↦ by omega)))
      (jTheta_ne_zero h1 3 h10 (fun ⟨_, hd⟩ ↦ by omega))
  exact mul_left_cancel₀ hne hclear

/-! ### Section 4: 2×2 Linear System, Determinant `[q²] det = -2 ≠ 0`, `MTC05 ℤ`, `MTC06 ℤ`, and All 10 Catalog Theorems -/

private lemma jTheta_coeff_neg_of_lt {s a Q : ℤ} (hQ : 0 < Q) (ha0 : 0 < a) (haQ : a < Q)
    {d : ℤ} (hd : d < 0) : (jTheta s a Q hQ).coeff d = 0 := by
  unfold jTheta
  obtain ⟨M, hM⟩ := (isSummableLS_jTheta s a hQ).finCutoff d
  rw [coeff_lsSum_eq_Icc _ hM]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [coeff_zSignPow_mul, coeff_qPow]
  have hmul : 2 * jExp Q a n = Q * n * (n - 1) + 2 * a * n := by
    unfold jExp; linear_combination Q * two_mul_div_two_mul_pred n
  have hnn : 0 ≤ jExp Q a n := by
    rcases le_or_gt 0 n with hn | hn
    · rcases eq_or_lt_of_le hn with rfl | hpos
      · linarith
      · have h1 : 0 ≤ Q * (n * (n - 1)) := mul_nonneg (by omega) (by nlinarith)
        have h2 : 0 ≤ 2 * a * n := by nlinarith
        nlinarith
    · have : n ≤ -1 := by omega
      have h1 : 0 ≤ (Q - a) * (-n) := by nlinarith
      have h2 : 0 ≤ Q * ((-n) * (-n - 1)) := mul_nonneg (by omega) (by nlinarith)
      nlinarith
  have hne : jExp Q a n ≠ d := by omega
  rw [ite_eq_right hne, mul_zero]

private lemma jTheta_coeff_zero_of_lt {s a Q : ℤ} (hQ : 0 < Q) (ha0 : 0 < a) (haQ : a < Q) :
    (jTheta s a Q hQ).coeff 0 = 1 := by
  unfold jTheta
  obtain ⟨M, hM⟩ := (isSummableLS_jTheta s a hQ).finCutoff 0
  rw [coeff_lsSum_eq_Icc _ hM]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · rw [zSignPow_zero, one_mul, show jExp Q a 0 = 0 by unfold jExp; simp, coeff_qPow, ite_eq_left rfl]
  · intro n _ hn0
    rw [coeff_zSignPow_mul, coeff_qPow]
    have hmul : 2 * jExp Q a n = Q * n * (n - 1) + 2 * a * n := by
      unfold jExp; linear_combination Q * two_mul_div_two_mul_pred n
    have hpos : 0 < jExp Q a n := by
      rcases lt_or_gt_of_ne hn0 with hn | hn
      · have : n ≤ -1 := by omega
        have h1 : 0 < 2 * (Q - a) * (-n) := by nlinarith
        have h2 : 0 ≤ Q * ((-n) * (-n - 1)) := mul_nonneg (by omega) (by nlinarith)
        nlinarith
      · have : 1 ≤ n := by omega
        have h1 : 0 ≤ Q * (n * (n - 1)) := mul_nonneg (by omega) (by nlinarith)
        have h2 : 0 < 2 * a * n := by nlinarith
        nlinarith
    have hne : jExp Q a n ≠ 0 := by omega
    rw [ite_eq_right hne, mul_zero]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot

private lemma C0_coeff_le_zero (s : ℤ) {d : ℤ} (hd : d ≤ 0) : (C0 s).coeff d = 0 := by
  unfold C0
  rw [HahnSeries.coeff_add, mul_assoc, coeff_zC_mul, coeff_qPow_mul, coeff_qPow_mul,
    jTheta_coeff_neg_of_lt (by omega) (by omega) (by omega) (by omega),
    jTheta_coeff_neg_of_lt (by omega) (by omega) (by omega) (by omega)]
  ring

private lemma C0_coeff_one (s : ℤ) : (C0 s).coeff 1 = (s : ℚ) := by
  unfold C0
  rw [HahnSeries.coeff_add, mul_assoc, coeff_zC_mul, coeff_qPow_mul, coeff_qPow_mul,
    show (1 : ℤ) - 1 = 0 by norm_num,
    jTheta_coeff_zero_of_lt (by omega) (by omega) (by omega),
    jTheta_coeff_neg_of_lt (by omega) (by omega) (by omega) (by omega)]
  ring

private lemma C1_coeff_le_zero (s : ℤ) {d : ℤ} (hd : d ≤ 0) : (C1 s).coeff d = 0 := by
  unfold C1
  rw [HahnSeries.coeff_add, mul_assoc, coeff_zC_mul, coeff_qPow_mul, coeff_qPow_mul,
    jTheta_coeff_neg_of_lt (by omega) (by omega) (by omega) (by omega),
    jTheta_coeff_neg_of_lt (by omega) (by omega) (by omega) (by omega)]
  ring

private lemma C1_coeff_one (s : ℤ) : (C1 s).coeff 1 = 1 := by
  unfold C1
  rw [HahnSeries.coeff_add, mul_assoc, coeff_zC_mul, coeff_qPow_mul, coeff_qPow_mul,
    show (1 : ℤ) - 1 = 0 by norm_num,
    jTheta_coeff_zero_of_lt (by omega) (by omega) (by omega),
    jTheta_coeff_neg_of_lt (by omega) (by omega) (by omega) (by omega)]
  ring

private lemma C_det_ne_zero : C0 (-1) * C1 1 - C0 1 * C1 (-1) ≠ 0 := by
  have hmul2 : ∀ s₁ s₂ : ℤ, (C0 s₁ * C1 s₂).coeff 2 = (s₁ : ℚ) := fun s₁ s₂ ↦ by
    rw [coeff_mul_eq_sum_Icc (C0 s₁) (C1 s₂) (Bc := 0) (Bg := 0)
      (fun d hd ↦ C0_coeff_le_zero s₁ (by omega))
      (fun d hd ↦ C1_coeff_le_zero s₂ (by omega)) 2]
    rw [Finset.sum_eq_single (1 : ℤ)]
    · rw [C0_coeff_one s₁, show (2 : ℤ) - 1 = 1 by norm_num, C1_coeff_one s₂, mul_one]
    · intro k hk hne
      simp only [Finset.mem_Icc] at hk
      rcases le_or_gt k 0 with hk0 | hk1
      · rw [C0_coeff_le_zero s₁ hk0, zero_mul]
      · rw [C1_coeff_le_zero s₂ (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  intro h
  have h2 := congrArg (fun x : LSQ ↦ x.coeff 2) h
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_zero, hmul2 (-1) 1, hmul2 1 (-1)] at h2
  norm_num at h2

/-- **Simultaneous Proof of `MTC05 ℤ` and `MTC06 ℤ`** from the 2×2 system at `z = ±q`. -/
theorem mtc05_and_mtc06_int : MTC05 ℤ ∧ MTC06 ℤ := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h10 : (0 : ℤ) < 10 := by omega
  set Δ₀ : LSQ := toLSQ (f0_5 ℤ -
    ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * rogersG ℤ -
      2 * (Phi5 ℤ).expand 2 (by decide)))
  set Δ₁ : LSQ := toLSQ (X * f1_5 ℤ -
    (X * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * rogersH ℤ) -
      2 * (Psi5 ℤ).expand 2 (by decide)))
  have hΔ₀_eq : Δ₀ = toLSQ (f0_5 ℤ) + 2 * toLSQ ((Phi5 ℤ).expand 2 (by decide)) -
      toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) * toLSQ (rogersG ℤ) := by
    dsimp only [Δ₀]; simp only [map_sub, map_mul, map_ofNat]; ring
  have hΔ₁_eq : Δ₁ = qPow 1 * toLSQ (f1_5 ℤ) + 2 * toLSQ ((Psi5 ℤ).expand 2 (by decide)) -
      qPow 1 * toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) * toLSQ (rogersH ℤ) := by
    dsimp only [Δ₁]
    simp only [map_sub, map_mul, map_ofNat]
    have hX : toLSQ (X : ℤ⟦X⟧) = qPow 1 := by simp
    rw [hX]; ring
  -- Row 1 (s = -1): C0 (-1) * (qPow 1 * Δ₀) + C1 (-1) * Δ₁ = 0
  have hrow_neg : C0 (-1) * (qPow 1 * Δ₀) + C1 (-1) * Δ₁ = 0 := by
    have hmc := master_collapsed hm1
    rw [lsSum_J1b_eval_neg] at hmc
    have hA := pure_theta_id_A
    have hprod : (jTheta (-1) 5 10 h10 * toLSQ (eulerProd ℤ)) *
        (C0 (-1) * (qPow 1 * Δ₀) + C1 (-1) * Δ₁) = 0 := by
      rw [hΔ₀_eq, hΔ₁_eq]
      linear_combination hA - hmc
    have hne : jTheta (-1) 5 10 h10 * toLSQ (eulerProd ℤ) ≠ 0 :=
      mul_ne_zero (jTheta_ne_zero hm1 5 h10 (fun ⟨h, _⟩ ↦ by omega)) toLSQ_eulerProd_ne_zero
    exact (mul_eq_zero.mp hprod).resolve_left hne
  -- Row 2 (s = 1): C0 1 * (qPow 1 * Δ₀) + C1 1 * Δ₁ = 0
  have hrow_pos : C0 1 * (qPow 1 * Δ₀) + C1 1 * Δ₁ = 0 := by
    have hmc := master_collapsed h1
    rw [lsSum_J1b_eval_pos] at hmc
    have hB := pure_theta_id_B
    have hprod : (jTheta 1 5 10 h10 * toLSQ (eulerProd ℤ)) *
        (C0 1 * (qPow 1 * Δ₀) + C1 1 * Δ₁) = 0 := by
      rw [hΔ₀_eq, hΔ₁_eq]
      linear_combination hB - hmc
    have hne : jTheta 1 5 10 h10 * toLSQ (eulerProd ℤ) ≠ 0 :=
      mul_ne_zero (jTheta_ne_zero h1 5 h10 (fun ⟨_, hd⟩ ↦ by omega)) toLSQ_eulerProd_ne_zero
    exact (mul_eq_zero.mp hprod).resolve_left hne
  -- Cramer elimination with det ≠ 0
  have hdet0 : (C0 (-1) * C1 1 - C0 1 * C1 (-1)) * (qPow 1 * Δ₀) = 0 := by
    linear_combination C1 1 * hrow_neg - C1 (-1) * hrow_pos
  have hdet1 : (C0 (-1) * C1 1 - C0 1 * C1 (-1)) * Δ₁ = 0 := by
    linear_combination C0 (-1) * hrow_pos - C0 1 * hrow_neg
  have hΔ₀_zero : Δ₀ = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hdet0).resolve_left C_det_ne_zero)).resolve_left (qPow_ne_zero 1)
  have hΔ₁_zero : Δ₁ = 0 := (mul_eq_zero.mp hdet1).resolve_left C_det_ne_zero
  constructor
  · unfold MTC05
    have hsub : f0_5 ℤ -
        ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * rogersG ℤ -
          2 * (Phi5 ℤ).expand 2 (by decide)) = 0 :=
      toLSQ_injective (by rw [map_zero]; exact hΔ₀_zero)
    exact sub_eq_zero.mp hsub
  · unfold MTC06
    have hsub : X * f1_5 ℤ -
        (X * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * rogersH ℤ) -
          2 * (Psi5 ℤ).expand 2 (by decide)) = 0 :=
      toLSQ_injective (by rw [map_zero]; exact hΔ₁_zero)
    exact sub_eq_zero.mp hsub

/-! ### All Ten Ramanujan Mock Theta Conjectures over Every Commutative Ring `R` -/

/-- Catalog ID: LN_p019_mtc_01 -/
theorem LN_p019_mtc_01 (R : Type*) [CommRing R] : MTC01 R :=
  ((andrews_garvan_group0_equiv.2.2.2.2 mtc05_and_mtc06_int.1) R).1

/-- Catalog ID: LN_p019_mtc_02 -/
theorem LN_p019_mtc_02 (R : Type*) [CommRing R] : MTC02 R :=
  ((andrews_garvan_group1_equiv.2.2.2.2 mtc05_and_mtc06_int.2) R).1

/-- Catalog ID: LN_p019_mtc_03 -/
theorem LN_p019_mtc_03 (R : Type*) [CommRing R] : MTC03 R :=
  ((andrews_garvan_group0_equiv.2.2.2.2 mtc05_and_mtc06_int.1) R).2.1

/-- Catalog ID: LN_p019_mtc_04 -/
theorem LN_p019_mtc_04 (R : Type*) [CommRing R] : MTC04 R :=
  ((andrews_garvan_group1_equiv.2.2.2.2 mtc05_and_mtc06_int.2) R).2.1

/-- Catalog ID: LN_p019_mtc_05 -/
theorem LN_p019_mtc_05 (R : Type*) [CommRing R] : MTC05 R :=
  ((andrews_garvan_group0_equiv.2.2.2.2 mtc05_and_mtc06_int.1) R).2.2.1

/-- Catalog ID: LN_p019_mtc_06 -/
theorem LN_p019_mtc_06 (R : Type*) [CommRing R] : MTC06 R :=
  ((andrews_garvan_group1_equiv.2.2.2.2 mtc05_and_mtc06_int.2) R).2.2.1

/-- Catalog ID: LN_p020_mtc_07 -/
theorem LN_p020_mtc_07 (R : Type*) [CommRing R] : MTC07 R :=
  ((andrews_garvan_group0_equiv.2.2.2.2 mtc05_and_mtc06_int.1) R).2.2.2.1

/-- Catalog ID: LN_p020_mtc_08 -/
theorem LN_p020_mtc_08 (R : Type*) [CommRing R] : MTC08 R :=
  ((andrews_garvan_group1_equiv.2.2.2.2 mtc05_and_mtc06_int.2) R).2.2.2.1

/-- Catalog ID: LN_p020_mtc_09 -/
theorem LN_p020_mtc_09 (R : Type*) [CommRing R] : MTC09 R :=
  ((andrews_garvan_group0_equiv.2.2.2.2 mtc05_and_mtc06_int.1) R).2.2.2.2

/-- Catalog ID: LN_p020_mtc_10 -/
theorem LN_p020_mtc_10 (R : Type*) [CommRing R] : MTC10 R :=
  ((andrews_garvan_group1_equiv.2.2.2.2 mtc05_and_mtc06_int.2) R).2.2.2.2

end LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof
