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

private lemma toLSQ_eulerProdPow_ne_zero {k : ℕ} (hk : k ≠ 0) : toLSQ (eulerProdPow ℤ k) ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : LSQ ↦ x.coeff 0) h
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeff_toLSQ_ofNat, HahnSeries.coeff_zero,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProdPow ℤ hk] at h0
  norm_num at h0

private lemma toLSQ_eulerProd_ne_zero : toLSQ (eulerProd ℤ) ≠ 0 := by
  simpa [eulerProdPow_one] using toLSQ_eulerProdPow_ne_zero (k := 1) (by decide)

private lemma zC_sq {s : ℤ} (hs : s ^ 2 = 1) : zC s * zC s = 1 := by
  rw [← zC_mul, ← sq, hs, zC_one]

private lemma zC_ne_zero {s : ℤ} (hs : s ^ 2 = 1) : zC s ≠ 0 := fun hz ↦ by
  have := congrArg (zC s * ·) hz; rw [zC_sq hs, mul_zero] at this; exact one_ne_zero this

private lemma qPow_mul_eq {a b c : ℤ} (h : a + b = c) : qPow a * qPow b = qPow c := by
  rw [qPow_mul_qPow, h]

private lemma expand_eulerProdPow_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (eulerProdPow ℤ m).expand n hn = eulerProdPow ℤ (m * n) := by
  unfold eulerProdPow
  rw [expand_qPochhammerInf hn (by simp [hm]), map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm n m]

/-- `j(q^k; q^{2k}) · (q^{2k}; q^{2k})_∞ = (q^k; q^k)_∞²` for all `k > 0`. -/
private lemma jTheta_one_half_mul_eulerProdPow {k : ℕ} (hk : 0 < k) :
    jTheta 1 (k : ℤ) (2 * (k : ℤ)) (by omega) * toLSQ (eulerProdPow ℤ (2 * k)) =
      (toLSQ (eulerProdPow ℤ k)) ^ 2 := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hj : jTheta 1 (k : ℤ) (2 * (k : ℤ)) (by omega) =
      toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ k)) (-((X : ℤ⟦X⟧) ^ k))) := by
    have h := jTheta_one_eq_toLSQ_fTheta (a := k) (Q := 2 * k) hk (by omega)
    rw [show 2 * k - k = k by omega] at h; simpa using h
  rw [hj, ← map_mul, ← map_pow]; congr 1
  have hsplit : eulerProdPow ℤ k =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ k) ((X : ℤ⟦X⟧) ^ (2 * k)) * eulerProdPow ℤ (2 * k) := by
    have h1 := congrArg (PowerSeries.expand k hk0) (eulerProd_split_even_odd ℤ)
    rwa [map_mul, ← eulerProdPow_eq_expand ℤ hk0,
      expand_qPochhammerInf hk0 (by simp : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0),
      expand_eulerProdPow_eq (by decide) hk0, PowerSeries.expand_X, map_pow, PowerSeries.expand_X,
      ← pow_mul, mul_comm k 2] at h1
  unfold fTheta
  rw [neg_neg, show (-((X : ℤ⟦X⟧) ^ k)) * (-((X : ℤ⟦X⟧) ^ k)) = (X : ℤ⟦X⟧) ^ (2 * k) by
    rw [neg_mul_neg, ← pow_add, two_mul],
    show qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * k)) ((X : ℤ⟦X⟧) ^ (2 * k)) = eulerProdPow ℤ (2 * k) from rfl, hsplit]
  ring

/-- `φ(-q⁵) = j(q⁵; q¹⁰)` in `LSQ`. -/
private lemma toLSQ_negSubst_ramanujanPhi_expand5 :
    toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) = jTheta 1 5 10 (by omega) := by
  have h1 : negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2 = (eulerProd ℤ) ^ 2 := by
    rw [negSubst_ramanujanPhi_eq_prod, mul_assoc, ← eulerProd_split_even_odd ℤ, sq]
  have hmul : (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * eulerProdPow ℤ 10 = (eulerProdPow ℤ 5) ^ 2 := by
    simpa only [map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide : (5 : ℕ) ≠ 0),
      expand_eulerProdPow_eq (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0)] using
      congrArg (PowerSeries.expand 5 (by decide)) h1
  refine mul_right_cancel₀ (toLSQ_eulerProdPow_ne_zero (k := 10) (by decide)) ?_
  rw [← map_mul, hmul, map_pow]; exact (jTheta_one_half_mul_eulerProdPow (k := 5) (by decide)).symm

private lemma jTheta_one_five_eq :
    jTheta 1 1 5 (by omega) = toLSQ (rogersGDenom ℤ * eulerProdPow ℤ 5) := by
  have h := jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
  rw [show (5 - 1 : ℕ) = 4 from rfl] at h; rw [show jTheta 1 1 5 _ = _ from h]
  refine congrArg toLSQ ?_; unfold fTheta rogersGDenom eulerProdPow
  rw [pow_one, neg_neg, neg_neg, show (-X : ℤ⟦X⟧) * -(X ^ 4) = X ^ 5 by ring]

private lemma jTheta_two_five_eq :
    jTheta 1 2 5 (by omega) = toLSQ (rogersHDenom ℤ * eulerProdPow ℤ 5) := by
  have h := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
  rw [show (5 - 2 : ℕ) = 3 from rfl] at h; rw [show jTheta 1 2 5 _ = _ from h]
  refine congrArg toLSQ ?_; unfold fTheta rogersHDenom eulerProdPow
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
  exact congrArg toLSQ (by linear_combination eulerProdPow ℤ 5 * rogersGDenom_mul_rogersHDenom_mul_eulerProdPow_five ℤ)

private lemma jTheta_two_ten_mul_four_ten :
    jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) =
      toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 10) := by
  have h2 := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
  have h4 := jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
  rw [show (10 - 2 : ℕ) = 8 from rfl] at h2; rw [show (10 - 4 : ℕ) = 6 from rfl] at h4
  rw [show jTheta 1 2 10 _ = _ from h2, show jTheta 1 4 10 _ = _ from h4, ← map_mul, ← map_mul]
  congr 1
  have hexp := congrArg (PowerSeries.expand 2 (by decide)) (rogersGDenom_mul_rogersHDenom_mul_eulerProdPow_five ℤ)
  have hq2 : ∀ k : ℕ, (qPochhammerInf ((X : ℤ⟦X⟧) ^ k) (X ^ 5)).expand 2 (by decide) =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * k)) (X ^ 10) := fun k ↦ by
    rw [expand_qPochhammerInf (by decide : (2 : ℕ) ≠ 0) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0)]
    simp only [map_pow, PowerSeries.expand_X, ← pow_mul]
  have hG2 : (rogersGDenom ℤ).expand 2 (by decide) =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 8) (X ^ 10) := by
    unfold rogersGDenom
    rw [map_mul, show (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 5)).expand 2 (by decide) =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 10) by simpa using hq2 1, hq2 4]
  have hH2 : (rogersHDenom ℤ).expand 2 (by decide) =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 6) (X ^ 10) := by
    unfold rogersHDenom; rw [map_mul, hq2 2, hq2 3]
  simp only [map_mul, ← eulerProdPow_eq_expand ℤ (by decide : (2 : ℕ) ≠ 0),
    expand_eulerProdPow_eq (by decide : (5 : ℕ) ≠ 0) (by decide : (2 : ℕ) ≠ 0), hG2, hH2] at hexp
  unfold fTheta
  rw [neg_neg, neg_neg, neg_neg, neg_neg,
    show (-((X : ℤ⟦X⟧) ^ 2)) * -(X ^ 8) = X ^ 10 by ring, show (-((X : ℤ⟦X⟧) ^ 4)) * -(X ^ 6) = X ^ 10 by ring,
    show qPochhammerInf ((X : ℤ⟦X⟧) ^ 10) ((X : ℤ⟦X⟧) ^ 10) = eulerProdPow ℤ 10 from rfl]
  linear_combination eulerProdPow ℤ 10 * hexp

private lemma jTheta_one_ten_mul_three_ten :
    jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) *
        toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) =
      toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 3 := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hs1 := jTheta_split2 h1 1 (Q := 5) (by omega)
  have hs2 := jTheta_split2 h1 2 (Q := 5) (by omega)
  norm_num only at hs1 hs2
  rw [show Int.toNat 10 = 10 from rfl, show Int.toNat 5 = 5 from rfl,
    show jTheta 1 6 10 _ = jTheta 1 4 10 _ by simpa using jTheta_sub h1 4 (Q := 10) (by omega)] at hs1
  rw [show Int.toNat 10 = 10 from rfl, show Int.toNat 5 = 5 from rfl,
    show jTheta 1 7 10 _ = jTheta 1 3 10 _ by simpa using jTheta_sub h1 3 (Q := 10) (by omega)] at hs2
  have hprod : (toLSQ (eulerProdPow ℤ 10)) ^ 4 * (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega)) =
      (toLSQ (eulerProdPow ℤ 5)) ^ 2 * (jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega)) *
        (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega)) := by
    linear_combination (toLSQ (eulerProdPow ℤ 10)) ^ 2 * jTheta 1 2 5 (by omega) * hs1 +
      toLSQ (eulerProdPow ℤ 5) * jTheta 1 1 10 (by omega) * jTheta 1 4 10 (by omega) * hs2
  rw [jTheta_one_five_mul_two_five, jTheta_two_ten_mul_four_ten] at hprod
  exact mul_left_cancel₀ (mul_ne_zero (toLSQ_eulerProdPow_ne_zero (k := 5) (by decide))
    (toLSQ_eulerProdPow_ne_zero (k := 10) (by decide))) (by linear_combination -hprod)

private lemma jTheta_neg_five_ten :
    jTheta (-1) 5 10 (by omega) * (toLSQ (eulerProdPow ℤ 5)) ^ 2 *
        (toLSQ (eulerProdPow ℤ 20)) ^ 2 = (toLSQ (eulerProdPow ℤ 10)) ^ 5 := by
  have hnm := jTheta_neg_mul (by norm_num : (1 : ℤ) ^ 2 = 1) 5 (Q := 10) (by omega)
  norm_num only at hnm; rw [show Int.toNat 20 = 20 from rfl, show Int.toNat 10 = 10 from rfl] at hnm
  have h5 := jTheta_one_half_mul_eulerProdPow (k := 5) (by decide)
  have h10 := jTheta_one_half_mul_eulerProdPow (k := 10) (by decide)
  norm_num only at h5 h10
  refine mul_left_cancel₀ (toLSQ_eulerProdPow_ne_zero (k := 10) (by decide)) ?_
  linear_combination -jTheta (-1) 5 10 (by omega) * (toLSQ (eulerProdPow ℤ 20)) ^ 2 * toLSQ (eulerProdPow ℤ 10) * h5 +
    toLSQ (eulerProdPow ℤ 20) * (toLSQ (eulerProdPow ℤ 10)) ^ 2 * hnm + (toLSQ (eulerProdPow ℤ 10)) ^ 4 * h10

/-- Reflection identity `M(-x, Q, q^Q z⁻¹) = x · M(x, Q, z)` from `appellM_shift_z` + `appellM_inv`. -/
private lemma appellM_refl {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    appellM hsx (-ax) Q hsz (Q - az) hQ =
      zC sx * qPow ax * appellM hsx ax Q hsz az hQ := by
  have h1 := appellM_shift_z hsx (-ax) hsz (-az) hQ
  rw [show -az + Q = Q - az by ring, neg_neg, appellM_inv hsx ax hsz az hQ] at h1
  rw [h1, zC_mul]
  linear_combination zC sx * qPow az * qPow (ax - az) * appellM hsx ax Q hsz az hQ * zC_sq hsz +
    zC sx * appellM hsx ax Q hsz az hQ * qPow_mul_eq (show az + (ax - az) = ax by ring)

private lemma jTheta_neg_shift {s a Q : ℤ} (hs : s ^ 2 = 1) (hQ : 0 < Q) :
    jTheta s (-a) Q hQ = -zC s * qPow (-a) * jTheta s (Q - a) Q hQ := by
  have h := jTheta_shift hs (-a) hQ
  rw [show -a + Q = Q - a by ring, neg_neg] at h
  have hq : qPow (-a) * qPow a = 1 := by rw [qPow_mul_qPow, neg_add_cancel, qPow_zero]
  rw [h]; linear_combination -jTheta s (-a) Q hQ * zC_sq hs - jTheta s (-a) Q hQ * zC s * zC s * hq

/-! ### Section 2: Level-30 Appell–Lerch Elimination (`j = 0, 1, 2, 3, 4`) -/

private lemma pSum_pair_j0 {s : ℤ} (hs : s ^ 2 = 1) :
    jTheta s 5 30 (by omega) ^ 2 * jTheta s 15 30 (by omega) *
      (appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 20 30 hs 5 (by omega) +
       appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 10 30 hs 5 (by omega) -
       jTheta s 5 30 (by omega)) =
    -(toLSQ (eulerProdPow ℤ 30)) ^ 3 * (toLSQ (eulerProdPow ℤ 10)) ^ 2 := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h30 : (0 : ℤ) < 30 := by omega
  have hj25 : jTheta s 25 30 h30 = jTheta s 5 30 h30 := by simpa using jTheta_sub hs 5 h30
  have hm10 : appellM h1 10 30 hs 5 h30 = jTheta s 5 30 h30 - appellM h1 20 30 hs 25 h30 := by
    have href := appellM_refl h1 10 hs 5 h30
    have hsh := appellM_shift_x_neg h1 20 hs 25 h30 (fun ⟨_, hd⟩ ↦ by omega)
    norm_num only [zC_one, one_mul, hj25] at href hsh
    rw [hsh] at href; exact mul_left_cancel₀ (qPow_ne_zero 10) href.symm
  have hcz := appellM_change_z h1 20 hs hs 5 25 h30
    (fun ⟨_, hd⟩ ↦ by omega) (fun ⟨_, hd⟩ ↦ by omega) (fun ⟨_, hd⟩ ↦ by omega)
  norm_num only at hcz
  rw [show Int.toNat 30 = 30 from rfl, one_mul, show s * s = 1 by rw [← sq]; exact hs, hj25] at hcz
  have h20 : jTheta 1 20 30 h30 = toLSQ (eulerProdPow ℤ 10) := by
    rw [show (20 : ℤ) = 30 - 10 by norm_num, jTheta_sub h1 10 h30]; exact jTheta_euler (k := 10) (by decide)
  have hj45 : jTheta s 45 30 h30 = -zC s * qPow (-15) * jTheta s 15 30 h30 := by simpa using jTheta_shift hs 15 h30
  have hj_m20 : jTheta 1 (-20) 30 h30 = -qPow (-20) * toLSQ (eulerProdPow ℤ 10) := by
    simpa [zC_one, h20] using jTheta_neg h1 20 h30
  have hj50 : jTheta 1 50 30 h30 = -qPow (-20) * toLSQ (eulerProdPow ℤ 10) := by
    simpa [zC_one, h20] using jTheta_shift h1 20 h30
  rw [hj45, hj_m20, hj50] at hcz
  refine mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (zC_ne_zero hs)) (qPow_ne_zero (-15))) ?_
  rw [hm10]
  linear_combination hcz + zC s * (toLSQ (eulerProdPow ℤ 30)) ^ 3 * (toLSQ (eulerProdPow ℤ 10)) ^ 2 *
    (by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num : qPow 25 * qPow (-20) * qPow (-20) = qPow (-15))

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
  have hphi11 := toLSQ_Phi5_expand2_eq_appellM hs 11 (fun ⟨_, hd⟩ ↦ by omega) (fun ⟨_, hd⟩ ↦ by omega)
  have hphi1 := toLSQ_Phi5_expand2_eq_appellM hs 1 (fun ⟨_, hd⟩ ↦ by omega) (fun ⟨_, hd⟩ ↦ by omega)
  norm_num only at hphi11 hphi1
  rw [show jTheta s 25 30 h30 = jTheta s 5 30 h30 by simpa using jTheta_sub hs 5 h30] at hphi11
  rw [show jTheta s (-3) 10 h10 = -zC s * qPow (-3) * jTheta s 7 10 h10 by
    have h := jTheta_neg_shift (a := 3) hs h10; norm_num only at h; exact h] at hphi1
  have hm4 : appellM h1 (-4) 30 hs 29 h30 = qPow 4 * appellM h1 4 30 hs 1 h30 := by
    simpa [zC_one] using appellM_refl h1 4 hs 1 h30
  have hm14 : appellM h1 (-14) 30 hs 29 h30 = qPow 14 * appellM h1 14 30 hs 1 h30 := by
    simpa [zC_one] using appellM_refl h1 14 hs 1 h30
  have hne : jTheta 1 2 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (jTheta_ne_zero h1 2 h10 (fun ⟨_, hd⟩ ↦ by omega))
      (jTheta_ne_zero hs 5 h30 (fun ⟨_, hd⟩ ↦ by omega))) (jTheta_ne_zero hs 15 h30 (fun ⟨_, hd⟩ ↦ by omega))
  refine (mul_eq_zero.mp ?_).resolve_left hne
  rw [hm4, hm14, show jTheta s 29 30 h30 = jTheta s 1 30 h30 by simpa using jTheta_sub hs 1 h30]
  linear_combination zC s * qPow (-1) * hphi11 + qPow 2 * hphi1 -
    jTheta 1 2 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 * zC s * appellM h1 4 30 hs 11 h30 * qPow_mul_eq (by omega : (-1 : ℤ) + -2 = -3) +
    jTheta 1 2 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 * appellM h1 4 30 hs 1 h30 *
      (by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num : qPow (-4) * qPow 4 = qPow 2 * qPow (-2)) +
    jTheta 1 2 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 * appellM h1 14 30 hs 1 h30 * qPow_mul_eq (by omega : (-12 : ℤ) + 14 = 2) +
    zC s * toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 30)) ^ 3 * jTheta s 7 10 h10 *
      (qPow_mul_eq (by omega : (-1 : ℤ) + 2 = 1) - (by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num : qPow 2 * qPow 2 * qPow (-3) = qPow 1))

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
  have hpsi17 := toLSQ_Psi5_expand2_eq_appellM hs 17 (fun ⟨_, hd⟩ ↦ by omega) (fun ⟨_, hd⟩ ↦ by omega)
  have hpsi7 := toLSQ_Psi5_expand2_eq_appellM hs 7 (fun ⟨_, hd⟩ ↦ by omega) (fun ⟨_, hd⟩ ↦ by omega)
  norm_num only at hpsi17 hpsi7
  rw [show jTheta s 25 30 h30 = jTheta s 5 30 h30 by simpa using jTheta_sub hs 5 h30] at hpsi17
  rw [show jTheta s (-1) 10 h10 = -zC s * qPow (-1) * jTheta s 9 10 h10 by
    have h := jTheta_neg_shift (a := 1) hs h10; norm_num only at h; exact h] at hpsi7
  have hm2 : appellM h1 2 30 hs 23 h30 = qPow (-2) * appellM h1 (-2) 30 hs 7 h30 := by
    simpa [zC_one] using appellM_refl h1 (-2) hs 7 h30
  have hm8 : appellM h1 (-8) 30 hs 23 h30 = qPow 8 * appellM h1 8 30 hs 7 h30 := by
    simpa [zC_one] using appellM_refl h1 8 hs 7 h30
  have hne : jTheta 1 4 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (jTheta_ne_zero h1 4 h10 (fun ⟨_, hd⟩ ↦ by omega))
      (jTheta_ne_zero hs 5 h30 (fun ⟨_, hd⟩ ↦ by omega))) (jTheta_ne_zero hs 15 h30 (fun ⟨_, hd⟩ ↦ by omega))
  refine (mul_eq_zero.mp ?_).resolve_left hne
  rw [hm2, hm8, show jTheta s 23 30 h30 = jTheta s 7 30 h30 by simpa using jTheta_sub hs 7 h30]
  linear_combination qPow (-2) * hpsi17 + zC s * qPow (-1) * hpsi7 -
    jTheta 1 4 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 * appellM h1 (-2) 30 hs 17 h30 * qPow_mul_eq (by omega : (-2 : ℤ) + -4 = -6) +
    zC s * jTheta 1 4 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 * appellM h1 (-2) 30 hs 7 h30 *
      (by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num : qPow (-3) * qPow (-2) = qPow (-1) * qPow (-4)) +
    zC s * jTheta 1 4 10 h10 * jTheta s 5 30 h30 * jTheta s 15 30 h30 * appellM h1 8 30 hs 7 h30 * qPow_mul_eq (by omega : (-9 : ℤ) + 8 = -1) +
    toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 30)) ^ 3 * jTheta s 9 10 h10 *
      (qPow_mul_eq (by omega : (-2 : ℤ) + 4 = 2) - qPow 2 * zC_sq hs -
        zC s * zC s * (by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num : qPow (-1) * qPow 4 * qPow (-1) = qPow 2))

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
  have hs2 : zSignPow s 2 = 1 := by rw [show (2 : ℤ) = 1 + 1 by norm_num, zSignPow_add hs, zSignPow_one, zC_sq hs]
  have hs3 : zSignPow s 3 = zC s := by rw [show (3 : ℤ) = 2 + 1 by norm_num, zSignPow_add hs, hs2, zSignPow_one, one_mul]
  have hs4 : zSignPow s 4 = 1 := by rw [show (4 : ℤ) = 2 + 2 by norm_num, zSignPow_add hs, hs2, mul_one]
  have hp2 := pSum_dissect5 (a := 2) hs; have hp4 := pSum_dissect5 (a := 4) hs
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hp2 hp4
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hp2 hp4
  rw [zSignPow_zero, zSignPow_one, hs2, hs3, hs4, qPow_zero] at hp2 hp4
  have hpsum : pSum 2 s hs + pSum 4 s hs - jTheta s 5 30 h30 =
      (appellM h1 20 30 hs 5 h30 + appellM h1 10 30 hs 5 h30 - jTheta s 5 30 h30) -
      (zC s * qPow (-1) * jTheta s 11 30 h30 + qPow 2 * jTheta s 29 30 h30) * toLSQ ((Phi5 ℤ).expand 2 (by decide)) -
      (qPow (-2) * jTheta s 17 30 h30 + zC s * qPow (-1) * jTheta s 23 30 h30) * toLSQ ((Psi5 ℤ).expand 2 (by decide)) := by
    linear_combination hp2 + hp4 + pSum_pair_j1_j4 hs + pSum_pair_j2_j3 hs
  have hme := master_eval_eq hs; rw [map_mul, map_mul] at hme
  have hcore : lsSum (fun k : ℤ ↦ J1b k * zSignPow s k * qPow k) (isSummableLS_J1b_eval s) -
      qPow 1 * toLSQ (eulerProd ℤ) * (toLSQ (f0_5 ℤ) + 2 * toLSQ ((Phi5 ℤ).expand 2 (by decide))) * C0 s -
      toLSQ (eulerProd ℤ) * (qPow 1 * toLSQ (f1_5 ℤ) + 2 * toLSQ ((Psi5 ℤ).expand 2 (by decide))) * C1 s =
    -2 * qPow 3 * toLSQ (eulerProd ℤ) * (appellM h1 20 30 hs 5 h30 + appellM h1 10 30 hs 5 h30 - jTheta s 5 30 h30) := by
    unfold C0 C1
    linear_combination hme - 2 * qPow 3 * toLSQ (eulerProd ℤ) * hpsum +
      2 * toLSQ (eulerProd ℤ) * toLSQ ((Phi5 ℤ).expand 2 (by decide)) *
        (zC s * jTheta s 11 30 h30 * (by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num : qPow 3 * qPow (-1) = qPow 1 * qPow 1) +
         jTheta s 29 30 h30 * (by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num : qPow 3 * qPow 2 = qPow 1 * qPow 4)) +
      2 * toLSQ (eulerProd ℤ) * toLSQ ((Psi5 ℤ).expand 2 (by decide)) *
        (jTheta s 17 30 h30 * qPow_mul_eq (by omega : (3 : ℤ) + -2 = 1) +
         zC s * jTheta s 23 30 h30 * qPow_mul_eq (by omega : (3 : ℤ) + -1 = 2)) -
      toLSQ (eulerProd ℤ) * toLSQ (f1_5 ℤ) *
        (jTheta s 17 30 h30 * qPow_mul_eq (by omega : (1 : ℤ) + 1 = 2) +
         zC s * jTheta s 23 30 h30 * qPow_mul_eq (by omega : (1 : ℤ) + 2 = 3))
  have hsp3 := jTheta_split3 hs 5 h10
  norm_num only at hsp3
  rw [show Int.toNat 30 = 30 from rfl, show Int.toNat 10 = 10 from rfl,
    show jTheta s 25 30 h30 = jTheta s 5 30 h30 by simpa using jTheta_sub hs 5 h30] at hsp3
  refine mul_left_cancel₀ (pow_ne_zero 3 (toLSQ_eulerProdPow_ne_zero (k := 30) (by decide))) ?_
  rw [hcore]
  linear_combination (-2 * qPow 3 * toLSQ (eulerProd ℤ) *
    (appellM h1 20 30 hs 5 h30 + appellM h1 10 30 hs 5 h30 - jTheta s 5 30 h30)) * hsp3 -
    2 * qPow 3 * toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 10) * pSum_pair_j0 hs

/-! ### Section 3: The Two Pure Theta Identities (Identity A at `s = -1`, Identity B at `s = 1`) -/

private lemma quintuple_C0 {s : ℤ} (hs : s ^ 2 = 1) :
    jTheta s 3 10 (by omega) * C0 s =
      zC s * qPow 1 * toLSQ (eulerProdPow ℤ 10) * jTheta 1 4 10 (by omega) := by
  have h10 : (0 : ℤ) < 10 := by omega
  have h30 : (0 : ℤ) < 30 := by omega
  have hqp := quintuple_product_jTheta hs 3 h10
  norm_num only at hqp
  rw [show Int.toNat 10 = 10 from rfl, show jTheta s 19 30 h30 = jTheta s 11 30 h30 by simpa using jTheta_sub hs 11 h30,
    show jTheta 1 6 10 h10 = jTheta 1 4 10 h10 by simpa using jTheta_sub (by norm_num : (1 : ℤ) ^ 2 = 1) 4 h10] at hqp
  unfold C0
  linear_combination zC s * qPow 1 * hqp - jTheta s 3 10 h10 * qPow 1 * qPow 3 * jTheta s 29 30 h30 * zC_sq hs -
    jTheta s 3 10 h10 * jTheta s 29 30 h30 * qPow_mul_eq (by omega : (1 : ℤ) + 3 = 4)

private lemma quintuple_C1 {s : ℤ} (hs : s ^ 2 = 1) :
    jTheta s 1 10 (by omega) * C1 s =
      qPow 1 * toLSQ (eulerProdPow ℤ 10) * jTheta 1 2 10 (by omega) := by
  have h10 : (0 : ℤ) < 10 := by omega
  have h30 : (0 : ℤ) < 30 := by omega
  have hqp := quintuple_product_jTheta hs 1 h10
  norm_num only at hqp
  rw [show Int.toNat 10 = 10 from rfl, show jTheta s 13 30 h30 = jTheta s 17 30 h30 by simpa using (jTheta_sub hs 13 h30).symm] at hqp
  unfold C1
  linear_combination qPow 1 * hqp - zC s * jTheta s 1 10 h10 * jTheta s 23 30 h30 * qPow_mul_eq (by omega : (1 : ℤ) + 1 = 2)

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
  have hs1 := jTheta_split2 h1 1 h5; have hs2 := jTheta_split2 h1 2 h5
  norm_num only at hs1 hs2
  rw [show Int.toNat 10 = 10 from rfl, show Int.toNat 5 = 5 from rfl,
    show jTheta 1 6 10 h10 = jTheta 1 4 10 h10 by simpa using jTheta_sub h1 4 h10] at hs1
  rw [show Int.toNat 10 = 10 from rfl, show Int.toNat 5 = 5 from rfl,
    show jTheta 1 7 10 h10 = jTheta 1 3 10 h10 by simpa using jTheta_sub h1 3 h10] at hs2
  refine mul_left_cancel₀ (mul_ne_zero (toLSQ_eulerProdPow_ne_zero (k := 5) (by decide))
    (pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero (k := 10) (by decide)))) ?_
  calc _ = (toLSQ (eulerProdPow ℤ 10)) ^ 2 * jTheta 1 2 5 h5 * (jTheta 1 1 5 h5 * toLSQ (rogersG ℤ)) *
            jTheta s 1 10 h10 * (jTheta s 3 10 h10 * C0 s) +
          (toLSQ (eulerProdPow ℤ 10)) ^ 2 * jTheta 1 1 5 h5 * (jTheta 1 2 5 h5 * toLSQ (rogersH ℤ)) *
            jTheta s 3 10 h10 * (jTheta s 1 10 h10 * C1 s) := by
          linear_combination -(toLSQ (eulerProdPow ℤ 10)) ^ 2 * jTheta s 1 10 h10 * jTheta s 3 10 h10 *
            (toLSQ (rogersG ℤ) * C0 s + toLSQ (rogersH ℤ) * C1 s) * jTheta_one_five_mul_two_five
    _ = qPow 1 * (toLSQ (eulerProdPow ℤ 5)) ^ 2 * toLSQ (eulerProdPow ℤ 10) *
          (jTheta 1 2 10 h10 * jTheta 1 4 10 h10) *
          (jTheta 1 1 10 h10 * jTheta s 3 10 h10 + zC s * jTheta 1 3 10 h10 * jTheta s 1 10 h10) := by
        rw [jTheta_one_five_mul_rogersG, jTheta_two_five_mul_rogersH, quintuple_C0 hs, quintuple_C1 hs, hs1, hs2]; ring
    _ = _ := by rw [jTheta_two_ten_mul_four_ten]; ring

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
  have hcomb := rogers_C_comb hm1; rw [zC_neg, zC_one] at hcomb
  have hss := jTheta_sign_sub h1 h1 1 3 h10; norm_num only at hss
  rw [zC_one, show jTheta 1 14 20 h20 = jTheta 1 6 20 h20 by simpa using jTheta_sub h1 6 h20] at hss
  have hnm1 := jTheta_neg_mul h1 1 h10; have hnm3 := jTheta_neg_mul h1 3 h10
  norm_num only at hnm1 hnm3
  rw [show Int.toNat 20 = 20 from rfl, show Int.toNat 10 = 10 from rfl] at hnm1 hnm3
  have hphi5 := jTheta_one_half_mul_eulerProdPow (k := 5) (by decide); norm_num only at hphi5
  have hne : (toLSQ (eulerProdPow ℤ 10)) ^ 5 * jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 5 (toLSQ_eulerProdPow_ne_zero (k := 10) (by decide)))
      (jTheta_ne_zero hm1 1 h10 (fun ⟨h, _⟩ ↦ by omega))) (jTheta_ne_zero hm1 3 h10 (fun ⟨h, _⟩ ↦ by omega))
  refine mul_left_cancel₀ hne ?_
  rw [toLSQ_negSubst_ramanujanPhi_expand5]
  calc _ = -(toLSQ (eulerProdPow ℤ 10)) ^ 4 * qPow 1 * jTheta (-1) 5 10 h10 *
            (jTheta 1 5 10 h10 * toLSQ (eulerProdPow ℤ 10)) *
            (toLSQ (eulerProd ℤ) * jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10 *
              (toLSQ (rogersG ℤ) * C0 (-1) + toLSQ (rogersH ℤ) * C1 (-1))) := by ring
    _ = 2 * (qPow 1 * qPow 1 * qPow 1) * jTheta (-1) 5 10 h10 * (toLSQ (eulerProdPow ℤ 5)) ^ 3 *
          toLSQ (eulerProdPow ℤ 2) * ((toLSQ (eulerProdPow ℤ 10)) ^ 2 * jTheta 1 2 20 h20) *
          ((toLSQ (eulerProdPow ℤ 10)) ^ 2 * jTheta 1 6 20 h20) := by
        rw [hphi5, hcomb]
        linear_combination (toLSQ (eulerProdPow ℤ 10)) ^ 4 * qPow 1 * qPow 1 * jTheta (-1) 5 10 h10 *
          (toLSQ (eulerProdPow ℤ 5)) ^ 3 * toLSQ (eulerProdPow ℤ 2) * hss
    _ = 2 * qPow 3 * (jTheta (-1) 5 10 h10 * (toLSQ (eulerProdPow ℤ 5)) ^ 2 * (toLSQ (eulerProdPow ℤ 20)) ^ 2) *
          (jTheta 1 1 10 h10 * jTheta 1 3 10 h10 * toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5)) *
          jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10 := by
        rw [show qPow 1 * qPow 1 * qPow 1 = qPow 3 by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num, ← hnm1, ← hnm3]; ring
    _ = _ := by rw [jTheta_neg_five_ten, jTheta_one_ten_mul_three_ten]; ring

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
  have hcomb := rogers_C_comb h1; rw [zC_one, one_mul] at hcomb
  have hkr := kronecker_appell h1 (a := 1) (Q := 2) h2 (by omega); rw [show Int.toNat 2 = 2 from rfl] at hkr
  have hj12 := jTheta_one_half_mul_eulerProdPow (k := 1) (by decide)
  have hj510 := jTheta_one_half_mul_eulerProdPow (k := 5) (by decide)
  norm_num only [eulerProdPow_one] at hj12 hj510
  have hmod : (toLSQ (eulerProdPow ℤ 5)) ^ 2 * toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 2)) ^ 4 -
      toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 5)) ^ 5 =
      qPow 1 * (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 10)) ^ 5 := by
    have hbase := congrArg toLSQ psi_sq_sub_X_psi5_sq_int
    have hp1 := congrArg toLSQ (ramanujanPsi_mul_eulerProd ℤ)
    have hp5 := congrArg toLSQ (show eulerProdPow ℤ 5 * (ramanujanPsi ℤ).expand 5 (by decide) = (eulerProdPow ℤ 10) ^ 2 by
      simpa only [map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide : (5 : ℕ) ≠ 0),
        expand_eulerProdPow_eq (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0)] using
        congrArg (PowerSeries.expand 5 (by decide)) (ramanujanPsi_mul_eulerProd ℤ))
    simp only [map_mul, map_sub, map_pow, toLSQ_X] at hbase hp1 hp5
    linear_combination toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 5)) ^ 2 * hbase -
      (toLSQ (eulerProdPow ℤ 5)) ^ 2 * toLSQ (eulerProdPow ℤ 10) *
        ((toLSQ (eulerProdPow ℤ 2)) ^ 2 + toLSQ (eulerProd ℤ) * toLSQ (ramanujanPsi ℤ)) * hp1 +
      qPow 1 * (toLSQ (eulerProd ℤ)) ^ 2 * toLSQ (eulerProdPow ℤ 10) *
        ((toLSQ (eulerProdPow ℤ 10)) ^ 2 + toLSQ (eulerProdPow ℤ 5) * toLSQ ((ramanujanPsi ℤ).expand 5 (by decide))) * hp5
  have hne : jTheta 1 1 2 h2 * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 10)) ^ 2 *
      jTheta 1 1 10 h10 * jTheta 1 3 10 h10 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (jTheta_ne_zero h1 1 h2 (fun ⟨_, hd⟩ ↦ by omega))
      (toLSQ_eulerProdPow_ne_zero (k := 2) (by decide))) (pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero (k := 10) (by decide))))
      (jTheta_ne_zero h1 1 h10 (fun ⟨_, hd⟩ ↦ by omega))) (jTheta_ne_zero h1 3 h10 (fun ⟨_, hd⟩ ↦ by omega))
  refine mul_left_cancel₀ hne ?_
  rw [toLSQ_negSubst_ramanujanPhi_expand5]
  calc _ = 2 * qPow 2 * toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 10) *
            jTheta 1 1 10 h10 * jTheta 1 3 10 h10 * (jTheta 1 5 10 h10 * toLSQ (eulerProdPow ℤ 10)) *
            (jTheta 1 1 2 h2 * kroneckerSum h1 1 2 h2) -
          qPow 1 * (jTheta 1 1 2 h2 * toLSQ (eulerProdPow ℤ 2)) * (jTheta 1 5 10 h10 * toLSQ (eulerProdPow ℤ 10)) ^ 2 *
            (toLSQ (eulerProd ℤ) * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 * (toLSQ (rogersG ℤ) * C0 1 + toLSQ (rogersH ℤ) * C1 1)) := by ring
    _ = 2 * qPow 2 * toLSQ (eulerProd ℤ) * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
          ((toLSQ (eulerProdPow ℤ 5)) ^ 2 * toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 2)) ^ 4 -
           toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 5)) ^ 5) := by
        rw [hkr, hj12, hj510, hcomb]
        linear_combination -2 * (toLSQ (eulerProd ℤ)) ^ 2 * toLSQ (eulerProdPow ℤ 2) *
          (toLSQ (eulerProdPow ℤ 5)) ^ 5 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
          qPow_mul_eq (by omega : (1 : ℤ) + 1 = 2)
    _ = 2 * (qPow 2 * qPow 1) * toLSQ (eulerProd ℤ) * (toLSQ (eulerProd ℤ)) ^ 2 *
          (toLSQ (eulerProdPow ℤ 10)) ^ 5 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 := by rw [hmod]; ring
    _ = _ := by rw [qPow_mul_eq (by omega : (2 : ℤ) + 1 = 3), ← hj12]; ring

/-! ### Section 4: 2×2 Linear System, Determinant `[q²] det = -2 ≠ 0`, `MTC05 ℤ`, `MTC06 ℤ`, and All 10 Catalog Theorems -/

private lemma jExp_pos_of_ne_zero {a Q n : ℤ} (hQ : 0 < Q) (ha0 : 0 < a) (haQ : a < Q) (hn0 : n ≠ 0) :
    0 < jExp Q a n := by
  have hmul : 2 * jExp Q a n = Q * n * (n - 1) + 2 * a * n := by
    unfold jExp; linear_combination Q * two_mul_div_two_mul_pred n
  rcases lt_or_gt_of_ne hn0 with hn | hn
  · have : 0 ≤ Q * ((-n) * (-n - 1)) := mul_nonneg (by omega) (by nlinarith); nlinarith
  · have : 0 ≤ Q * (n * (n - 1)) := mul_nonneg (by omega) (by nlinarith); nlinarith

private lemma jTheta_coeff_neg_of_lt {s a Q : ℤ} (hQ : 0 < Q) (ha0 : 0 < a) (haQ : a < Q)
    {d : ℤ} (hd : d < 0) : (jTheta s a Q hQ).coeff d = 0 := by
  unfold jTheta; obtain ⟨M, hM⟩ := (isSummableLS_jTheta s a hQ).finCutoff d
  rw [coeff_lsSum_eq_Icc _ hM]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [coeff_zSignPow_mul, coeff_qPow]
  exact mul_eq_zero_of_right _ (ite_eq_right (by
    rcases eq_or_ne n 0 with rfl | hn0
    · unfold jExp; omega
    · have := jExp_pos_of_ne_zero hQ ha0 haQ hn0; omega))

private lemma jTheta_coeff_zero_of_lt {s a Q : ℤ} (hQ : 0 < Q) (ha0 : 0 < a) (haQ : a < Q) :
    (jTheta s a Q hQ).coeff 0 = 1 := by
  unfold jTheta; obtain ⟨M, hM⟩ := (isSummableLS_jTheta s a hQ).finCutoff 0
  rw [coeff_lsSum_eq_Icc _ hM, Finset.sum_eq_single (0 : ℤ)]
  · rw [zSignPow_zero, one_mul, show jExp Q a 0 = 0 by unfold jExp; simp, coeff_qPow, ite_eq_left rfl]
  · intro n _ hn0; rw [coeff_zSignPow_mul, coeff_qPow]
    exact mul_eq_zero_of_right _ (ite_eq_right (ne_of_gt (jExp_pos_of_ne_zero hQ ha0 haQ hn0)))
  · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot

private lemma C_det_ne_zero : C0 (-1) * C1 1 - C0 1 * C1 (-1) ≠ 0 := by
  have hC0_le : ∀ s d, d ≤ 0 → (C0 s).coeff d = 0 := fun s d hd ↦ by
    unfold C0; rw [HahnSeries.coeff_add, mul_assoc, coeff_zC_mul, coeff_qPow_mul, coeff_qPow_mul,
      jTheta_coeff_neg_of_lt (by omega) (by omega) (by omega) (by omega),
      jTheta_coeff_neg_of_lt (by omega) (by omega) (by omega) (by omega)]; ring
  have hC1_le : ∀ s d, d ≤ 0 → (C1 s).coeff d = 0 := fun s d hd ↦ by
    unfold C1; rw [HahnSeries.coeff_add, mul_assoc, coeff_zC_mul, coeff_qPow_mul, coeff_qPow_mul,
      jTheta_coeff_neg_of_lt (by omega) (by omega) (by omega) (by omega),
      jTheta_coeff_neg_of_lt (by omega) (by omega) (by omega) (by omega)]; ring
  have hC0_1 : ∀ s, (C0 s).coeff 1 = (s : ℚ) := fun s ↦ by
    unfold C0; rw [HahnSeries.coeff_add, mul_assoc, coeff_zC_mul, coeff_qPow_mul, coeff_qPow_mul,
      show (1 : ℤ) - 1 = 0 by norm_num, jTheta_coeff_zero_of_lt (by omega) (by omega) (by omega),
      jTheta_coeff_neg_of_lt (by omega) (by omega) (by omega) (by omega)]; ring
  have hC1_1 : ∀ s, (C1 s).coeff 1 = 1 := fun s ↦ by
    unfold C1; rw [HahnSeries.coeff_add, mul_assoc, coeff_zC_mul, coeff_qPow_mul, coeff_qPow_mul,
      show (1 : ℤ) - 1 = 0 by norm_num, jTheta_coeff_zero_of_lt (by omega) (by omega) (by omega),
      jTheta_coeff_neg_of_lt (by omega) (by omega) (by omega) (by omega)]; ring
  have hmul2 : ∀ s₁ s₂ : ℤ, (C0 s₁ * C1 s₂).coeff 2 = (s₁ : ℚ) := fun s₁ s₂ ↦ by
    rw [coeff_mul_eq_sum_Icc (C0 s₁) (C1 s₂) (Bc := 0) (Bg := 0)
      (fun d hd ↦ hC0_le s₁ d (by omega)) (fun d hd ↦ hC1_le s₂ d (by omega)) 2, Finset.sum_eq_single (1 : ℤ)]
    · rw [hC0_1 s₁, show (2 : ℤ) - 1 = 1 by norm_num, hC1_1 s₂, mul_one]
    · intro k hk hne; simp only [Finset.mem_Icc] at hk
      rcases le_or_gt k 0 with hk0 | hk1
      · rw [hC0_le s₁ k hk0, zero_mul]
      · rw [hC1_le s₂ (2 - k) (by omega), mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  intro h; have h2 := congrArg (fun x : LSQ ↦ x.coeff 2) h
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_zero, hmul2 (-1) 1, hmul2 1 (-1)] at h2; norm_num at h2

/-- **Simultaneous Proof of `MTC05 ℤ` and `MTC06 ℤ`** from the 2×2 system at `z = ±q`. -/
theorem mtc05_and_mtc06_int : MTC05 ℤ ∧ MTC06 ℤ := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h10 : (0 : ℤ) < 10 := by omega
  set Δ₀ : LSQ := toLSQ (f0_5 ℤ - ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * rogersG ℤ -
    2 * (Phi5 ℤ).expand 2 (by decide)))
  set Δ₁ : LSQ := toLSQ (X * f1_5 ℤ - (X * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * rogersH ℤ) -
    2 * (Psi5 ℤ).expand 2 (by decide)))
  have hΔ₀_eq : Δ₀ = toLSQ (f0_5 ℤ) + 2 * toLSQ ((Phi5 ℤ).expand 2 (by decide)) -
      toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) * toLSQ (rogersG ℤ) := by
    dsimp only [Δ₀]; simp only [map_sub, map_mul, map_ofNat]; ring
  have hΔ₁_eq : Δ₁ = qPow 1 * toLSQ (f1_5 ℤ) + 2 * toLSQ ((Psi5 ℤ).expand 2 (by decide)) -
      qPow 1 * toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) * toLSQ (rogersH ℤ) := by
    dsimp only [Δ₁]; simp only [map_sub, map_mul, map_ofNat, toLSQ_X]; ring
  have hrow_neg : C0 (-1) * (qPow 1 * Δ₀) + C1 (-1) * Δ₁ = 0 := by
    have hmc := master_collapsed hm1; rw [lsSum_J1b_eval_neg] at hmc
    refine (mul_eq_zero.mp ?_).resolve_left
      (mul_ne_zero (jTheta_ne_zero hm1 5 h10 (fun ⟨h, _⟩ ↦ by omega)) toLSQ_eulerProd_ne_zero)
    rw [hΔ₀_eq, hΔ₁_eq]; linear_combination pure_theta_id_A - hmc
  have hrow_pos : C0 1 * (qPow 1 * Δ₀) + C1 1 * Δ₁ = 0 := by
    have hmc := master_collapsed h1; rw [lsSum_J1b_eval_pos] at hmc
    refine (mul_eq_zero.mp ?_).resolve_left
      (mul_ne_zero (jTheta_ne_zero h1 5 h10 (fun ⟨_, hd⟩ ↦ by omega)) toLSQ_eulerProd_ne_zero)
    rw [hΔ₀_eq, hΔ₁_eq]; linear_combination pure_theta_id_B - hmc
  have hΔ₀_zero : Δ₀ = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination C1 1 * hrow_neg - C1 (-1) * hrow_pos :
      (C0 (-1) * C1 1 - C0 1 * C1 (-1)) * (qPow 1 * Δ₀) = 0)).resolve_left C_det_ne_zero)).resolve_left (qPow_ne_zero 1)
  have hΔ₁_zero : Δ₁ = 0 :=
    (mul_eq_zero.mp (by linear_combination C0 (-1) * hrow_pos - C0 1 * hrow_neg :
      (C0 (-1) * C1 1 - C0 1 * C1 (-1)) * Δ₁ = 0)).resolve_left C_det_ne_zero
  exact ⟨sub_eq_zero.mp (toLSQ_injective (by rw [map_zero]; exact hΔ₀_zero)),
    sub_eq_zero.mp (toLSQ_injective (by rw [map_zero]; exact hΔ₁_zero))⟩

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
