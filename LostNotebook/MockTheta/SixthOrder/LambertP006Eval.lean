/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder.LambertP006Master

/-!
# Evaluations of Master Function `H(z)` at `z = 1, -1, -q` for `LN_p006_mt6_01`
Proves summability and exact evaluations of `cH_p006` at the three pole-free points
`z = 1`, `z = -1`, and `z = -q`.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook LostNotebook.Core.HickersonG

namespace LostNotebook.MockTheta.SixthOrder

/-! ### Section 4: Summability and Evaluations at `z = 1` and `z = -1` -/

lemma isSummableLS_evalZ_zero {F : LP⟦X⟧} (s : ℤ) :
    IsSummableLS (fun k ↦ toZLSQ F k * zSignPow s k * qPow (0 * k)) := by
  refine ⟨⟨0, fun k d hd ↦ ?_⟩, fun d ↦ ?_⟩
  · rw [zero_mul, qPow_zero, mul_one, mul_comm, coeff_zSignPow_mul, coeff_toZLSQ_neg _ _ hd, mul_zero]
  · rcases le_or_gt 0 d with hd | hd
    · lift d to ℕ using hd
      let B : ℕ := (lpSupport (F.coeff d)).sup (fun k ↦ k.natAbs) + 1
      refine ⟨B, fun k hk ↦ ?_⟩
      rw [zero_mul, qPow_zero, mul_one, mul_comm, coeff_zSignPow_mul, coeff_toZLSQ_nat]
      have hnot : k ∉ lpSupport (F.coeff d) := by
        intro hmem
        have hle : k.natAbs ≤ (lpSupport (F.coeff d)).sup (fun j ↦ j.natAbs) :=
          Finset.le_sup (f := fun j : ℤ ↦ j.natAbs) hmem
        omega
      have h0 : (F.coeff d).coeff k = 0 := notMem_lpSupport_iff.mp hnot
      rw [h0]; simp
    · refine ⟨0, fun k _ ↦ ?_⟩
      rw [zero_mul, qPow_zero, mul_one, mul_comm, coeff_zSignPow_mul, coeff_toZLSQ_neg _ _ hd, mul_zero]

lemma isSummableLS_cH_p006_one :
    IsSummableLS (fun k ↦ cH_p006 k * zSignPow 1 k * qPow (0 * k)) :=
  isSummableLS_evalZ_zero 1

lemma isSummableLS_cH_p006_negOne :
    IsSummableLS (fun k ↦ cH_p006 k * zSignPow (-1) k * qPow (0 * k)) :=
  isSummableLS_evalZ_zero (-1)

lemma isSummableLS_evalZ_negQ {C : ℤ} {F : LP⟦X⟧} (hF : ShiftBound C F) :
    IsSummableLS (fun k ↦ toZLSQ F k * zSignPow (-1) k * qPow (1 * k)) := by
  refine ⟨⟨-C.natAbs - 1, fun k d hd ↦ ?_⟩, fun d ↦ ?_⟩
  · rw [one_mul, coeff_mul_qPow, mul_comm, coeff_zSignPow_mul]
    rcases le_or_gt 0 (d - k) with h0 | h0
    · lift (d - k) to ℕ using h0 with a ha
      rw [coeff_toZLSQ_nat]
      by_cases hne : (F.coeff a).coeff k = 0
      · simp [hne]
      · exfalso
        have hsb := hF a k hne
        have : (3 : ℤ) * d = 2 * (a : ℤ) + ((a : ℤ) + 3 * k) := by omega
        omega
    · rw [coeff_toZLSQ_neg _ _ h0, mul_zero]
  · refine ⟨d.natAbs + C.natAbs + 1, fun k hk ↦ ?_⟩
    rw [one_mul, coeff_mul_qPow, mul_comm, coeff_zSignPow_mul]
    rcases le_or_gt 0 (d - k) with h0 | h0
    · lift (d - k) to ℕ using h0 with a ha
      rw [coeff_toZLSQ_nat]
      by_cases hne : (F.coeff a).coeff k = 0
      · simp [hne]
      · exfalso
        have hsb := hF a k hne
        omega
    · rw [coeff_toZLSQ_neg _ _ h0, mul_zero]

lemma isSummableLS_cH_p006_negQ :
    IsSummableLS (fun k ↦ cH_p006 k * zSignPow (-1) k * qPow (1 * k)) :=
  isSummableLS_evalZ_negQ ShiftBound_H_p006

/-- Ring homomorphism `LP →+* ℤ` evaluating `z = 1` or `z = -1`. -/
noncomputable def evalLPUnit (u : ℤˣ) : LP →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) u

lemma evalLPUnit_C (u : ℤˣ) (c : ℤ) : evalLPUnit u (LaurentPolynomial.C c) = c := by
  unfold evalLPUnit
  rw [← Polynomial.toLaurent_C, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_C]
  rfl

lemma evalLPUnit_T (u : ℤˣ) (k : ℤ) : evalLPUnit u (LaurentPolynomial.T k) = (u ^ k).val :=
  LaurentPolynomial.eval₂_T (RingHom.id ℤ) u k

lemma evalLPUnit_eq_sum_support (u : ℤˣ) (p : LP) :
    evalLPUnit u p = ∑ k ∈ lpSupport p, p.coeff k * (u ^ k).val := by
  conv_lhs => rw [LP_eq_sum_support p]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, evalLPUnit_C, evalLPUnit_T]

lemma lsSum_evalZ_zero_eq_map (u : ℤˣ) (F : LP⟦X⟧) :
    lsSum (fun k ↦ toZLSQ F k * zSignPow (u : ℤ) k * qPow (0 * k))
      (isSummableLS_evalZ_zero (u : ℤ)) =
      toLSQ (PowerSeries.map (evalLPUnit u) F) := by
  ext d
  rcases le_or_gt 0 d with hd | hd
  · lift d to ℕ using hd
    rw [coeff_toLSQ_ofNat, PowerSeries.coeff_map, evalLPUnit_eq_sum_support]
    set B := (lpSupport (F.coeff d)).sup (fun k ↦ k.natAbs) + 1
    have hfin : ∀ k : ℤ, B < k.natAbs →
        (toZLSQ F k * zSignPow (u : ℤ) k * qPow (0 * k)).coeff (d : ℤ) = 0 := fun k hk ↦ by
      rw [zero_mul, qPow_zero, mul_one, mul_comm, coeff_zSignPow_mul, coeff_toZLSQ_nat]
      have hnot : k ∉ lpSupport (F.coeff d) := fun hm ↦ by
        have := Finset.le_sup (f := fun j : ℤ ↦ j.natAbs) hm; omega
      simp [notMem_lpSupport_iff.mp hnot]
    rw [coeff_lsSum_eq_Icc _ (M := B) hfin, Int.cast_sum]
    have hsub : lpSupport (F.coeff d) ⊆ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
      intro k hk
      have hle := Finset.le_sup (f := fun j : ℤ ↦ j.natAbs) hk
      simp only [Finset.mem_Icc]; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [zero_mul, qPow_zero, mul_one, mul_comm, coeff_zSignPow_mul, coeff_toZLSQ_nat,
        Int.cast_mul, mul_comm]
      congr 1
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · have hpow : (((-1 : ℤˣ) ^ k).val : ℚ) = if k % 2 = 0 then 1 else -1 := by
          have : ((-1 : ℤˣ) ^ k) = Int.negOnePow k := rfl
          rw [this]
          by_cases hk : k % 2 = 0
          · rw [ite_eq_left hk]
            have : Even k := Int.even_iff.mpr hk
            rw [Int.negOnePow_even _ this]; rfl
          · rw [ite_eq_right hk]
            have : Odd k := Int.odd_iff.mpr (by omega)
            rw [Int.negOnePow_odd _ this]; rfl
        rw [hpow]
        simp only [Units.val_neg, Units.val_one]
        by_cases hk : k % 2 = 0 <;> simp [hk]
    · intro k _ hk
      rw [zero_mul, qPow_zero, mul_one, mul_comm, coeff_zSignPow_mul, coeff_toZLSQ_nat,
        notMem_lpSupport_iff.mp hk, Int.cast_zero, mul_zero]
  · rw [coeff_toLSQ_neg _ hd]
    rw [coeff_lsSum_eq_Icc _ (M := 0) (fun k _ ↦ by
      rw [zero_mul, qPow_zero, mul_one, mul_comm, coeff_zSignPow_mul, coeff_toZLSQ_neg _ _ hd, mul_zero])]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [zero_mul, qPow_zero, mul_one, mul_comm, coeff_zSignPow_mul, coeff_toZLSQ_neg _ _ hd, mul_zero]

private lemma map_evalLPUnit_cInt (u : ℤˣ) (c : ℤ) :
    PowerSeries.map (evalLPUnit u) (cInt c) = PowerSeries.C c := by
  unfold cInt
  rw [PowerSeries.map_C, evalLPUnit_C]

private lemma map_evalLPUnit_zT (u : ℤˣ) (k : ℤ) :
    PowerSeries.map (evalLPUnit u) (zT k) = PowerSeries.C ((u ^ k).val) := by
  unfold zT
  rw [PowerSeries.map_C, evalLPUnit_T]

private lemma map_evalLPUnit_map_C (u : ℤˣ) (f : ℤ⟦X⟧) :
    PowerSeries.map (evalLPUnit u) (PowerSeries.map LaurentPolynomial.C f) = f := by
  ext d; rw [PowerSeries.coeff_map, PowerSeries.coeff_map, evalLPUnit_C]

private lemma qPochhammerInf_tail_mul {a q : ℤ⟦X⟧}
    (hq : q.constantCoeff = 0) (n : ℕ) :
    qPochhammer a q n * qPochhammerInf (a * q ^ n) q = qPochhammerInf a q := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ k ih =>
    have hsplit : qPochhammerInf (a * q ^ k) q =
        (1 - a * q ^ k) * qPochhammerInf (a * q ^ (k + 1)) q := by
      ext d
      have h1 : ∀ j ≤ d, (qPochhammerInf (a * q ^ k) q).coeff j =
          (qPochhammer (a * q ^ k) q (d + 2)).coeff j :=
        fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm
      have h2 : ∀ j ≤ d, (qPochhammerInf (a * q ^ (k + 1)) q).coeff j =
          (qPochhammer (a * q ^ (k + 1)) q (d + 1)).coeff j :=
        fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm
      rw [h1 d le_rfl, qPochhammer_succ', show a * q ^ k * q = a * q ^ (k + 1) by rw [mul_assoc, ← pow_succ],
        coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) h2]
    rw [qPochhammer_succ, mul_assoc, ← hsplit, ih]

private lemma qPochhammerInf_tail_eq_invOfUnit {a q : ℤ⟦X⟧} (ha : a.constantCoeff = 0)
    (hq : q.constantCoeff = 0) (n : ℕ) :
    qPochhammerInf (a * q ^ n) q =
      qPochhammerInf a q * PowerSeries.invOfUnit (qPochhammer a q n) 1 := by
  have hu : IsUnit (qPochhammer a q n) :=
    isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one ha n)
  apply hu.mul_left_cancel
  rw [qPochhammerInf_tail_mul hq n, mul_left_comm,
    mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one ha n), mul_one]

/-- **Evaluation at `z = 1`**:
`H(1) = (q²; q²)²_∞ * (φ₆(q) + 2 * S_p006(q))`. -/
theorem evalZ_cH_p006_one :
    lsSum (fun k ↦ cH_p006 k * zSignPow 1 k * qPow (0 * k)) isSummableLS_cH_p006_one =
      toLSQ (eulerProdPow ℤ 2 ^ 2 * (phi6 ℤ + 2 * S_p006 ℤ)) := by
  have hev := lsSum_evalZ_zero_eq_map (1 : ℤˣ) H_p006
  simp only [Units.val_one] at hev
  change lsSum (fun k ↦ toZLSQ H_p006 k * zSignPow 1 k * qPow (0 * k)) _ = _
  rw [hev]
  congr 1
  unfold H_p006 B_p006
  rw [map_mul, map_evalLPUnit_map_C, map_add, map_psSum, map_psSum]
  congr 1
  have hX : (X : ℤ⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have heod : qPochhammerInf (-X : ℤ⟦X⟧) X * qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) = 1 := by
    rw [mul_comm]; exact euler_odd_distinct ℤ
  have hpos_eval : ∀ n : ℕ, PowerSeries.map (evalLPUnit 1) (T_pos n) =
      if n = 0 then 1
      else 2 * ((X : ℤ⟦X⟧) ^ n * qPochhammer (-X : ℤ⟦X⟧) X (2 * n - 1) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n) 1) := by
    intro n
    unfold T_pos
    simp only [map_mul, map_pow, map_neg, PowerSeries.map_X, map_qPochhammer, map_qPochhammerInf,
      map_evalLPUnit_zT, one_zpow, Units.val_one, map_one, one_mul, neg_one_mul]
    have htail : qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * n + 1)) (X ^ 2) =
        qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n) 1 := by
      have h := qPochhammerInf_tail_eq_invOfUnit hX hX2 n
      rwa [show (X : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ 2) ^ n = (X : ℤ⟦X⟧) ^ (2 * n + 1) by
        rw [← pow_mul, ← pow_succ', add_comm]] at h
    cases n with
    | zero =>
      simp [qPochhammer_zero, heod]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), htail]
      have hpoch : qPochhammer (-1 : ℤ⟦X⟧) X (2 * (m + 1)) =
          2 * qPochhammer (-X : ℤ⟦X⟧) X (2 * m + 1) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, qPochhammer_succ',
          show (1 - (-1 : ℤ⟦X⟧)) = 2 by ring, show (-1 : ℤ⟦X⟧) * X = -X by ring]
      have hring : ∀ a b c d e : ℤ⟦X⟧,
          a * (2 * b) * c * (d * e) = 2 * (a * b * e) * (c * d) := fun _ _ _ _ _ ↦ by ring
      rw [hpoch, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hring, heod, mul_one]
  have hneg_eval : ∀ m : ℕ, PowerSeries.map (evalLPUnit 1) (T_neg m) =
      (-1 : ℤ⟦X⟧) ^ (m + 1) * (X : ℤ⟦X⟧) ^ ((m + 1) * (m + 1)) *
        qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (m + 1) *
        PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X (2 * (m + 1))) 1 := by
    intro m
    unfold T_neg
    simp only [map_mul, map_pow, map_neg, PowerSeries.map_X, map_qPochhammer, map_qPochhammerInf,
      map_evalLPUnit_zT, map_evalLPUnit_cInt, one_zpow, Units.val_one, map_one, one_mul, mul_one,
      neg_one_mul]
    have htail : qPochhammerInf (-((X : ℤ⟦X⟧) ^ (2 * m + 3))) X =
        qPochhammerInf (-X : ℤ⟦X⟧) X *
          PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X (2 * (m + 1))) 1 := by
      have h := qPochhammerInf_tail_eq_invOfUnit (a := (-X : ℤ⟦X⟧)) (by simp) hX (2 * (m + 1))
      rwa [show (-X : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (2 * (m + 1)) = -((X : ℤ⟦X⟧) ^ (2 * m + 3)) by
        rw [neg_mul, ← pow_succ', show 2 * (m + 1) + 1 = 2 * m + 3 by omega]] at h
    have hring : ∀ a b c d e f : ℤ⟦X⟧,
        a * b * c * (d * e) * f = a * b * c * e * (d * f) := fun _ _ _ _ _ _ ↦ by ring
    rw [htail, sq, hring, heod, mul_one]
  have hS_ord : ∀ m d, d < m →
      ((X : ℤ⟦X⟧) ^ (m + 1) * qPochhammer (-X : ℤ⟦X⟧) X (2 * m + 1) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (m + 1)) 1).coeff d = 0 := fun m d hd ↦ by
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hpos_sum : psSum (fun n ↦ PowerSeries.map (evalLPUnit 1) (T_pos n)) = 1 + 2 * S_p006 ℤ := by
    rw [psSum_eq_head_add_tail _ (fun n d hd ↦ by rw [PowerSeries.coeff_map, T_pos_ord n d hd, map_zero])]
    rw [hpos_eval 0, ite_eq_left rfl, S_p006, ← psSum_mul_left 2 hS_ord]
    congr 1
    refine psSum_congr fun m ↦ ?_
    rw [hpos_eval (m + 1), ite_eq_right (Nat.succ_ne_zero m), show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have hphi_ord : ∀ n d, d < n →
      ((-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ (n * n) * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)) 1).coeff d = 0 := fun n d hd ↦ by
    rw [show (-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ (n * n) * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)) 1 =
        (X : ℤ⟦X⟧) ^ (n * n) * ((-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)) 1) by ring,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (by nlinarith))]
  have hphi_split : phi6 ℤ = 1 + psSum (fun m ↦ PowerSeries.map (evalLPUnit 1) (T_neg m)) := by
    unfold phi6
    rw [psSum_eq_head_add_tail _ hphi_ord]
    simp only [pow_zero, mul_zero, qPochhammer_zero, invOfUnit_one_eq_one, mul_one]
    congr 1
    exact psSum_congr fun m ↦ (hneg_eval m).symm
  rw [hpos_sum, hphi_split]; ring

/-- **Evaluation at `z = -1`**:
`H(-1) = (q²; q²)²_∞ * (-q; q²)_∞ * (q; q)_∞ * ∑_{n≥0} (-q; q²)_n q^{n²} / (q; q)_{2n}`. -/
theorem evalZ_cH_p006_negOne :
    lsSum (fun k ↦ cH_p006 k * zSignPow (-1) k * qPow (0 * k)) isSummableLS_cH_p006_negOne =
      toLSQ (eulerProdPow ℤ 2 ^ 2 * ramanujanChi ℤ * eulerProd ℤ *
        psSum (fun n ↦ qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n * (X : ℤ⟦X⟧) ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * n)) 1)) := by
  have hev := lsSum_evalZ_zero_eq_map (-1 : ℤˣ) H_p006
  simp only [Units.val_neg, Units.val_one] at hev
  change lsSum (fun k ↦ toZLSQ H_p006 k * zSignPow (-1) k * qPow (0 * k)) _ = _
  rw [hev]
  congr 1
  unfold H_p006 B_p006
  rw [map_mul, map_evalLPUnit_map_C, map_add, map_psSum, map_psSum]
  have hX : (X : ℤ⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hpos_eval : ∀ n : ℕ, PowerSeries.map (evalLPUnit (-1)) (T_pos n) =
      if n = 0 then eulerProd ℤ * ramanujanChi ℤ else 0 := by
    intro n
    unfold T_pos
    simp only [map_mul, map_pow, map_neg, PowerSeries.map_X, map_qPochhammer, map_qPochhammerInf,
      map_evalLPUnit_zT, zpow_one, zpow_neg_one, inv_neg, inv_one, Units.val_neg, Units.val_one,
      map_neg, map_one, neg_neg, one_mul, neg_one_mul]
    cases n with
    | zero =>
      simp [qPochhammer_zero, eulerProd, ramanujanChi]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m),
        show 2 * (m + 1) = (2 * m + 1) + 1 by omega, qPochhammer_succ', sub_self, zero_mul,
        mul_zero, zero_mul, zero_mul]
  have hneg_eval : ∀ m : ℕ, PowerSeries.map (evalLPUnit (-1)) (T_neg m) =
      ramanujanChi ℤ * eulerProd ℤ *
        (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (m + 1) * (X : ℤ⟦X⟧) ^ ((m + 1) * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * (m + 1))) 1) := by
    intro m
    unfold T_neg
    simp only [map_mul, map_pow, map_neg, PowerSeries.map_X, map_qPochhammer, map_qPochhammerInf,
      map_evalLPUnit_zT, map_evalLPUnit_cInt, zpow_one, zpow_neg_one, inv_neg, inv_one,
      Units.val_neg, Units.val_one, map_neg, map_one, neg_neg, one_mul, neg_one_mul]
    have hsign : (-1 : ℤ⟦X⟧) ^ (m + 1) *
        PowerSeries.C (((-1 : ℤˣ) ^ (-(m + 1 : ℤ))).val) = (1 : ℤ⟦X⟧) := by
      rw [show (-1 : ℤ⟦X⟧) ^ (m + 1) = PowerSeries.C ((-1 : ℤ) ^ (m + 1)) by simp, ← map_mul]
      have hval : ((-1 : ℤ) ^ (m + 1)) * (((-1 : ℤˣ) ^ (-(m + 1 : ℤ))).val) = 1 := by
        rw [zpow_neg, ← inv_zpow, inv_neg, inv_one,
          show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
          Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← mul_pow]; norm_num
      rw [hval, map_one]
    have htail : qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * m + 3)) X =
        eulerProd ℤ * PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * (m + 1))) 1 := by
      have h := qPochhammerInf_tail_eq_invOfUnit hX hX (2 * (m + 1))
      rwa [show (X : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (2 * (m + 1)) = (X : ℤ⟦X⟧) ^ (2 * m + 3) by
        rw [← pow_succ', show 2 * (m + 1) + 1 = 2 * m + 3 by omega]] at h
    rw [htail, sq]
    calc (-1 : ℤ⟦X⟧) ^ (m + 1) * PowerSeries.C (((-1 : ℤˣ) ^ (-(m + 1 : ℤ))).val) *
          (X : ℤ⟦X⟧) ^ ((m + 1) * (m + 1)) * qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (m + 1) *
          (eulerProd ℤ * PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * (m + 1))) 1) *
          qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 2)
        = ((-1 : ℤ⟦X⟧) ^ (m + 1) * PowerSeries.C (((-1 : ℤˣ) ^ (-(m + 1 : ℤ))).val)) *
            (ramanujanChi ℤ * eulerProd ℤ *
              (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (m + 1) * (X : ℤ⟦X⟧) ^ ((m + 1) * (m + 1)) *
                PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * (m + 1))) 1)) := by
          unfold ramanujanChi; ring
      _ = _ := by rw [hsign, one_mul]
  have hpos_sum : psSum (fun n ↦ PowerSeries.map (evalLPUnit (-1)) (T_pos n)) =
      ramanujanChi ℤ * eulerProd ℤ := by
    rw [psSum_eq_head_add_tail _ (fun n d hd ↦ by rw [PowerSeries.coeff_map, T_pos_ord n d hd, map_zero]),
      hpos_eval 0, ite_eq_left rfl]
    have htail0 : psSum (fun n ↦ PowerSeries.map (evalLPUnit (-1)) (T_pos (n + 1))) = 0 := by
      have : (fun n ↦ PowerSeries.map (evalLPUnit (-1)) (T_pos (n + 1))) = fun _ ↦ 0 :=
        funext fun n ↦ by rw [hpos_eval (n + 1), ite_eq_right (Nat.succ_ne_zero n)]
      rw [this]; ext d; simp [coeff_psSum]
    rw [htail0, add_zero]; ring
  have hS_ord : ∀ n d, d < n →
      (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n * (X : ℤ⟦X⟧) ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * n)) 1).coeff d = 0 := fun n d hd ↦ by
    rw [show qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n * (X : ℤ⟦X⟧) ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * n)) 1 =
        (X : ℤ⟦X⟧) ^ (n * n) * (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * n)) 1) by ring,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (by nlinarith))]
  have hRHS_split :
      ramanujanChi ℤ * eulerProd ℤ *
        psSum (fun n ↦ qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n * (X : ℤ⟦X⟧) ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * n)) 1) =
      ramanujanChi ℤ * eulerProd ℤ +
        psSum (fun m ↦ PowerSeries.map (evalLPUnit (-1)) (T_neg m)) := by
    rw [psSum_eq_head_add_tail _ hS_ord, mul_add]
    simp only [qPochhammer_zero, mul_zero, pow_zero, invOfUnit_one_eq_one, mul_one]
    congr 1
    rw [← psSum_mul_left (ramanujanChi ℤ * eulerProd ℤ) (fun m d hd ↦ hS_ord (m + 1) d (by omega))]
    exact psSum_congr fun m ↦ (hneg_eval m).symm
  rw [hpos_sum, ← hRHS_split]; ring

/-! ### Section 5: Evaluation at `z = -q` via `evalZNegQ` -/

/-- Evaluation of any `ShiftBound C` series `F : LP⟦X⟧` at `z = -q` in `LSQ`. -/
noncomputable def evalZNegQ (F : LP⟦X⟧) {C : ℤ} (hF : ShiftBound C F) : LSQ :=
  lsSum (fun k ↦ toZLSQ F k * zSignPow (-1) k * qPow (1 * k)) (isSummableLS_evalZ_negQ hF)

lemma evalZNegQ_congr_bound {F : LP⟦X⟧} {C₁ C₂ : ℤ} (h1 : ShiftBound C₁ F) (h2 : ShiftBound C₂ F) :
    evalZNegQ F h1 = evalZNegQ F h2 :=
  lsSum_congr _ _ fun _ ↦ rfl

lemma evalZNegQ_add {C : ℤ} {F G : LP⟦X⟧} (hF : ShiftBound C F) (hG : ShiftBound C G) :
    evalZNegQ (F + G) (hF.add hG) = evalZNegQ F hF + evalZNegQ G hG := by
  unfold evalZNegQ
  rw [← lsSum_add]
  exact lsSum_congr _ _ fun k ↦ by rw [toZLSQ_add]; ring

lemma evalZNegQ_sub {C : ℤ} {F G : LP⟦X⟧} (hF : ShiftBound C F) (hG : ShiftBound C G) :
    evalZNegQ (F - G) (hF.sub hG) = evalZNegQ F hF - evalZNegQ G hG := by
  unfold evalZNegQ
  rw [← lsSum_sub]
  exact lsSum_congr _ _ fun k ↦ by rw [toZLSQ_sub]; ring

lemma evalZNegQ_one : evalZNegQ 1 ShiftBound.one = 1 := by
  unfold evalZNegQ
  ext d
  rw [coeff_lsSum_eq_Icc _ (M := 0) (fun k hk ↦ by
    have hk0 : k ≠ 0 := by omega
    rw [one_mul, coeff_mul_qPow, mul_comm, coeff_zSignPow_mul]
    rcases le_or_gt 0 (d - k) with h0 | h0
    · lift (d - k) to ℕ using h0 with a ha
      refine mul_eq_zero_of_right _ ?_
      rw [coeff_toZLSQ_nat, PowerSeries.coeff_one]
      split_ifs
      · rw [coeff_LP_one, ite_eq_right hk0]; simp
      · simp
    · rw [coeff_toZLSQ_neg _ _ h0, mul_zero])]
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, mul_zero, qPow_zero,
    mul_one, zSignPow_zero, HahnSeries.coeff_one]
  rcases le_or_gt 0 d with h0 | h0
  · lift d to ℕ using h0
    rw [coeff_toZLSQ_nat, PowerSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd; simp
    · simp [hd]
  · rw [coeff_toZLSQ_neg _ _ h0, ite_eq_right (ne_of_lt h0)]

lemma evalZNegQ_map_C (f : ℤ⟦X⟧) :
    evalZNegQ (PowerSeries.map LaurentPolynomial.C f) (ShiftBound.map_C f) = toLSQ f := by
  unfold evalZNegQ
  ext d
  rw [coeff_lsSum_eq_Icc _ (M := 0) (fun k hk ↦ by
    have hk0 : k ≠ 0 := by omega
    rw [one_mul, coeff_mul_qPow, mul_comm, coeff_zSignPow_mul]
    rcases le_or_gt 0 (d - k) with h0 | h0
    · lift (d - k) to ℕ using h0 with a ha
      rw [coeff_toZLSQ_nat, PowerSeries.coeff_map, coeff_LP_C, ite_eq_right hk0]; simp
    · rw [coeff_toZLSQ_neg _ _ h0, mul_zero])]
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, mul_zero, qPow_zero,
    mul_one, zSignPow_zero]
  rcases le_or_gt 0 d with h0 | h0
  · lift d to ℕ using h0
    rw [coeff_toZLSQ_nat, PowerSeries.coeff_map, coeff_LP_C, ite_eq_left rfl, coeff_toLSQ_ofNat]
  · rw [coeff_toZLSQ_neg _ _ h0, coeff_toLSQ_neg _ h0]

private lemma toLSQ_C_int (c : ℤ) : toLSQ (PowerSeries.C c) = zC c := by
  rw [show PowerSeries.C c = (c : ℤ⟦X⟧) by simp, toLSQ_intCast]

private lemma qPow_nat (n : ℕ) : qPow (n : ℤ) = (toLSQ (X : ℤ⟦X⟧)) ^ n := by
  rw [← map_pow, toLSQ_X_pow]

lemma evalZNegQ_cInt (c : ℤ) : evalZNegQ (cInt c) (ShiftBound.of_cInt c) = zC c := by
  have h1 : PowerSeries.map LaurentPolynomial.C (PowerSeries.C c) = cInt c := by
    unfold cInt; rw [PowerSeries.map_C]
  calc evalZNegQ (cInt c) (ShiftBound.of_cInt c)
      = evalZNegQ (PowerSeries.map LaurentPolynomial.C (PowerSeries.C c))
          (ShiftBound.map_C (PowerSeries.C c)) := by
        refine lsSum_congr _ _ fun k ↦ ?_; rw [h1]
    _ = toLSQ (PowerSeries.C c) := evalZNegQ_map_C _
    _ = zC c := toLSQ_C_int c

lemma evalZNegQ_zT_mul_X_pow (e : ℤ) (m : ℕ) {C : ℤ} (hC : 3 * (-e) ≤ (m : ℤ) + C) :
    evalZNegQ (zT e * (X : LP⟦X⟧) ^ m) (ShiftBound.zT_mul_X_pow e m hC) =
      zSignPow (-1) e * qPow ((m : ℤ) + e) := by
  unfold evalZNegQ
  ext d
  rw [coeff_lsSum_eq_Icc _ (M := e.natAbs) (fun k hk ↦ by
    have hke : k ≠ e := by omega
    rw [one_mul, coeff_mul_qPow, mul_comm, coeff_zSignPow_mul]
    rcases le_or_gt 0 (d - k) with h0 | h0
    · lift (d - k) to ℕ using h0 with a ha
      refine mul_eq_zero_of_right _ ?_
      rw [coeff_toZLSQ_nat, zT, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs
      · rw [mul_one, coeff_LP_T, ite_eq_right (Ne.symm hke)]; simp
      · rw [mul_zero, coeff_LP_zero]; simp
    · rw [coeff_toZLSQ_neg _ _ h0, mul_zero])]
  rw [Finset.sum_eq_single e]
  · rw [one_mul, coeff_mul_qPow, mul_comm, coeff_zSignPow_mul, coeff_zSignPow_mul,
      coeff_qPow]
    congr 1
    by_cases hde : (m : ℤ) + e = d
    · rw [ite_eq_left hde, show d - e = (m : ℤ) by omega, coeff_toZLSQ_nat, zT,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one,
        coeff_LP_T, ite_eq_left rfl, Int.cast_one]
    · rw [ite_eq_right hde]
      rcases le_or_gt 0 (d - e) with h0 | h0
      · lift (d - e) to ℕ using h0 with a ha
        rw [coeff_toZLSQ_nat, zT, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_right (by omega), mul_zero, coeff_LP_zero, Int.cast_zero]
      · exact coeff_toZLSQ_neg _ _ h0
  · intro k _ hke
    rw [one_mul, coeff_mul_qPow, mul_comm, coeff_zSignPow_mul]
    rcases le_or_gt 0 (d - k) with h0 | h0
    · lift (d - k) to ℕ using h0 with a ha
      refine mul_eq_zero_of_right _ ?_
      rw [coeff_toZLSQ_nat, zT, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs
      · rw [mul_one, coeff_LP_T, ite_eq_right (Ne.symm hke)]; simp
      · rw [mul_zero, coeff_LP_zero]; simp
    · rw [coeff_toZLSQ_neg _ _ h0, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr (by omega)) hnot

private lemma evalZNegQ_coeff_eq_sum {C : ℤ} {F : LP⟦X⟧} (hF : ShiftBound C F) (d : ℤ) (N : ℕ)
    (hN : 3 * d + C ≤ 2 * (N : ℤ)) :
    (evalZNegQ F hF).coeff d =
      ∑ a ∈ Finset.range (N + 1),
        ((F.coeff a).coeff (d - (a : ℤ)) : ℚ) * (if (d - (a : ℤ)) % 2 = 0 then (1 : ℚ) else -1) := by
  unfold evalZNegQ
  set B := d.natAbs + C.natAbs + N + 1
  have hfin : ∀ k : ℤ, B < k.natAbs →
      (toZLSQ F k * zSignPow (-1) k * qPow (1 * k)).coeff d = 0 := fun k hk ↦ by
    rw [one_mul, coeff_mul_qPow, mul_comm, coeff_zSignPow_mul]
    rcases le_or_gt 0 (d - k) with h0 | h0
    · lift (d - k) to ℕ using h0 with a ha
      rw [coeff_toZLSQ_nat]
      by_cases hne : (F.coeff a).coeff k = 0
      · simp [hne]
      · exfalso; have := hF a k hne; omega
    · rw [coeff_toZLSQ_neg _ _ h0, mul_zero]
  rw [coeff_lsSum_eq_Icc _ (M := B) hfin]
  have hsub : (Finset.range (N + 1)).image (fun a : ℕ ↦ d - (a : ℤ)) ⊆
      Finset.Icc (-(B : ℤ)) (B : ℤ) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [one_mul, coeff_mul_qPow, show d - (d - (a : ℤ)) = (a : ℤ) by ring,
      mul_comm, coeff_zSignPow_mul, coeff_toZLSQ_nat, mul_comm]
    simp only [Int.cast_neg, Int.cast_one]
  · intro k _ hnot
    rw [one_mul, coeff_mul_qPow, mul_comm, coeff_zSignPow_mul]
    rcases le_or_gt 0 (d - k) with h0 | h0
    · lift (d - k) to ℕ using h0 with a ha
      rw [coeff_toZLSQ_nat]
      by_cases hne : (F.coeff a).coeff k = 0
      · simp [hne]
      · exfalso
        have hsb := hF a k hne
        have haN : a ≤ N := by omega
        exact hnot (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), by omega⟩)
    · rw [coeff_toZLSQ_neg _ _ h0, mul_zero]

lemma evalZNegQ_coeff_eq_of_forall_coeff_eq {C : ℤ} {F G : LP⟦X⟧}
    (hF : ShiftBound C F) (hG : ShiftBound C G) (d : ℤ) (N : ℕ)
    (hN : 3 * d + C ≤ 2 * (N : ℤ)) (heq : ∀ a ≤ N, F.coeff a = G.coeff a) :
    (evalZNegQ F hF).coeff d = (evalZNegQ G hG).coeff d := by
  rw [evalZNegQ_coeff_eq_sum hF d N hN, evalZNegQ_coeff_eq_sum hG d N hN]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [heq a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]

lemma evalZNegQ_mul {C₁ C₂ : ℤ} {F G : LP⟦X⟧} (hF : ShiftBound C₁ F) (hG : ShiftBound C₂ G) :
    evalZNegQ (F * G) (hF.mul hG) = evalZNegQ F hF * evalZNegQ G hG := by
  ext d
  set N : ℕ := (3 * d.natAbs + C₁.natAbs + C₂.natAbs + 2)
  have hN12 : 3 * d + (C₁ + C₂) ≤ 2 * (N : ℤ) := by omega
  rw [evalZNegQ_coeff_eq_sum (hF.mul hG) d N hN12]
  have hF_min : ∀ d₁ : ℤ, d₁ < -C₁.natAbs - 1 → (evalZNegQ F hF).coeff d₁ = 0 := fun d₁ hd₁ ↦ by
    unfold evalZNegQ
    rw [coeff_lsSum_eq_Icc _ (M := 0) (fun k _ ↦ by
      rw [one_mul, coeff_mul_qPow, mul_comm, coeff_zSignPow_mul]
      rcases le_or_gt 0 (d₁ - k) with h0 | h0
      · lift (d₁ - k) to ℕ using h0 with a ha
        rw [coeff_toZLSQ_nat]
        by_cases hne : (F.coeff a).coeff k = 0
        · simp [hne]
        · exfalso; have := hF a k hne; omega
      · rw [coeff_toZLSQ_neg _ _ h0, mul_zero])]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, mul_zero, qPow_zero,
      mul_one, zSignPow_zero]
    rcases le_or_gt 0 d₁ with h0 | h0
    · lift d₁ to ℕ using h0 with a; exfalso; omega
    · exact coeff_toZLSQ_neg _ _ h0
  have hG_min : ∀ d₂ : ℤ, d₂ < -C₂.natAbs - 1 → (evalZNegQ G hG).coeff d₂ = 0 := fun d₂ hd₂ ↦ by
    unfold evalZNegQ
    rw [coeff_lsSum_eq_Icc _ (M := 0) (fun k _ ↦ by
      rw [one_mul, coeff_mul_qPow, mul_comm, coeff_zSignPow_mul]
      rcases le_or_gt 0 (d₂ - k) with h0 | h0
      · lift (d₂ - k) to ℕ using h0 with a ha
        rw [coeff_toZLSQ_nat]
        by_cases hne : (G.coeff a).coeff k = 0
        · simp [hne]
        · exfalso; have := hG a k hne; omega
      · rw [coeff_toZLSQ_neg _ _ h0, mul_zero])]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, mul_zero, qPow_zero,
      mul_one, zSignPow_zero]
    rcases le_or_gt 0 d₂ with h0 | h0
    · lift d₂ to ℕ using h0 with a; exfalso; omega
    · exact coeff_toZLSQ_neg _ _ h0
  set L : ℤ := -C₁.natAbs - 1
  set U : ℤ := d + C₂.natAbs + 1
  rw [coeff_mul_eq_sum_Icc (evalZNegQ F hF) (evalZNegQ G hG) hF_min hG_min d,
    show d - (-C₂.natAbs - 1 : ℤ) = U by omega]
  set M : ℕ := 3 * (d.natAbs + C₁.natAbs + C₂.natAbs + 2) + C₁.natAbs + C₂.natAbs + 2
  have hR_rew : ∀ d₁ ∈ Finset.Icc L U,
      (evalZNegQ F hF).coeff d₁ * (evalZNegQ G hG).coeff (d - d₁) =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        ((F.coeff a).coeff (d₁ - (a : ℤ)) : ℚ) *
        ((G.coeff b).coeff ((d - d₁) - (b : ℤ)) : ℚ) *
        (if (d - ((a + b : ℕ) : ℤ)) % 2 = 0 then (1 : ℚ) else -1) := by
    intro d₁ hd₁
    rw [Finset.mem_Icc] at hd₁
    rw [evalZNegQ_coeff_eq_sum hF d₁ M (by omega),
      evalZNegQ_coeff_eq_sum hG (d - d₁) M (by omega), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hsgn : (if (d₁ - (a : ℤ)) % 2 = 0 then (1 : ℚ) else -1) *
        (if (d - d₁ - (b : ℤ)) % 2 = 0 then (1 : ℚ) else -1) =
        if (d - ((a + b : ℕ) : ℤ)) % 2 = 0 then (1 : ℚ) else -1 := by
      have h1 : (d₁ - (a : ℤ)) % 2 = 0 ∨ (d₁ - (a : ℤ)) % 2 = 1 := by omega
      have h2 : (d - d₁ - (b : ℤ)) % 2 = 0 ∨ (d - d₁ - (b : ℤ)) % 2 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (by push_cast; omega)]; ring
      · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by push_cast; omega)]; ring
      · rw [ite_eq_right (by omega), ite_eq_left h2, ite_eq_right (by push_cast; omega)]; ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by push_cast; omega)]; ring
    calc ((F.coeff a).coeff (d₁ - (a : ℤ)) : ℚ) * (if (d₁ - (a : ℤ)) % 2 = 0 then (1 : ℚ) else -1) *
          (((G.coeff b).coeff (d - d₁ - (b : ℤ)) : ℚ) * (if (d - d₁ - (b : ℤ)) % 2 = 0 then (1 : ℚ) else -1))
        = ((F.coeff a).coeff (d₁ - (a : ℤ)) : ℚ) * ((G.coeff b).coeff (d - d₁ - (b : ℤ)) : ℚ) *
          ((if (d₁ - (a : ℤ)) % 2 = 0 then (1 : ℚ) else -1) *
           (if (d - d₁ - (b : ℤ)) % 2 = 0 then (1 : ℚ) else -1)) := by ring
      _ = _ := by rw [hsgn]
  rw [Finset.sum_congr rfl hR_rew]
  -- Swap sums on RHS and match with LHS!
  rw [Finset.sum_comm]
  have hR_swap :
      (∑ a ∈ Finset.range (M + 1), ∑ d₁ ∈ Finset.Icc L U, ∑ b ∈ Finset.range (M + 1),
          ((F.coeff a).coeff (d₁ - (a : ℤ)) : ℚ) *
          ((G.coeff b).coeff (d - d₁ - (b : ℤ)) : ℚ) *
          (if (d - ((a + b : ℕ) : ℤ)) % 2 = 0 then (1 : ℚ) else -1)) =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        (((F.coeff a * G.coeff b).coeff (d - ((a + b : ℕ) : ℤ)) : ℤ) : ℚ) *
          (if (d - ((a + b : ℕ) : ℤ)) % 2 = 0 then (1 : ℚ) else -1) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    -- Compute (F.coeff a * G.coeff b).coeff (d - (a + b)) using support of F.coeff a
    rw [coeff_LP_mul_eq_sum Subset.rfl, Int.cast_sum]
    simp only [Int.cast_mul]
    rw [← Finset.sum_filter_ne_zero (s := Finset.Icc L U),
      ← Finset.sum_filter_ne_zero (s := lpSupport (F.coeff a))]
    refine Finset.sum_nbij' (fun d₁ ↦ d₁ - (a : ℤ)) (fun i ↦ i + (a : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro d₁ hd₁
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_lpSupport_iff] at hd₁ ⊢
      refine ⟨?_, ?_⟩
      · intro h0; apply left_ne_zero_of_mul hd₁.2; exact_mod_cast h0
      · rw [show d - ((a + b : ℕ) : ℤ) - (d₁ - (a : ℤ)) = d - d₁ - (b : ℤ) by push_cast; ring]
        exact hd₁.2
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_lpSupport_iff] at hi ⊢
      have h1 : (F.coeff a).coeff i ≠ 0 := hi.1
      have h2 : (G.coeff b).coeff (d - ((a + b : ℕ) : ℤ) - i) ≠ 0 := by
        intro h0; apply right_ne_zero_of_mul hi.2; exact_mod_cast h0
      have hsb1 := hF a i h1
      have hsb2 := hG b (d - ((a + b : ℕ) : ℤ) - i) h2
      have hd1L : L ≤ i + (a : ℤ) := by omega
      have hd1U : i + (a : ℤ) ≤ U := by push_cast at hsb2; omega
      refine ⟨⟨hd1L, hd1U⟩, ?_⟩
      rw [show i + (a : ℤ) - (a : ℤ) = i by ring,
        show d - (i + (a : ℤ)) - (b : ℤ) = d - ((a + b : ℕ) : ℤ) - i by push_cast; ring]
      exact hi.2
    · intro d₁ _; omega
    · intro i _; omega
    · intro d₁ _
      rw [show d - ((a + b : ℕ) : ℤ) - (d₁ - (a : ℤ)) = d - d₁ - (b : ℤ) by push_cast; ring]
  rw [hR_swap]
  -- Expand LHS `(F * G).coeff c = ∑_{a+b=c} F.coeff a * G.coeff b` and match with RHS!
  have hL_exp :
      (∑ c ∈ Finset.range (N + 1),
          (((F * G).coeff c).coeff (d - (c : ℤ)) : ℚ) * (if (d - (c : ℤ)) % 2 = 0 then (1 : ℚ) else -1)) =
      ∑ ab ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun ab ↦ ab.1 + ab.2 ≤ N),
        (((F.coeff ab.1 * G.coeff ab.2).coeff (d - ((ab.1 + ab.2 : ℕ) : ℤ)) : ℤ) : ℚ) *
          (if (d - ((ab.1 + ab.2 : ℕ) : ℤ)) % 2 = 0 then (1 : ℚ) else -1) := by
    have h1 : ∀ c ∈ Finset.range (N + 1),
        (((F * G).coeff c).coeff (d - (c : ℤ)) : ℚ) * (if (d - (c : ℤ)) % 2 = 0 then (1 : ℚ) else -1) =
        ∑ ab ∈ HasAntidiagonal.antidiagonal c,
          (((F.coeff ab.1 * G.coeff ab.2).coeff (d - ((ab.1 + ab.2 : ℕ) : ℤ)) : ℤ) : ℚ) *
            (if (d - ((ab.1 + ab.2 : ℕ) : ℤ)) % 2 = 0 then (1 : ℚ) else -1) := by
      intro c _
      rw [PowerSeries.coeff_mul]
      have hsum : (∑ ab ∈ HasAntidiagonal.antidiagonal c, F.coeff ab.1 * G.coeff ab.2).coeff (d - (c : ℤ)) =
          ∑ ab ∈ HasAntidiagonal.antidiagonal c, (F.coeff ab.1 * G.coeff ab.2).coeff (d - (c : ℤ)) :=
        coeff_LP_sum _ _ _
      rw [hsum, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hab
      rw [hab]
    have hsig :
        (∑ c ∈ Finset.range (N + 1), ∑ ab ∈ HasAntidiagonal.antidiagonal c,
          (((F.coeff ab.1 * G.coeff ab.2).coeff (d - ((ab.1 + ab.2 : ℕ) : ℤ)) : ℤ) : ℚ) *
            (if (d - ((ab.1 + ab.2 : ℕ) : ℤ)) % 2 = 0 then (1 : ℚ) else -1)) =
        ∑ x ∈ (Finset.range (N + 1)).sigma (fun c ↦ HasAntidiagonal.antidiagonal c),
          (((F.coeff x.2.1 * G.coeff x.2.2).coeff (d - ((x.2.1 + x.2.2 : ℕ) : ℤ)) : ℤ) : ℚ) *
            (if (d - ((x.2.1 + x.2.2 : ℕ) : ℤ)) % 2 = 0 then (1 : ℚ) else -1) :=
      (Finset.sum_sigma (Finset.range (N + 1)) (fun c ↦ HasAntidiagonal.antidiagonal c)
        (fun x : Σ _ : ℕ, ℕ × ℕ ↦
          (((F.coeff x.2.1 * G.coeff x.2.2).coeff (d - ((x.2.1 + x.2.2 : ℕ) : ℤ)) : ℤ) : ℚ) *
            (if (d - ((x.2.1 + x.2.2 : ℕ) : ℤ)) % 2 = 0 then (1 : ℚ) else -1))).symm
    rw [Finset.sum_congr rfl h1, hsig]
    refine Finset.sum_nbij' (fun x ↦ x.2) (fun ab ↦ ⟨ab.1 + ab.2, ab⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range, HasAntidiagonal.mem_antidiagonal,
        Finset.mem_filter, Finset.mem_product] at hx ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_sigma,
        HasAntidiagonal.mem_antidiagonal] at hab ⊢
      exact ⟨by omega, trivial⟩
    · intro x hx
      simp only [Finset.mem_sigma, HasAntidiagonal.mem_antidiagonal] at hx
      cases x with | mk c ab =>
        dsimp only at hx ⊢
        rw [hx.2]
    · intro ab _; rfl
    · intro _ _; rfl
  rw [hL_exp, ← Finset.sum_product']
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot ↦ ?_
  simp only [Finset.mem_product, Finset.mem_range] at hab
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hnot
  have hgt : N < ab.1 + ab.2 := by omega
  have h0 : (F.coeff ab.1 * G.coeff ab.2).coeff (d - ((ab.1 + ab.2 : ℕ) : ℤ)) = 0 := by
    rw [coeff_LP_mul_eq_sum Subset.rfl]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : (F.coeff ab.1).coeff i = 0
    · rw [h1, zero_mul]
    · by_cases h2 : (G.coeff ab.2).coeff (d - ((ab.1 + ab.2 : ℕ) : ℤ) - i) = 0
      · rw [h2, mul_zero]
      · exfalso
        have hsb1 := hF ab.1 i h1
        have hsb2 := hG ab.2 (d - ((ab.1 + ab.2 : ℕ) : ℤ) - i) h2
        push_cast at hsb2
        omega
  rw [h0]; simp

lemma evalZNegQ_qPochhammer_zT_pos (c : ℤ) (a b n : ℕ) :
    evalZNegQ (qPochhammer (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b) n)
      (ShiftBound.qPochhammer_zero
        (by simpa [mul_assoc] using (ShiftBound.of_cInt c).mul (ShiftBound.zT_mul_X_pow 1 a (C := 0) (by omega)))
        (ShiftBound.X_pow b) n) =
      toLSQ (qPochhammer (PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a + 1)) (X ^ b) n) := by
  induction n with
  | zero =>
    simp only [qPochhammer_zero, map_one]
    exact evalZNegQ_congr_bound _ ShiftBound.one |>.trans evalZNegQ_one
  | succ k ih =>
    have ha : ShiftBound 0 (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) := by
      simpa [mul_assoc] using (ShiftBound.of_cInt c).mul (ShiftBound.zT_mul_X_pow 1 a (C := 0) (by omega))
    have hq : ShiftBound 0 ((X : LP⟦X⟧) ^ b) := ShiftBound.X_pow b
    have hfac_sb : ShiftBound 0 (1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + b * k)) :=
      ShiftBound.one.sub (by
        simpa [mul_assoc] using (ShiftBound.of_cInt c).mul
          (ShiftBound.zT_mul_X_pow 1 (a + b * k) (C := 0) (by omega)))
    have hfac_eq : 1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ a * ((X : LP⟦X⟧) ^ b) ^ k =
        1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + b * k) := by
      rw [← pow_mul, mul_assoc, ← pow_add]
    have hstep : qPochhammer (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b) (k + 1) =
        qPochhammer (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b) k *
          (1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + b * k)) := by
      rw [qPochhammer_succ, hfac_eq]
    have hmul := evalZNegQ_mul (ShiftBound.qPochhammer_zero ha hq k) hfac_sb
    have hev_fac : evalZNegQ (1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + b * k)) hfac_sb =
        toLSQ (1 - PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a + 1) * ((X : ℤ⟦X⟧) ^ b) ^ k) := by
      have hterm_sb : ShiftBound 0 (cInt c * (zT 1 * (X : LP⟦X⟧) ^ (a + b * k))) := by
        simpa using (ShiftBound.of_cInt c).mul (ShiftBound.zT_mul_X_pow 1 (a + b * k) (C := 0) (by omega))
      have hterm_ev : evalZNegQ (cInt c * (zT 1 * (X : LP⟦X⟧) ^ (a + b * k))) hterm_sb =
          toLSQ (PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a + 1) * ((X : ℤ⟦X⟧) ^ b) ^ k) := by
        rw [evalZNegQ_congr_bound hterm_sb ((ShiftBound.of_cInt c).mul
              (ShiftBound.zT_mul_X_pow 1 (a + b * k) (C := 0) (by omega))),
          evalZNegQ_mul (ShiftBound.of_cInt c) (ShiftBound.zT_mul_X_pow 1 (a + b * k) (C := 0) (by omega)),
          evalZNegQ_cInt, evalZNegQ_zT_mul_X_pow 1 (a + b * k) (C := 0) (by omega)]
        simp only [zSignPow_one, map_mul, map_pow, toLSQ_C_int, zC_neg, zC_one]
        rw [← pow_mul, ← qPow_nat, ← qPow_nat]
        have hexp : ((a + b * k : ℕ) : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) + ((b * k : ℕ) : ℤ) := by
          push_cast; ring
        rw [hexp, ← qPow_mul_qPow]
        ring
      have h1 : evalZNegQ (1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + b * k)) hfac_sb =
          evalZNegQ (1 - cInt c * (zT 1 * (X : LP⟦X⟧) ^ (a + b * k))) (ShiftBound.one.sub hterm_sb) := by
        refine lsSum_congr _ _ fun j ↦ ?_; rw [mul_assoc (cInt c)]
      rw [h1, evalZNegQ_sub ShiftBound.one hterm_sb, evalZNegQ_one, hterm_ev, map_sub, map_one]
    calc evalZNegQ (qPochhammer (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b) (k + 1)) _
        = evalZNegQ (qPochhammer (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b) k *
            (1 - cInt c * zT 1 * (X : LP⟦X⟧) ^ (a + b * k)))
            ((ShiftBound.qPochhammer_zero ha hq k).mul hfac_sb) :=
          lsSum_congr _ _ fun j ↦ by rw [hstep]
      _ = evalZNegQ _ _ * evalZNegQ _ hfac_sb := hmul
      _ = toLSQ (qPochhammer (PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a + 1)) (X ^ b) k) *
            toLSQ (1 - PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a + 1) * ((X : ℤ⟦X⟧) ^ b) ^ k) := by
          rw [ih, hev_fac]
      _ = toLSQ (qPochhammer (PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a + 1)) (X ^ b) (k + 1)) := by
          rw [← map_mul, qPochhammer_succ]

lemma evalZNegQ_qPochhammer_zT_neg (c : ℤ) (a b n : ℕ) (ha3 : 3 ≤ a) :
    evalZNegQ (qPochhammer (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b) n)
      (ShiftBound.qPochhammer_zero
        (by simpa [mul_assoc] using (ShiftBound.of_cInt c).mul (ShiftBound.zT_mul_X_pow (-1) a (C := 0) (by omega)))
        (ShiftBound.X_pow b) n) =
      toLSQ (qPochhammer (PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a - 1)) (X ^ b) n) := by
  induction n with
  | zero =>
    simp only [qPochhammer_zero, map_one]
    exact evalZNegQ_congr_bound _ ShiftBound.one |>.trans evalZNegQ_one
  | succ k ih =>
    have ha : ShiftBound 0 (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) := by
      simpa [mul_assoc] using (ShiftBound.of_cInt c).mul (ShiftBound.zT_mul_X_pow (-1) a (C := 0) (by omega))
    have hq : ShiftBound 0 ((X : LP⟦X⟧) ^ b) := ShiftBound.X_pow b
    have hfac_sb : ShiftBound 0 (1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + b * k)) :=
      ShiftBound.one.sub (by
        simpa [mul_assoc] using (ShiftBound.of_cInt c).mul
          (ShiftBound.zT_mul_X_pow (-1) (a + b * k) (C := 0) (by omega)))
    have hfac_eq : 1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ a * ((X : LP⟦X⟧) ^ b) ^ k =
        1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + b * k) := by
      rw [← pow_mul, mul_assoc, ← pow_add]
    have hstep : qPochhammer (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b) (k + 1) =
        qPochhammer (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b) k *
          (1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + b * k)) := by
      rw [qPochhammer_succ, hfac_eq]
    have hmul := evalZNegQ_mul (ShiftBound.qPochhammer_zero ha hq k) hfac_sb
    have hev_fac : evalZNegQ (1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + b * k)) hfac_sb =
        toLSQ (1 - PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a - 1) * ((X : ℤ⟦X⟧) ^ b) ^ k) := by
      have hterm_sb : ShiftBound 0 (cInt c * (zT (-1) * (X : LP⟦X⟧) ^ (a + b * k))) := by
        simpa using (ShiftBound.of_cInt c).mul
          (ShiftBound.zT_mul_X_pow (-1) (a + b * k) (C := 0) (by omega))
      have hterm_ev : evalZNegQ (cInt c * (zT (-1) * (X : LP⟦X⟧) ^ (a + b * k))) hterm_sb =
          toLSQ (PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a - 1) * ((X : ℤ⟦X⟧) ^ b) ^ k) := by
        rw [evalZNegQ_congr_bound hterm_sb ((ShiftBound.of_cInt c).mul
              (ShiftBound.zT_mul_X_pow (-1) (a + b * k) (C := 0) (by omega))),
          evalZNegQ_mul (ShiftBound.of_cInt c) (ShiftBound.zT_mul_X_pow (-1) (a + b * k) (C := 0) (by omega)),
          evalZNegQ_cInt, evalZNegQ_zT_mul_X_pow (-1) (a + b * k) (C := 0) (by omega)]
        simp only [zSignPow_neg, zSignPow_one, map_mul, map_pow, toLSQ_C_int, zC_neg, zC_one]
        rw [← pow_mul, ← qPow_nat, ← qPow_nat]
        have hexp : ((a + b * k : ℕ) : ℤ) + (-1 : ℤ) = ((a - 1 : ℕ) : ℤ) + ((b * k : ℕ) : ℤ) := by
          omega
        rw [hexp, ← qPow_mul_qPow]
        ring
      have h1 : evalZNegQ (1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + b * k)) hfac_sb =
          evalZNegQ (1 - cInt c * (zT (-1) * (X : LP⟦X⟧) ^ (a + b * k))) (ShiftBound.one.sub hterm_sb) := by
        refine lsSum_congr _ _ fun j ↦ ?_; rw [mul_assoc (cInt c)]
      rw [h1, evalZNegQ_sub ShiftBound.one hterm_sb, evalZNegQ_one, hterm_ev, map_sub, map_one]
    calc evalZNegQ (qPochhammer (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b) (k + 1)) _
        = evalZNegQ (qPochhammer (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b) k *
            (1 - cInt c * zT (-1) * (X : LP⟦X⟧) ^ (a + b * k)))
            ((ShiftBound.qPochhammer_zero ha hq k).mul hfac_sb) :=
          lsSum_congr _ _ fun j ↦ by rw [hstep]
      _ = evalZNegQ _ _ * evalZNegQ _ hfac_sb := hmul
      _ = toLSQ (qPochhammer (PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a - 1)) (X ^ b) k) *
            toLSQ (1 - PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a - 1) * ((X : ℤ⟦X⟧) ^ b) ^ k) := by
          rw [ih, hev_fac]
      _ = toLSQ (qPochhammer (PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a - 1)) (X ^ b) (k + 1)) := by
          rw [← map_mul, qPochhammer_succ]

lemma evalZNegQ_qPochhammerInf_zT_pos (c : ℤ) (a b : ℕ) (hb : 0 < b) :
    evalZNegQ (qPochhammerInf (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b))
      (ShiftBound.qPochhammerInf_zero (by simp [map_pow, zero_pow hb.ne'])
        (by simpa [mul_assoc] using (ShiftBound.of_cInt c).mul (ShiftBound.zT_mul_X_pow 1 a (C := 0) (by omega)))
        (ShiftBound.X_pow b)) =
      toLSQ (qPochhammerInf (PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a + 1)) (X ^ b)) := by
  have hXb : ((X : LP⟦X⟧) ^ b).constantCoeff = 0 := by simp [map_pow, zero_pow hb.ne']
  have hXbZ : ((X : ℤ⟦X⟧) ^ b).constantCoeff = 0 := by simp [map_pow, zero_pow hb.ne']
  ext d
  set N := 2 * d.natAbs + 2
  have hsb_inf : ShiftBound 0 (qPochhammerInf (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b)) :=
    ShiftBound.qPochhammerInf_zero hXb
      (by simpa [mul_assoc] using (ShiftBound.of_cInt c).mul (ShiftBound.zT_mul_X_pow 1 a (C := 0) (by omega)))
      (ShiftBound.X_pow b)
  have hsb_fin : ShiftBound 0 (qPochhammer (cInt c * zT 1 * (X : LP⟦X⟧) ^ a) (X ^ b) (N + 1)) :=
    ShiftBound.qPochhammer_zero
      (by simpa [mul_assoc] using (ShiftBound.of_cInt c).mul (ShiftBound.zT_mul_X_pow 1 a (C := 0) (by omega)))
      (ShiftBound.X_pow b) (N + 1)
  rw [evalZNegQ_coeff_eq_of_forall_coeff_eq hsb_inf hsb_fin d N (by omega)
    (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hXb (by omega)).symm),
    evalZNegQ_qPochhammer_zT_pos c a b (N + 1)]
  rcases le_or_gt 0 d with h0 | h0
  · lift d to ℕ using h0
    rw [coeff_toLSQ_ofNat, coeff_toLSQ_ofNat,
      coeff_qPochhammer_eq_coeff_qPochhammerInf hXbZ (by omega)]
  · rw [coeff_toLSQ_neg _ h0, coeff_toLSQ_neg _ h0]

lemma evalZNegQ_qPochhammerInf_zT_neg (c : ℤ) (a b : ℕ) (ha3 : 3 ≤ a) (hb : 0 < b) :
    evalZNegQ (qPochhammerInf (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b))
      (ShiftBound.qPochhammerInf_zero (by simp [map_pow, zero_pow hb.ne'])
        (by simpa [mul_assoc] using (ShiftBound.of_cInt c).mul (ShiftBound.zT_mul_X_pow (-1) a (C := 0) (by omega)))
        (ShiftBound.X_pow b)) =
      toLSQ (qPochhammerInf (PowerSeries.C (-c) * (X : ℤ⟦X⟧) ^ (a - 1)) (X ^ b)) := by
  have hXb : ((X : LP⟦X⟧) ^ b).constantCoeff = 0 := by simp [map_pow, zero_pow hb.ne']
  have hXbZ : ((X : ℤ⟦X⟧) ^ b).constantCoeff = 0 := by simp [map_pow, zero_pow hb.ne']
  ext d
  set N := 2 * d.natAbs + 2
  have hsb_inf : ShiftBound 0 (qPochhammerInf (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b)) :=
    ShiftBound.qPochhammerInf_zero hXb
      (by simpa [mul_assoc] using (ShiftBound.of_cInt c).mul (ShiftBound.zT_mul_X_pow (-1) a (C := 0) (by omega)))
      (ShiftBound.X_pow b)
  have hsb_fin : ShiftBound 0 (qPochhammer (cInt c * zT (-1) * (X : LP⟦X⟧) ^ a) (X ^ b) (N + 1)) :=
    ShiftBound.qPochhammer_zero
      (by simpa [mul_assoc] using (ShiftBound.of_cInt c).mul (ShiftBound.zT_mul_X_pow (-1) a (C := 0) (by omega)))
      (ShiftBound.X_pow b) (N + 1)
  rw [evalZNegQ_coeff_eq_of_forall_coeff_eq hsb_inf hsb_fin d N (by omega)
    (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hXb (by omega)).symm),
    evalZNegQ_qPochhammer_zT_neg c a b (N + 1) ha3]
  rcases le_or_gt 0 d with h0 | h0
  · lift d to ℕ using h0
    rw [coeff_toLSQ_ofNat, coeff_toLSQ_ofNat,
      coeff_qPochhammer_eq_coeff_qPochhammerInf hXbZ (by omega)]
  · rw [coeff_toLSQ_neg _ h0, coeff_toLSQ_neg _ h0]

lemma evalZNegQ_T_pos (n : ℕ) : evalZNegQ (T_pos n) (ShiftBound_T_pos n) = 0 := by
  have hX : (X : LP⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : LP⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hfactor : T_pos n = (1 + zT (-1) * (X : LP⟦X⟧)) *
      ((X : LP⟦X⟧) ^ n * qPochhammer (-zT 1) X (2 * n) *
        (1 + zT (-1) * X ^ 2) * qPochhammerInf (-zT (-1) * X ^ 3) X *
        qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ (2 * n + 1)) (X ^ 2)) := by
    unfold T_pos
    rw [qPochhammerInf_split_one hX, qPochhammerInf_split_one hX]
    have h1 : 1 - -zT (-1) * (X : LP⟦X⟧) = 1 + zT (-1) * X := by ring
    have h2 : -zT (-1) * (X : LP⟦X⟧) * X = -zT (-1) * X ^ 2 := by ring
    have h3 : 1 - -zT (-1) * (X : LP⟦X⟧) ^ 2 = 1 + zT (-1) * X ^ 2 := by ring
    have h4 : -zT (-1) * (X : LP⟦X⟧) ^ 2 * X = -zT (-1) * X ^ 3 := by ring
    rw [h1, h2, h3, h4]; ring
  have hsb1 : ShiftBound 2 (1 + zT (-1) * (X : LP⟦X⟧)) :=
    (ShiftBound.one.mono (by omega)).add
      (by simpa using ShiftBound.zT_mul_X_pow (-1) 1 (C := 2) (by omega))
  have hsb2 : ShiftBound 1 ((X : LP⟦X⟧) ^ n * qPochhammer (-zT 1) X (2 * n) *
      (1 + zT (-1) * X ^ 2) * qPochhammerInf (-zT (-1) * X ^ 3) X *
      qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ (2 * n + 1)) (X ^ 2)) := by
    have ha1 : ShiftBound 0 ((X : LP⟦X⟧) ^ n) := ShiftBound.X_pow n
    have ha2 : ShiftBound 0 (qPochhammer (-zT 1) X (2 * n)) :=
      ShiftBound.qPochhammer_zero (by simpa using (ShiftBound.zT_mul_X_pow 1 0 (C := 0) (by omega)).neg)
        (by simpa using ShiftBound.X_pow 1) (2 * n)
    have ha3 : ShiftBound 1 (1 + zT (-1) * (X : LP⟦X⟧) ^ 2) :=
      (ShiftBound.one.mono (by omega)).add (ShiftBound.zT_mul_X_pow (-1) 2 (C := 1) (by omega))
    have ha4 : ShiftBound 0 (qPochhammerInf (-zT (-1) * (X : LP⟦X⟧) ^ 3) X) :=
      ShiftBound.qPochhammerInf_zero hX
        (by simpa [neg_mul] using (ShiftBound.zT_mul_X_pow (-1) 3 (C := 0) (by omega)).neg)
        (by simpa using ShiftBound.X_pow 1)
    have ha5 : ShiftBound 0 (qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ (2 * n + 1)) (X ^ 2)) :=
      ShiftBound.qPochhammerInf_zero hX2
        (ShiftBound.zT_mul_X_pow 1 (2 * n + 1) (C := 0) (by omega)) (ShiftBound.X_pow 2)
    simpa using (((ha1.mul ha2).mul ha3).mul ha4).mul ha5
  have hzero : evalZNegQ (1 + zT (-1) * (X : LP⟦X⟧)) hsb1 = 0 := by
    have hsb_one2 : ShiftBound 2 (1 : LP⟦X⟧) := ShiftBound.one.mono (by omega)
    have hsb_z : ShiftBound 2 (zT (-1) * (X : LP⟦X⟧) ^ 1) :=
      ShiftBound.zT_mul_X_pow (-1) 1 (C := 2) (by omega)
    have h1 : evalZNegQ (1 + zT (-1) * (X : LP⟦X⟧)) hsb1 =
        evalZNegQ (1 + zT (-1) * (X : LP⟦X⟧) ^ 1) (hsb_one2.add hsb_z) := by
      refine lsSum_congr _ _ fun j ↦ ?_; rw [pow_one]
    rw [h1, evalZNegQ_add hsb_one2 hsb_z, evalZNegQ_congr_bound hsb_one2 ShiftBound.one, evalZNegQ_one,
      evalZNegQ_zT_mul_X_pow (-1) 1 (C := 2) (by omega)]
    simp [zSignPow_neg, zSignPow_one, zC_neg, zC_one]
  calc evalZNegQ (T_pos n) (ShiftBound_T_pos n)
      = evalZNegQ ((1 + zT (-1) * (X : LP⟦X⟧)) *
          ((X : LP⟦X⟧) ^ n * qPochhammer (-zT 1) X (2 * n) *
            (1 + zT (-1) * X ^ 2) * qPochhammerInf (-zT (-1) * X ^ 3) X *
            qPochhammerInf (zT 1 * (X : LP⟦X⟧) ^ (2 * n + 1)) (X ^ 2))) (hsb1.mul hsb2) := by
        refine lsSum_congr _ _ fun j ↦ ?_; rw [hfactor]
    _ = 0 := by rw [evalZNegQ_mul hsb1 hsb2, hzero, zero_mul]

lemma evalZNegQ_T_neg (m : ℕ) :
    evalZNegQ (T_neg m) (ShiftBound_T_neg m) =
      toLSQ (2 * eulerProd ℤ * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) *
        (qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1)) := by
  have hX : (X : LP⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : LP⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hXZ : (X : ℤ⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hsb0 : ShiftBound 0 (cInt ((-1 : ℤ) ^ (m + 1))) := ShiftBound.of_cInt _
  have hsb1 : ShiftBound 2 (zT (-(m + 1 : ℤ)) * (X : LP⟦X⟧) ^ ((m + 1) ^ 2)) :=
    ShiftBound.zT_mul_X_pow (-(m + 1 : ℤ)) ((m + 1) ^ 2) (C := 2) (by
      have hm : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
      have hsq : (((m + 1) ^ 2 : ℕ) : ℤ) = ((m : ℤ) + 1) ^ 2 := by push_cast; ring
      rw [hsq]; nlinarith [sq_nonneg ((m : ℤ) - 1)])
  have hsb2a : ShiftBound 2 (1 - zT (-1) * (X : LP⟦X⟧) ^ 1) :=
    (ShiftBound.one.mono (by omega)).sub (ShiftBound.zT_mul_X_pow (-1) 1 (C := 2) (by omega))
  have hsb2b : ShiftBound 0 (qPochhammer (cInt 1 * zT (-1) * (X : LP⟦X⟧) ^ 3) (X ^ 2) m) :=
    ShiftBound.qPochhammer_zero
      (by simpa [mul_assoc] using (ShiftBound.of_cInt 1).mul (ShiftBound.zT_mul_X_pow (-1) 3 (C := 0) (by omega)))
      (ShiftBound.X_pow 2) m
  have hsb3 : ShiftBound 0 (qPochhammerInf (cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) X) :=
    ShiftBound.qPochhammerInf_zero hX
      (by
        simpa [mul_assoc] using (ShiftBound.of_cInt (-1)).mul
          (ShiftBound.zT_mul_X_pow (-1) (2 * m + 3) (C := 0) (by omega)))
      (by simpa using ShiftBound.X_pow 1)
  have hsb4 : ShiftBound 0 (qPochhammerInf (cInt 1 * zT 1 * (X : LP⟦X⟧) ^ 1) (X ^ 2)) :=
    ShiftBound.qPochhammerInf_zero hX2
      (by simpa [mul_assoc] using (ShiftBound.of_cInt 1).mul (ShiftBound.zT_mul_X_pow 1 1 (C := 0) (by omega)))
      (ShiftBound.X_pow 2)
  have hfactor : T_neg m =
      cInt ((-1 : ℤ) ^ (m + 1)) * (zT (-(m + 1 : ℤ)) * (X : LP⟦X⟧) ^ ((m + 1) ^ 2)) *
        (1 - zT (-1) * (X : LP⟦X⟧) ^ 1) *
        qPochhammer (cInt 1 * zT (-1) * (X : LP⟦X⟧) ^ 3) (X ^ 2) m *
        qPochhammerInf (cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) X *
        qPochhammerInf (cInt 1 * zT 1 * (X : LP⟦X⟧) ^ 1) (X ^ 2) := by
    unfold T_neg
    have hc1 : cInt 1 = 1 := by simp [cInt]
    have hcm1 : cInt (-1) = -1 := by simp [cInt, map_neg, map_one]
    rw [hc1, hcm1, one_mul, one_mul, neg_one_mul, pow_one, qPochhammer_succ',
      show zT (-1) * (X : LP⟦X⟧) * X ^ 2 = zT (-1) * X ^ 3 by ring]
    ring
  have h2a : evalZNegQ (1 - zT (-1) * (X : LP⟦X⟧) ^ 1) hsb2a = zC 2 := by
    rw [evalZNegQ_sub (ShiftBound.one.mono (by omega)) (ShiftBound.zT_mul_X_pow (-1) 1 (C := 2) (by omega)),
      evalZNegQ_congr_bound _ ShiftBound.one, evalZNegQ_one,
      evalZNegQ_zT_mul_X_pow (-1) 1 (C := 2) (by omega)]
    simp only [zSignPow_neg, zSignPow_one, zC_neg, zC_one, Nat.cast_one, add_neg_cancel, qPow_zero,
      mul_one, sub_neg_eq_add]
    rw [show (2 : ℤ) = 1 + 1 by rfl, zC_add, zC_one]
  have h2b := evalZNegQ_qPochhammer_zT_neg 1 3 2 m (by decide)
  have h3 : evalZNegQ (qPochhammerInf (cInt (-1) * zT (-1) * (X : LP⟦X⟧) ^ (2 * m + 3)) X) hsb3 =
      toLSQ (qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * m + 2)) X) := by
    have h := evalZNegQ_qPochhammerInf_zT_neg (-1) (2 * m + 3) 1 (by omega) (by decide)
    simp only [pow_one, neg_neg, map_one, one_mul, show 2 * m + 3 - 1 = 2 * m + 2 by omega] at h
    simpa [pow_one] using h
  have h4 : evalZNegQ (qPochhammerInf (cInt 1 * zT 1 * (X : LP⟦X⟧) ^ 1) (X ^ 2)) hsb4 =
      toLSQ (qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2)) := by
    have h := evalZNegQ_qPochhammerInf_zT_pos 1 1 2 (by decide)
    simp only [map_neg, map_one, neg_one_mul] at h
    exact h
  have h01 : zC ((-1 : ℤ) ^ (m + 1)) * (zSignPow (-1) (-(m + 1 : ℤ)) *
      qPow ((((m + 1) ^ 2 : ℕ) : ℤ) + -(m + 1 : ℤ))) = toLSQ ((X : ℤ⟦X⟧) ^ (m * (m + 1))) := by
    have hsgn : zC ((-1 : ℤ) ^ (m + 1)) * zSignPow (-1) (-(m + 1 : ℤ)) = 1 := by
      rw [zSignPow_neg, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
        show zSignPow (-1) ((m + 1 : ℕ) : ℤ) = zC ((-1 : ℤ) ^ (m + 1)) by
        clear hfactor hsb1 hsb2b hsb3 hsb4 h2a h2b h3 h4
        induction (m + 1) with
        | zero => simp [zC_one]
        | succ k ih =>
          rw [Nat.cast_succ, zSignPow_add (by norm_num), ih, zSignPow_one, pow_succ, zC_mul]]
      rw [← zC_mul, ← mul_pow]; norm_num [zC_one]
    have hexp : (((m + 1) ^ 2 : ℕ) : ℤ) + -(m + 1 : ℤ) = ((m * (m + 1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [← mul_assoc, hsgn, one_mul, hexp, ← toLSQ_X_pow]
  have htail : qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * m + 2)) X =
      eulerProd ℤ * PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1 := by
    have h := qPochhammerInf_tail_eq_invOfUnit hXZ hXZ (2 * m + 1)
    rwa [show (X : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (2 * m + 1) = (X : ℤ⟦X⟧) ^ (2 * m + 2) by
      rw [← pow_succ', show 2 * m + 1 + 1 = 2 * m + 2 by omega]] at h
  have htot := (((((hsb0.mul hsb1).mul hsb2a).mul hsb2b).mul hsb3).mul hsb4)
  calc evalZNegQ (T_neg m) (ShiftBound_T_neg m)
      = evalZNegQ _ htot := by refine lsSum_congr _ _ fun j ↦ ?_; rw [hfactor]
    _ = zC ((-1 : ℤ) ^ (m + 1)) * (zSignPow (-1) (-(m + 1 : ℤ)) *
          qPow ((((m + 1) ^ 2 : ℕ) : ℤ) + -(m + 1 : ℤ))) *
        zC 2 *
        toLSQ (qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m) *
        toLSQ (qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * m + 2)) X) *
        toLSQ (qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2)) := by
        rw [evalZNegQ_mul (((((hsb0.mul hsb1).mul hsb2a).mul hsb2b).mul hsb3)) hsb4,
          evalZNegQ_mul ((((hsb0.mul hsb1).mul hsb2a).mul hsb2b)) hsb3,
          evalZNegQ_mul (((hsb0.mul hsb1).mul hsb2a)) hsb2b,
          evalZNegQ_mul (hsb0.mul hsb1) hsb2a,
          evalZNegQ_mul hsb0 hsb1,
          evalZNegQ_cInt,
          evalZNegQ_zT_mul_X_pow (-(m + 1 : ℤ)) ((m + 1) ^ 2) (C := 2) (by
            have hsq : (((m + 1) ^ 2 : ℕ) : ℤ) = ((m : ℤ) + 1) ^ 2 := by push_cast; ring
            rw [hsq]; nlinarith [sq_nonneg ((m : ℤ) - 1)]),
          h2a, h2b, h3, h4]
        simp only [map_neg, map_one, neg_one_mul]
    _ = toLSQ ((X : ℤ⟦X⟧) ^ (m * (m + 1))) * toLSQ (2 : ℤ⟦X⟧) *
        toLSQ (qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m) *
        toLSQ (eulerProd ℤ * PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1) *
        toLSQ (qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2)) := by
        rw [h01, htail, show zC 2 = toLSQ (2 : ℤ⟦X⟧) by
          rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, toLSQ_C_int]]
    _ = _ := by
        simp only [← map_mul]; congr 1; ring

private lemma ShiftBound.sum_range {C : ℤ} {f : ℕ → LP⟦X⟧} (hf : ∀ n, ShiftBound C (f n)) :
    ∀ K : ℕ, ShiftBound C (∑ n ∈ Finset.range K, f n)
  | 0 => by simpa using ShiftBound.zero C
  | k + 1 => by rw [Finset.sum_range_succ]; exact (ShiftBound.sum_range hf k).add (hf k)

private lemma evalZNegQ_sum_range {C : ℤ} {f : ℕ → LP⟦X⟧} (hf : ∀ n, ShiftBound C (f n)) :
    ∀ K : ℕ, evalZNegQ (∑ n ∈ Finset.range K, f n) (ShiftBound.sum_range hf K) =
      ∑ n ∈ Finset.range K, evalZNegQ (f n) (hf n)
  | 0 => by
      ext e; unfold evalZNegQ
      rw [coeff_lsSum_eq_Icc _ (M := 0) (fun k _ ↦ by simp [toZLSQ_zero])]
      simp [toZLSQ_zero]
  | k + 1 => by
      have hstep : evalZNegQ (∑ n ∈ Finset.range (k + 1), f n) (ShiftBound.sum_range hf (k + 1)) =
          evalZNegQ ((∑ n ∈ Finset.range k, f n) + f k)
            ((ShiftBound.sum_range hf k).add (hf k)) :=
        lsSum_congr _ _ fun j ↦ by rw [Finset.sum_range_succ]
      rw [hstep, evalZNegQ_add (ShiftBound.sum_range hf k) (hf k),
        evalZNegQ_sum_range hf k, Finset.sum_range_succ]

/-- **Evaluation at `z = -q`**:
`H(-q) = 2 (q²; q²)²_∞ (q; q)_∞ (-q²; q²)_∞ ∑_{m≥0} (-q²; q²)_m q^{m(m+1)} / (q; q)_{2m+1}`. -/
theorem evalZ_cH_p006_negQ :
    lsSum (fun k ↦ cH_p006 k * zSignPow (-1) k * qPow (1 * k)) isSummableLS_cH_p006_negQ =
      toLSQ (2 * eulerProdPow ℤ 2 ^ 2 * eulerProd ℤ *
        qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) *
        psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1)) := by
  change evalZNegQ H_p006 ShiftBound_H_p006 = _
  have hsbB : ShiftBound 4 B_p006 :=
    (ShiftBound.of_psSum T_pos_ord ShiftBound_T_pos).add (ShiftBound.of_psSum T_neg_ord ShiftBound_T_neg)
  have hH_eq : evalZNegQ H_p006 ShiftBound_H_p006 =
      evalZNegQ (PowerSeries.map LaurentPolynomial.C (eulerProdPow ℤ 2 ^ 2) * B_p006)
        ((ShiftBound.map_C _).mul hsbB) := lsSum_congr _ _ fun _ ↦ rfl
  rw [hH_eq, evalZNegQ_mul (ShiftBound.map_C _) hsbB, evalZNegQ_map_C]
  have hB_ev : evalZNegQ B_p006 hsbB =
      toLSQ (2 * eulerProd ℤ * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) *
        psSum (fun m ↦ qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1)) := by
    change evalZNegQ (psSum T_pos + psSum T_neg)
      ((ShiftBound.of_psSum T_pos_ord ShiftBound_T_pos).add (ShiftBound.of_psSum T_neg_ord ShiftBound_T_neg)) = _
    rw [evalZNegQ_add (ShiftBound.of_psSum T_pos_ord ShiftBound_T_pos)
      (ShiftBound.of_psSum T_neg_ord ShiftBound_T_neg)]
    have hpos0 : evalZNegQ (psSum T_pos) (ShiftBound.of_psSum T_pos_ord ShiftBound_T_pos) = 0 := by
      ext d
      set N := 2 * d.natAbs + 4
      rw [evalZNegQ_coeff_eq_of_forall_coeff_eq _ (ShiftBound.sum_range ShiftBound_T_pos (N + 1))
        d N (by omega) (fun a ha ↦ coeff_psSum_eq_sum T_pos_ord (by omega)),
        evalZNegQ_sum_range ShiftBound_T_pos (N + 1),
        Finset.sum_eq_zero (fun n _ ↦ evalZNegQ_T_pos n)]
    rw [hpos0, zero_add]
    have hS_ord : ∀ m d, d < m →
        (qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1).coeff d = 0 := fun m d hd ↦ by
      rw [show qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1 =
          (X : ℤ⟦X⟧) ^ (m * (m + 1)) * (qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1) by ring,
        PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (by nlinarith))]
    rw [← psSum_mul_left (2 * eulerProd ℤ * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2)) hS_ord]
    ext d
    set N := 2 * d.natAbs + 4
    have hsum_eq : evalZNegQ (∑ m ∈ Finset.range (N + 1), T_neg m)
        (ShiftBound.sum_range ShiftBound_T_neg (N + 1)) =
        toLSQ (∑ m ∈ Finset.range (N + 1),
          2 * eulerProd ℤ * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) *
            (qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 2) m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) *
              PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * m + 1)) 1)) := by
      rw [evalZNegQ_sum_range ShiftBound_T_neg (N + 1), map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ evalZNegQ_T_neg m
    rw [evalZNegQ_coeff_eq_of_forall_coeff_eq _ (ShiftBound.sum_range ShiftBound_T_neg (N + 1))
      d N (by omega) (fun a ha ↦ coeff_psSum_eq_sum T_neg_ord (by omega)), hsum_eq]
    rcases le_or_gt 0 d with h0 | h0
    · lift d to ℕ using h0
      rw [coeff_toLSQ_ofNat, coeff_toLSQ_ofNat,
        coeff_psSum_eq_sum (fun m t ht ↦ coeff_mul_eq_zero_of_right_forall_le fun j hj ↦
          hS_ord m j (by omega)) (N := N + 1) (by omega)]
    · rw [coeff_toLSQ_neg _ h0, coeff_toLSQ_neg _ h0]
  rw [hB_ev, ← map_mul]; congr 1; ring

end LostNotebook.MockTheta.SixthOrder
