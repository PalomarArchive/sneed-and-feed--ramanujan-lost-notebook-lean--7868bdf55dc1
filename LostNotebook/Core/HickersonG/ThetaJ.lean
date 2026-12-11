/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG.LaurentSum
public import LostNotebook.MockTheta.FifthOrderConjectures.ThetaLemmas

/-!
# Hickerson's Formal `j(x; q)` Theta Calculus, Schröter's Identity, and Weierstrass 3-Term Theorem

Builds the formal `j(x; q)` theta function over `LSQ = HahnSeries ℤ ℚ`:
* `jTheta s a Q hQ`: `j(s · q^a; q^Q) = ∑_{n ∈ ℤ} (-s)^n q^{Q n(n-1)/2 + a n}`.
* Fundamental shift/inversion symmetries (`jTheta_shift`, `jTheta_neg`, `jTheta_sub`,
  `jTheta_zero_one`, `jTheta_ne_zero`).
* Exact bridges to `fTheta`, `eulerProdPow`, `ramanujanPhi`, `ramanujanPsi`.
* `schroeter_identity` and `schroeter_det`: Schröter's 2-term theta identity and determinant.
* `theta_deg2_evalZ_eq_zero`: formal degree-2 theta uniqueness theorem.
* `weierstrass_three_term`: unconditional Weierstrass 3-term theta identity.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.Core.HickersonG

/-! ### Section 1: Formal Theta Function `jTheta` and Fundamental Symmetries -/

/-- Exponent `Q * n * (n - 1) / 2 + a * n` appearing in `j(s · q^a; q^Q)`. -/
def jExp (Q a n : ℤ) : ℤ := Q * (n * (n - 1) / 2) + a * n

lemma two_mul_div_two_mul_pred (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have heven : 2 ∣ n * (n - 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  exact Int.mul_ediv_cancel' heven

lemma jExp_shift_one (Q a n : ℤ) : jExp Q a (n + 1) = jExp Q (a + Q) n + a := by
  unfold jExp
  have h1 := two_mul_div_two_mul_pred (n + 1)
  have h0 := two_mul_div_two_mul_pred n
  have hdiff : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by ring
  have hdiv : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by omega
  rw [hdiv]; ring

lemma jExp_neg_idx (Q a n : ℤ) : jExp Q (-a) (-n) = jExp Q (a + Q) n := by
  unfold jExp
  have h1 := two_mul_div_two_mul_pred (-n)
  have h0 := two_mul_div_two_mul_pred n
  have hdiff : (-n) * (-n - 1) = n * (n - 1) + 2 * n := by ring
  have hdiv : (-n) * (-n - 1) / 2 = n * (n - 1) / 2 + n := by omega
  rw [hdiv]; ring

private lemma coeff_zSignPow_qPow_eq_zero {s e d : ℤ} (n : ℤ) (h : e ≠ d) :
    (zSignPow s n * qPow e).coeff d = 0 := by
  rw [coeff_zSignPow_mul, coeff_qPow, show (if e = d then (1 : ℚ) else 0) = 0 from ite_eq_right h,
    mul_zero]

lemma isSummableLS_jTheta (s a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    IsSummableLS (fun n ↦ zSignPow (-s) n * qPow (jExp Q a n)) where
  bddBelow := by
    obtain ⟨B, _, hB⟩ := quad_exp_ge_linear hQ a
    refine ⟨B, fun n d hd ↦ coeff_zSignPow_qPow_eq_zero n (by have := (hB n).1; unfold jExp; omega)⟩
  finCutoff d := by
    obtain ⟨_, C, hC⟩ := quad_exp_ge_linear hQ a
    refine ⟨d.natAbs + C + 1, fun n hn ↦ ?_⟩
    have hd : d < (n.natAbs : ℤ) - C := by omega
    have hlt := (hC n).2 d hd
    exact coeff_zSignPow_qPow_eq_zero n (by unfold jExp; omega)

/-- Hickerson's formal theta function `j(s · q^a; q^Q) = ∑_{n ∈ ℤ} (-s)^n q^{Q n(n-1)/2 + a n}`
in `LSQ = HahnSeries ℤ ℚ` for `s ∈ {-1, 1}`, `a : ℤ`, and `Q > 0`. -/
noncomputable def jTheta (s a : ℤ) (Q : ℤ) (hQ : 0 < Q) : LSQ :=
  lsSum (fun n ↦ zSignPow (-s) n * qPow (jExp Q a n)) (isSummableLS_jTheta s a hQ)

lemma jTheta_shift {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta s (a + Q) Q hQ = -zC s * qPow (-a) * jTheta s a Q hQ := by
  have hns : (-s) ^ 2 = 1 := by ring_nf; exact hs
  have h1 : jTheta s a Q hQ = -zC s * qPow a * jTheta s (a + Q) Q hQ := by
    unfold jTheta
    rw [← lsSum_shift (isSummableLS_jTheta s a hQ) 1, ← lsSum_mul_left]
    refine lsSum_congr _ _ fun n ↦ ?_
    rw [jExp_shift_one, zSignPow_add hns, zSignPow_one, qPow_add]
    simp only [zC_neg]
    ring
  have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
  calc jTheta s (a + Q) Q hQ
      = (zC s * zC s) * (qPow (-a) * qPow a) * jTheta s (a + Q) Q hQ := by
          rw [hs2, qPow_mul_qPow, neg_add_cancel, qPow_zero, one_mul, one_mul]
    _ = -zC s * qPow (-a) * (-zC s * qPow a * jTheta s (a + Q) Q hQ) := by ring
    _ = -zC s * qPow (-a) * jTheta s a Q hQ := by rw [← h1]

lemma jTheta_shift_sub {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta s (a - Q) Q hQ = -zC s * qPow (a - Q) * jTheta s a Q hQ := by
  have h := jTheta_shift hs (a - Q) hQ
  have ha : a - Q + Q = a := by ring
  rw [ha] at h
  have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
  calc jTheta s (a - Q) Q hQ
      = (zC s * zC s) * (qPow (a - Q) * qPow (-(a - Q))) * jTheta s (a - Q) Q hQ := by
          rw [hs2, qPow_mul_qPow, add_neg_cancel, qPow_zero, one_mul, one_mul]
    _ = -zC s * qPow (a - Q) * (-zC s * qPow (-(a - Q)) * jTheta s (a - Q) Q hQ) := by ring
    _ = -zC s * qPow (a - Q) * jTheta s a Q hQ := by rw [← h]

lemma jTheta_shift_mul {s : ℤ} (hs : s ^ 2 = 1) (a k : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta s (a + k * Q) Q hQ =
      zSignPow (-s) k * qPow (-(Q * (k * (k - 1) / 2) + a * k)) * jTheta s a Q hQ := by
  have hns : (-s) ^ 2 = 1 := by ring_nf; exact hs
  have hshift : ∀ m : ℤ, jTheta s (a + m * Q) Q hQ =
      zSignPow (-s) m * qPow (-(jExp Q a m)) * jTheta s a Q hQ := by
    intro m
    induction m using Int.induction_on with
    | zero => simp [jExp]
    | succ n ih =>
      have heq : a + ((n : ℤ) + 1) * Q = (a + (n : ℤ) * Q) + Q := by ring
      rw [heq, jTheta_shift hs _ hQ, ih, zSignPow_add hns, zSignPow_one, jExp_shift_one]
      have hexp : -(a + (n : ℤ) * Q) + -(jExp Q a (n : ℤ)) = -(jExp Q (a + Q) (n : ℤ) + a) := by
        unfold jExp; ring
      have hmul : qPow (-(a + (n : ℤ) * Q)) * qPow (-(jExp Q a (n : ℤ))) =
          qPow (-(jExp Q (a + Q) (n : ℤ) + a)) := by
        rw [qPow_mul_qPow, hexp]
      simp only [zC_neg]
      linear_combination (-zC s * zSignPow (-s) (n : ℤ) * jTheta s a Q hQ) * hmul
    | pred n ih =>
      have heq : a + (-(n : ℤ) - 1) * Q = (a + (-(n : ℤ)) * Q) - Q := by ring
      rw [heq, jTheta_shift_sub hs _ hQ, ih]
      have hsub : zSignPow (-s) (-(n : ℤ) - 1) = -zC s * zSignPow (-s) (-(n : ℤ)) := by
        have hm1 : zSignPow (-s) (-1) = -zC s := by rw [zSignPow_neg, zSignPow_one, zC_neg]
        rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zSignPow_add hns, hm1]
        ring
      have h2 := two_mul_div_two_mul_pred (-(n : ℤ) - 1)
      have h1 := two_mul_div_two_mul_pred (-(n : ℤ))
      have hexp : (a + -(n : ℤ) * Q - Q) + -(jExp Q a (-(n : ℤ))) = -(jExp Q a (-(n : ℤ) - 1)) := by
        unfold jExp
        have hd : (-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) = (-(n : ℤ)) * (-(n : ℤ) - 1) + 2 * ((n : ℤ) + 1) := by ring
        have hdiv : (-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) / 2 = (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 + ((n : ℤ) + 1) := by omega
        rw [hdiv]; ring
      have hmul : qPow (a + -(n : ℤ) * Q - Q) * qPow (-(jExp Q a (-(n : ℤ)))) =
          qPow (-(jExp Q a (-(n : ℤ) - 1))) := by
        rw [qPow_mul_qPow, hexp]
      rw [hsub]
      linear_combination (-zC s * zSignPow (-s) (-(n : ℤ)) * jTheta s a Q hQ) * hmul
  exact hshift k

lemma jTheta_neg {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta s (-a) Q hQ = -zC s * qPow (-a) * jTheta s a Q hQ := by
  rw [← jTheta_shift hs a hQ]
  unfold jTheta
  rw [← lsSum_neg_idx (isSummableLS_jTheta s (-a) hQ)]
  refine lsSum_congr _ _ fun n ↦ ?_
  rw [zSignPow_neg, jExp_neg_idx]

lemma jTheta_sub {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta s (Q - a) Q hQ = jTheta s a Q hQ := by
  have h1 : Q - a = (-a) + Q := by ring
  rw [h1, jTheta_shift hs (-a) hQ, jTheta_neg hs a hQ]
  have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
  calc -zC s * qPow (- -a) * (-zC s * qPow (-a) * jTheta s a Q hQ)
      = (zC s * zC s) * (qPow a * qPow (-a)) * jTheta s a Q hQ := by rw [neg_neg]; ring
    _ = jTheta s a Q hQ := by rw [hs2, qPow_mul_qPow, add_neg_cancel, qPow_zero, one_mul, one_mul]

lemma jTheta_zero_one {Q : ℤ} (hQ : 0 < Q) : jTheta 1 0 Q hQ = 0 := by
  have h := jTheta_neg (s := 1) (by decide) 0 hQ
  simp only [neg_zero, zC_one, qPow_zero, mul_one, neg_mul, one_mul] at h
  have h2 : (2 : LSQ) * jTheta 1 0 Q hQ = 0 := by linear_combination h
  have h2ne : (2 : LSQ) ≠ 0 := by
    have : (2 : LSQ) = zC 2 := rfl
    rw [this]; exact zC_ne_zero (by decide)
  exact (mul_eq_zero.mp h2).resolve_left h2ne

lemma coeff_zero_jTheta_of_between {s a Q : ℤ} (ha0 : 0 < a) (haQ : a < Q) :
    (jTheta s a Q (by omega)).coeff 0 = 1 := by
  have hQ : 0 < Q := by omega
  unfold jTheta
  have hpos : ∀ n : ℤ, n ≠ 0 → 0 < jExp Q a n := by
    intro n hn
    unfold jExp
    have h2 := two_mul_div_two_mul_pred n
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have h1 : 0 ≤ (n + 1) * (n * Q) :=
        mul_nonneg_of_nonpos_of_nonpos (by omega) (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega))
      nlinarith
    · have h1 : 0 ≤ (n - 1) * (n * Q) :=
        mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
      nlinarith
  rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta s a hQ) (M := 0) (fun n hn ↦
    coeff_zSignPow_qPow_eq_zero n (by have := hpos n (by omega); omega))]
  simp [jExp]

lemma coeff_zero_jTheta_neg_zero {Q : ℤ} (hQ : 0 < Q) :
    (jTheta (-1) 0 Q hQ).coeff 0 = 2 := by
  unfold jTheta
  have hpos : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → 0 < jExp Q 0 n := by
    intro n hn0 hn1
    unfold jExp
    have h2 := two_mul_div_two_mul_pred n
    rcases lt_or_gt_of_ne hn0 with hlt | hgt
    · have h1 : 0 < n * (n - 1) := mul_pos_of_neg_of_neg hlt (by omega)
      have h3 : 0 < n * (n - 1) / 2 := by omega
      have h4 : 0 < Q * (n * (n - 1) / 2) := mul_pos hQ h3
      omega
    · have h1 : 0 < n * (n - 1) := mul_pos hgt (by omega)
      have h3 : 0 < n * (n - 1) / 2 := by omega
      have h4 : 0 < Q * (n * (n - 1) / 2) := mul_pos hQ h3
      omega
  rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta (-1) 0 hQ) (M := 1) (fun n hn ↦
    coeff_zSignPow_qPow_eq_zero n (by have := hpos n (by omega) (by omega); omega))]
  have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [Nat.cast_one, hIcc]
  have hm1 : jExp Q 0 (-1) = Q := by unfold jExp; norm_num
  have h0 : jExp Q 0 0 = 0 := by unfold jExp; norm_num
  have h1 : jExp Q 0 1 = 0 := by unfold jExp; norm_num
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hm1, h0, h1, coeff_zSignPow_qPow_eq_zero (-1) (by omega),
    coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow]
  norm_num

lemma jTheta_ne_zero {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (h : ¬ (s = 1 ∧ Q ∣ a)) : jTheta s a Q hQ ≠ 0 := by
  set r := a % Q
  set k := a / Q
  have ha : a = r + k * Q := by
    have := Int.mul_ediv_add_emod a Q
    linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg a (by omega)
  have hrQ : r < Q := Int.emod_lt_of_pos a hQ
  rw [ha, jTheta_shift_mul hs r k hQ]
  refine mul_ne_zero (mul_ne_zero (zSignPow_ne_zero (by ring_nf; exact hs) k) (qPow_ne_zero _)) ?_
  by_cases hr : r = 0
  · rw [hr]
    have hs_neg : s = -1 := by
      have hdiv : Q ∣ a := by rw [ha, hr, zero_add]; exact dvd_mul_left Q k
      have hs1 : s ≠ 1 := fun hs1 ↦ h ⟨hs1, hdiv⟩
      have : (s - 1) * (s + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h' | h' <;> omega
    rw [hs_neg]
    intro hz
    have hc := congrArg (fun f : LSQ ↦ f.coeff 0) hz
    rw [coeff_zero_jTheta_neg_zero hQ, HahnSeries.coeff_zero] at hc
    norm_num at hc
  · intro hz
    have hc := congrArg (fun f : LSQ ↦ f.coeff 0) hz
    rw [coeff_zero_jTheta_of_between (by omega) hrQ, HahnSeries.coeff_zero] at hc
    norm_num at hc

/-! ### Section 2: Bridges to `fTheta`, `eulerProdPow`, `ramanujanPhi`, and `ramanujanPsi` -/

lemma jTheta_one_eq_toLSQ_fTheta {a Q : ℕ} (ha0 : 0 < a) (haQ : a < Q) :
    jTheta 1 (a : ℤ) (Q : ℤ) (by omega) =
      toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ a)) (-((X : ℤ⟦X⟧) ^ (Q - a)))) := by
  have hQ : (0 : ℤ) < Q := by omega
  have hmul : (-((X : ℤ⟦X⟧) ^ a)) * (-((X : ℤ⟦X⟧) ^ (Q - a))) = (X : ℤ⟦X⟧) ^ Q := by
    rw [neg_mul_neg, ← pow_add, Nat.add_sub_cancel' (le_of_lt haQ)]
  have hf : fTheta (-((X : ℤ⟦X⟧) ^ a)) (-((X : ℤ⟦X⟧) ^ (Q - a))) = jtpPowSeries ℤ Q a := by
    unfold fTheta
    rw [hmul, neg_neg, neg_neg, show qPochhammerInf ((X : ℤ⟦X⟧) ^ Q) (X ^ Q) = eulerProdPow ℤ Q from rfl,
      ← jacobi_triple_product_pow ℤ ha0 haQ]
    ring
  rw [hf, jtpPowSeries_eq_psBilateralSum ℤ ha0 haQ]
  have hvan : ∀ (m : ℤ) (d : ℕ), d < m.natAbs →
      (((m.negOnePow : ℤ) : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ jtpPowExp Q a m).coeff d = 0 := by
    intro m d hd
    have hle : m.natAbs ≤ jtpPowExp Q a m := by
      have h1 := jtpPowExp_cast ha0 haQ m
      have h2 := two_mul_triInt m
      cases m with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at h1 h2 ⊢
        by_cases hn : n = 0
        · subst hn; exact Nat.zero_le _
        · have ht1 : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) * Q :=
            mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
          have ht2 : (0 : ℤ) ≤ (n : ℤ) * ((Q : ℤ) - a - 1) :=
            mul_nonneg (by omega) (by omega)
          zify; nlinarith
      | negSucc n =>
        simp only [Int.natAbs_negSucc]
        have hneg : (Int.negSucc n : ℤ) = -((n : ℤ) + 1) := Int.negSucc_eq n
        rw [hneg] at h1 h2
        have ht1 : (0 : ℤ) ≤ ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * Q :=
          mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
        have ht2 : (0 : ℤ) ≤ ((n : ℤ) + 1) * ((a : ℤ) - 1) :=
          mul_nonneg (by omega) (by omega)
        zify; rw [hneg]; nlinarith
    rw [PowerSeries.coeff_intCast_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  obtain ⟨hsum, hbridge⟩ := toLSQ_psBilateralSum hvan
  rw [hbridge]
  unfold jTheta
  rw [← lsSum_neg_idx (isSummableLS_jTheta 1 (a : ℤ) hQ)]
  refine lsSum_congr _ _ fun m ↦ ?_
  have hexp : jExp (Q : ℤ) (a : ℤ) (-m) = (jtpPowExp Q a m : ℤ) := by
    have h1 := jtpPowExp_cast ha0 haQ m
    have h2 := two_mul_triInt m
    have h3 := two_mul_div_two_mul_pred (-m)
    unfold jExp
    have h4 : (-m) * (-m - 1) = m * (m + 1) := by ring
    have hdiv : (-m) * (-m - 1) / 2 = (triInt m : ℤ) := by omega
    rw [hdiv]; linarith
  rw [hexp, map_mul, toLSQ_X_pow, toLSQ_intCast]
  congr 1
  unfold zSignPow
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmod : (-m) % 2 = 0 := by omega
    rw [ite_eq_left hmod, hk, show k + k = 2 * k by ring, Int.negOnePow_even _ ⟨k, by ring⟩]
    simp [zC]
  · have hmod : (-m) % 2 ≠ 0 := by omega
    rw [ite_eq_right hmod, hk, Int.negOnePow_odd _ ⟨k, rfl⟩]
    simp [zC]

lemma jTheta_neg_one_eq_toLSQ_fTheta {a Q : ℕ} (ha0 : 0 < a) (haQ : a < Q) :
    jTheta (-1) (a : ℤ) (Q : ℤ) (by omega) =
      toLSQ (fTheta ((X : ℤ⟦X⟧) ^ a) ((X : ℤ⟦X⟧) ^ (Q - a))) := by
  have hQ : (0 : ℤ) < Q := by omega
  rw [jacobi_triple_product_pos_pow ℤ ha0 haQ]
  unfold jtpPosPowSeries
  have hvan : ∀ (m : ℤ) (d : ℕ), d < m.natAbs → ((X : ℤ⟦X⟧) ^ jtpPowExp Q a m).coeff d = 0 := by
    intro m d hd
    have hle : m.natAbs ≤ jtpPowExp Q a m := by
      have h1 := jtpPowExp_cast ha0 haQ m
      have h2 := two_mul_triInt m
      cases m with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at h1 h2 ⊢
        by_cases hn : n = 0
        · subst hn; exact Nat.zero_le _
        · have ht1 : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) * Q :=
            mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
          have ht2 : (0 : ℤ) ≤ (n : ℤ) * ((Q : ℤ) - a - 1) :=
            mul_nonneg (by omega) (by omega)
          zify; nlinarith
      | negSucc n =>
        simp only [Int.natAbs_negSucc]
        have hneg : (Int.negSucc n : ℤ) = -((n : ℤ) + 1) := Int.negSucc_eq n
        rw [hneg] at h1 h2
        have ht1 : (0 : ℤ) ≤ ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * Q :=
          mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
        have ht2 : (0 : ℤ) ≤ ((n : ℤ) + 1) * ((a : ℤ) - 1) :=
          mul_nonneg (by omega) (by omega)
        zify; rw [hneg]; nlinarith
    simp [PowerSeries.coeff_X_pow, show d ≠ jtpPowExp Q a m by omega]
  obtain ⟨hsum, hbridge⟩ := toLSQ_psBilateralSum hvan
  rw [hbridge]
  unfold jTheta
  rw [← lsSum_neg_idx (isSummableLS_jTheta (-1) (a : ℤ) hQ)]
  refine lsSum_congr _ _ fun m ↦ ?_
  have hexp : jExp (Q : ℤ) (a : ℤ) (-m) = (jtpPowExp Q a m : ℤ) := by
    have h1 := jtpPowExp_cast ha0 haQ m
    have h2 := two_mul_triInt m
    have h3 := two_mul_div_two_mul_pred (-m)
    unfold jExp
    have h4 : (-m) * (-m - 1) = m * (m + 1) := by ring
    have hdiv : (-m) * (-m - 1) / 2 = (triInt m : ℤ) := by omega
    rw [hdiv]; linarith
  rw [hexp, neg_neg, zSignPow_one_base, one_mul, toLSQ_X_pow]

lemma jTheta_euler {k : ℕ} (hk : 0 < k) :
    jTheta 1 (k : ℤ) (3 * (k : ℤ)) (by omega) = toLSQ (eulerProdPow ℤ k) := by
  have hk3 : k < 3 * k := by omega
  have h1 : jTheta 1 (k : ℤ) (3 * (k : ℤ)) (by omega) =
      toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ k)) (-((X : ℤ⟦X⟧) ^ (3 * k - k)))) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using jTheta_one_eq_toLSQ_fTheta hk hk3
  rw [h1]
  congr 1
  unfold fTheta eulerProdPow
  have hmul : (-((X : ℤ⟦X⟧) ^ k)) * (-((X : ℤ⟦X⟧) ^ (3 * k - k))) = (X : ℤ⟦X⟧) ^ (3 * k) := by
    rw [neg_mul_neg, ← pow_add, Nat.add_sub_cancel' (le_of_lt hk3)]
  rw [hmul, neg_neg, neg_neg, show 3 * k - k = 2 * k by omega]
  have hprod : qPochhammerInf ((X : ℤ⟦X⟧) ^ k) (X ^ (3 * k)) *
      qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * k)) (X ^ (3 * k)) *
      qPochhammerInf ((X : ℤ⟦X⟧) ^ (3 * k)) (X ^ (3 * k)) =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ k) (X ^ k) := by
    have hfin : ∀ N : ℕ,
        qPochhammer ((X : ℤ⟦X⟧) ^ k) (X ^ (3 * k)) N *
          qPochhammer ((X : ℤ⟦X⟧) ^ (2 * k)) (X ^ (3 * k)) N *
          qPochhammer ((X : ℤ⟦X⟧) ^ (3 * k)) (X ^ (3 * k)) N =
        qPochhammer ((X : ℤ⟦X⟧) ^ k) (X ^ k) (3 * N) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [qPochhammer_succ, qPochhammer_succ, qPochhammer_succ,
          show 3 * (N + 1) = 3 * N + 3 by omega,
          qPochhammer_succ, qPochhammer_succ, qPochhammer_succ]
        have h1' : (X : ℤ⟦X⟧) ^ k * ((X : ℤ⟦X⟧) ^ (3 * k)) ^ N = (X : ℤ⟦X⟧) ^ k * ((X : ℤ⟦X⟧) ^ k) ^ (3 * N) := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
        have h2' : (X : ℤ⟦X⟧) ^ (2 * k) * ((X : ℤ⟦X⟧) ^ (3 * k)) ^ N =
            (X : ℤ⟦X⟧) ^ k * ((X : ℤ⟦X⟧) ^ k) ^ (3 * N + 1) := by
          rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]; congr 1; ring
        have h3' : (X : ℤ⟦X⟧) ^ (3 * k) * ((X : ℤ⟦X⟧) ^ (3 * k)) ^ N =
            (X : ℤ⟦X⟧) ^ k * ((X : ℤ⟦X⟧) ^ k) ^ (3 * N + 2) := by
          rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]; congr 1; ring
        rw [h1', h2', h3']
        linear_combination (1 - (X : ℤ⟦X⟧) ^ k * ((X : ℤ⟦X⟧) ^ k) ^ (3 * N)) *
          (1 - (X : ℤ⟦X⟧) ^ k * ((X : ℤ⟦X⟧) ^ k) ^ (3 * N + 1)) *
          (1 - (X : ℤ⟦X⟧) ^ k * ((X : ℤ⟦X⟧) ^ k) ^ (3 * N + 2)) * ih
    ext d
    have hq1 : ((X : ℤ⟦X⟧) ^ k).constantCoeff = 0 := by simp [show k ≠ 0 by omega]
    have hq3 : ((X : ℤ⟦X⟧) ^ (3 * k)).constantCoeff = 0 := by simp [show 3 * k ≠ 0 by omega]
    have hlim : ∀ n : ℕ, d < n →
        (qPochhammerInf ((X : ℤ⟦X⟧) ^ k) (X ^ (3 * k)) *
          qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * k)) (X ^ (3 * k)) *
          qPochhammerInf ((X : ℤ⟦X⟧) ^ (3 * k)) (X ^ (3 * k))).coeff d =
        (qPochhammer ((X : ℤ⟦X⟧) ^ k) (X ^ (3 * k)) n *
          qPochhammer ((X : ℤ⟦X⟧) ^ (2 * k)) (X ^ (3 * k)) n *
          qPochhammer ((X : ℤ⟦X⟧) ^ (3 * k)) (X ^ (3 * k)) n).coeff d := by
      intro n hn
      have hc1 : ∀ j ≤ d, (qPochhammerInf ((X : ℤ⟦X⟧) ^ k) (X ^ (3 * k))).coeff j =
          (qPochhammer ((X : ℤ⟦X⟧) ^ k) (X ^ (3 * k)) n).coeff j := fun j hj ↦
        (coeff_qPochhammer_eq_coeff_qPochhammerInf hq3 (by omega)).symm
      have hc2 : ∀ j ≤ d, (qPochhammerInf ((X : ℤ⟦X⟧) ^ (2 * k)) (X ^ (3 * k))).coeff j =
          (qPochhammer ((X : ℤ⟦X⟧) ^ (2 * k)) (X ^ (3 * k)) n).coeff j := fun j hj ↦
        (coeff_qPochhammer_eq_coeff_qPochhammerInf hq3 (by omega)).symm
      have hc3 : ∀ j ≤ d, (qPochhammerInf ((X : ℤ⟦X⟧) ^ (3 * k)) (X ^ (3 * k))).coeff j =
          (qPochhammer ((X : ℤ⟦X⟧) ^ (3 * k)) (X ^ (3 * k)) n).coeff j := fun j hj ↦
        (coeff_qPochhammer_eq_coeff_qPochhammerInf hq3 (by omega)).symm
      simp only [PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy ↦ ?_
      have hle1 : xy.1 ≤ d := (HasAntidiagonal.mem_antidiagonal.mp hxy) ▸ Nat.le_add_right _ _
      have hle2 : xy.2 ≤ d := (HasAntidiagonal.mem_antidiagonal.mp hxy) ▸ Nat.le_add_left _ _
      rw [hc3 xy.2 hle2]
      congr 1
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      have hu : uv.1 ≤ d := by
        have := HasAntidiagonal.mem_antidiagonal.mp huv; omega
      have hv : uv.2 ≤ d := by
        have := HasAntidiagonal.mem_antidiagonal.mp huv; omega
      rw [hc1 uv.1 hu, hc2 uv.2 hv]
    rw [hlim (d + 1) (Nat.lt_succ_self d), hfin (d + 1),
      coeff_qPochhammer_eq_coeff_qPochhammerInf hq1 (by omega)]
  exact hprod

lemma jTheta_phi_pos {k : ℕ} (hk : 0 < k) :
    jTheta (-1) (k : ℤ) (2 * (k : ℤ)) (by omega) =
      toLSQ ((ramanujanPhi ℤ).expand k (by omega)) := by
  have hQ : (0 : ℤ) < 2 * k := by omega
  ext d
  unfold jTheta
  have hker : ∀ n : ℤ, jExp (2 * (k : ℤ)) (k : ℤ) n = (k : ℤ) * (n * n) := by
    intro n
    unfold jExp
    have h2 := two_mul_div_two_mul_pred n
    nlinarith
  have hM : ∀ n : ℤ, d.natAbs + 1 < n.natAbs →
      (zSignPow (-(-1 : ℤ)) n * qPow (jExp (2 * (k : ℤ)) (k : ℤ) n)).coeff d = 0 := by
    intro n hn
    rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, ite_eq_right]
    have hna : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by
      cases n <;> simp [Int.negSucc_eq]
    have : d < (k : ℤ) * (n * n) := by
      rw [← hna]
      have h1 : (d.natAbs : ℤ) + 2 ≤ (n.natAbs : ℤ) := by omega
      have h2 : (1 : ℤ) ≤ (k : ℤ) := by omega
      have h3 : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      nlinarith
    omega
  rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta (-1) (k : ℤ) hQ) hM]
  cases d with
  | negSucc m =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero m)]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, ite_eq_right]
    have : 0 ≤ (k : ℤ) * (n * n) := mul_nonneg (by omega) (mul_self_nonneg n)
    omega
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    rw [coeff_toLSQ_ofNat]
    by_cases hdiv : k ∣ m
    · obtain ⟨r, rfl⟩ := hdiv
      rw [PowerSeries.coeff_expand_mul]
      have hphi := ramanujanPhi_eq_psBilateralSum ℤ
      rw [hphi, coeff_psBilateralSum_eq_Icc (fun n s hs ↦ by
        rw [PowerSeries.coeff_X_pow, ite_eq_right]
        have hsq : n.natAbs ≤ n.natAbs * n.natAbs := Nat.le_mul_self _
        omega) (N := (k * r) + 1) (by nlinarith), map_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, PowerSeries.coeff_X_pow]
      have hnn : (n * n : ℤ) = ((n.natAbs * n.natAbs : ℕ) : ℤ) := by
        cases n <;> simp [Int.negSucc_eq]
      rw [hnn]
      by_cases heq : r = n.natAbs * n.natAbs
      · rw [ite_eq_left heq, ite_eq_left (by rw [heq]; push_cast; rfl), Int.cast_one]
      · have hne : (k : ℤ) * ((n.natAbs * n.natAbs : ℕ) : ℤ) ≠ ((k * r : ℕ) : ℤ) := by
          push_cast; intro h; exact heq (by nlinarith)
        rw [ite_eq_right heq, ite_eq_right hne, Int.cast_zero]
    · rw [PowerSeries.coeff_expand_of_not_dvd k (by omega) (ramanujanPhi ℤ) hdiv, Int.cast_zero]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [neg_neg, zSignPow_one_base, one_mul, hker n, coeff_qPow, ite_eq_right]
      intro heq
      apply hdiv
      have hnn : (n * n : ℤ) = ((n.natAbs * n.natAbs : ℕ) : ℤ) := by
        cases n <;> simp [Int.negSucc_eq]
      rw [hnn] at heq
      exact ⟨n.natAbs * n.natAbs, by exact_mod_cast heq.symm⟩

lemma jTheta_phi_neg {k : ℕ} (hk : 0 < k) :
    jTheta 1 (k : ℤ) (2 * (k : ℤ)) (by omega) =
      toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand k (by omega)) := by
  have hQ : (0 : ℤ) < 2 * k := by omega
  ext d
  unfold jTheta
  have hker : ∀ n : ℤ, jExp (2 * (k : ℤ)) (k : ℤ) n = (k : ℤ) * (n * n) := by
    intro n
    unfold jExp
    have h2 := two_mul_div_two_mul_pred n
    nlinarith
  have hM : ∀ n : ℤ, d.natAbs + 1 < n.natAbs →
      (zSignPow (-1 : ℤ) n * qPow (jExp (2 * (k : ℤ)) (k : ℤ) n)).coeff d = 0 := by
    intro n hn
    refine coeff_zSignPow_qPow_eq_zero n ?_
    rw [hker n]
    have hna : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by
      cases n <;> simp [Int.negSucc_eq]
    have : d < (k : ℤ) * (n * n) := by
      rw [← hna]
      have h1 : (d.natAbs : ℤ) + 2 ≤ (n.natAbs : ℤ) := by omega
      have h2 : (1 : ℤ) ≤ (k : ℤ) := by omega
      have h3 : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      nlinarith
    omega
  rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta 1 (k : ℤ) hQ) hM]
  cases d with
  | negSucc m =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero m)]
    refine Finset.sum_eq_zero fun n _ ↦ coeff_zSignPow_qPow_eq_zero n ?_
    rw [hker n]
    have : 0 ≤ (k : ℤ) * (n * n) := mul_nonneg (by omega) (mul_self_nonneg n)
    omega
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    rw [coeff_toLSQ_ofNat]
    by_cases hdiv : k ∣ m
    · obtain ⟨r, rfl⟩ := hdiv
      rw [PowerSeries.coeff_expand_mul, coeff_negSubst]
      have hphi := ramanujanPhi_eq_psBilateralSum ℤ
      rw [hphi, coeff_psBilateralSum_eq_Icc (fun n s hs ↦ by
        rw [PowerSeries.coeff_X_pow, ite_eq_right]
        have hsq : n.natAbs ≤ n.natAbs * n.natAbs := Nat.le_mul_self _
        omega) (N := (k * r) + 1) (by nlinarith), map_sum, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [coeff_zSignPow_mul, hker n, coeff_qPow, PowerSeries.coeff_X_pow]
      have hnn : (n * n : ℤ) = ((n.natAbs * n.natAbs : ℕ) : ℤ) := by
        cases n <;> simp [Int.negSucc_eq]
      rw [hnn]
      by_cases heq : r = n.natAbs * n.natAbs
      · have hqeq : (k : ℤ) * ((n.natAbs * n.natAbs : ℕ) : ℤ) = ((k * r : ℕ) : ℤ) := by
          rw [heq]; push_cast; rfl
        rw [show (if (k : ℤ) * ((n.natAbs * n.natAbs : ℕ) : ℤ) = ((k * r : ℕ) : ℤ) then (1 : ℚ) else 0) = 1
              from ite_eq_left hqeq,
            show (if r = n.natAbs * n.natAbs then (1 : ℤ) else 0) = 1 from ite_eq_left heq,
            mul_one, mul_one]
        subst heq
        have hpar : (n.natAbs * n.natAbs) % 2 = 0 ↔ n % 2 = 0 := by
          cases n with
          | ofNat a =>
            simp only [Int.natAbs_natCast, Int.ofNat_eq_natCast]
            rcases Nat.even_or_odd a with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · have hsq : (t + t) * (t + t) = 2 * (2 * t * t) := by ring
              omega
            · have hsq : (2 * t + 1) * (2 * t + 1) = 2 * (2 * t * t + 2 * t) + 1 := by ring
              omega
          | negSucc a =>
            rw [Int.natAbs_negSucc, Int.negSucc_eq, Nat.succ_eq_add_one]
            rcases Nat.even_or_odd a with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · have hsq : (t + t + 1) * (t + t + 1) = 2 * (2 * t * t + 2 * t) + 1 := by ring
              rw [hsq]; omega
            · have hsq : (2 * t + 1 + 1) * (2 * t + 1 + 1) = 2 * (2 * (t + 1) * (t + 1)) := by ring
              rw [hsq]; omega
        split_ifs with h1
        · have hev : Even (n.natAbs * n.natAbs) := Nat.even_iff.mpr (hpar.mpr h1)
          simp [hev.neg_one_pow]
        · have hodd : Odd (n.natAbs * n.natAbs) := Nat.odd_iff.mpr (by
            have : (n.natAbs * n.natAbs) % 2 ≠ 0 := fun hc ↦ h1 (hpar.mp hc); omega)
          simp [hodd.neg_one_pow]
      · have hne : (k : ℤ) * ((n.natAbs * n.natAbs : ℕ) : ℤ) ≠ ((k * r : ℕ) : ℤ) := by
          push_cast; intro h; exact heq (by nlinarith)
        rw [show (if (k : ℤ) * ((n.natAbs * n.natAbs : ℕ) : ℤ) = ((k * r : ℕ) : ℤ) then (1 : ℚ) else 0) = 0
              from ite_eq_right hne,
            show (if r = n.natAbs * n.natAbs then (1 : ℤ) else 0) = 0 from ite_eq_right heq,
            mul_zero, mul_zero, Int.cast_zero]
    · rw [PowerSeries.coeff_expand_of_not_dvd k (by omega) (negSubst ℤ (ramanujanPhi ℤ)) hdiv,
        Int.cast_zero]
      refine Finset.sum_eq_zero fun n _ ↦ coeff_zSignPow_qPow_eq_zero n ?_
      rw [hker n]
      intro heq
      apply hdiv
      have hnn : (n * n : ℤ) = ((n.natAbs * n.natAbs : ℕ) : ℤ) := by
        cases n <;> simp [Int.negSucc_eq]
      rw [hnn] at heq
      exact ⟨n.natAbs * n.natAbs, by exact_mod_cast heq.symm⟩

/-! ### Section 3: Schröter's 2-Term Theta Identity and Determinant -/

private lemma coeff_jTheta_mul_eq_double_sum
    (sA aA QA : ℤ) (hQA : 0 < QA) (sB aB QB : ℤ) (hQB : 0 < QB)
    (BA BB : ℤ) (CA CB : ℕ)
    (hA : ∀ n, BA ≤ jExp QA aA n ∧ ∀ e < (n.natAbs : ℤ) - CA, e < jExp QA aA n)
    (hB : ∀ n, BB ≤ jExp QB aB n ∧ ∀ e < (n.natAbs : ℤ) - CB, e < jExp QB aB n)
    (L : ℕ) (e : ℤ) (hL : e.natAbs + BA.natAbs + BB.natAbs + CA + CB + 2 ≤ L) :
    (jTheta sA aA QA hQA * jTheta sB aB QB hQB).coeff e =
      ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        if jExp QA aA m + jExp QB aB n = e then
          (if m % 2 = 0 then (1 : ℚ) else (-sA : ℚ)) * (if n % 2 = 0 then (1 : ℚ) else (-sB : ℚ))
        else 0 := by
  have hlowA : ∀ k < BA, (jTheta sA aA QA hQA).coeff k = 0 := fun k hk ↦ by
    unfold jTheta
    rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta sA aA hQA) (M := 0) (fun m _ ↦
      coeff_zSignPow_qPow_eq_zero m (by have := (hA m).1; omega))]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    exact coeff_zSignPow_qPow_eq_zero 0 (by have := (hA 0).1; omega)
  have hlowB : ∀ k < BB, (jTheta sB aB QB hQB).coeff k = 0 := fun k hk ↦ by
    unfold jTheta
    rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta sB aB hQB) (M := 0) (fun n _ ↦
      coeff_zSignPow_qPow_eq_zero n (by have := (hB n).1; omega))]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    exact coeff_zSignPow_qPow_eq_zero 0 (by have := (hB 0).1; omega)
  rw [coeff_mul_eq_sum_Icc _ _ hlowA hlowB e]
  have hrew : ∑ k ∈ Finset.Icc BA (e - BB),
      (jTheta sA aA QA hQA).coeff k * (jTheta sB aB QB hQB).coeff (e - k) =
      ∑ k ∈ Finset.Icc BA (e - BB),
        (∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (zSignPow (-sA) m * qPow (jExp QA aA m)).coeff k) *
        (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (zSignPow (-sB) n * qPow (jExp QB aB n)).coeff (e - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    congr 1
    · exact coeff_lsSum_eq_Icc (isSummableLS_jTheta sA aA hQA) (M := L) fun m hm ↦
        coeff_zSignPow_qPow_eq_zero m (by have := (hA m).2 k (by omega); omega)
    · exact coeff_lsSum_eq_Icc (isSummableLS_jTheta sB aB hQB) (M := L) fun n hn ↦
        coeff_zSignPow_qPow_eq_zero n (by have := (hB n).2 (e - k) (by omega); omega)
  rw [hrew]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hsum : jExp QA aA m + jExp QB aB n = e
  · rw [ite_eq_left hsum]
    have hmem : jExp QA aA m ∈ Finset.Icc BA (e - BB) := by
      simp only [Finset.mem_Icc]
      have := (hA m).1; have := (hB n).1; omega
    rw [Finset.sum_eq_single (jExp QA aA m)]
    · rw [coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow, coeff_qPow,
        show (if jExp QA aA m = jExp QA aA m then (1 : ℚ) else 0) = 1 from ite_eq_left rfl,
        show (if jExp QB aB n = e - jExp QA aA m then (1 : ℚ) else 0) = 1
          from ite_eq_left (by omega)]
      simp only [mul_one, Int.cast_neg]
    · intro k _ hne
      rw [coeff_zSignPow_qPow_eq_zero m (Ne.symm hne), zero_mul]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hsum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : jExp QA aA m = k
    · rw [coeff_zSignPow_qPow_eq_zero n (by omega), mul_zero]
    · rw [coeff_zSignPow_qPow_eq_zero m h1, zero_mul]

private lemma schroeter_even_sum
    {s₁ s₂ : ℤ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (a b Q d Ba Bb : ℤ) (Ca Cb M : ℕ)
    (hBa : ∀ n, Ba ≤ jExp Q a n ∧ ∀ e < (n.natAbs : ℤ) - Ca, e < jExp Q a n)
    (hBb : ∀ n, Bb ≤ jExp Q b n ∧ ∀ e < (n.natAbs : ℤ) - Cb, e < jExp Q b n)
    (hM1 : d.natAbs + Bb.natAbs + Ca + 1 ≤ M)
    (hM2 : d.natAbs + Ba.natAbs + Cb + 1 ≤ M) :
    ∑ p ∈ (Finset.Icc (-(2 * (M : ℤ) + 3)) (2 * (M : ℤ) + 3) ×ˢ
            Finset.Icc (-(2 * (M : ℤ) + 3)) (2 * (M : ℤ) + 3)).filter (fun p ↦ (p.1 + p.2) % 2 = 0),
      (if jExp Q a p.1 + jExp Q b p.2 = d then
        (if p.1 % 2 = 0 then (1 : ℚ) else (-s₁ : ℚ)) * (if p.2 % 2 = 0 then (1 : ℚ) else (-s₂ : ℚ))
      else 0) =
    ∑ uv ∈ Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1) ×ˢ Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1),
      (if jExp (2 * Q) (a + b) uv.1 + jExp (2 * Q) (Q + a - b) uv.2 = d then
        (if uv.1 % 2 = 0 then (1 : ℚ) else (- -(s₁ * s₂) : ℚ)) *
          (if uv.2 % 2 = 0 then (1 : ℚ) else (- -(s₁ * s₂) : ℚ))
      else 0) := by
  let φ : ℤ × ℤ → ℤ × ℤ := fun uv ↦ (uv.1 + uv.2, uv.1 - uv.2)
  have hsub : (Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1) ×ˢ
      Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1)).image φ ⊆
      (Finset.Icc (-(2 * (M : ℤ) + 3)) (2 * (M : ℤ) + 3) ×ˢ
        Finset.Icc (-(2 * (M : ℤ) + 3)) (2 * (M : ℤ) + 3)).filter (fun p ↦ (p.1 + p.2) % 2 = 0) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨uv, huv, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, φ] at huv ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun uv₁ _ uv₂ _ h ↦ by simp only [φ, Prod.mk.injEq] at h; ext <;> omega)]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    have hexp : jExp (2 * Q) (a + b) uv.1 + jExp (2 * Q) (Q + a - b) uv.2 =
        jExp Q a (uv.1 + uv.2) + jExp Q b (uv.1 - uv.2) := by
      unfold jExp
      have h1 := two_mul_div_two_mul_pred uv.1
      have h2 := two_mul_div_two_mul_pred uv.2
      have h3 := two_mul_div_two_mul_pred (uv.1 + uv.2)
      have h4 := two_mul_div_two_mul_pred (uv.1 - uv.2)
      have hmul2 : 2 * (2 * Q * (uv.1 * (uv.1 - 1) / 2) + (a + b) * uv.1 +
          (2 * Q * (uv.2 * (uv.2 - 1) / 2) + (Q + a - b) * uv.2)) =
          2 * (Q * ((uv.1 + uv.2) * (uv.1 + uv.2 - 1) / 2) + a * (uv.1 + uv.2) +
          (Q * ((uv.1 - uv.2) * (uv.1 - uv.2 - 1) / 2) + b * (uv.1 - uv.2))) := by
        linear_combination 2 * Q * h1 + 2 * Q * h2 - Q * h3 - Q * h4
      omega
    simp only [φ]
    rw [hexp]
    by_cases hcond : jExp Q a (uv.1 + uv.2) + jExp Q b (uv.1 - uv.2) = d
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      have hs1q : (s₁ : ℚ) * (s₁ : ℚ) = 1 := by exact_mod_cast (by rw [← sq]; exact hs₁ : s₁ * s₁ = 1)
      have hs2q : (s₂ : ℚ) * (s₂ : ℚ) = 1 := by exact_mod_cast (by rw [← sq]; exact hs₂ : s₂ * s₂ = 1)
      have hu : uv.1 % 2 = 0 ∨ uv.1 % 2 = 1 := by omega
      have hv : uv.2 % 2 = 0 ∨ uv.2 % 2 = 1 := by omega
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · simp [show (uv.1 + uv.2) % 2 = 0 by omega, show (uv.1 - uv.2) % 2 = 0 by omega, hu, hv]
      · simp [show (uv.1 + uv.2) % 2 ≠ 0 by omega, show (uv.1 - uv.2) % 2 ≠ 0 by omega, hu, hv]
      · simp [show (uv.1 + uv.2) % 2 ≠ 0 by omega, show (uv.1 - uv.2) % 2 ≠ 0 by omega, hu, hv]
      · simp [show (uv.1 + uv.2) % 2 = 0 by omega, show (uv.1 - uv.2) % 2 = 0 by omega, hu, hv]
        calc (1 : ℚ) = ((s₁ : ℚ) * s₁) * ((s₂ : ℚ) * s₂) := by rw [hs1q, hs2q, mul_one]
          _ = ((s₁ : ℚ) * s₂) * ((s₁ : ℚ) * s₂) := by ring
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  · intro p hp hnot
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    by_cases hcond : jExp Q a p.1 + jExp Q b p.2 = d
    · exfalso
      have h1 : p.1.natAbs ≤ M := by
        by_contra hgt
        have hb2 : Bb ≤ jExp Q b p.2 := (hBb p.2).1
        have hlt : d - jExp Q b p.2 < jExp Q a p.1 := (hBa p.1).2 (d - jExp Q b p.2) (by omega)
        omega
      have h2 : p.2.natAbs ≤ M := by
        by_contra hgt
        have ha1 : Ba ≤ jExp Q a p.1 := (hBa p.1).1
        have hlt : d - jExp Q a p.1 < jExp Q b p.2 := (hBb p.2).2 (d - jExp Q a p.1) (by omega)
        omega
      apply hnot
      refine Finset.mem_image.mpr ⟨((p.1 + p.2) / 2, (p.1 - p.2) / 2), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Icc]
        have h1' : -(M : ℤ) ≤ p.1 ∧ p.1 ≤ (M : ℤ) := by omega
        have h2' : -(M : ℤ) ≤ p.2 ∧ p.2 ≤ (M : ℤ) := by omega
        omega
      · ext <;> dsimp only [φ] <;> omega
    · rw [ite_eq_right hcond]

private lemma schroeter_odd_sum
    {s₁ s₂ : ℤ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (a b Q d Ba Bb : ℤ) (Ca Cb M : ℕ)
    (hBa : ∀ n, Ba ≤ jExp Q a n ∧ ∀ e < (n.natAbs : ℤ) - Ca, e < jExp Q a n)
    (hBb : ∀ n, Bb ≤ jExp Q b n ∧ ∀ e < (n.natAbs : ℤ) - Cb, e < jExp Q b n)
    (hM1 : d.natAbs + Bb.natAbs + Ca + 1 ≤ M)
    (hM2 : d.natAbs + Ba.natAbs + Cb + 1 ≤ M) :
    ∑ p ∈ (Finset.Icc (-(2 * (M : ℤ) + 3)) (2 * (M : ℤ) + 3) ×ˢ
            Finset.Icc (-(2 * (M : ℤ) + 3)) (2 * (M : ℤ) + 3)).filter (fun p ↦ (p.1 + p.2) % 2 ≠ 0),
      (if jExp Q a p.1 + jExp Q b p.2 = d then
        (if p.1 % 2 = 0 then (1 : ℚ) else (-s₁ : ℚ)) * (if p.2 % 2 = 0 then (1 : ℚ) else (-s₂ : ℚ))
      else 0) =
    ∑ uv ∈ Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1) ×ˢ Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1),
      ((-s₁ : ℚ) *
        if jExp (2 * Q) (Q + a + b) uv.1 + jExp (2 * Q) (a - b + 2 * Q) uv.2 = d - a then
          (if uv.1 % 2 = 0 then (1 : ℚ) else (- -(s₁ * s₂) : ℚ)) *
            (if uv.2 % 2 = 0 then (1 : ℚ) else (- -(s₁ * s₂) : ℚ))
        else 0) := by
  let ψ : ℤ × ℤ → ℤ × ℤ := fun uv ↦ (uv.1 + uv.2 + 1, uv.1 - uv.2)
  have hsub : (Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1) ×ˢ
      Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1)).image ψ ⊆
      (Finset.Icc (-(2 * (M : ℤ) + 3)) (2 * (M : ℤ) + 3) ×ˢ
        Finset.Icc (-(2 * (M : ℤ) + 3)) (2 * (M : ℤ) + 3)).filter (fun p ↦ (p.1 + p.2) % 2 ≠ 0) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨uv, huv, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ψ] at huv ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun uv₁ _ uv₂ _ h ↦ by simp only [ψ, Prod.mk.injEq] at h; ext <;> omega)]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    have hexp : jExp (2 * Q) (Q + a + b) uv.1 + jExp (2 * Q) (a - b + 2 * Q) uv.2 + a =
        jExp Q a (uv.1 + uv.2 + 1) + jExp Q b (uv.1 - uv.2) := by
      unfold jExp
      have h1 := two_mul_div_two_mul_pred uv.1
      have h2 := two_mul_div_two_mul_pred uv.2
      have h3 := two_mul_div_two_mul_pred (uv.1 + uv.2 + 1)
      have h4 := two_mul_div_two_mul_pred (uv.1 - uv.2)
      have hmul2 : 2 * (2 * Q * (uv.1 * (uv.1 - 1) / 2) + (Q + a + b) * uv.1 +
          (2 * Q * (uv.2 * (uv.2 - 1) / 2) + (a - b + 2 * Q) * uv.2) + a) =
          2 * (Q * ((uv.1 + uv.2 + 1) * (uv.1 + uv.2 + 1 - 1) / 2) + a * (uv.1 + uv.2 + 1) +
          (Q * ((uv.1 - uv.2) * (uv.1 - uv.2 - 1) / 2) + b * (uv.1 - uv.2))) := by
        linear_combination 2 * Q * h1 + 2 * Q * h2 - Q * h3 - Q * h4
      omega
    have hiff : jExp (2 * Q) (Q + a + b) uv.1 + jExp (2 * Q) (a - b + 2 * Q) uv.2 = d - a ↔
        jExp Q a (uv.1 + uv.2 + 1) + jExp Q b (uv.1 - uv.2) = d := by omega
    simp only [ψ]
    by_cases hcond : jExp Q a (uv.1 + uv.2 + 1) + jExp Q b (uv.1 - uv.2) = d
    · rw [ite_eq_left hcond, ite_eq_left (hiff.mpr hcond)]
      have hs1q : (s₁ : ℚ) * (s₁ : ℚ) = 1 := by exact_mod_cast (by rw [← sq]; exact hs₁ : s₁ * s₁ = 1)
      have hs2q : (s₂ : ℚ) * (s₂ : ℚ) = 1 := by exact_mod_cast (by rw [← sq]; exact hs₂ : s₂ * s₂ = 1)
      have hu : uv.1 % 2 = 0 ∨ uv.1 % 2 = 1 := by omega
      have hv : uv.2 % 2 = 0 ∨ uv.2 % 2 = 1 := by omega
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · simp [show (uv.1 + uv.2 + 1) % 2 ≠ 0 by omega, show (uv.1 - uv.2) % 2 = 0 by omega, hu, hv]
      · simp [show (uv.1 + uv.2 + 1) % 2 = 0 by omega, show (uv.1 - uv.2) % 2 ≠ 0 by omega, hu, hv]
        calc (s₂ : ℚ) = ((s₁ : ℚ) * s₁) * s₂ := by rw [hs1q]; ring
          _ = (s₁ : ℚ) * ((s₁ : ℚ) * s₂) := by ring
      · simp [show (uv.1 + uv.2 + 1) % 2 = 0 by omega, show (uv.1 - uv.2) % 2 ≠ 0 by omega, hu, hv]
        calc (s₂ : ℚ) = ((s₁ : ℚ) * s₁) * s₂ := by rw [hs1q]; ring
          _ = (s₁ : ℚ) * ((s₁ : ℚ) * s₂) := by ring
      · simp [show (uv.1 + uv.2 + 1) % 2 ≠ 0 by omega, show (uv.1 - uv.2) % 2 = 0 by omega, hu, hv]
        calc (s₁ : ℚ) = (s₁ : ℚ) * (((s₁ : ℚ) * s₁) * ((s₂ : ℚ) * s₂)) := by rw [hs1q, hs2q]; ring
          _ = (s₁ : ℚ) * (((s₁ : ℚ) * s₂) * ((s₁ : ℚ) * s₂)) := by ring
    · rw [ite_eq_right hcond, ite_eq_right (fun hc ↦ hcond (hiff.mp hc)), mul_zero]
  · intro p hp hnot
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    by_cases hcond : jExp Q a p.1 + jExp Q b p.2 = d
    · exfalso
      have h1 : p.1.natAbs ≤ M := by
        by_contra hgt
        have hb2 : Bb ≤ jExp Q b p.2 := (hBb p.2).1
        have hlt : d - jExp Q b p.2 < jExp Q a p.1 := (hBa p.1).2 (d - jExp Q b p.2) (by omega)
        omega
      have h2 : p.2.natAbs ≤ M := by
        by_contra hgt
        have ha1 : Ba ≤ jExp Q a p.1 := (hBa p.1).1
        have hlt : d - jExp Q a p.1 < jExp Q b p.2 := (hBb p.2).2 (d - jExp Q a p.1) (by omega)
        omega
      apply hnot
      refine Finset.mem_image.mpr ⟨((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Icc]
        have h1' : -(M : ℤ) ≤ p.1 ∧ p.1 ≤ (M : ℤ) := by omega
        have h2' : -(M : ℤ) ≤ p.2 ∧ p.2 ≤ (M : ℤ) := by omega
        omega
      · ext <;> dsimp only [ψ] <;> omega
    · rw [ite_eq_right hcond]

/-- **Schröter's 2-Term Theta Identity** over `LSQ`:
$$j(s_1 q^a; q^Q) \, j(s_2 q^b; q^Q) = j(-s_1 s_2 q^{a+b}; q^{2Q}) \, j(-s_1 s_2 q^{Q+a-b}; q^{2Q}) - s_2 q^b \, j(-s_1 s_2 q^{Q+a+b}; q^{2Q}) \, j(-s_1 s_2 q^{a-b}; q^{2Q}).$$ -/
theorem schroeter_identity {s₁ s₂ : ℤ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (a b : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta s₁ a Q hQ * jTheta s₂ b Q hQ =
      jTheta (-(s₁ * s₂)) (a + b) (2 * Q) (by omega) *
        jTheta (-(s₁ * s₂)) (Q + a - b) (2 * Q) (by omega) -
      zC s₂ * qPow b *
        jTheta (-(s₁ * s₂)) (Q + a + b) (2 * Q) (by omega) *
        jTheta (-(s₁ * s₂)) (a - b) (2 * Q) (by omega) := by
  have h2Q : 0 < 2 * Q := by omega
  have h12 : (s₁ * s₂) ^ 2 = 1 := by
    calc (s₁ * s₂) ^ 2 = s₁ ^ 2 * s₂ ^ 2 := by ring
      _ = 1 * 1 := by rw [hs₁, hs₂]
      _ = 1 := one_mul 1
  -- Rewrite the 2nd RHS term using jTheta_shift at (a - b) -> (2Q + a - b)
  have hshift_rhs :
      -zC s₂ * qPow b * jTheta (-(s₁ * s₂)) (a - b) (2 * Q) h2Q =
        -zC s₁ * qPow a * jTheta (-(s₁ * s₂)) (a - b + 2 * Q) (2 * Q) h2Q := by
    have hn12 : (-(s₁ * s₂)) ^ 2 = 1 := by
      calc (-(s₁ * s₂)) ^ 2 = (s₁ * s₂) ^ 2 := by ring
        _ = 1 := h12
    rw [jTheta_shift hn12 (a - b) h2Q]
    have hs1s1 : zC s₁ * zC s₁ = 1 := by rw [← zC_mul, ← sq, hs₁, zC_one]
    have hexp : a + -(a - b) = b := by ring
    calc -zC s₂ * qPow b * jTheta (-(s₁ * s₂)) (a - b) (2 * Q) h2Q
        = -((zC s₁ * zC s₁) * zC s₂) * qPow (a + -(a - b)) *
            jTheta (-(s₁ * s₂)) (a - b) (2 * Q) h2Q := by rw [hs1s1, one_mul, hexp]
      _ = -zC s₁ * qPow a * (-zC (-(s₁ * s₂)) * qPow (-(a - b)) *
            jTheta (-(s₁ * s₂)) (a - b) (2 * Q) h2Q) := by
          rw [zC_neg, zC_mul, qPow_add]; ring
  have hrhs_rew :
      jTheta (-(s₁ * s₂)) (a + b) (2 * Q) h2Q *
        jTheta (-(s₁ * s₂)) (Q + a - b) (2 * Q) h2Q -
      zC s₂ * qPow b *
        jTheta (-(s₁ * s₂)) (Q + a + b) (2 * Q) h2Q *
        jTheta (-(s₁ * s₂)) (a - b) (2 * Q) h2Q =
      jTheta (-(s₁ * s₂)) (a + b) (2 * Q) h2Q *
        jTheta (-(s₁ * s₂)) (Q + a - b) (2 * Q) h2Q +
      (-zC s₁ * qPow a) *
        jTheta (-(s₁ * s₂)) (Q + a + b) (2 * Q) h2Q *
        jTheta (-(s₁ * s₂)) (a - b + 2 * Q) (2 * Q) h2Q := by
    linear_combination jTheta (-(s₁ * s₂)) (Q + a + b) (2 * Q) h2Q * hshift_rhs
  rw [hrhs_rew]
  -- Compare coefficientwise at every d : ℤ via exact 2D parity bijection (m, n) ↔ (u+v, u-v) / (u+v+1, u-v)
  ext d
  obtain ⟨Ba, Ca, hBa⟩ := quad_exp_ge_linear hQ a
  obtain ⟨Bb, Cb, hBb⟩ := quad_exp_ge_linear hQ b
  obtain ⟨Be1, Ce1, hBe1⟩ := quad_exp_ge_linear h2Q (a + b)
  obtain ⟨Be2, Ce2, hBe2⟩ := quad_exp_ge_linear h2Q (Q + a - b)
  obtain ⟨Bo1, Co1, hBo1⟩ := quad_exp_ge_linear h2Q (Q + a + b)
  obtain ⟨Bo2, Co2, hBo2⟩ := quad_exp_ge_linear h2Q (a - b + 2 * Q)
  set M1 : ℕ := d.natAbs + Ba.natAbs + Bb.natAbs + Ca + Cb + 2
  set M2 : ℕ := d.natAbs + Be1.natAbs + Be2.natAbs + Ce1 + Ce2 + 2
  set M3 : ℕ := (d - a).natAbs + Bo1.natAbs + Bo2.natAbs + Co1 + Co2 + 2
  obtain ⟨M, hM1, hM2, hM3⟩ : ∃ M : ℕ, M1 ≤ M ∧ M2 ≤ M ∧ M3 ≤ M :=
    ⟨max M1 (max M2 M3), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hLHS := coeff_jTheta_mul_eq_double_sum s₁ a Q hQ s₂ b Q hQ Ba Bb Ca Cb hBa hBb (2 * M + 3) d
    (le_trans hM1 (by omega))
  have hE := coeff_jTheta_mul_eq_double_sum (-(s₁ * s₂)) (a + b) (2 * Q) h2Q (-(s₁ * s₂)) (Q + a - b) (2 * Q) h2Q
    Be1 Be2 Ce1 Ce2 hBe1 hBe2 (M + 1) d (le_trans hM2 (by omega))
  have hO := coeff_jTheta_mul_eq_double_sum (-(s₁ * s₂)) (Q + a + b) (2 * Q) h2Q (-(s₁ * s₂)) (a - b + 2 * Q) (2 * Q) h2Q
    Bo1 Bo2 Co1 Co2 hBo1 hBo2 (M + 1) (d - a) (le_trans hM3 (by omega))
  rw [HahnSeries.coeff_add, hLHS, hE,
    show (-zC s₁ * qPow a) * jTheta (-(s₁ * s₂)) (Q + a + b) (2 * Q) h2Q *
      jTheta (-(s₁ * s₂)) (a - b + 2 * Q) (2 * Q) h2Q =
      zC (-s₁) * (qPow a * (jTheta (-(s₁ * s₂)) (Q + a + b) (2 * Q) h2Q *
        jTheta (-(s₁ * s₂)) (a - b + 2 * Q) (2 * Q) h2Q)) by rw [zC_neg]; ring,
    coeff_zC_mul, coeff_qPow_mul, hO, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
  have hcast2 : ((2 * M + 3 : ℕ) : ℤ) = 2 * (M : ℤ) + 3 := by push_cast; ring
  have hcast1 : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by push_cast; ring
  rw [hcast2, hcast1]
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.Icc (-(2 * (M : ℤ) + 3)) (2 * (M : ℤ) + 3) ×ˢ
      Finset.Icc (-(2 * (M : ℤ) + 3)) (2 * (M : ℤ) + 3))
    (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0)]
  have hMa : d.natAbs + Bb.natAbs + Ca + 1 ≤ M :=
    le_trans (Nat.le_of_lt (by dsimp only [M1]; omega)) hM1
  have hMb : d.natAbs + Ba.natAbs + Cb + 1 ≤ M :=
    le_trans (Nat.le_of_lt (by dsimp only [M1]; omega)) hM1
  rw [schroeter_even_sum hs₁ hs₂ a b Q d Ba Bb Ca Cb M hBa hBb hMa hMb,
    schroeter_odd_sum hs₁ hs₂ a b Q d Ba Bb Ca Cb M hBa hBb hMa hMb]
  congr 1
  · refine Finset.sum_congr rfl fun uv _ ↦ ?_
    simp only [Int.cast_neg, Int.cast_mul]
  · refine Finset.sum_congr rfl fun uv _ ↦ ?_
    simp only [Int.cast_neg, Int.cast_mul]

/-- **Schröter Determinant Identity** for the degree-2 theta basis
`e₀(z) = j(-s₀ q^{a₀} z²; q^{2Q})`, `e₁(z) = z · j(-s₀ q^{Q+a₀} z²; q^{2Q})`:
$$e_0(z_1) e_1(z_2) - e_1(z_1) e_0(z_2) = s_1 q^{a_1} j(s_1 s_2 q^{a_2 - a_1}; q^Q) j(s_0 s_1 s_2 q^{a_0 + a_1 + a_2}; q^Q).$$ -/
theorem schroeter_det {s₀ s₁ s₂ : ℤ} (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (a₀ a₁ a₂ : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta (-s₀) (a₀ + 2 * a₁) (2 * Q) (by omega) *
      (zC s₂ * qPow a₂ * jTheta (-s₀) (Q + a₀ + 2 * a₂) (2 * Q) (by omega)) -
    (zC s₁ * qPow a₁ * jTheta (-s₀) (Q + a₀ + 2 * a₁) (2 * Q) (by omega)) *
      jTheta (-s₀) (a₀ + 2 * a₂) (2 * Q) (by omega) =
    -(zC s₁ * qPow a₁) *
      jTheta (s₁ * s₂) (a₂ - a₁) Q hQ *
      jTheta (s₀ * s₁ * s₂) (a₀ + a₁ + a₂) Q hQ := by
  have h2Q : 0 < 2 * Q := by omega
  have h12 : (s₁ * s₂) ^ 2 = 1 := by
    calc (s₁ * s₂) ^ 2 = s₁ ^ 2 * s₂ ^ 2 := by ring
      _ = 1 := by rw [hs₁, hs₂, mul_one]
  have h012 : (s₀ * s₁ * s₂) ^ 2 = 1 := by
    calc (s₀ * s₁ * s₂) ^ 2 = s₀ ^ 2 * (s₁ * s₂) ^ 2 := by ring
      _ = 1 := by rw [hs₀, h12, mul_one]
  have hsch := schroeter_identity h12 h012 (a₂ - a₁) (a₀ + a₁ + a₂) hQ
  have hsign : -((s₁ * s₂) * (s₀ * s₁ * s₂)) = -s₀ := by
    calc -((s₁ * s₂) * (s₀ * s₁ * s₂)) = -s₀ * (s₁ * s₂) ^ 2 := by ring
      _ = -s₀ := by rw [h12, mul_one]
  rw [hsign] at hsch
  have hns0 : (-s₀) ^ 2 = 1 := by ring_nf; exact hs₀
  have ha1 : (a₂ - a₁) + (a₀ + a₁ + a₂) = a₀ + 2 * a₂ := by ring
  have ha2 : Q + (a₂ - a₁) - (a₀ + a₁ + a₂) = 2 * Q - (Q + a₀ + 2 * a₁) := by ring
  have ha3 : Q + (a₂ - a₁) + (a₀ + a₁ + a₂) = Q + a₀ + 2 * a₂ := by ring
  have ha4 : (a₂ - a₁) - (a₀ + a₁ + a₂) = -(a₀ + 2 * a₁) := by ring
  rw [ha1, ha2, ha3, ha4, jTheta_sub hns0 (Q + a₀ + 2 * a₁) h2Q,
    jTheta_neg hns0 (a₀ + 2 * a₁) h2Q] at hsch
  have hs1s1 : zC s₁ * zC s₁ = 1 := by rw [← zC_mul, ← sq, hs₁, zC_one]
  have hs0s0 : zC s₀ * zC s₀ = 1 := by rw [← zC_mul, ← sq, hs₀, zC_one]
  have hq : qPow a₁ * qPow (a₀ + a₁ + a₂) * qPow (-(a₀ + 2 * a₁)) = qPow a₂ := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
  have hterm : zC s₁ * qPow a₁ * (zC (s₀ * s₁ * s₂) * qPow (a₀ + a₁ + a₂) *
      jTheta (-s₀) (Q + a₀ + 2 * a₂) (2 * Q) h2Q *
      (-zC (-s₀) * qPow (-(a₀ + 2 * a₁)) * jTheta (-s₀) (a₀ + 2 * a₁) (2 * Q) h2Q)) =
      jTheta (-s₀) (a₀ + 2 * a₁) (2 * Q) h2Q *
        (zC s₂ * qPow a₂ * jTheta (-s₀) (Q + a₀ + 2 * a₂) (2 * Q) h2Q) := by
    simp only [zC_neg, zC_mul]
    calc zC s₁ * qPow a₁ * (zC s₀ * zC s₁ * zC s₂ * qPow (a₀ + a₁ + a₂) *
            jTheta (-s₀) (Q + a₀ + 2 * a₂) (2 * Q) h2Q *
            (- -zC s₀ * qPow (-(a₀ + 2 * a₁)) * jTheta (-s₀) (a₀ + 2 * a₁) (2 * Q) h2Q))
        = (zC s₀ * zC s₀) * (zC s₁ * zC s₁) * zC s₂ *
            (qPow a₁ * qPow (a₀ + a₁ + a₂) * qPow (-(a₀ + 2 * a₁))) *
            jTheta (-s₀) (a₀ + 2 * a₁) (2 * Q) h2Q *
            jTheta (-s₀) (Q + a₀ + 2 * a₂) (2 * Q) h2Q := by ring
      _ = zC s₂ * qPow a₂ * jTheta (-s₀) (a₀ + 2 * a₁) (2 * Q) h2Q *
            jTheta (-s₀) (Q + a₀ + 2 * a₂) (2 * Q) h2Q := by rw [hs0s0, hs1s1, hq, one_mul, one_mul]
      _ = _ := by ring
  linear_combination zC s₁ * qPow a₁ * hsch - hterm

/-! ### Section 4: Degree-2 Formal Theta Uniqueness and Weierstrass 3-Term Theorem -/

/-- **Degree-2 Formal Theta Uniqueness Theorem**:
If a bilateral coefficient family `c : ℤ → LSQ` satisfies the degree-2 theta recurrence
`c (n + 2) = s₀ · q^{a₀ + Q · n} · c n`, then for every `(s, a)` with `s² = 1`,
`∑_{n ∈ ℤ} c n · s^n · q^{a n}` is a linear combination of `e₀(s q^a)` and `e₁(s q^a)` with
coefficients `c 0` and `c 1`. Consequently, if it vanishes at two points `(s₁, a₁)` and `(s₂, a₂)`
whose Schröter determinant is nonzero (`j(s₁ s₂ q^{a₂-a₁}; q^Q) ≠ 0` and
`j(s₀ s₁ s₂ q^{a₀+a₁+a₂}; q^Q) ≠ 0`), then `c n = 0` for all `n : ℤ` and the sum vanishes identically. -/
theorem theta_deg2_evalZ_eq_basis {s₀ : ℤ} (hs₀ : s₀ ^ 2 = 1) (a₀ : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (c : ℤ → LSQ) (hrec : ∀ n : ℤ, c (n + 2) = zC s₀ * qPow (a₀ + Q * n) * c n)
    (s a : ℤ) (_hs : s ^ 2 = 1)
    (hsum : IsSummableLS (fun n ↦ c n * zSignPow s n * qPow (a * n))) :
    lsSum (fun n ↦ c n * zSignPow s n * qPow (a * n)) hsum =
      c 0 * jTheta (-s₀) (a₀ + 2 * a) (2 * Q) (by omega) +
      c 1 * (zC s * qPow a * jTheta (-s₀) (Q + a₀ + 2 * a) (2 * Q) (by omega)) := by
  have h2Q : 0 < 2 * Q := by omega
  have heven : ∀ k : ℤ, c (2 * k) =
      c 0 * zSignPow s₀ k * qPow (Q * k * (k - 1) + a₀ * k) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show 2 * ((m : ℤ) + 1) = 2 * (m : ℤ) + 2 by ring, hrec, ih,
        zSignPow_add hs₀, zSignPow_one]
      have hexp : (a₀ + Q * (2 * (m : ℤ))) + (Q * (m : ℤ) * ((m : ℤ) - 1) + a₀ * (m : ℤ)) =
          Q * ((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) + a₀ * ((m : ℤ) + 1) := by ring
      have hq : qPow (a₀ + Q * (2 * (m : ℤ))) * qPow (Q * (m : ℤ) * ((m : ℤ) - 1) + a₀ * (m : ℤ)) =
          qPow (Q * ((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) + a₀ * ((m : ℤ) + 1)) := by
        rw [qPow_mul_qPow, hexp]
      linear_combination (c 0 * zC s₀ * zSignPow s₀ (m : ℤ)) * hq
    | pred m ih =>
      have hstep := hrec (2 * (-(m : ℤ) - 1))
      rw [show 2 * (-(m : ℤ) - 1) + 2 = 2 * (-(m : ℤ)) by ring, ih] at hstep
      have hs0s0 : zC s₀ * zC s₀ = 1 := by rw [← zC_mul, ← sq, hs₀, zC_one]
      have hsign : zSignPow s₀ (-(m : ℤ) - 1) = zC s₀ * zSignPow s₀ (-(m : ℤ)) := by
        have hm1 : zSignPow s₀ (-1) = zC s₀ := by rw [zSignPow_neg, zSignPow_one]
        rw [show -(m : ℤ) - 1 = -(m : ℤ) + (-1) by ring, zSignPow_add hs₀, hm1]
        ring
      have hexp : -(a₀ + Q * (2 * (-(m : ℤ) - 1))) + (Q * (-(m : ℤ)) * (-(m : ℤ) - 1) + a₀ * (-(m : ℤ))) =
          Q * (-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) + a₀ * (-(m : ℤ) - 1) := by ring
      calc c (2 * (-(m : ℤ) - 1))
          = (zC s₀ * zC s₀) * (qPow (-(a₀ + Q * (2 * (-(m : ℤ) - 1)))) * qPow (a₀ + Q * (2 * (-(m : ℤ) - 1)))) *
              c (2 * (-(m : ℤ) - 1)) := by
              rw [hs0s0, qPow_mul_qPow, neg_add_cancel, qPow_zero, one_mul, one_mul]
        _ = zC s₀ * qPow (-(a₀ + Q * (2 * (-(m : ℤ) - 1)))) *
              (zC s₀ * qPow (a₀ + Q * (2 * (-(m : ℤ) - 1))) * c (2 * (-(m : ℤ) - 1))) := by ring
        _ = zC s₀ * qPow (-(a₀ + Q * (2 * (-(m : ℤ) - 1)))) *
              (c 0 * zSignPow s₀ (-(m : ℤ)) * qPow (Q * (-(m : ℤ)) * (-(m : ℤ) - 1) + a₀ * (-(m : ℤ)))) := by
              rw [← hstep]
        _ = c 0 * (zC s₀ * zSignPow s₀ (-(m : ℤ))) *
              (qPow (-(a₀ + Q * (2 * (-(m : ℤ) - 1)))) * qPow (Q * (-(m : ℤ)) * (-(m : ℤ) - 1) + a₀ * (-(m : ℤ)))) := by
              ring
        _ = c 0 * zSignPow s₀ (-(m : ℤ) - 1) *
              qPow (Q * (-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) + a₀ * (-(m : ℤ) - 1)) := by
              rw [← hsign, qPow_mul_qPow, hexp]
  have hodd : ∀ k : ℤ, c (2 * k + 1) =
      c 1 * zSignPow s₀ k * qPow (Q * k * k + a₀ * k) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show 2 * ((m : ℤ) + 1) + 1 = (2 * (m : ℤ) + 1) + 2 by ring, hrec, ih,
        zSignPow_add hs₀, zSignPow_one]
      have hexp : (a₀ + Q * (2 * (m : ℤ) + 1)) + (Q * (m : ℤ) * (m : ℤ) + a₀ * (m : ℤ)) =
          Q * ((m : ℤ) + 1) * ((m : ℤ) + 1) + a₀ * ((m : ℤ) + 1) := by ring
      have hq : qPow (a₀ + Q * (2 * (m : ℤ) + 1)) * qPow (Q * (m : ℤ) * (m : ℤ) + a₀ * (m : ℤ)) =
          qPow (Q * ((m : ℤ) + 1) * ((m : ℤ) + 1) + a₀ * ((m : ℤ) + 1)) := by
        rw [qPow_mul_qPow, hexp]
      linear_combination (c 1 * zC s₀ * zSignPow s₀ (m : ℤ)) * hq
    | pred m ih =>
      have hstep := hrec (2 * (-(m : ℤ) - 1) + 1)
      rw [show 2 * (-(m : ℤ) - 1) + 1 + 2 = 2 * (-(m : ℤ)) + 1 by ring, ih] at hstep
      have hs0s0 : zC s₀ * zC s₀ = 1 := by rw [← zC_mul, ← sq, hs₀, zC_one]
      have hsign : zSignPow s₀ (-(m : ℤ) - 1) = zC s₀ * zSignPow s₀ (-(m : ℤ)) := by
        have hm1 : zSignPow s₀ (-1) = zC s₀ := by rw [zSignPow_neg, zSignPow_one]
        rw [show -(m : ℤ) - 1 = -(m : ℤ) + (-1) by ring, zSignPow_add hs₀, hm1]
        ring
      have hexp : -(a₀ + Q * (2 * (-(m : ℤ) - 1) + 1)) + (Q * (-(m : ℤ)) * (-(m : ℤ)) + a₀ * (-(m : ℤ))) =
          Q * (-(m : ℤ) - 1) * (-(m : ℤ) - 1) + a₀ * (-(m : ℤ) - 1) := by ring
      calc c (2 * (-(m : ℤ) - 1) + 1)
          = (zC s₀ * zC s₀) * (qPow (-(a₀ + Q * (2 * (-(m : ℤ) - 1) + 1))) *
              qPow (a₀ + Q * (2 * (-(m : ℤ) - 1) + 1))) * c (2 * (-(m : ℤ) - 1) + 1) := by
              rw [hs0s0, qPow_mul_qPow, neg_add_cancel, qPow_zero, one_mul, one_mul]
        _ = zC s₀ * qPow (-(a₀ + Q * (2 * (-(m : ℤ) - 1) + 1))) *
              (zC s₀ * qPow (a₀ + Q * (2 * (-(m : ℤ) - 1) + 1)) * c (2 * (-(m : ℤ) - 1) + 1)) := by ring
        _ = zC s₀ * qPow (-(a₀ + Q * (2 * (-(m : ℤ) - 1) + 1))) *
              (c 1 * zSignPow s₀ (-(m : ℤ)) * qPow (Q * (-(m : ℤ)) * (-(m : ℤ)) + a₀ * (-(m : ℤ)))) := by
              rw [← hstep]
        _ = c 1 * (zC s₀ * zSignPow s₀ (-(m : ℤ))) *
              (qPow (-(a₀ + Q * (2 * (-(m : ℤ) - 1) + 1))) *
                qPow (Q * (-(m : ℤ)) * (-(m : ℤ)) + a₀ * (-(m : ℤ)))) := by ring
        _ = c 1 * zSignPow s₀ (-(m : ℤ) - 1) *
              qPow (Q * (-(m : ℤ) - 1) * (-(m : ℤ) - 1) + a₀ * (-(m : ℤ) - 1)) := by
              rw [← hsign, qPow_mul_qPow, hexp]
  rw [lsSum_even_add_odd hsum]
  congr 1
  · unfold jTheta
    rw [← lsSum_mul_left]
    refine lsSum_congr _ _ fun k ↦ ?_
    rw [heven k, zSignPow_two_mul, mul_one, neg_neg]
    have hexp : Q * k * (k - 1) + a₀ * k + a * (2 * k) = jExp (2 * Q) (a₀ + 2 * a) k := by
      unfold jExp
      have h2 := two_mul_div_two_mul_pred k
      nlinarith
    have hq : qPow (Q * k * (k - 1) + a₀ * k) * qPow (a * (2 * k)) =
        qPow (jExp (2 * Q) (a₀ + 2 * a) k) := by rw [qPow_mul_qPow, hexp]
    linear_combination (c 0 * zSignPow s₀ k) * hq
  · unfold jTheta
    rw [← lsSum_mul_left, ← lsSum_mul_left]
    refine lsSum_congr _ _ fun k ↦ ?_
    rw [hodd k, zSignPow_two_mul_add_one, neg_neg]
    have hexp : Q * k * k + a₀ * k + a * (2 * k + 1) = a + jExp (2 * Q) (Q + a₀ + 2 * a) k := by
      unfold jExp
      have h2 := two_mul_div_two_mul_pred k
      nlinarith
    have hq : qPow (Q * k * k + a₀ * k) * qPow (a * (2 * k + 1)) =
        qPow a * qPow (jExp (2 * Q) (Q + a₀ + 2 * a) k) := by rw [qPow_mul_qPow, qPow_mul_qPow, hexp]
    linear_combination (c 1 * zC s * zSignPow s₀ k) * hq

/-- Corollary: if a degree-2 formal theta series vanishes at two points with nonzero Schröter
determinant, then every coefficient `c n` vanishes (`c 0 = 0` and `c 1 = 0`), hence the series
vanishes at EVERY point `(s, a)`. -/
theorem theta_deg2_evalZ_eq_zero {s₀ : ℤ} (hs₀ : s₀ ^ 2 = 1) (a₀ : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (c : ℤ → LSQ) (hrec : ∀ n : ℤ, c (n + 2) = zC s₀ * qPow (a₀ + Q * n) * c n)
    {s₁ s₂ : ℤ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (a₁ a₂ : ℤ)
    (hsum₁ : IsSummableLS (fun n ↦ c n * zSignPow s₁ n * qPow (a₁ * n)))
    (hsum₂ : IsSummableLS (fun n ↦ c n * zSignPow s₂ n * qPow (a₂ * n)))
    (hz₁ : lsSum (fun n ↦ c n * zSignPow s₁ n * qPow (a₁ * n)) hsum₁ = 0)
    (hz₂ : lsSum (fun n ↦ c n * zSignPow s₂ n * qPow (a₂ * n)) hsum₂ = 0)
    (hne₁ : jTheta (s₁ * s₂) (a₂ - a₁) Q hQ ≠ 0)
    (hne₂ : jTheta (s₀ * s₁ * s₂) (a₀ + a₁ + a₂) Q hQ ≠ 0) :
    c 0 = 0 ∧ c 1 = 0 := by
  have heq₁ := theta_deg2_evalZ_eq_basis hs₀ a₀ hQ c hrec s₁ a₁ hs₁ hsum₁
  have heq₂ := theta_deg2_evalZ_eq_basis hs₀ a₀ hQ c hrec s₂ a₂ hs₂ hsum₂
  rw [hz₁] at heq₁
  rw [hz₂] at heq₂
  set e01 := jTheta (-s₀) (a₀ + 2 * a₁) (2 * Q) (by omega)
  set e11 := zC s₁ * qPow a₁ * jTheta (-s₀) (Q + a₀ + 2 * a₁) (2 * Q) (by omega)
  set e02 := jTheta (-s₀) (a₀ + 2 * a₂) (2 * Q) (by omega)
  set e12 := zC s₂ * qPow a₂ * jTheta (-s₀) (Q + a₀ + 2 * a₂) (2 * Q) (by omega)
  have hdet_eq : e01 * e12 - e11 * e02 =
      -(zC s₁ * qPow a₁) * jTheta (s₁ * s₂) (a₂ - a₁) Q hQ *
        jTheta (s₀ * s₁ * s₂) (a₀ + a₁ + a₂) Q hQ :=
    schroeter_det hs₀ hs₁ hs₂ a₀ a₁ a₂ hQ
  have hdet_ne : e01 * e12 - e11 * e02 ≠ 0 := by
    rw [hdet_eq]
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ?_ (qPow_ne_zero a₁))) hne₁) hne₂
    exact zC_ne_zero (by intro h; rw [h] at hs₁; norm_num at hs₁)
  have hc0 : (e01 * e12 - e11 * e02) * c 0 = 0 := by
    linear_combination -e12 * heq₁ + e11 * heq₂
  have hc1 : (e01 * e12 - e11 * e02) * c 1 = 0 := by
    linear_combination e02 * heq₁ - e01 * heq₂
  exact ⟨(mul_eq_zero.mp hc0).resolve_left hdet_ne, (mul_eq_zero.mp hc1).resolve_left hdet_ne⟩

/-- **Weierstrass 3-Term Theta Identity** over `LSQ` (completely general, no parity restrictions):
For any `(S, E)` and three points `(s₁, e₁), (s₂, e₂), (s₃, e₃)` with `S² = s₁² = s₂² = s₃² = 1`:
$$j(t_1) j(A/t_1) j(t_3/t_2) j(t_2 t_3 / A) - j(t_2) j(A/t_2) j(t_3/t_1) j(t_1 t_3 / A) + (t_3 / t_2) j(t_3) j(A/t_3) j(t_2/t_1) j(t_1 t_2 / A) = 0$$
where `t_i = s_i q^{e_i}`, `A = S q^E`, and all `j(·)` have base `q^Q`. -/
theorem weierstrass_three_term
    {S s₁ s₂ s₃ : ℤ} (hS : S ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1)
    (E e₁ e₂ e₃ : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta s₁ e₁ Q hQ * jTheta (S * s₁) (E - e₁) Q hQ *
      jTheta (s₂ * s₃) (e₃ - e₂) Q hQ * jTheta (S * s₂ * s₃) (e₂ + e₃ - E) Q hQ -
    jTheta s₂ e₂ Q hQ * jTheta (S * s₂) (E - e₂) Q hQ *
      jTheta (s₁ * s₃) (e₃ - e₁) Q hQ * jTheta (S * s₁ * s₃) (e₁ + e₃ - E) Q hQ +
    zC (s₂ * s₃) * qPow (e₃ - e₂) *
      jTheta s₃ e₃ Q hQ * jTheta (S * s₃) (E - e₃) Q hQ *
      jTheta (s₁ * s₂) (e₂ - e₁) Q hQ * jTheta (S * s₁ * s₂) (e₁ + e₂ - E) Q hQ = 0 := by
  have h2Q : 0 < 2 * Q := by omega
  set e₀ := jTheta (-S) E (2 * Q) h2Q
  set e₁b := zC S * qPow E * jTheta (-S) (Q + E) (2 * Q) h2Q
  let α : ℤ → LSQ := fun e ↦ jTheta (-S) (Q - E + 2 * e) (2 * Q) h2Q
  let β : ℤ → ℤ → LSQ := fun s e ↦ zC s * qPow (-e) * jTheta (-S) (-E + 2 * e) (2 * Q) h2Q
  have hP : ∀ (s e : ℤ), s ^ 2 = 1 →
      jTheta s e Q hQ * jTheta (S * s) (E - e) Q hQ = e₀ * α e - e₁b * β s e := by
    intro s e hs
    have hSs : (S * s) ^ 2 = 1 := by
      calc (S * s) ^ 2 = S ^ 2 * s ^ 2 := by ring
        _ = 1 := by rw [hS, hs, mul_one]
    have hsch := schroeter_identity hs hSs e (E - e) hQ
    have hsign : -(s * (S * s)) = -S := by
      calc -(s * (S * s)) = -S * s ^ 2 := by ring
        _ = -S := by rw [hs, mul_one]
    rw [hsign, show e + (E - e) = E by ring, show Q + e - (E - e) = Q - E + 2 * e by ring,
      show Q + e + (E - e) = Q + E by ring, show e - (E - e) = -E + 2 * e by ring] at hsch
    rw [hsch]
    simp only [e₀, e₁b, α, β, zC_mul]
    have hq : qPow (E - e) = qPow E * qPow (-e) := by rw [qPow_mul_qPow]; congr 1
    rw [hq]
    ring
  have hD : ∀ (sa sb ea eb : ℤ), sa ^ 2 = 1 → sb ^ 2 = 1 →
      zC (sa * sb) * qPow (ea + eb) * (α ea * β sb eb - β sa ea * α eb) =
        zC sa * qPow ea * jTheta (sa * sb) (eb - ea) Q hQ *
          jTheta (S * sa * sb) (ea + eb - E) Q hQ := by
    intro sa sb ea eb hsa hsb
    have hdet := schroeter_det hS hsa hsb (-E) ea eb hQ
    rw [show -E + ea + eb = ea + eb - E by ring,
      show Q + -E + 2 * ea = Q - E + 2 * ea by ring,
      show Q + -E + 2 * eb = Q - E + 2 * eb by ring] at hdet
    have hsasa : zC sa * zC sa = 1 := by rw [← zC_mul, ← sq, hsa, zC_one]
    have hsbsb : zC sb * zC sb = 1 := by rw [← zC_mul, ← sq, hsb, zC_one]
    have hqa : qPow (ea + eb) * qPow (-eb) = qPow ea := by rw [qPow_mul_qPow]; congr 1; ring
    have hqb : qPow (ea + eb) * qPow (-ea) = qPow eb := by rw [qPow_mul_qPow]; congr 1; ring
    have hlhs : zC (sa * sb) * qPow (ea + eb) * (α ea * β sb eb - β sa ea * α eb) =
        -(jTheta (-S) (-E + 2 * ea) (2 * Q) h2Q *
            (zC sb * qPow eb * jTheta (-S) (Q - E + 2 * eb) (2 * Q) h2Q) -
          (zC sa * qPow ea * jTheta (-S) (Q - E + 2 * ea) (2 * Q) h2Q) *
            jTheta (-S) (-E + 2 * eb) (2 * Q) h2Q) := by
      simp only [α, β, zC_mul]
      calc zC sa * zC sb * qPow (ea + eb) *
            (jTheta (-S) (Q - E + 2 * ea) (2 * Q) h2Q * (zC sb * qPow (-eb) * jTheta (-S) (-E + 2 * eb) (2 * Q) h2Q) -
              zC sa * qPow (-ea) * jTheta (-S) (-E + 2 * ea) (2 * Q) h2Q * jTheta (-S) (Q - E + 2 * eb) (2 * Q) h2Q)
          = zC sa * (zC sb * zC sb) * (qPow (ea + eb) * qPow (-eb)) *
              jTheta (-S) (Q - E + 2 * ea) (2 * Q) h2Q * jTheta (-S) (-E + 2 * eb) (2 * Q) h2Q -
            (zC sa * zC sa) * zC sb * (qPow (ea + eb) * qPow (-ea)) *
              jTheta (-S) (-E + 2 * ea) (2 * Q) h2Q * jTheta (-S) (Q - E + 2 * eb) (2 * Q) h2Q := by ring
        _ = zC sa * qPow ea * jTheta (-S) (Q - E + 2 * ea) (2 * Q) h2Q * jTheta (-S) (-E + 2 * eb) (2 * Q) h2Q -
            zC sb * qPow eb * jTheta (-S) (-E + 2 * ea) (2 * Q) h2Q * jTheta (-S) (Q - E + 2 * eb) (2 * Q) h2Q := by
              rw [hsasa, hsbsb, hqa, hqb]; ring
        _ = -(jTheta (-S) (-E + 2 * ea) (2 * Q) h2Q *
              (zC sb * qPow eb * jTheta (-S) (Q - E + 2 * eb) (2 * Q) h2Q) -
            (zC sa * qPow ea * jTheta (-S) (Q - E + 2 * ea) (2 * Q) h2Q) *
              jTheta (-S) (-E + 2 * eb) (2 * Q) h2Q) := by ring
    rw [hlhs, hdet]; ring
  have hP1 := hP s₁ e₁ hs₁
  have hP2 := hP s₂ e₂ hs₂
  have hP3 := hP s₃ e₃ hs₃
  have hD23 := hD s₂ s₃ e₂ e₃ hs₂ hs₃
  have hD13 := hD s₁ s₃ e₁ e₃ hs₁ hs₃
  have hD12 := hD s₁ s₂ e₁ e₂ hs₁ hs₂
  -- Pure 3×2 determinant identity in LSQ:
  have hdet0 : (α e₂ * β s₃ e₃ - β s₂ e₂ * α e₃) * (e₀ * α e₁ - e₁b * β s₁ e₁) -
      (α e₁ * β s₃ e₃ - β s₁ e₁ * α e₃) * (e₀ * α e₂ - e₁b * β s₂ e₂) +
      (α e₁ * β s₂ e₂ - β s₁ e₁ * α e₂) * (e₀ * α e₃ - e₁b * β s₃ e₃) = 0 := by ring
  -- Multiply hdet0 by zC (s₁ * s₂ * s₃) * qPow (e₁ + e₂ + e₃) and clear unit zC (s₁ * s₂) * qPow (e₁ + e₂):
  have hs1s1 : zC s₁ * zC s₁ = 1 := by rw [← zC_mul, ← sq, hs₁, zC_one]
  have hs2s2 : zC s₂ * zC s₂ = 1 := by rw [← zC_mul, ← sq, hs₂, zC_one]
  have hunit1 : zC s₃ * qPow e₃ * (zC (s₁ * s₂) * qPow (e₁ + e₂)) =
      zC (s₁ * s₂ * s₃) * qPow (e₁ + e₂ + e₃) := by
    have hq : qPow e₃ * qPow (e₁ + e₂) = qPow (e₁ + e₂ + e₃) := by rw [qPow_mul_qPow]; congr 1; ring
    simp only [zC_mul]
    linear_combination (zC s₁ * zC s₂ * zC s₃) * hq
  have hunit2 : zC s₂ * qPow e₂ * (zC (s₁ * s₃) * qPow (e₁ + e₃)) =
      zC (s₁ * s₂ * s₃) * qPow (e₁ + e₂ + e₃) := by
    have hq : qPow e₂ * qPow (e₁ + e₃) = qPow (e₁ + e₂ + e₃) := by rw [qPow_mul_qPow]; congr 1; ring
    simp only [zC_mul]
    linear_combination (zC s₁ * zC s₂ * zC s₃) * hq
  have hunit3 : zC s₁ * qPow e₁ * (zC (s₂ * s₃) * qPow (e₂ + e₃)) =
      zC (s₁ * s₂ * s₃) * qPow (e₁ + e₂ + e₃) := by
    have hq : qPow e₁ * qPow (e₂ + e₃) = qPow (e₁ + e₂ + e₃) := by rw [qPow_mul_qPow]; congr 1; ring
    simp only [zC_mul]
    linear_combination (zC s₁ * zC s₂ * zC s₃) * hq
  have hscaled : zC s₁ * zC s₂ * qPow (e₁ + e₂) *
      (jTheta s₁ e₁ Q hQ * jTheta (S * s₁) (E - e₁) Q hQ *
        jTheta (s₂ * s₃) (e₃ - e₂) Q hQ * jTheta (S * s₂ * s₃) (e₂ + e₃ - E) Q hQ -
      jTheta s₂ e₂ Q hQ * jTheta (S * s₂) (E - e₂) Q hQ *
        jTheta (s₁ * s₃) (e₃ - e₁) Q hQ * jTheta (S * s₁ * s₃) (e₁ + e₃ - E) Q hQ +
      zC (s₂ * s₃) * qPow (e₃ - e₂) *
        jTheta s₃ e₃ Q hQ * jTheta (S * s₃) (E - e₃) Q hQ *
        jTheta (s₁ * s₂) (e₂ - e₁) Q hQ * jTheta (S * s₁ * s₂) (e₁ + e₂ - E) Q hQ) = 0 := by
    have ht1 : zC s₁ * zC s₂ * qPow (e₁ + e₂) *
        (jTheta s₁ e₁ Q hQ * jTheta (S * s₁) (E - e₁) Q hQ *
          jTheta (s₂ * s₃) (e₃ - e₂) Q hQ * jTheta (S * s₂ * s₃) (e₂ + e₃ - E) Q hQ) =
        zC (s₁ * s₂ * s₃) * qPow (e₁ + e₂ + e₃) *
          ((α e₂ * β s₃ e₃ - β s₂ e₂ * α e₃) * (e₀ * α e₁ - e₁b * β s₁ e₁)) := by
      rw [← hP1, ← hunit3]
      calc zC s₁ * zC s₂ * qPow (e₁ + e₂) *
            (jTheta s₁ e₁ Q hQ * jTheta (S * s₁) (E - e₁) Q hQ *
              jTheta (s₂ * s₃) (e₃ - e₂) Q hQ * jTheta (S * s₂ * s₃) (e₂ + e₃ - E) Q hQ)
          = (zC s₁ * qPow e₁) *
              (zC s₂ * qPow e₂ * jTheta (s₂ * s₃) (e₃ - e₂) Q hQ * jTheta (S * s₂ * s₃) (e₂ + e₃ - E) Q hQ) *
              (jTheta s₁ e₁ Q hQ * jTheta (S * s₁) (E - e₁) Q hQ) := by
                rw [qPow_add]; ring
        _ = (zC s₁ * qPow e₁) * (zC (s₂ * s₃) * qPow (e₂ + e₃) * (α e₂ * β s₃ e₃ - β s₂ e₂ * α e₃)) *
              (jTheta s₁ e₁ Q hQ * jTheta (S * s₁) (E - e₁) Q hQ) := by rw [← hD23]
        _ = _ := by ring
    have ht2 : zC s₁ * zC s₂ * qPow (e₁ + e₂) *
        (jTheta s₂ e₂ Q hQ * jTheta (S * s₂) (E - e₂) Q hQ *
          jTheta (s₁ * s₃) (e₃ - e₁) Q hQ * jTheta (S * s₁ * s₃) (e₁ + e₃ - E) Q hQ) =
        zC (s₁ * s₂ * s₃) * qPow (e₁ + e₂ + e₃) *
          ((α e₁ * β s₃ e₃ - β s₁ e₁ * α e₃) * (e₀ * α e₂ - e₁b * β s₂ e₂)) := by
      rw [← hP2, ← hunit2]
      calc zC s₁ * zC s₂ * qPow (e₁ + e₂) *
            (jTheta s₂ e₂ Q hQ * jTheta (S * s₂) (E - e₂) Q hQ *
              jTheta (s₁ * s₃) (e₃ - e₁) Q hQ * jTheta (S * s₁ * s₃) (e₁ + e₃ - E) Q hQ)
          = (zC s₂ * qPow e₂) *
              (zC s₁ * qPow e₁ * jTheta (s₁ * s₃) (e₃ - e₁) Q hQ * jTheta (S * s₁ * s₃) (e₁ + e₃ - E) Q hQ) *
              (jTheta s₂ e₂ Q hQ * jTheta (S * s₂) (E - e₂) Q hQ) := by
                rw [qPow_add]; ring
        _ = (zC s₂ * qPow e₂) * (zC (s₁ * s₃) * qPow (e₁ + e₃) * (α e₁ * β s₃ e₃ - β s₁ e₁ * α e₃)) *
              (jTheta s₂ e₂ Q hQ * jTheta (S * s₂) (E - e₂) Q hQ) := by rw [← hD13]
        _ = _ := by ring
    have ht3 : zC s₁ * zC s₂ * qPow (e₁ + e₂) *
        (zC (s₂ * s₃) * qPow (e₃ - e₂) *
          jTheta s₃ e₃ Q hQ * jTheta (S * s₃) (E - e₃) Q hQ *
          jTheta (s₁ * s₂) (e₂ - e₁) Q hQ * jTheta (S * s₁ * s₂) (e₁ + e₂ - E) Q hQ) =
        zC (s₁ * s₂ * s₃) * qPow (e₁ + e₂ + e₃) *
          ((α e₁ * β s₂ e₂ - β s₁ e₁ * α e₂) * (e₀ * α e₃ - e₁b * β s₃ e₃)) := by
      rw [← hP3, ← hunit1]
      have hq3 : qPow (e₁ + e₂) * qPow (e₃ - e₂) = qPow e₃ * qPow e₁ := by
        rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
      calc zC s₁ * zC s₂ * qPow (e₁ + e₂) *
            (zC (s₂ * s₃) * qPow (e₃ - e₂) *
              jTheta s₃ e₃ Q hQ * jTheta (S * s₃) (E - e₃) Q hQ *
              jTheta (s₁ * s₂) (e₂ - e₁) Q hQ * jTheta (S * s₁ * s₂) (e₁ + e₂ - E) Q hQ)
          = (zC s₂ * zC s₂) * (zC s₃ * qPow e₃) *
              (zC s₁ * qPow e₁ * jTheta (s₁ * s₂) (e₂ - e₁) Q hQ * jTheta (S * s₁ * s₂) (e₁ + e₂ - E) Q hQ) *
              (jTheta s₃ e₃ Q hQ * jTheta (S * s₃) (E - e₃) Q hQ) := by
                rw [zC_mul]
                linear_combination (zC s₁ * zC s₂ * zC s₂ * zC s₃ *
                  jTheta s₃ e₃ Q hQ * jTheta (S * s₃) (E - e₃) Q hQ *
                  jTheta (s₁ * s₂) (e₂ - e₁) Q hQ * jTheta (S * s₁ * s₂) (e₁ + e₂ - E) Q hQ) * hq3
        _ = (zC s₃ * qPow e₃) * (zC (s₁ * s₂) * qPow (e₁ + e₂) * (α e₁ * β s₂ e₂ - β s₁ e₁ * α e₂)) *
              (jTheta s₃ e₃ Q hQ * jTheta (S * s₃) (E - e₃) Q hQ) := by rw [hs2s2, one_mul, ← hD12]
        _ = _ := by ring
    linear_combination ht1 - ht2 + ht3 + zC (s₁ * s₂ * s₃) * qPow (e₁ + e₂ + e₃) * hdet0
  have hunit_ne : zC s₁ * zC s₂ * qPow (e₁ + e₂) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (qPow_ne_zero _)
    · exact zC_ne_zero (by intro h; rw [h] at hs₁; norm_num at hs₁)
    · exact zC_ne_zero (by intro h; rw [h] at hs₂; norm_num at hs₂)
  exact (mul_eq_zero.mp hscaled).resolve_left hunit_ne

end LostNotebook.Core.HickersonG

