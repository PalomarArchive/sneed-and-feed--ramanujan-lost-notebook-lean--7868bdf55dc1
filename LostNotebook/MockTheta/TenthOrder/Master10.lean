/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.QuadSeries

/-!
# Tenth-Order Master Identity for `H₀(x) = f_{4,6,4}(x, x, q)`

Proves the 1-variable master identity relating the universal tenth-order Hecke double sum
$$H_0(x) = \left(\sum_{r,s \ge 0} - \sum_{r,s < 0}\right) (-x)^{r+s} q^{2 r(r-1) + 6 r s + 2 s(s-1)}$$
to level-20 Appell–Lerch sums `appellM`, via degree-3 formal theta uniqueness from `QuadSeries`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.HickersonG

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 5: Explicit Coefficient Families for `H₀(x)`, `jTheta`, and `sSum` -/

/-- `x^n`-coefficient of `j(s q^a x; q^Q)`: `(-s)^n q^{Q n(n-1)/2 + a n}`. -/
noncomputable def jCoeff (s a Q : ℤ) (n : ℤ) : LSQ :=
  zSignPow (-s) n * qPow (jExp Q a n)

lemma isQuadSeries_jCoeff (s a : ℤ) {Q : ℤ} (hQ : 0 < Q) : IsQuadSeries (jCoeff s a Q) := by
  refine ⟨4, 4 * (a.natAbs : ℤ) ^ 2 + 4 * (a.natAbs : ℤ) + 4, by omega, fun n d hd ↦ ?_⟩
  have hne : jExp Q a n ≠ d := by
    intro heq; unfold jExp at heq
    have h2 := two_mul_div_two_mul_pred n
    have hsq : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by cases n <;> simp [Int.negSucc_eq]
    have ha : -((a.natAbs : ℤ) * (n.natAbs : ℤ)) ≤ a * n := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, ← abs_mul]; exact neg_abs_le (a * n)
    have hnn1 := sq_nonneg ((n.natAbs : ℤ) - 2 * (a.natAbs : ℤ) - 1)
    have hnn2 : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with h | h <;> nlinarith
    have h3 : -(n.natAbs : ℤ) ≤ -n := by omega
    have h4d : 4 * d = 2 * Q * (n * (n - 1)) + 4 * a * n := by linear_combination 4 * heq.symm + 2 * Q * h2
    have : ((4 : ℕ) : ℤ) * d = 4 * d := by norm_num
    nlinarith
  unfold jCoeff; rw [coeff_zSignPow_mul, coeff_qPow, ite_eq_right hne, mul_zero]

lemma evalX_jCoeff {s : ℤ} (_hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q)
    {sx : ℤ} (_hsx : sx ^ 2 = 1) (ax : ℤ) :
    evalX (jCoeff s a Q) (isQuadSeries_jCoeff s a hQ) sx ax = jTheta (s * sx) (a + ax) Q hQ := by
  unfold evalX jCoeff jTheta
  refine lsSum_congr _ _ fun n ↦ ?_
  rw [show zSignPow (-s) n * qPow (jExp Q a n) * zSignPow sx n * qPow (ax * n) =
      (zSignPow (-s) n * zSignPow sx n) * (qPow (jExp Q a n) * qPow (ax * n)) by ring,
    ← zSignPow_mul_sign, show (-s) * sx = -(s * sx) by ring, qPow_mul_qPow,
    show jExp Q a n + ax * n = jExp Q (a + ax) n by unfold jExp; ring]

lemma jCoeff_shift {s : ℤ} (hs : s ^ 2 = 1) (a Q n : ℤ) :
    qPow (Q * n) * jCoeff s a Q n = -zC s * qPow (-a) * jCoeff s a Q (n + 1) := by
  unfold jCoeff
  have hexp : Q * n + jExp Q a n = -a + jExp Q a (n + 1) := by
    unfold jExp
    have h1 := two_mul_div_two_mul_pred n; have h2 := two_mul_div_two_mul_pred (n + 1)
    have : 2 * (Q * n + (Q * (n * (n - 1) / 2) + a * n)) =
        2 * (-a + (Q * ((n + 1) * (n + 1 - 1) / 2) + a * (n + 1))) := by
      linear_combination Q * h1 - Q * h2
    omega
  have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
  rw [zSignPow_add (by linear_combination hs : (-s) ^ 2 = 1), zSignPow_one, zC_neg,
    mul_left_comm, qPow_mul_qPow, hexp, qPow_add]
  linear_combination -(zSignPow (-s) n * qPow (-a) * qPow (jExp Q a (n + 1))) * hs2

lemma jCoeff_shift10_4_0 (n : ℤ) :
    qPow (10 * n) * jCoeff 1 0 4 n = qPow (-8) * jCoeff 1 2 4 (n + 2) := by
  unfold jCoeff
  have hexp : 10 * n + jExp 4 0 n = -8 + jExp 4 2 (n + 2) := by
    unfold jExp; have h1 := two_mul_div_two_mul_pred n; have h2 := two_mul_div_two_mul_pred (n + 2); linarith
  have hsp : zSignPow (-1) (n + 2) = zSignPow (-1) n := by
    rw [zSignPow_add (by norm_num), show (2 : ℤ) = 2 * 1 by ring, zSignPow_two_mul, mul_one]
  rw [hsp, mul_left_comm, qPow_mul_qPow, hexp, qPow_add, mul_left_comm]

lemma jCoeff_shift10_4_2 (n : ℤ) :
    qPow (10 * n) * jCoeff 1 2 4 n = -qPow (-12) * jCoeff 1 0 4 (n + 3) := by
  unfold jCoeff
  have hexp : 10 * n + jExp 4 2 n = -12 + jExp 4 0 (n + 3) := by
    unfold jExp; have h1 := two_mul_div_two_mul_pred n; have h2 := two_mul_div_two_mul_pred (n + 3); linarith
  have hsp : zSignPow (-1) (n + 3) = -zSignPow (-1) n := by
    rw [show n + 3 = n + 2 * 1 + 1 by ring, zSignPow_add (by norm_num), zSignPow_add (by norm_num),
      zSignPow_two_mul, zSignPow_one, zC_neg, zC_one]; ring
  rw [hsp, mul_left_comm, qPow_mul_qPow, hexp, qPow_add]; ring

lemma jCoeff_shift10_20_m2 (n : ℤ) :
    qPow (10 * n) * jCoeff (-1) (-2) 20 n = jCoeff (-1) 8 20 n := by
  unfold jCoeff jExp; rw [mul_left_comm, qPow_mul_qPow]; congr 2; ring

lemma jCoeff_shift10_20_8 (n : ℤ) :
    qPow (10 * n) * jCoeff (-1) 8 20 n = qPow 2 * jCoeff (-1) (-2) 20 (n + 1) := by
  unfold jCoeff
  have hexp : 10 * n + jExp 20 8 n = 2 + jExp 20 (-2) (n + 1) := by
    unfold jExp; have h1 := two_mul_div_two_mul_pred n; have h2 := two_mul_div_two_mul_pred (n + 1); linarith
  rw [neg_neg, zSignPow_one_base, zSignPow_one_base, one_mul, one_mul, qPow_mul_qPow, hexp, qPow_add]

/-- `x^n`-coefficient of `j(q^6 x²; q^{20})`. -/
noncomputable def j2Coeff (n : ℤ) : LSQ :=
  if n % 2 = 0 then jCoeff 1 6 20 (n / 2) else 0

lemma isQuadSeries_j2Coeff : IsQuadSeries j2Coeff := by
  obtain ⟨β, B, hβ, h⟩ := isQuadSeries_jCoeff 1 6 (Q := 20) (by omega)
  refine ⟨4 * β, 4 * B + 1, by omega, fun n d hd ↦ ?_⟩
  unfold j2Coeff; split_ifs with h2
  · apply h (n / 2) d
    have hdiv : 2 * (n / 2) = n := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h2)
    have hsq : 4 * ((n / 2) * (n / 2)) = n * n := by linear_combination (2 * (n / 2) + n) * hdiv
    push_cast at hd; nlinarith
  · simp

lemma evalX_j2Coeff {sx : ℤ} (_hsx : sx ^ 2 = 1) (ax : ℤ) :
    evalX j2Coeff isQuadSeries_j2Coeff sx ax = jTheta 1 (6 + 2 * ax) 20 (by omega) := by
  have h20 : (0 : ℤ) < 20 := by omega
  ext d
  obtain ⟨N₁, hN₁⟩ := (isQuadSeries_j2Coeff.summable_evalX sx ax).finCutoff d
  obtain ⟨N₂, hN₂⟩ := (isSummableLS_jTheta 1 (6 + 2 * ax) h20).finCutoff d
  set M := max N₁ N₂ + 2
  unfold evalX jTheta
  rw [coeff_lsSum_eq_Icc _ (M := 2 * M) (fun n hn ↦ hN₁ n (by omega)),
    coeff_lsSum_eq_Icc _ (M := M) (fun m hm ↦ hN₂ m (by omega)), Nat.cast_mul, Nat.cast_ofNat]
  have hfilt : ∑ n ∈ Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ)),
      (j2Coeff n * zSignPow sx n * qPow (ax * n)).coeff d =
      ∑ n ∈ (Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ))).filter (fun n ↦ n % 2 = 0),
        (j2Coeff n * zSignPow sx n * qPow (ax * n)).coeff d := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦ by
      simp [j2Coeff, show n % 2 ≠ 0 from fun h ↦ hnot (Finset.mem_filter.mpr ⟨hn, h⟩)]
  rw [hfilt, show (Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ))).filter (fun n ↦ n % 2 = 0) =
      (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 2 * m) by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      exact ⟨fun ⟨h, hm⟩ ↦ ⟨n / 2, by omega, by omega⟩, by rintro ⟨m, h, rfl⟩; omega⟩,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  unfold j2Coeff jCoeff
  rw [ite_eq_left (by omega : (2 * m) % 2 = 0), show 2 * m / 2 = m by omega,
    zSignPow_two_mul, mul_one, mul_assoc, qPow_mul_qPow, show jExp 20 6 m + ax * (2 * m) = jExp 20 (6 + 2 * ax) m by unfold jExp; ring]

lemma j2Coeff_shift10 (n : ℤ) :
    qPow (10 * n) * j2Coeff n = -qPow (-6) * j2Coeff (n + 2) := by
  unfold j2Coeff
  by_cases h2 : n % 2 = 0
  · rw [ite_eq_left h2, ite_eq_left (by omega : (n + 2) % 2 = 0), show (n + 2) / 2 = n / 2 + 1 by omega,
      show 10 * n = 20 * (n / 2) by omega]
    simpa [zC_one] using jCoeff_shift (by norm_num : (1 : ℤ) ^ 2 = 1) 6 20 (n / 2)
  · rw [ite_eq_right h2, ite_eq_right (by omega : (n + 2) % 2 ≠ 0), mul_zero, mul_zero]

/-- `x^n`-coefficient of `H₀(x) = f_{4,6,4}(x, x, q)`. -/
noncomputable def h0Coeff (n : ℤ) : LSQ :=
  if 0 ≤ n then
    zSignPow (-1) n * ∑ r ∈ Finset.range (n.toNat + 1),
      qPow (2 * n * (n - 1) + 2 * (r : ℤ) * (n - (r : ℤ)))
  else if n ≤ -2 then
    -(zSignPow (-1) n * ∑ k ∈ Finset.range ((-n - 1).toNat),
      qPow (2 * n * (n - 1) + 2 * ((k : ℤ) + 1) * (-n - 1 - (k : ℤ))))
  else 0

lemma isQuadSeries_h0Coeff : IsQuadSeries h0Coeff := by
  refine ⟨1, 4, by omega, fun n d hd ↦ ?_⟩
  have hsq : n * n - 4 ≤ 2 * n * (n - 1) := by nlinarith [sq_nonneg (n - 1)]
  unfold h0Coeff; split_ifs with h1 h2
  · rw [coeff_zSignPow_mul, HahnSeries.coeff_sum]
    convert mul_zero _
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrle : (r : ℤ) ≤ n := by have := Finset.mem_range.mp hr; omega
    have : 0 ≤ 2 * (r : ℤ) * (n - (r : ℤ)) := by nlinarith
    rw [coeff_qPow, ite_eq_right (by omega)]
  · rw [HahnSeries.coeff_neg, coeff_zSignPow_mul, HahnSeries.coeff_sum]
    convert neg_zero; convert mul_zero _
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkle : (k : ℤ) + 1 ≤ -n - 1 := by have := Finset.mem_range.mp hk; omega
    have : 0 ≤ 2 * ((k : ℤ) + 1) * (-n - 1 - (k : ℤ)) := by nlinarith
    rw [coeff_qPow, ite_eq_right (by omega)]
  · simp

/-- `H₀(x) = f_{4,6,4}(x, x, q)` evaluated at `x = s_x q^{a_x}`. -/
noncomputable def H0 (sx ax : ℤ) : LSQ :=
  evalX h0Coeff isQuadSeries_h0Coeff sx ax

/-- **Exact 1-step shift identity for `h0Coeff`**:
`h0Coeff n - q^{10 n - 14} * h0Coeff (n - 2) = 2 * jCoeff 1 0 4 n`. -/
lemma h0Coeff_shift (n : ℤ) :
    h0Coeff n - qPow (10 * n - 14) * h0Coeff (n - 2) = 2 * jCoeff 1 0 4 n := by
  have hsign2 : zSignPow (-1 : ℤ) (n - 2) = zSignPow (-1 : ℤ) n := by
    rw [show n - 2 = n + 2 * (-1) by ring, zSignPow_add (by norm_num), zSignPow_two_mul, mul_one]
  have hj : jCoeff 1 0 4 n = zSignPow (-1) n * qPow (2 * n * (n - 1)) := by
    unfold jCoeff jExp; have := two_mul_div_two_mul_pred n
    rw [show 4 * (n * (n - 1) / 2) + 0 * n = 2 * n * (n - 1) by linarith]
  rw [hj]
  by_cases hn2 : 2 ≤ n
  · unfold h0Coeff
    rw [ite_eq_left (by omega : 0 ≤ n), ite_eq_left (by omega : 0 ≤ n - 2), hsign2,
      show n.toNat = (n - 2).toNat + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range ((n - 2).toNat + 1),
        qPow (2 * n * (n - 1) + 2 * (((k + 1 : ℕ) : ℤ)) * (n - ((k + 1 : ℕ) : ℤ))) =
        qPow (10 * n - 14) * ∑ k ∈ Finset.range ((n - 2).toNat + 1),
          qPow (2 * (n - 2) * (n - 2 - 1) + 2 * (k : ℤ) * (n - 2 - (k : ℤ))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [qPow_mul_qPow]; congr 1; push_cast; ring
    rw [show 2 * n * (n - 1) + 2 * ((0 : ℕ) : ℤ) * (n - ((0 : ℕ) : ℤ)) = 2 * n * (n - 1) by ring,
      show 2 * n * (n - 1) + 2 * (((n - 2).toNat + 1 + 1 : ℕ) : ℤ) *
        (n - (((n - 2).toNat + 1 + 1 : ℕ) : ℤ)) = 2 * n * (n - 1) by
          rw [show (((n - 2).toNat + 1 + 1 : ℕ) : ℤ) = n by omega]; ring,
      hmid]; ring
  · by_cases hle : n ≤ -2
    · unfold h0Coeff
      rw [ite_eq_right (by omega : ¬ 0 ≤ n), ite_eq_left hle,
        ite_eq_right (by omega : ¬ 0 ≤ n - 2), ite_eq_left (by omega : n - 2 ≤ -2), hsign2,
        show (-(n - 2) - 1).toNat = (-n - 1).toNat + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid : qPow (10 * n - 14) * ∑ k ∈ Finset.range ((-n - 1).toNat),
          qPow (2 * (n - 2) * (n - 2 - 1) + 2 * (((k + 1 : ℕ) : ℤ) + 1) *
            (-(n - 2) - 1 - ((k + 1 : ℕ) : ℤ))) =
          ∑ k ∈ Finset.range ((-n - 1).toNat),
            qPow (2 * n * (n - 1) + 2 * ((k : ℤ) + 1) * (-n - 1 - (k : ℤ))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [qPow_mul_qPow]; congr 1; push_cast; ring
      have hq0 : qPow (10 * n - 14) * qPow (2 * (n - 2) * (n - 2 - 1) +
          2 * (((0 : ℕ) : ℤ) + 1) * (-(n - 2) - 1 - ((0 : ℕ) : ℤ))) = qPow (2 * n * (n - 1)) := by
        rw [qPow_mul_qPow]; congr 1; ring
      have hqt : qPow (10 * n - 14) * qPow (2 * (n - 2) * (n - 2 - 1) +
          2 * ((((-n - 1).toNat + 1 : ℕ) : ℤ) + 1) *
            (-(n - 2) - 1 - (((-n - 1).toNat + 1 : ℕ) : ℤ))) = qPow (2 * n * (n - 1)) := by
        rw [qPow_mul_qPow]; congr 1; rw [show (((-n - 1).toNat + 1 : ℕ) : ℤ) = -n by omega]; ring
      linear_combination zSignPow (-1) n * (hmid + hq0 + hqt)
    · have hcases : n = 1 ∨ n = 0 ∨ n = -1 := by omega
      rcases hcases with rfl | rfl | rfl
      · unfold h0Coeff
        simp only [show (0 : ℤ) ≤ 1 by decide, ↓reduceIte, show ¬ (0 : ℤ) ≤ 1 - 2 by decide,
          show ¬ (1 : ℤ) - 2 ≤ -2 by decide, show (1 : ℤ).toNat = 1 by decide,
          Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one]
        norm_num [zSignPow]
      · unfold h0Coeff
        have hq : qPow (-14) * qPow 14 = 1 := by rw [qPow_mul_qPow]; norm_num
        simp only [le_refl, ↓reduceIte, show ¬ (0 : ℤ) ≤ 0 - 2 by decide,
          show (0 : ℤ) - 2 ≤ -2 by decide, show (0 : ℤ).toNat = 0 by decide,
          show (-(0 - 2) - 1 : ℤ).toNat = 1 by decide,
          Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero]
        norm_num [zSignPow]; linear_combination hq
      · unfold h0Coeff
        have hq : qPow (-24) * qPow 28 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
        simp only [show ¬ (0 : ℤ) ≤ -1 by decide, show ¬ (-1 : ℤ) ≤ -2 by decide,
          show ¬ (0 : ℤ) ≤ -1 - 2 by decide, show (-1 : ℤ) - 2 ≤ -2 by decide,
          show (-(-1 - 2) - 1 : ℤ).toNat = 2 by decide,
          Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, ↓reduceIte]
        norm_num [zSignPow]; linear_combination 2 * hq

/-- Involution symmetry of `h0Coeff`: `h0Coeff (-n - 2) = -q^{14(n + 1)} * h0Coeff n`. -/
lemma h0Coeff_neg_sub_two (n : ℤ) :
    h0Coeff (-n - 2) = -qPow (14 * (n + 1)) * h0Coeff n := by
  have hsign : zSignPow (-1 : ℤ) (-n - 2) = zSignPow (-1 : ℤ) n := by
    rw [show -n - 2 = -(n + 2 * 1) by ring, zSignPow_neg, zSignPow_add (by norm_num),
      zSignPow_two_mul, mul_one]
  by_cases hn0 : 0 ≤ n
  · unfold h0Coeff
    rw [ite_eq_left hn0, ite_eq_right (by omega : ¬ 0 ≤ -n - 2), ite_eq_left (by omega : -n - 2 ≤ -2),
      hsign, show -(-n - 2) - 1 = n + 1 by ring, show (n + 1).toNat = n.toNat + 1 by omega,
      show ∑ k ∈ Finset.range (n.toNat + 1),
          qPow (2 * (-n - 2) * (-n - 2 - 1) + 2 * ((k : ℤ) + 1) * (n + 1 - (k : ℤ))) =
        qPow (14 * (n + 1)) * ∑ r ∈ Finset.range (n.toNat + 1),
          qPow (2 * n * (n - 1) + 2 * (r : ℤ) * (n - (r : ℤ))) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [qPow_mul_qPow]; congr 1; ring]
    ring
  · by_cases hnm1 : n = -1
    · subst hnm1; simp [h0Coeff]
    · unfold h0Coeff
      rw [ite_eq_right hn0, ite_eq_left (by omega : n ≤ -2), ite_eq_left (by omega : 0 ≤ -n - 2),
        hsign, show (-n - 2).toNat + 1 = (-n - 1).toNat by omega,
        show ∑ r ∈ Finset.range (-n - 1).toNat,
            qPow (2 * (-n - 2) * (-n - 2 - 1) + 2 * (r : ℤ) * (-n - 2 - (r : ℤ))) =
          qPow (14 * (n + 1)) * ∑ k ∈ Finset.range (-n - 1).toNat,
            qPow (2 * n * (n - 1) + 2 * ((k : ℤ) + 1) * (-n - 1 - (k : ℤ))) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [qPow_mul_qPow]; congr 1; ring]
      ring

/-- `H₀(±q⁷) = 0` by a 3-line involution `n ↦ -n - 2`. -/
lemma H0_at_seven {sx : ℤ} (hsx : sx ^ 2 = 1) : H0 sx 7 = 0 := by
  unfold H0 evalX
  have hsum := isQuadSeries_h0Coeff.summable_evalX sx 7
  have hneg : lsSum (fun n : ℤ ↦ h0Coeff n * zSignPow sx n * qPow (7 * n)) hsum =
      -(lsSum (fun n : ℤ ↦ h0Coeff n * zSignPow sx n * qPow (7 * n)) hsum) := by
    rw [← lsSum_neg, ← lsSum_neg_idx hsum, ← lsSum_shift (isSummableLS_neg_idx hsum) 2]
    refine lsSum_congr _ _ fun n ↦ ?_
    rw [show -(n + 2) = -n - 2 by ring, h0Coeff_neg_sub_two n,
      show zSignPow sx (-n - 2) = zSignPow sx n by
        rw [show -n - 2 = -(n + 2 * 1) by ring, zSignPow_neg, zSignPow_add hsx, zSignPow_two_mul, mul_one],
      show -qPow (14 * (n + 1)) * h0Coeff n * zSignPow sx n * qPow (7 * (-n - 2)) =
        -(h0Coeff n * zSignPow sx n * (qPow (14 * (n + 1)) * qPow (7 * (-n - 2)))) by ring,
      qPow_mul_qPow, show 14 * (n + 1) + 7 * (-n - 2) = 7 * n by ring]
  exact (mul_eq_zero.mp (by linear_combination hneg :
    (2 : LSQ) * lsSum _ hsum = 0)).resolve_left (zC_ne_zero (by decide : (2 : ℤ) ≠ 0))

/-- `H₀(q²) = φ(-q²) = j(q²; q⁴)` by pairing `n` with `-n` (only boundary `r = 0` / `r = n` survives). -/
lemma H0_at_two : H0 1 2 = jTheta 1 2 4 (by omega) := by
  have hsym : ∀ n : ℤ,
      h0Coeff n * qPow (2 * n) + h0Coeff (-n) * qPow (2 * (-n)) =
        2 * zSignPow (-1) n * qPow (2 * n * n) := by
    intro n
    have hinv := h0Coeff_neg_sub_two (n - 2)
    rw [show -(n - 2) - 2 = -n by ring, show n - 2 + 1 = n - 1 by ring] at hinv
    have hq1 : qPow (14 * (n - 1)) * qPow (2 * (-n)) = qPow (10 * n - 14) * qPow (2 * n) := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    have hj : jCoeff 1 0 4 n * qPow (2 * n) = zSignPow (-1) n * qPow (2 * n * n) := by
      unfold jCoeff jExp; have := two_mul_div_two_mul_pred n
      rw [mul_assoc, qPow_mul_qPow, show 4 * (n * (n - 1) / 2) + 0 * n + 2 * n = 2 * n * n by linarith]
    rw [hinv]
    linear_combination qPow (2 * n) * h0Coeff_shift n + 2 * hj - h0Coeff (n - 2) * hq1
  ext d
  unfold H0 evalX jTheta
  obtain ⟨N₁, hN₁⟩ := (isQuadSeries_h0Coeff.summable_evalX 1 2).finCutoff d
  obtain ⟨N₂, hN₂⟩ := (isSummableLS_jTheta 1 2 (by omega : (0 : ℤ) < 4)).finCutoff d
  set M := max N₁ N₂ + 2
  rw [coeff_lsSum_eq_Icc _ (M := M) (fun n hn ↦ hN₁ n (by omega)),
    coeff_lsSum_eq_Icc _ (M := M) (fun n hn ↦ hN₂ n (by omega))]
  have hsplit : ∀ f : ℤ → ℚ,
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f n =
        f 0 + ∑ s ∈ Finset.range M, (f ((s + 1 : ℕ) : ℤ) + f (-((s + 1 : ℕ) : ℤ))) := by
    intro f
    induction M with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih, Finset.sum_range_succ]; ring
  rw [hsplit, hsplit]
  congr 1
  · simp [h0Coeff, jExp]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    set n : ℤ := ((s + 1 : ℕ) : ℤ)
    have h1 := two_mul_div_two_mul_pred n; have h2 := two_mul_div_two_mul_pred (-n)
    rw [zSignPow_one_base, zSignPow_one_base, mul_one, mul_one, ← HahnSeries.coeff_add, hsym n,
      show jExp 4 2 n = 2 * n * n by unfold jExp; linarith,
      show jExp 4 2 (-n) = 2 * n * n by unfold jExp; linarith,
      zSignPow_neg, ← HahnSeries.coeff_add]
    congr 1; ring

/-- `x^n`-coefficient of `S_{20}(q^a x⁻¹)`: `q^{10 n(n-1) - a n} / (1 + q^{-20 n})`. -/
noncomputable def sInvCoeff (a n : ℤ) : LSQ :=
  qPow (10 * n * (n - 1) - a * n) * invOneSub (-1) (-20 * n)

lemma isQuadSeries_sInvCoeff (a : ℤ) : IsQuadSeries (sInvCoeff a) := by
  refine ⟨1, (a.natAbs : ℤ) ^ 2 + 20, by omega, fun n d hd ↦ ?_⟩
  unfold sInvCoeff; rw [coeff_qPow_mul]
  apply coeff_invOneSub_eq_zero_of_lt_zero (by norm_num : (-1 : ℤ) ^ 2 = 1)
  have hsq : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by cases n <;> simp [Int.negSucc_eq]
  have ha : -((a.natAbs : ℤ) * (n.natAbs : ℤ)) ≤ -a * n := by
    have h0 := neg_abs_le (-a * n)
    rw [show -a * n = -(a * n) by ring, abs_neg, abs_mul, ← Int.natCast_natAbs, ← Int.natCast_natAbs] at h0
    linarith
  have := sq_nonneg (2 * (a.natAbs : ℤ) - (n.natAbs : ℤ))
  have := sq_nonneg ((n.natAbs : ℤ) - 1)
  have : -(n.natAbs : ℤ) ≤ -n := by omega
  norm_num at hd; nlinarith

lemma evalX_sInvCoeff (a : ℤ) {sx : ℤ} (_hsx : sx ^ 2 = 1) (ax : ℤ) :
    evalX (sInvCoeff a) (isQuadSeries_sInvCoeff a) sx ax = sSum 20 sx (a - ax) (by omega) := by
  unfold evalX sSum
  rw [← lsSum_neg_idx ((isQuadSeries_sInvCoeff a).summable_evalX sx ax)]
  refine lsSum_congr _ _ fun m ↦ ?_
  unfold sInvCoeff
  have h1 := two_mul_div_two_mul_pred (m + 1)
  rw [show (m + 1) * (m + 1 - 1) = m * (m + 1) by ring] at h1
  rw [show -20 * (-m) = 20 * m by ring, zSignPow_neg,
    show qPow (10 * (-m) * (-m - 1) - a * (-m)) * invOneSub (-1) (20 * m) * zSignPow sx m * qPow (ax * (-m)) =
      (qPow (10 * (-m) * (-m - 1) - a * (-m)) * qPow (ax * (-m))) * invOneSub (-1) (20 * m) * zSignPow sx m by ring,
    qPow_mul_qPow, show 10 * (-m) * (-m - 1) - a * (-m) + ax * (-m) =
      20 * (m * (m + 1) / 2) + (a - ax) * m by linarith, qPow_add]; ring

lemma sInvCoeff_shift10_12 (n : ℤ) :
    qPow (10 * n) * sInvCoeff 12 n = sInvCoeff 2 n := by
  unfold sInvCoeff; rw [← mul_assoc, qPow_mul_qPow]; congr 2; ring

lemma sInvCoeff_shift10_2 (n : ℤ) :
    qPow (10 * n) * sInvCoeff 2 n + sInvCoeff 12 n = jCoeff (-1) 8 20 n := by
  unfold sInvCoeff jCoeff jExp
  have h1 := two_mul_div_two_mul_pred n
  have hmul := mul_invOneSub (by norm_num : (-1 : ℤ) ^ 2 = 1) (-20 * n) (by omega)
  rw [zC_neg, zC_one, neg_mul, one_mul, sub_neg_eq_add] at hmul
  rw [neg_neg, zSignPow_one_base, one_mul,
    show 20 * (n * (n - 1) / 2) + 8 * n = 10 * n * (n - 1) + 8 * n by linarith,
    ← mul_assoc, qPow_mul_qPow,
    show 10 * n + (10 * n * (n - 1) - 2 * n) = 10 * n * (n - 1) + 8 * n by ring,
    show 10 * n * (n - 1) - 12 * n = (10 * n * (n - 1) + 8 * n) + -20 * n by ring,
    qPow_add (10 * n * (n - 1) + 8 * n) (-20 * n)]
  linear_combination qPow (10 * n * (n - 1) + 8 * n) * hmul

/-- Exact convolution identity corresponding to `J₁₀ · j(-q⁻² x; q²⁰) j(-q⁸ x; q²⁰) = J₂₀² · j(-q⁻² x; q¹⁰)`. -/
lemma J10_mul_conv_j20 (n : ℤ) :
    toLSQ (eulerProdPow ℤ 10) *
      conv (jCoeff (-1) (-2) 20) (jCoeff (-1) 8 20)
        (isQuadSeries_jCoeff (-1) (-2) (by omega)) (isQuadSeries_jCoeff (-1) 8 (by omega)) n =
      (toLSQ (eulerProdPow ℤ 20)) ^ 2 * jCoeff (-1) (-2) 10 n := by
  have hpsi10 : toLSQ (eulerProdPow ℤ 10) * jTheta (-1) 10 40 (by omega) =
      (toLSQ (eulerProdPow ℤ 20)) ^ 2 := by
    have h1 := congrArg (fun f ↦ toLSQ (PowerSeries.expand 10 (by decide) f)) (ramanujanPsi_mul_eulerProd ℤ)
    rw [map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide : 10 ≠ 0),
      eulerProdPow_eq_expand ℤ (by decide : 2 ≠ 0), expand_expand_eq] at h1
    change toLSQ (eulerProdPow ℤ 10 * (ramanujanPsi ℤ).expand 10 (by decide)) =
      toLSQ (((eulerProd ℤ).expand 20 (by decide)) ^ 2) at h1
    rw [← eulerProdPow_eq_expand ℤ (by decide : 20 ≠ 0), map_mul, map_pow] at h1
    have hj40 : jTheta (-1) 10 40 (by omega) = toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) := by
      have h2 := jTheta_dissect2 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (Q := 10) (by omega)
      change jTheta (-1) 0 10 (by omega) =
        jTheta (-1) 10 40 (by omega) - zC (-1) * qPow 0 * jTheta (-1) 30 40 (by omega) at h2
      have hpsi : jTheta (-1) 0 10 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) :=
        jTheta_psi (k := 10) (by omega)
      rw [hpsi, zC_neg, zC_one, qPow_zero, mul_one, neg_mul, one_mul,
        sub_neg_eq_add, show jTheta (-1) 30 40 (by omega) = jTheta (-1) 10 40 (by omega) by
          simpa [show (40 : ℤ) - 10 = 30 by norm_num] using
            jTheta_sub (by norm_num : (-1 : ℤ) ^ 2 = 1) 10 (Q := 40) (by omega)] at h2
      have h2ne : (2 : LSQ) ≠ 0 := zC_ne_zero (by decide : (2 : ℤ) ≠ 0)
      exact mul_left_cancel₀ h2ne (by linear_combination -h2)
    rw [hj40]; exact h1
  have hconv : conv (jCoeff (-1) (-2) 20) (jCoeff (-1) 8 20)
      (isQuadSeries_jCoeff (-1) (-2) (by omega)) (isQuadSeries_jCoeff (-1) 8 (by omega)) n =
      jTheta (-1) 10 40 (by omega) * jCoeff (-1) (-2) 10 n := by
    unfold TenthOrder.conv jTheta; rw [← lsSum_mul_right]
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← lsSum_shift _ m]
      refine lsSum_congr _ _ fun r ↦ ?_
      unfold jCoeff; simp only [neg_neg, zSignPow_one_base, one_mul, qPow_mul_qPow]; congr 1
      have := two_mul_div_two_mul_pred (r + m); have := two_mul_div_two_mul_pred (m + m - (r + m))
      have := two_mul_div_two_mul_pred r; have := two_mul_div_two_mul_pred (m + m)
      unfold jExp; linarith
    · rw [← lsSum_neg_idx _, ← lsSum_shift _ (-(m + 1))]
      refine lsSum_congr _ _ fun r ↦ ?_
      unfold jCoeff; simp only [neg_neg, zSignPow_one_base, one_mul, qPow_mul_qPow]; congr 1
      rw [show -(r + -(m + 1)) = m + 1 - r by ring]
      have := two_mul_div_two_mul_pred (m + 1 - r)
      have := two_mul_div_two_mul_pred (2 * m + 1 - (m + 1 - r))
      have := two_mul_div_two_mul_pred r; have := two_mul_div_two_mul_pred (2 * m + 1)
      unfold jExp; linarith
  rw [hconv, ← mul_assoc, hpsi10]

/-! ### Section 6: Proof of the Tenth-Order Master Identity `master_H0_eq` -/

private lemma conv_right_comm {c₁ c₂ c₃ : ℤ → LSQ}
    (h₁ : IsQuadSeries c₁) (h₂ : IsQuadSeries c₂) (h₃ : IsQuadSeries c₃) (m : ℤ) :
    conv (conv c₁ c₂ h₁ h₂) c₃ (h₁.conv h₂) h₃ m =
      conv (conv c₁ c₃ h₁ h₃) c₂ (h₁.conv h₃) h₂ m := by
  ext d
  obtain ⟨L1, hL1⟩ := h₁.bddBelow
  obtain ⟨L2, hL2⟩ := h₂.bddBelow
  obtain ⟨L3, hL3⟩ := h₃.bddBelow
  obtain ⟨N1, hN1⟩ := ((h₁.conv h₂).summable_conv h₃ m).finCutoff d
  obtain ⟨N2, hN2⟩ := ((h₁.conv h₃).summable_conv h₂ m).finCutoff d
  obtain ⟨β1, B1, hβ1, hb1⟩ := id h₁
  obtain ⟨β2, B2, hβ2, hb2⟩ := id h₂
  obtain ⟨β3, B3, hβ3, hb3⟩ := id h₃
  set D := d.natAbs + L1.natAbs + L2.natAbs + L3.natAbs
  set M : ℕ := max N1 N2 + (β1 + β2 + β3) * D + B1.natAbs + B2.natAbs + B3.natAbs + m.natAbs + 6
  set K : ℕ := 3 * M + 4
  have htri_zero : ∀ a b c : ℤ, a + b + c = m →
      (M < a.natAbs ∨ M < b.natAbs ∨ M < c.natAbs) →
      (c₁ a * c₂ b * c₃ c).coeff d = 0 := by
    intro a b c habc hbig
    have hstep : ∀ (f g : LSQ) (Lf Lg : ℤ), (∀ e < Lf, f.coeff e = 0) → (∀ e < Lg, g.coeff e = 0) →
        (∀ e ≤ d - Lg, f.coeff e = 0) → (f * g).coeff d = 0 := fun f g Lf Lg hf hg h0 ↦ by
      rw [coeff_mul_eq_sum_Icc f g hf hg d]
      exact Finset.sum_eq_zero fun e he ↦ by simp only [Finset.mem_Icc] at he; rw [h0 e he.2, zero_mul]
    have hqbound : ∀ (β : ℕ) (B : ℤ) (f : ℤ → LSQ), 0 < β →
        (∀ u v, (β : ℤ) * v < u * u - B → (f u).coeff v = 0) →
        β ≤ β1 + β2 + β3 → B.natAbs ≤ B1.natAbs + B2.natAbs + B3.natAbs →
        ∀ u v : ℤ, M < u.natAbs → v ≤ (D : ℤ) → (f u).coeff v = 0 := by
      intro β B f hβ hf hβle hBle u v hu hv
      apply hf u v
      have hsq : (u.natAbs : ℤ) * (u.natAbs : ℤ) = u * u := by cases u <;> simp [Int.negSucc_eq]
      have hB : B ≤ (B.natAbs : ℤ) := by omega
      have huM : (M : ℤ) < (u.natAbs : ℤ) := by exact_mod_cast hu
      have hM_nat : β * D + B.natAbs + 4 ≤ M := by
        have := Nat.mul_le_mul_right D hβle; dsimp only [M]; omega
      have hM_ge : ((β * D + B.natAbs + 4 : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_nat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hM_ge
      have : (β : ℤ) * v ≤ (β : ℤ) * (D : ℤ) := mul_le_mul_of_nonneg_left hv (by positivity)
      nlinarith
    have hlow_mul : ∀ (f g : LSQ) (Lf Lg : ℤ), (∀ e < Lf, f.coeff e = 0) →
        (∀ e < Lg, g.coeff e = 0) → ∀ e < Lf + Lg, (f * g).coeff e = 0 := fun f g Lf Lg hf hg e he ↦ by
      rw [coeff_mul_eq_sum_Icc f g hf hg e]
      exact Finset.sum_eq_zero fun x hx ↦ by simp only [Finset.mem_Icc] at hx; omega
    rcases hbig with ha | hb | hc
    · rw [mul_assoc]
      exact hstep _ _ L1 (L2 + L3) (hL1 a) (hlow_mul _ _ L2 L3 (hL2 b) (hL3 c))
        (fun e he ↦ hqbound β1 B1 c₁ hβ1 hb1 (by omega) (by omega) a e ha (by dsimp only [D]; omega))
    · rw [show c₁ a * c₂ b * c₃ c = c₂ b * (c₁ a * c₃ c) by ring]
      exact hstep _ _ L2 (L1 + L3) (hL2 b) (hlow_mul _ _ L1 L3 (hL1 a) (hL3 c))
        (fun e he ↦ hqbound β2 B2 c₂ hβ2 hb2 (by omega) (by omega) b e hb (by dsimp only [D]; omega))
    · rw [mul_comm]
      exact hstep _ _ L3 (L1 + L2) (hL3 c) (hlow_mul _ _ L1 L2 (hL1 a) (hL2 b))
        (fun e he ↦ hqbound β3 B3 c₃ hβ3 hb3 (by omega) (by omega) c e hc (by dsimp only [D]; omega))
  let S₁ := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let S₂ := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hL_eq : (conv (conv c₁ c₂ h₁ h₂) c₃ (h₁.conv h₂) h₃ m).coeff d =
      ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (c₁ a * c₂ b * c₃ (m - a - b)).coeff d := by
    change (lsSum (fun k ↦ conv c₁ c₂ h₁ h₂ k * c₃ (m - k)) _).coeff d = _
    have hinner : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (conv c₁ c₂ h₁ h₂ k * c₃ (m - k)).coeff d =
        ∑ a ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (c₁ a * c₂ (k - a) * c₃ (m - k)).coeff d := fun k _ ↦ by
      unfold TenthOrder.conv; rw [← lsSum_mul_right]
      exact coeff_lsSum_eq_Icc _ (M := K) fun a ha ↦ htri_zero a (k - a) (m - k) (by ring) (Or.inl (by omega))
    rw [coeff_lsSum_eq_Icc _ (M := K) (fun k hk ↦ hN1 k (by omega)), Finset.sum_congr rfl hinner]
    let F : ℤ × ℤ → ℚ := fun p ↦ (c₁ p.2 * c₂ (p.1 - p.2) * c₃ (m - p.1)).coeff d
    rw [show (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ a ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (c₁ a * c₂ (k - a) * c₃ (m - k)).coeff d) = ∑ p ∈ S₂, F p by simp only [S₂, F, Finset.sum_product],
        show (∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (c₁ a * c₂ b * c₃ (m - a - b)).coeff d) =
          ∑ p ∈ S₁.image (fun q : ℤ × ℤ ↦ (q.1 + q.2, q.1)), F p by
          rw [Finset.sum_image (by rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; ext <;> omega)]
          simp only [S₁, F, Finset.sum_product, add_sub_cancel_left, sub_add_eq_sub_sub]]
    symm
    refine Finset.sum_subset (fun p hp ↦ ?_) (fun ⟨k, a⟩ _ hnot ↦ ?_)
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
      simp only [S₁, S₂, Finset.mem_product, Finset.mem_Icc] at hab ⊢; omega
    · have hbig : M < a.natAbs ∨ M < (k - a).natAbs := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_image.mpr ⟨(a, k - a), by simp only [S₁, Finset.mem_product, Finset.mem_Icc]; omega, by simp⟩)
      exact htri_zero a (k - a) (m - k) (by ring) (hbig.imp id Or.inl)
  have hR_eq : (conv (conv c₁ c₃ h₁ h₃) c₂ (h₁.conv h₃) h₂ m).coeff d =
      ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (c₁ a * c₂ b * c₃ (m - a - b)).coeff d := by
    change (lsSum (fun k ↦ conv c₁ c₃ h₁ h₃ k * c₂ (m - k)) _).coeff d = _
    have hinner : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (conv c₁ c₃ h₁ h₃ k * c₂ (m - k)).coeff d =
        ∑ a ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (c₁ a * c₂ (m - k) * c₃ (k - a)).coeff d := fun k _ ↦ by
      unfold TenthOrder.conv; rw [← lsSum_mul_right, coeff_lsSum_eq_Icc _ (M := K) fun a ha ↦ by
        rw [show c₁ a * c₃ (k - a) * c₂ (m - k) = c₁ a * c₂ (m - k) * c₃ (k - a) by ring]
        exact htri_zero a (m - k) (k - a) (by ring) (Or.inl (by omega))]
      exact Finset.sum_congr rfl fun a _ ↦ by congr 1; ring
    rw [coeff_lsSum_eq_Icc _ (M := K) (fun k hk ↦ hN2 k (by omega)), Finset.sum_congr rfl hinner]
    let F : ℤ × ℤ → ℚ := fun p ↦ (c₁ p.2 * c₂ (m - p.1) * c₃ (p.1 - p.2)).coeff d
    rw [show (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ a ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (c₁ a * c₂ (m - k) * c₃ (k - a)).coeff d) = ∑ p ∈ S₂, F p by simp only [S₂, F, Finset.sum_product],
        show (∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (c₁ a * c₂ b * c₃ (m - a - b)).coeff d) =
          ∑ p ∈ S₁.image (fun q : ℤ × ℤ ↦ (m - q.2, q.1)), F p by
          rw [Finset.sum_image (by rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; ext <;> omega)]
          simp only [S₁, F, Finset.sum_product, sub_sub_cancel, show ∀ a b : ℤ, m - b - a = m - a - b by intros; ring]]
    symm
    refine Finset.sum_subset (fun p hp ↦ ?_) (fun ⟨k, a⟩ _ hnot ↦ ?_)
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
      simp only [S₁, S₂, Finset.mem_product, Finset.mem_Icc] at hab ⊢; omega
    · have hbig : M < a.natAbs ∨ M < (m - k).natAbs := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_image.mpr ⟨(a, m - k), by simp only [S₁, Finset.mem_product, Finset.mem_Icc]; omega, by simp⟩)
      exact htri_zero a (m - k) (k - a) (by ring) (hbig.imp id Or.inl)
  rw [hL_eq, hR_eq]

set_option maxHeartbeats 800000 in
/-- **Pole-Free Tenth-Order Master Identity** (valid for ALL `sx² = 1`, `ax : ℤ`, including `x = -q²`!):
$$j(-1; q^{20}) \Bigl(J_{20}^2\, j(-q^{-2} x; q^{10})\, H_0(x)
  - 2 J_{10}\, j(-q^{-2} x; q^{20})\, j(x; q^4)\, S_{20}(q^{12} x^{-1})
  - 2 q^{-4} x J_{10}\, j(-q^8 x; q^{20})\, j(q^2 x; q^4)\, S_{20}(q^2 x^{-1})\Bigr)$$
$$= J_{20}^2\, q^{-2}\, j(-1; q^4)\, j(q^{10}; q^{20})\, j(q^{-2} x; q^{10})\, j(q^6 x^2; q^{20}).$$ -/
theorem master_H0_poleFree_eq {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) :
    jTheta (-1) 0 20 (by omega) *
      ((toLSQ (eulerProdPow ℤ 20)) ^ 2 * jTheta (-sx) (ax - 2) 10 (by omega) * H0 sx ax -
       2 * toLSQ (eulerProdPow ℤ 10) * jTheta (-sx) (ax - 2) 20 (by omega) *
         jTheta sx ax 4 (by omega) * sSum 20 sx (12 - ax) (by omega) -
       2 * zC sx * qPow (ax - 4) * toLSQ (eulerProdPow ℤ 10) *
         jTheta (-sx) (ax + 8) 20 (by omega) * jTheta sx (ax + 2) 4 (by omega) *
         sSum 20 sx (2 - ax) (by omega)) =
    (toLSQ (eulerProdPow ℤ 20)) ^ 2 * qPow (-2) *
      jTheta (-1) 0 4 (by omega) * jTheta 1 10 20 (by omega) *
      jTheta sx (ax - 2) 10 (by omega) * jTheta 1 (6 + 2 * ax) 20 (by omega) := by
  have h4 : (0 : ℤ) < 4 := by omega
  have h10 : (0 : ℤ) < 10 := by omega
  have h20 : (0 : ℤ) < 20 := by omega
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  set J10 := toLSQ (eulerProdPow ℤ 10)
  set J20 := toLSQ (eulerProdPow ℤ 20)
  set j20 := jTheta (-1) 0 20 h20
  let cJ10m := jCoeff (-1) (-2) 10; let cJ10p := jCoeff 1 (-2) 10
  let cJ20a := jCoeff (-1) (-2) 20; let cJ20b := jCoeff (-1) 8 20
  let cJ4a  := jCoeff 1 0 4;        let cJ4b  := jCoeff 1 2 4
  let cS12  := sInvCoeff 12;        let cS2   := sInvCoeff 2
  have hcJ10m := isQuadSeries_jCoeff (-1) (-2) h10
  have hcJ10p := isQuadSeries_jCoeff 1 (-2) h10
  have hcJ20a := isQuadSeries_jCoeff (-1) (-2) h20
  have hcJ20b := isQuadSeries_jCoeff (-1) 8 h20
  have hcJ4a  := isQuadSeries_jCoeff 1 0 h4
  have hcJ4b  := isQuadSeries_jCoeff 1 2 h4
  have hcS12  := isQuadSeries_sInvCoeff 12
  have hcS2   := isQuadSeries_sInvCoeff 2
  let t0 : ℤ → LSQ := fun n ↦ J20 ^ 2 * conv cJ10m h0Coeff hcJ10m isQuadSeries_h0Coeff n
  have ht0 : IsQuadSeries t0 := (hcJ10m.conv isQuadSeries_h0Coeff).smul_lsq (J20 ^ 2)
  let t1 : ℤ → LSQ := fun n ↦
    2 * J10 * conv (conv cJ20a cJ4a hcJ20a hcJ4a) cS12 (hcJ20a.conv hcJ4a) hcS12 n
  have ht1 : IsQuadSeries t1 := ((hcJ20a.conv hcJ4a).conv hcS12).smul_lsq (2 * J10)
  let t2raw : ℤ → LSQ := conv (conv cJ20b cJ4b hcJ20b hcJ4b) cS2 (hcJ20b.conv hcJ4b) hcS2
  have ht2raw : IsQuadSeries t2raw := (hcJ20b.conv hcJ4b).conv hcS2
  let t2 : ℤ → LSQ := fun n ↦ 2 * qPow (-4) * J10 * t2raw (n - 1)
  have ht2 : IsQuadSeries t2 := (ht2raw.mulX 1).smul_lsq (2 * qPow (-4) * J10)
  let Lc : ℤ → LSQ := fun n ↦ j20 * (t0 n - t1 n - t2 n)
  have hLc : IsQuadSeries Lc := ((ht0.sub ht1).sub ht2).smul_lsq j20
  set CR : LSQ := J20 ^ 2 * qPow (-2) * jTheta (-1) 0 4 h4 * jTheta 1 10 20 h20
  let Rc : ℤ → LSQ := fun n ↦ CR * conv cJ10p j2Coeff hcJ10p isQuadSeries_j2Coeff n
  have hRc : IsQuadSeries Rc := (hcJ10p.conv isQuadSeries_j2Coeff).smul_lsq CR
  let Δc : ℤ → LSQ := fun n ↦ Lc n - Rc n
  have hΔc : IsQuadSeries Δc := hLc.sub hRc
  have heval_Δ : ∀ {s : ℤ}, s ^ 2 = 1 → ∀ a : ℤ,
      evalX Δc hΔc s a =
        j20 * (J20 ^ 2 * jTheta (-s) (a - 2) 10 h10 * H0 s a -
               2 * J10 * jTheta (-s) (a - 2) 20 h20 * jTheta s a 4 h4 * sSum 20 s (12 - a) h20 -
               2 * zC s * qPow (a - 4) * J10 * jTheta (-s) (a + 8) 20 h20 *
                 jTheta s (a + 2) 4 h4 * sSum 20 s (2 - a) h20) -
        CR * jTheta s (a - 2) 10 h10 * jTheta 1 (6 + 2 * a) 20 h20 := by
    intro s hs a
    change evalX (fun n ↦ Lc n - Rc n) (hLc.sub hRc) s a = _
    rw [evalX_sub hLc hRc]
    have hL_ev : evalX Lc hLc s a = j20 * (evalX t0 ht0 s a - evalX t1 ht1 s a - evalX t2 ht2 s a) := by
      change evalX (fun n ↦ j20 * (t0 n - t1 n - t2 n)) (((ht0.sub ht1).sub ht2).smul_lsq j20) s a = _
      rw [evalX_smul_lsq j20 ((ht0.sub ht1).sub ht2), evalX_sub (ht0.sub ht1) ht2, evalX_sub ht0 ht1]
    have ht0_ev : evalX t0 ht0 s a = J20 ^ 2 * (jTheta (-s) (a - 2) 10 h10 * H0 s a) := by
      change evalX (fun n ↦ J20 ^ 2 * conv cJ10m h0Coeff hcJ10m isQuadSeries_h0Coeff n) _ s a = _
      rw [evalX_smul_lsq (J20 ^ 2) (hcJ10m.conv isQuadSeries_h0Coeff),
        evalX_conv hcJ10m isQuadSeries_h0Coeff hs, evalX_jCoeff hm1 (-2) h10 hs a]
      simp only [show (-1 : ℤ) * s = -s by ring, show (-2 : ℤ) + a = a - 2 by ring]; rfl
    have ht1_ev : evalX t1 ht1 s a =
        2 * J10 * (jTheta (-s) (a - 2) 20 h20 * jTheta s a 4 h4 * sSum 20 s (12 - a) h20) := by
      change evalX (fun n ↦ 2 * J10 * conv (conv cJ20a cJ4a hcJ20a hcJ4a) cS12 (hcJ20a.conv hcJ4a) hcS12 n) _ s a = _
      rw [evalX_smul_lsq (2 * J10) ((hcJ20a.conv hcJ4a).conv hcS12),
        evalX_conv (hcJ20a.conv hcJ4a) hcS12 hs, evalX_conv hcJ20a hcJ4a hs,
        evalX_jCoeff hm1 (-2) h20 hs a, evalX_jCoeff h1 0 h4 hs a, evalX_sInvCoeff 12 hs a]
      simp only [show (-1 : ℤ) * s = -s by ring, show (1 : ℤ) * s = s by ring,
        show (-2 : ℤ) + a = a - 2 by ring, zero_add]
    have ht2_ev : evalX t2 ht2 s a =
        2 * qPow (-4) * J10 * (zC s * qPow a *
          (jTheta (-s) (a + 8) 20 h20 * jTheta s (a + 2) 4 h4 * sSum 20 s (2 - a) h20)) := by
      change evalX (fun n ↦ 2 * qPow (-4) * J10 * t2raw (n - 1)) _ s a = _
      rw [evalX_smul_lsq (2 * qPow (-4) * J10) (ht2raw.mulX 1), evalX_mulX 1 ht2raw hs a]
      dsimp only [t2raw]
      rw [evalX_conv (hcJ20b.conv hcJ4b) hcS2 hs, evalX_conv hcJ20b hcJ4b hs,
        evalX_jCoeff hm1 8 h20 hs a, evalX_jCoeff h1 2 h4 hs a, evalX_sInvCoeff 2 hs a]
      simp only [show (-1 : ℤ) * s = -s by ring, show (1 : ℤ) * s = s by ring,
        show (8 : ℤ) + a = a + 8 by ring, show (2 : ℤ) + a = a + 2 by ring, zSignPow_one, mul_one]
    have hR_ev : evalX Rc hRc s a = CR * (jTheta s (a - 2) 10 h10 * jTheta 1 (6 + 2 * a) 20 h20) := by
      change evalX (fun n ↦ CR * conv cJ10p j2Coeff hcJ10p isQuadSeries_j2Coeff n) _ s a = _
      rw [evalX_smul_lsq CR (hcJ10p.conv isQuadSeries_j2Coeff),
        evalX_conv hcJ10p isQuadSeries_j2Coeff hs, evalX_jCoeff h1 (-2) h10 hs a, evalX_j2Coeff hs a]
      simp only [show (1 : ℤ) * s = s by ring, show (-2 : ℤ) + a = a - 2 by ring]
    rw [hL_ev, ht0_ev, ht1_ev, ht2_ev, hR_ev]
    have hq4 : qPow (-4) * qPow a = qPow (a - 4) := by rw [qPow_mul_qPow]; congr 1; ring
    linear_combination -2 * j20 * zC s * J10 * jTheta (-s) (a + 8) 20 h20 *
      jTheta s (a + 2) 4 h4 * sSum 20 s (2 - a) h20 * hq4
  have hrec : ∀ n : ℤ, Δc (n + 3) = qPow (10 * n + 4) * Δc n := by
    intro n
    suffices hsh : qPow (10 * n) * Δc n = qPow (-4) * Δc (n + 3) by
      calc Δc (n + 3) = qPow 4 * (qPow (-4) * Δc (n + 3)) := by rw [← mul_assoc, qPow_mul_qPow]; norm_num
        _ = qPow 4 * (qPow (10 * n) * Δc n) := by rw [← hsh]
        _ = qPow (10 * n + 4) * Δc n := by rw [← mul_assoc, qPow_mul_qPow, add_comm]
    have hR_sh : qPow (10 * n) * Rc n = qPow (-4) * Rc (n + 3) := by
      dsimp only [Rc]
      rw [mul_left_comm, conv_shift 10 hcJ10p isQuadSeries_j2Coeff n,
        conv_congr (hcJ10p.shift 10) ((hcJ10p.mulX (-1)).smul_lsq (-qPow 2))
          (isQuadSeries_j2Coeff.shift 10) ((isQuadSeries_j2Coeff.mulX (-2)).smul_lsq (-qPow (-6)))
          (fun k ↦ by simpa [zC_one, sub_neg_eq_add] using jCoeff_shift h1 (-2) 10 k)
          (fun k ↦ by simpa [sub_neg_eq_add] using j2Coeff_shift10 k),
        conv_smul_left (-qPow 2) (hcJ10p.mulX (-1)),
        conv_smul_right (-qPow (-6)) (hcJ10p.mulX (-1)) (isQuadSeries_j2Coeff.mulX (-2)),
        conv_mulX_left (-1) hcJ10p (isQuadSeries_j2Coeff.mulX (-2)),
        conv_mulX_right (-2) hcJ10p isQuadSeries_j2Coeff, show n - -1 - -2 = n + 3 by ring]
      have hq : (-qPow 2) * (-qPow (-6)) = qPow (-4) := by rw [neg_mul_neg, qPow_mul_qPow]; norm_num
      linear_combination CR * conv cJ10p j2Coeff hcJ10p isQuadSeries_j2Coeff (n + 3) * hq
    have ht0_sh : qPow (10 * n) * t0 n =
        qPow (-4) * (t0 (n + 3) - 2 * J20 ^ 2 * conv cJ10m cJ4a hcJ10m hcJ4a (n + 3)) := by
      dsimp only [t0]
      rw [mul_left_comm, conv_shift 10 hcJ10m isQuadSeries_h0Coeff n,
        conv_congr (hcJ10m.shift 10) ((hcJ10m.mulX (-1)).smul_lsq (qPow 2))
          (isQuadSeries_h0Coeff.shift 10)
          (((isQuadSeries_h0Coeff.mulX (-2)).sub ((hcJ4a.mulX (-2)).smul_lsq 2)).smul_lsq (qPow (-6)))
          (fun k ↦ by simpa [zC_neg, zC_one, sub_neg_eq_add] using jCoeff_shift hm1 (-2) 10 k)
          (fun k ↦ by
            have hs := h0Coeff_shift (k + 2)
            rw [show k + 2 - 2 = k by ring, show 10 * (k + 2) - 14 = 10 * k + 6 by ring] at hs
            rw [sub_neg_eq_add, show qPow (10 * k) = qPow (-6) * qPow (10 * k + 6) by rw [qPow_mul_qPow]; congr 1; ring,
              mul_assoc]; congr 1; linear_combination -hs),
        conv_smul_left (qPow 2) (hcJ10m.mulX (-1)),
        conv_smul_right (qPow (-6)) (hcJ10m.mulX (-1))
          ((isQuadSeries_h0Coeff.mulX (-2)).sub ((hcJ4a.mulX (-2)).smul_lsq 2)),
        conv_sub_right (hcJ10m.mulX (-1)) (isQuadSeries_h0Coeff.mulX (-2)) ((hcJ4a.mulX (-2)).smul_lsq 2),
        conv_smul_right 2 (hcJ10m.mulX (-1)) (hcJ4a.mulX (-2)),
        conv_mulX_left (-1) hcJ10m (isQuadSeries_h0Coeff.mulX (-2)),
        conv_mulX_left (-1) hcJ10m (hcJ4a.mulX (-2)),
        conv_mulX_right (-2) hcJ10m isQuadSeries_h0Coeff,
        conv_mulX_right (-2) hcJ10m hcJ4a, show n - -1 - -2 = n + 3 by ring]
      have hq : qPow 2 * qPow (-6) = qPow (-4) := by rw [qPow_mul_qPow]; norm_num
      linear_combination J20 ^ 2 * (conv cJ10m h0Coeff hcJ10m isQuadSeries_h0Coeff (n + 3) -
        2 * conv cJ10m cJ4a hcJ10m hcJ4a (n + 3)) * hq
    have ht1_sh : qPow (10 * n) * t1 n = qPow (-4) * t2 (n + 3) := by
      dsimp only [t1, t2, t2raw]
      rw [mul_left_comm, conv_shift 10 (hcJ20a.conv hcJ4a) hcS12 n,
        conv_congr ((hcJ20a.conv hcJ4a).shift 10) (((hcJ20b.conv hcJ4b).mulX (-2)).smul_lsq (qPow (-8)))
          (hcS12.shift 10) hcS2
          (fun k ↦ by
            rw [conv_shift 10 hcJ20a hcJ4a k,
              conv_congr (hcJ20a.shift 10) hcJ20b (hcJ4a.shift 10) ((hcJ4b.mulX (-2)).smul_lsq (qPow (-8)))
                jCoeff_shift10_20_m2 (fun m ↦ by simpa [sub_neg_eq_add] using jCoeff_shift10_4_0 m),
              conv_smul_right (qPow (-8)) hcJ20b (hcJ4b.mulX (-2)), conv_mulX_right (-2) hcJ20b hcJ4b])
          sInvCoeff_shift10_12,
        conv_smul_left (qPow (-8)) ((hcJ20b.conv hcJ4b).mulX (-2)) hcS2,
        conv_mulX_left (-2) (hcJ20b.conv hcJ4b) hcS2, show n - -2 = n + 3 - 1 by ring,
        show qPow (-8) = qPow (-4) * qPow (-4) by rw [qPow_mul_qPow]; norm_num]; ring
    have ht2_sh : qPow (10 * n) * t2 n =
        qPow (-4) * (t1 (n + 3) - 2 * J20 ^ 2 * conv cJ10m cJ4a hcJ10m hcJ4a (n + 3)) := by
      dsimp only [t2, t2raw, t1]
      have hq10 : qPow (10 * n) * qPow (-4) = qPow 6 * qPow (10 * (n - 1)) := by
        rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
      rw [show qPow (10 * n) * (2 * qPow (-4) * J10 *
            conv (conv cJ20b cJ4b hcJ20b hcJ4b) cS2 (hcJ20b.conv hcJ4b) hcS2 (n - 1)) =
          2 * (qPow (10 * n) * qPow (-4)) * J10 *
            conv (conv cJ20b cJ4b hcJ20b hcJ4b) cS2 (hcJ20b.conv hcJ4b) hcS2 (n - 1) by ring,
        hq10, show 2 * (qPow 6 * qPow (10 * (n - 1))) * J10 *
            conv (conv cJ20b cJ4b hcJ20b hcJ4b) cS2 (hcJ20b.conv hcJ4b) hcS2 (n - 1) =
          2 * qPow 6 * J10 * (qPow (10 * (n - 1)) *
            conv (conv cJ20b cJ4b hcJ20b hcJ4b) cS2 (hcJ20b.conv hcJ4b) hcS2 (n - 1)) by ring,
        conv_shift 10 (hcJ20b.conv hcJ4b) hcS2 (n - 1),
        conv_congr ((hcJ20b.conv hcJ4b).shift 10) (((hcJ20a.conv hcJ4a).mulX (-4)).smul_lsq (-qPow (-10)))
          (hcS2.shift 10) (hcJ20b.sub hcS12)
          (fun k ↦ by
            rw [conv_shift 10 hcJ20b hcJ4b k,
              conv_congr (hcJ20b.shift 10) ((hcJ20a.mulX (-1)).smul_lsq (qPow 2))
                (hcJ4b.shift 10) ((hcJ4a.mulX (-3)).smul_lsq (-qPow (-12)))
                (fun m ↦ by simpa [sub_neg_eq_add] using jCoeff_shift10_20_8 m)
                (fun m ↦ by simpa [sub_neg_eq_add] using jCoeff_shift10_4_2 m),
              conv_smul_left (qPow 2) (hcJ20a.mulX (-1)),
              conv_smul_right (-qPow (-12)) (hcJ20a.mulX (-1)) (hcJ4a.mulX (-3)),
              conv_mulX_left (-1) hcJ20a (hcJ4a.mulX (-3)),
              conv_mulX_right (-3) hcJ20a hcJ4a, show k - -1 - -3 = k - -4 by ring]
            have hq : qPow 2 * (-qPow (-12)) = -qPow (-10) := by rw [mul_neg, qPow_mul_qPow]; norm_num
            linear_combination conv cJ20a cJ4a hcJ20a hcJ4a (k - -4) * hq)
          (fun k ↦ by linear_combination sInvCoeff_shift10_2 k),
        conv_smul_left (-qPow (-10)) ((hcJ20a.conv hcJ4a).mulX (-4)) (hcJ20b.sub hcS12),
        conv_sub_right ((hcJ20a.conv hcJ4a).mulX (-4)) hcJ20b hcS12,
        conv_mulX_left (-4) (hcJ20a.conv hcJ4a) hcJ20b,
        conv_mulX_left (-4) (hcJ20a.conv hcJ4a) hcS12, show n - 1 - -4 = n + 3 by ring]
      have hassoc : J10 * conv (conv cJ20a cJ4a hcJ20a hcJ4a) cJ20b (hcJ20a.conv hcJ4a) hcJ20b (n + 3) =
          J20 ^ 2 * conv cJ10m cJ4a hcJ10m hcJ4a (n + 3) := by
        rw [conv_right_comm hcJ20a hcJ4a hcJ20b (n + 3), ← conv_smul_left J10 (hcJ20a.conv hcJ20b) hcJ4a,
          conv_congr ((hcJ20a.conv hcJ20b).smul_lsq J10) (hcJ10m.smul_lsq (J20 ^ 2)) hcJ4a hcJ4a
            J10_mul_conv_j20 (fun _ ↦ rfl), conv_smul_left]
      have hq : qPow 6 * (-qPow (-10)) = -qPow (-4) := by rw [mul_neg, qPow_mul_qPow]; norm_num
      linear_combination 2 * qPow 6 * (-qPow (-10)) * hassoc +
        2 * (J20 ^ 2 * conv cJ10m cJ4a hcJ10m hcJ4a (n + 3) -
          J10 * conv (conv cJ20a cJ4a hcJ20a hcJ4a) cS12 (hcJ20a.conv hcJ4a) hcS12 (n + 3)) * hq
    dsimp only [Δc, Lc]; linear_combination j20 * (ht0_sh - ht1_sh - ht2_sh) - hR_sh
  have hpt0 : evalX Δc hΔc 1 2 = 0 := by
    rw [heval_Δ h1 2, show jTheta 1 (2 - 2) 10 h10 = 0 by rw [sub_self, jTheta_zero_one h10],
      show jTheta 1 (2 + 2) 4 h4 = 0 by
        rw [show (2 : ℤ) + 2 = 0 + 4 by norm_num, jTheta_shift h1 0 h4, jTheta_zero_one h4, mul_zero],
      H0_at_two, show (2 : ℤ) - 2 = 0 by norm_num, mul_zero, zero_mul, sub_zero, mul_zero, zero_mul, sub_zero]
    have hS10 : j20 * sSum 20 1 (12 - 2) h20 = jTheta (-1) 10 20 h20 * appellM h1 10 20 hm1 0 h20 := by
      rw [show (12 : ℤ) - 2 = 10 by norm_num]; exact (jTheta_neg_mul_appellM_neg_one h1 10 h20 (by omega)).symm
    have hM10 : 2 * appellM h1 10 20 hm1 0 h20 = j20 := by
      have hi := appellM_inv h1 10 hm1 0 h20
      have hs := appellM_shift_x h1 (-10) hm1 0 h20 (by intro ⟨h, _⟩; omega)
      rw [show (-10 : ℤ) + 20 = 10 by norm_num, zC_one, one_mul] at hs
      rw [neg_zero, show (1 : ℤ) * (-1) = -1 by norm_num, zC_neg, zC_one, neg_neg, one_mul, sub_zero] at hi
      rw [hi] at hs
      have hq : qPow (-10) * qPow 10 = 1 := by rw [qPow_mul_qPow]; norm_num
      linear_combination hs - appellM h1 10 20 hm1 0 h20 * hq
    have hsp : J20 ^ 2 * jTheta (-1) 0 10 h10 = J10 * jTheta (-1) 0 20 h20 * jTheta (-1) 10 20 h20 := by
      have h := jTheta_split2 hm1 0 h10; change J20 ^ 2 * _ = J10 * _ * jTheta (-1) (0 + 10) 20 h20 at h
      rwa [zero_add] at h
    linear_combination j20 * jTheta 1 2 4 h4 * hsp - 2 * J10 * j20 * jTheta 1 2 4 h4 * hS10 -
      J10 * j20 * jTheta 1 2 4 h4 * jTheta (-1) 10 20 h20 * hM10
  have hpt1 : evalX Δc hΔc 1 7 = 0 := by
    rw [heval_Δ h1 7, H0_at_seven h1,
      show jTheta 1 (6 + 2 * 7) 20 h20 = 0 by
        rw [show (6 : ℤ) + 2 * 7 = 0 + 20 by norm_num, jTheta_shift h1 0 h20, jTheta_zero_one h20, mul_zero],
      mul_zero, mul_zero, sub_zero, zero_sub, zC_one, mul_one,
      show (7 : ℤ) - 2 = 5 by norm_num, show (7 : ℤ) - 4 = 3 by norm_num]
    have hS5 : j20 * sSum 20 1 (12 - 7) h20 = jTheta (-1) 5 20 h20 * appellM h1 5 20 hm1 0 h20 := by
      rw [show (12 : ℤ) - 7 = 5 by norm_num]; exact (jTheta_neg_mul_appellM_neg_one h1 5 h20 (by omega)).symm
    have hSm5 : j20 * sSum 20 1 (2 - 7) h20 = jTheta (-1) (-5) 20 h20 * appellM h1 (-5) 20 hm1 0 h20 := by
      rw [show (2 : ℤ) - 7 = -5 by norm_num]; exact (jTheta_neg_mul_appellM_neg_one h1 (-5) h20 (by omega)).symm
    have hMm5 : appellM h1 (-5) 20 hm1 0 h20 = qPow 5 * appellM h1 5 20 hm1 0 h20 := by
      simpa [zC_neg, zC_one] using appellM_inv h1 5 hm1 0 h20
    have hj20_m5 : jTheta (-1) (-5) 20 h20 = qPow (-5) * jTheta (-1) 5 20 h20 := by
      simpa [zC_neg, zC_one] using jTheta_neg hm1 5 h20
    have hj20_15 : jTheta (-1) (7 + 8) 20 h20 = jTheta (-1) 5 20 h20 := by
      simpa [show (20 : ℤ) - 5 = 15 by norm_num] using jTheta_sub hm1 5 h20
    have hj4_9 : jTheta 1 (7 + 2) 4 h4 = -qPow (-3) * jTheta 1 7 4 h4 := by
      have h1' := jTheta_shift h1 5 h4; have h2' := jTheta_shift h1 3 h4
      have h3' := jTheta_sub h1 3 h4;   have h4' := jTheta_shift h1 1 h4
      norm_num [zC_one] at h1' h2' h3' h4'
      rw [show (7 : ℤ) + 2 = 9 by norm_num, h1', h4', h3', h2']
      have hq : qPow (-5) * qPow (-1) = qPow (-3) * qPow (-3) := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
      linear_combination jTheta 1 3 4 h4 * hq
    have hq1 : qPow 3 * qPow (-3) = 1 := by rw [qPow_mul_qPow]; norm_num
    have hq2 : qPow (-5) * qPow 5 = 1 := by rw [qPow_mul_qPow]; norm_num
    rw [show j20 * (-(2 * J10 * jTheta (-1) 5 20 h20 * jTheta 1 7 4 h4 * sSum 20 1 (12 - 7) h20) -
          2 * qPow 3 * J10 * jTheta (-1) (7 + 8) 20 h20 * jTheta 1 (7 + 2) 4 h4 * sSum 20 1 (2 - 7) h20) =
        -2 * J10 * jTheta (-1) 5 20 h20 * jTheta 1 7 4 h4 * (j20 * sSum 20 1 (12 - 7) h20) -
        2 * qPow 3 * J10 * jTheta (-1) (7 + 8) 20 h20 * jTheta 1 (7 + 2) 4 h4 * (j20 * sSum 20 1 (2 - 7) h20) by ring,
      hS5, hSm5, hMm5, hj20_m5, hj20_15, hj4_9]
    linear_combination 2 * J10 * jTheta (-1) 5 20 h20 ^ 2 * jTheta 1 7 4 h4 * appellM h1 5 20 hm1 0 h20 *
      (qPow (-5) * qPow 5 * hq1 + hq2)
  have hpt2 : evalX Δc hΔc (-1) 2 = 0 := by
    rw [heval_Δ hm1 2,
      show jTheta (-(-1)) (2 - 2) 10 h10 = 0 by rw [neg_neg, sub_self, jTheta_zero_one h10],
      show jTheta (-(-1)) (2 - 2) 20 h20 = 0 by rw [neg_neg, sub_self, jTheta_zero_one h20],
      show jTheta (-1) (2 + 2) 4 h4 = jTheta (-1) 0 4 h4 by
        simpa [zC_neg, zC_one, qPow_zero] using jTheta_shift hm1 0 h4,
      mul_zero, zero_mul, mul_zero, zero_mul, zero_mul, sub_zero, zero_sub, zC_neg, zC_one, neg_neg,
      show (2 : ℤ) - 4 = -2 by norm_num, show (2 : ℤ) + 8 = 10 by norm_num,
      show (2 : ℤ) - 2 = 0 by norm_num, show (6 : ℤ) + 2 * 2 = 10 by norm_num]
    have hkron : j20 * sSum 20 (-1) 0 h20 = J20 ^ 3 := jTheta_neg_one_mul_sSum_neg_one (k := 20) (by decide)
    have hprod10 : jTheta (-1) 0 10 h10 * jTheta 1 10 20 h20 = 2 * J10 * J20 := by
      have hpsi : jTheta (-1) 0 10 h10 = 2 * toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) :=
        jTheta_psi (k := 10) (by decide)
      have hphi : jTheta 1 10 20 h20 = toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide)) :=
        jTheta_phi_neg (k := 10) (by decide)
      rw [hpsi, hphi]
      have h1' : ramanujanPsi ℤ * negSubst ℤ (ramanujanPhi ℤ) = eulerProd ℤ * eulerProdPow ℤ 2 := by
        have hb : negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2 = (eulerProd ℤ) ^ 2 := by
          rw [negSubst_ramanujanPhi_eq_prod ℤ, ← eulerProd_mul_neg ℤ]
          calc eulerProd ℤ * qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * (eulerProd ℤ * qPochhammerInf (-X : ℤ⟦X⟧) X)
              = (eulerProd ℤ) ^ 2 * (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * qPochhammerInf (-X : ℤ⟦X⟧) X) := by ring
            _ = (eulerProd ℤ) ^ 2 := by rw [euler_odd_distinct ℤ, mul_one]
        have hu : IsUnit (eulerProd ℤ * eulerProdPow ℤ 2) := by
          rw [PowerSeries.isUnit_iff_constantCoeff]; simp [constantCoeff_eulerProd, constantCoeff_eulerProdPow]
        exact hu.mul_left_cancel <| by
          calc _ = (eulerProd ℤ * ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2) := by ring
            _ = (eulerProdPow ℤ 2) ^ 2 * (eulerProd ℤ) ^ 2 := by rw [ramanujanPsi_mul_eulerProd ℤ, hb]
            _ = _ := by ring
      have hexp := congrArg (fun f ↦ toLSQ (PowerSeries.expand 10 (by decide) f)) h1'
      simp only [map_mul] at hexp
      rw [← eulerProdPow_eq_expand ℤ (by decide : 10 ≠ 0),
        eulerProdPow_eq_expand ℤ (by decide : 2 ≠ 0), expand_expand_eq] at hexp
      change toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) *
          toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide)) =
        toLSQ (eulerProdPow ℤ 10) * toLSQ ((eulerProd ℤ).expand 20 (by decide)) at hexp
      rw [← eulerProdPow_eq_expand ℤ (by decide : 20 ≠ 0)] at hexp
      linear_combination 2 * hexp
    dsimp only [CR]
    linear_combination 2 * qPow (-2) * J10 * jTheta 1 10 20 h20 * jTheta (-1) 0 4 h4 * hkron -
      J20 ^ 2 * qPow (-2) * jTheta (-1) 0 4 h4 * jTheta 1 10 20 h20 * hprod10
  have hzero := theta_deg3_evalX_eq_zero Δc hΔc hrec hpt0 hpt1 hpt2 hsx ax
  rw [heval_Δ hsx ax] at hzero
  exact sub_eq_zero.mp hzero

/-- **Tenth-Order Master Identity in `appellM` Form** (valid whenever `¬(10 ∣ (ax - 2))`):
$$j(-1; q^{20})\, j(-q^{-2} x; q^{10})\, H_0(x)
  - 2\, j(-q^{-2} x; q^{10})\, j(x; q^4)\, M(q^{12} x^{-1}, 20, -1)
  - 2 q^{-2}\, j(-q^{-2} x; q^{10})\, j(q^2 x; q^4)\, M(q^2 x^{-1}, 20, -1)$$
$$= q^{-2}\, j(-1; q^4)\, j(q^{10}; q^{20})\, j(q^{-2} x; q^{10})\, j(q^6 x^2; q^{20}).$$ -/
theorem master_H0_eq {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) (hnd : ¬ (10 ∣ (ax - 2))) :
    jTheta (-1) 0 20 (by omega) * jTheta (-sx) (ax - 2) 10 (by omega) * H0 sx ax -
      2 * jTheta (-sx) (ax - 2) 10 (by omega) * jTheta sx ax 4 (by omega) *
        appellM hsx (12 - ax) 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) -
      2 * qPow (-2) * jTheta (-sx) (ax - 2) 10 (by omega) * jTheta sx (ax + 2) 4 (by omega) *
        appellM hsx (2 - ax) 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) =
    qPow (-2) * jTheta (-1) 0 4 (by omega) * jTheta 1 10 20 (by omega) *
      jTheta sx (ax - 2) 10 (by omega) * jTheta 1 (6 + 2 * ax) 20 (by omega) := by
  have h10 : (0 : ℤ) < 10 := by omega
  have h20 : (0 : ℤ) < 20 := by omega
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hnsx : (-sx) ^ 2 = 1 := by linear_combination hsx
  have hS1 := jTheta_neg_mul_appellM_neg_one hsx (12 - ax) h20 (fun ⟨k, hk⟩ ↦ hnd ⟨1 - 2 * k, by linarith⟩)
  have hS2 := jTheta_neg_mul_appellM_neg_one hsx (2 - ax) h20 (fun ⟨k, hk⟩ ↦ hnd ⟨-2 * k, by linarith⟩)
  have hj_sub : jTheta (-sx) (12 - ax) 20 h20 = jTheta (-sx) (ax + 8) 20 h20 := by
    simpa [show (20 : ℤ) - (12 - ax) = ax + 8 by ring] using (jTheta_sub hnsx (12 - ax) h20).symm
  have hj_neg : jTheta (-sx) (ax - 2) 20 h20 = zC sx * qPow (ax - 2) * jTheta (-sx) (2 - ax) 20 h20 := by
    simpa [zC_neg, show -(2 - ax) = ax - 2 by ring] using jTheta_neg hnsx (2 - ax) h20
  set J10 := toLSQ (eulerProdPow ℤ 10)
  set J20 := toLSQ (eulerProdPow ℤ 20)
  have hsp : J20 ^ 2 * jTheta (-sx) (ax - 2) 10 h10 =
      J10 * jTheta (-sx) (ax - 2) 20 h20 * jTheta (-sx) (ax + 8) 20 h20 := by
    have h := jTheta_split2 hnsx (ax - 2) h10
    change J20 ^ 2 * _ = J10 * _ * jTheta (-sx) (ax - 2 + 10) 20 h20 at h
    rwa [show ax - 2 + 10 = ax + 8 by ring] at h
  have hJ20_ne : J20 ^ 2 ≠ 0 := pow_ne_zero 2 fun h0 ↦ by
    have hc := congrArg (fun f : LSQ ↦ f.coeff 0) h0
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeff_toLSQ_ofNat,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProdPow ℤ (by decide : 20 ≠ 0)] at hc
    norm_num at hc
  have hq : qPow (-2) * qPow (ax - 2) = qPow (ax - 4) := by rw [qPow_mul_qPow]; congr 1; ring
  apply mul_left_cancel₀ hJ20_ne
  linear_combination master_H0_poleFree_eq hsx ax -
    2 * jTheta sx ax 4 (by omega) * appellM hsx (12 - ax) 20 hm1 0 h20 * hsp +
    2 * J10 * jTheta (-sx) (ax - 2) 20 h20 * jTheta sx ax 4 (by omega) * appellM hsx (12 - ax) 20 hm1 0 h20 * hj_sub -
    2 * J10 * jTheta (-sx) (ax - 2) 20 h20 * jTheta sx ax 4 (by omega) * hS1 -
    2 * qPow (-2) * jTheta sx (ax + 2) 4 (by omega) * appellM hsx (2 - ax) 20 hm1 0 h20 * hsp -
    2 * qPow (-2) * J10 * jTheta (-sx) (ax + 8) 20 h20 * jTheta sx (ax + 2) 4 (by omega) *
      appellM hsx (2 - ax) 20 hm1 0 h20 * hj_neg -
    2 * zC sx * J10 * jTheta (-sx) (ax + 8) 20 h20 * jTheta sx (ax + 2) 4 (by omega) *
      jTheta (-sx) (2 - ax) 20 h20 * appellM hsx (2 - ax) 20 hm1 0 h20 * hq -
    2 * zC sx * qPow (ax - 4) * J10 * jTheta (-sx) (ax + 8) 20 h20 * jTheta sx (ax + 2) 4 (by omega) * hS2

end LostNotebook.MockTheta.TenthOrder
