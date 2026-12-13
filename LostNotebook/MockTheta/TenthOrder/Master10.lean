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
    intro heq
    unfold jExp at heq
    have h2 := two_mul_div_two_mul_pred n
    have hsq : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by cases n <;> simp [Int.negSucc_eq]
    have ha : -((a.natAbs : ℤ) * (n.natAbs : ℤ)) ≤ a * n := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, ← abs_mul]; exact neg_abs_le (a * n)
    have hnn1 : 0 ≤ ((n.natAbs : ℤ) - 2 * (a.natAbs : ℤ) - 1) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with h | h <;> nlinarith
    have h1 : n * (n - 1) ≤ Q * (n * (n - 1)) := by nlinarith
    have h3 : -(n.natAbs : ℤ) ≤ -n := by omega
    have h4d : 4 * d = 2 * Q * (n * (n - 1)) + 4 * a * n := by linear_combination 4 * heq.symm + 2 * Q * h2
    have hd' : 4 * d < n * n - (4 * (a.natAbs : ℤ) ^ 2 + 4 * (a.natAbs : ℤ) + 4) := by
      have : ((4 : ℕ) : ℤ) * d = 4 * d := by norm_num
      linarith
    nlinarith
  unfold jCoeff
  rw [coeff_zSignPow_mul, coeff_qPow, ite_eq_right hne, mul_zero]

lemma evalX_jCoeff {s : ℤ} (_hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q)
    {sx : ℤ} (_hsx : sx ^ 2 = 1) (ax : ℤ) :
    evalX (jCoeff s a Q) (isQuadSeries_jCoeff s a hQ) sx ax = jTheta (s * sx) (a + ax) Q hQ := by
  unfold evalX jCoeff jTheta
  refine lsSum_congr _ _ fun n ↦ ?_
  have hsign : zSignPow (-s) n * zSignPow sx n = zSignPow (-(s * sx)) n := by
    rw [← zSignPow_mul_sign]; congr 1; ring
  have hexp : jExp Q a n + ax * n = jExp Q (a + ax) n := by unfold jExp; ring
  calc zSignPow (-s) n * qPow (jExp Q a n) * zSignPow sx n * qPow (ax * n)
      = (zSignPow (-s) n * zSignPow sx n) * (qPow (jExp Q a n) * qPow (ax * n)) := by ring
    _ = zSignPow (-(s * sx)) n * qPow (jExp Q (a + ax) n) := by rw [hsign, qPow_mul_qPow, hexp]

lemma jCoeff_shift {s : ℤ} (hs : s ^ 2 = 1) (a Q n : ℤ) :
    qPow (Q * n) * jCoeff s a Q n = -zC s * qPow (-a) * jCoeff s a Q (n + 1) := by
  unfold jCoeff
  have h1 := two_mul_div_two_mul_pred n
  have h2 := two_mul_div_two_mul_pred (n + 1)
  have hexp : Q * n + jExp Q a n = -a + jExp Q a (n + 1) := by
    unfold jExp
    have : 2 * (Q * n + (Q * (n * (n - 1) / 2) + a * n)) =
        2 * (-a + (Q * ((n + 1) * (n + 1 - 1) / 2) + a * (n + 1))) := by
      linear_combination Q * h1 - Q * h2
    omega
  have hns : (-s) ^ 2 = 1 := by ring_nf; exact hs
  have hsign : zSignPow (-s) (n + 1) = -zC s * zSignPow (-s) n := by
    rw [zSignPow_add hns, zSignPow_one, zC_neg]; ring
  have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
  rw [hsign]
  calc qPow (Q * n) * (zSignPow (-s) n * qPow (jExp Q a n))
      = zSignPow (-s) n * (qPow (Q * n) * qPow (jExp Q a n)) := by ring
    _ = zSignPow (-s) n * (qPow (-a) * qPow (jExp Q a (n + 1))) := by rw [qPow_mul_qPow, hexp, qPow_add]
    _ = (zC s * zC s) * zSignPow (-s) n * qPow (-a) * qPow (jExp Q a (n + 1)) := by rw [hs2]; ring
    _ = _ := by ring

lemma jCoeff_shift10_4_0 (n : ℤ) :
    qPow (10 * n) * jCoeff 1 0 4 n = qPow (-8) * jCoeff 1 2 4 (n + 2) := by
  unfold jCoeff
  have h1 := two_mul_div_two_mul_pred n
  have h2 := two_mul_div_two_mul_pred (n + 2)
  have hexp : 10 * n + jExp 4 0 n = -8 + jExp 4 2 (n + 2) := by
    unfold jExp
    have : 2 * (10 * n + (4 * (n * (n - 1) / 2) + 0 * n)) =
        2 * (-8 + (4 * ((n + 2) * ((n + 2) - 1) / 2) + 2 * (n + 2))) := by
      linear_combination 4 * h1 - 4 * h2
    omega
  have hsign : zSignPow (-1 : ℤ) (n + 2) = zSignPow (-1 : ℤ) n := by
    rw [zSignPow_add (by norm_num), show (2 : ℤ) = 2 * 1 by ring, zSignPow_two_mul, mul_one]
  rw [hsign, mul_left_comm, qPow_mul_qPow, hexp, qPow_add]; ring

lemma jCoeff_shift10_4_2 (n : ℤ) :
    qPow (10 * n) * jCoeff 1 2 4 n = -qPow (-12) * jCoeff 1 0 4 (n + 3) := by
  unfold jCoeff
  have h1 := two_mul_div_two_mul_pred n
  have h2 := two_mul_div_two_mul_pred (n + 3)
  have hexp : 10 * n + jExp 4 2 n = -12 + jExp 4 0 (n + 3) := by
    unfold jExp
    have : 2 * (10 * n + (4 * (n * (n - 1) / 2) + 2 * n)) =
        2 * (-12 + (4 * ((n + 3) * ((n + 3) - 1) / 2) + 0 * (n + 3))) := by
      linear_combination 4 * h1 - 4 * h2
    omega
  have hsign : zSignPow (-1 : ℤ) (n + 3) = -zSignPow (-1 : ℤ) n := by
    rw [show n + 3 = n + 2 * 1 + 1 by ring, zSignPow_add (by norm_num), zSignPow_add (by norm_num),
      zSignPow_two_mul, zSignPow_one, zC_neg, zC_one]; ring
  rw [hsign, mul_left_comm, qPow_mul_qPow, hexp, qPow_add]; ring

lemma jCoeff_shift10_20_m2 (n : ℤ) :
    qPow (10 * n) * jCoeff (-1) (-2) 20 n = jCoeff (-1) 8 20 n := by
  unfold jCoeff jExp
  rw [mul_left_comm, qPow_mul_qPow]; congr 2; ring

lemma jCoeff_shift10_20_8 (n : ℤ) :
    qPow (10 * n) * jCoeff (-1) 8 20 n = qPow 2 * jCoeff (-1) (-2) 20 (n + 1) := by
  unfold jCoeff
  have h1 := two_mul_div_two_mul_pred n
  have h2 := two_mul_div_two_mul_pred (n + 1)
  have hexp : 10 * n + jExp 20 8 n = 2 + jExp 20 (-2) (n + 1) := by
    unfold jExp
    have : 2 * (10 * n + (20 * (n * (n - 1) / 2) + 8 * n)) =
        2 * (2 + (20 * ((n + 1) * ((n + 1) - 1) / 2) + (-2) * (n + 1))) := by
      linear_combination 20 * h1 - 20 * h2
    omega
  rw [neg_neg, zSignPow_one_base, zSignPow_one_base, one_mul, one_mul, qPow_mul_qPow, hexp, qPow_add]

/-- `x^n`-coefficient of `j(q^6 x²; q^{20})`. -/
noncomputable def j2Coeff (n : ℤ) : LSQ :=
  if n % 2 = 0 then jCoeff 1 6 20 (n / 2) else 0

lemma isQuadSeries_j2Coeff : IsQuadSeries j2Coeff := by
  obtain ⟨β, B, hβ, h⟩ := isQuadSeries_jCoeff 1 6 (Q := 20) (by omega)
  refine ⟨4 * β, 4 * B + 1, by omega, fun n d hd ↦ ?_⟩
  unfold j2Coeff
  split_ifs with h2
  · apply h (n / 2) d
    have hdiv : 2 * (n / 2) = n := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h2)
    have hsq : 4 * ((n / 2) * (n / 2)) = n * n := by
      calc 4 * ((n / 2) * (n / 2)) = (2 * (n / 2)) * (2 * (n / 2)) := by ring
        _ = n * n := by rw [hdiv]
    push_cast at hd
    nlinarith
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
    coeff_lsSum_eq_Icc _ (M := M) (fun m hm ↦ hN₂ m (by omega)),
    Nat.cast_mul, Nat.cast_ofNat]
  have hfilt : ∑ n ∈ Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ)),
      (j2Coeff n * zSignPow sx n * qPow (ax * n)).coeff d =
      ∑ n ∈ (Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ))).filter (fun n ↦ n % 2 = 0),
        (j2Coeff n * zSignPow sx n * qPow (ax * n)).coeff d := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦ ?_
    have hne : n % 2 ≠ 0 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
    simp [j2Coeff, hne]
  rw [hfilt]
  have himg : (Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ))).filter (fun n ↦ n % 2 = 0) =
      (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 2 * m) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, hm⟩; exact ⟨n / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [himg, Finset.sum_image (fun x _ y _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  unfold j2Coeff jCoeff
  rw [ite_eq_left (by omega : (2 * m) % 2 = 0), show 2 * m / 2 = m by omega,
    zSignPow_two_mul, mul_one, mul_assoc, qPow_mul_qPow]
  congr 1; congr 1; congr 1; unfold jExp; ring

lemma j2Coeff_shift10 (n : ℤ) :
    qPow (10 * n) * j2Coeff n = -qPow (-6) * j2Coeff (n + 2) := by
  unfold j2Coeff
  by_cases h2 : n % 2 = 0
  · have h2' : (n + 2) % 2 = 0 := by omega
    rw [ite_eq_left h2, ite_eq_left h2', show (n + 2) / 2 = n / 2 + 1 by omega]
    have hdiv : 2 * (n / 2) = n := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h2)
    rw [show 10 * n = 20 * (n / 2) by omega]
    have hs := jCoeff_shift (by norm_num : (1 : ℤ) ^ 2 = 1) 6 20 (n / 2)
    rw [zC_one, neg_mul, one_mul] at hs
    exact hs
  · have h2' : (n + 2) % 2 ≠ 0 := by omega
    rw [ite_eq_right h2, ite_eq_right h2', mul_zero, mul_zero]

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
  unfold h0Coeff
  split_ifs with h1 h2
  · rw [coeff_zSignPow_mul, HahnSeries.coeff_sum]
    convert mul_zero _
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrle : (r : ℤ) ≤ n := by have := Finset.mem_range.mp hr; omega
    have hprod : 0 ≤ 2 * (r : ℤ) * (n - (r : ℤ)) := by nlinarith
    have hsq : n * n - 4 ≤ 2 * n * (n - 1) := by nlinarith [sq_nonneg (n - 1)]
    rw [coeff_qPow, ite_eq_right (by omega)]
  · rw [HahnSeries.coeff_neg, coeff_zSignPow_mul, HahnSeries.coeff_sum]
    convert neg_zero
    convert mul_zero _
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkle : (k : ℤ) + 1 ≤ -n - 1 := by have := Finset.mem_range.mp hk; omega
    have hprod : 0 ≤ 2 * ((k : ℤ) + 1) * (-n - 1 - (k : ℤ)) := by nlinarith
    have hsq : n * n - 4 ≤ 2 * n * (n - 1) := by nlinarith [sq_nonneg (n - 1)]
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
    unfold jCoeff jExp
    have h2 := two_mul_div_two_mul_pred n
    have : 4 * (n * (n - 1) / 2) + 0 * n = 2 * n * (n - 1) := by linarith
    rw [this]
  rw [hj]
  by_cases hn2 : 2 ≤ n
  · -- Both n ≥ 0 and n - 2 ≥ 0
    have h1 : 0 ≤ n := by omega
    have h2 : 0 ≤ n - 2 := by omega
    unfold h0Coeff
    rw [ite_eq_left h1, ite_eq_left h2, hsign2]
    have hnat : n.toNat = (n - 2).toNat + 2 := by omega
    rw [hnat, Finset.sum_range_succ, Finset.sum_range_succ']
    have h0 : 2 * n * (n - 1) + 2 * ((0 : ℕ) : ℤ) * (n - ((0 : ℕ) : ℤ)) = 2 * n * (n - 1) := by ring
    have htop : 2 * n * (n - 1) + 2 * (((n - 2).toNat + 1 + 1 : ℕ) : ℤ) *
        (n - (((n - 2).toNat + 1 + 1 : ℕ) : ℤ)) = 2 * n * (n - 1) := by
      have : (((n - 2).toNat + 1 + 1 : ℕ) : ℤ) = n := by omega
      rw [this]; ring
    have hmid : ∑ k ∈ Finset.range ((n - 2).toNat + 1),
        qPow (2 * n * (n - 1) + 2 * (((k + 1 : ℕ) : ℤ)) * (n - ((k + 1 : ℕ) : ℤ))) =
        qPow (10 * n - 14) * ∑ k ∈ Finset.range ((n - 2).toNat + 1),
          qPow (2 * (n - 2) * (n - 2 - 1) + 2 * (k : ℤ) * (n - 2 - (k : ℤ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [qPow_mul_qPow]; congr 1; push_cast; ring
    rw [h0, htop, hmid]; ring
  · by_cases hn1 : n = 1
    · subst hn1; unfold h0Coeff
      simp only [show (0 : ℤ) ≤ 1 by decide, ↓reduceIte, show ¬ (0 : ℤ) ≤ 1 - 2 by decide,
        show ¬ (1 : ℤ) - 2 ≤ -2 by decide, show (1 : ℤ).toNat = 1 by decide,
        Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one]
      norm_num [zSignPow]
    · by_cases hn0 : n = 0
      · subst hn0; unfold h0Coeff
        have hq : qPow (-14) * qPow 14 = 1 := by rw [qPow_mul_qPow]; norm_num
        simp only [le_refl, ↓reduceIte, show ¬ (0 : ℤ) ≤ 0 - 2 by decide,
          show (0 : ℤ) - 2 ≤ -2 by decide, show (0 : ℤ).toNat = 0 by decide,
          show (-(0 - 2) - 1 : ℤ).toNat = 1 by decide,
          Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero]
        norm_num [zSignPow]
        linear_combination hq
      · by_cases hnm1 : n = -1
        · subst hnm1; unfold h0Coeff
          have hq : qPow (-24) * qPow 28 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
          simp only [show ¬ (0 : ℤ) ≤ -1 by decide, show ¬ (-1 : ℤ) ≤ -2 by decide,
            show ¬ (0 : ℤ) ≤ -1 - 2 by decide, show (-1 : ℤ) - 2 ≤ -2 by decide,
            show (-(-1 - 2) - 1 : ℤ).toNat = 2 by decide,
            Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, ↓reduceIte]
          norm_num [zSignPow]
          linear_combination 2 * hq
        · -- n ≤ -2, so both n ≤ -2 and n - 2 ≤ -2
          have hle : n ≤ -2 := by omega
          have hle2 : n - 2 ≤ -2 := by omega
          unfold h0Coeff
          rw [ite_eq_right (by omega : ¬ 0 ≤ n), ite_eq_left hle,
            ite_eq_right (by omega : ¬ 0 ≤ n - 2), ite_eq_left hle2, hsign2]
          have hnat : (-(n - 2) - 1).toNat = (-n - 1).toNat + 2 := by omega
          rw [hnat, Finset.sum_range_succ, Finset.sum_range_succ']
          have h0 : 10 * n - 14 + (2 * (n - 2) * (n - 2 - 1) +
              2 * (((0 : ℕ) : ℤ) + 1) * (-(n - 2) - 1 - ((0 : ℕ) : ℤ))) = 2 * n * (n - 1) := by ring
          have htop : 10 * n - 14 + (2 * (n - 2) * (n - 2 - 1) +
              2 * ((((-n - 1).toNat + 1 : ℕ) : ℤ) + 1) *
                (-(n - 2) - 1 - (((-n - 1).toNat + 1 : ℕ) : ℤ))) = 2 * n * (n - 1) := by
            have : (((-n - 1).toNat + 1 : ℕ) : ℤ) = -n := by omega
            rw [this]; ring
          have hmid : qPow (10 * n - 14) * ∑ k ∈ Finset.range ((-n - 1).toNat),
              qPow (2 * (n - 2) * (n - 2 - 1) + 2 * (((k + 1 : ℕ) : ℤ) + 1) *
                (-(n - 2) - 1 - ((k + 1 : ℕ) : ℤ))) =
              ∑ k ∈ Finset.range ((-n - 1).toNat),
                qPow (2 * n * (n - 1) + 2 * ((k : ℤ) + 1) * (-n - 1 - (k : ℤ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [qPow_mul_qPow]; congr 1; push_cast; ring
          have hq0 : qPow (10 * n - 14) * qPow (2 * (n - 2) * (n - 2 - 1) +
              2 * (((0 : ℕ) : ℤ) + 1) * (-(n - 2) - 1 - ((0 : ℕ) : ℤ))) = qPow (2 * n * (n - 1)) := by
            rw [qPow_mul_qPow, h0]
          have hqt : qPow (10 * n - 14) * qPow (2 * (n - 2) * (n - 2 - 1) +
              2 * ((((-n - 1).toNat + 1 : ℕ) : ℤ) + 1) *
                (-(n - 2) - 1 - (((-n - 1).toNat + 1 : ℕ) : ℤ))) = qPow (2 * n * (n - 1)) := by
            rw [qPow_mul_qPow, htop]
          linear_combination zSignPow (-1) n * (hmid + hq0 + hqt)

/-- Involution symmetry of `h0Coeff`: `h0Coeff (-n - 2) = -q^{14(n + 1)} * h0Coeff n`. -/
lemma h0Coeff_neg_sub_two (n : ℤ) :
    h0Coeff (-n - 2) = -qPow (14 * (n + 1)) * h0Coeff n := by
  have hsign : zSignPow (-1 : ℤ) (-n - 2) = zSignPow (-1 : ℤ) n := by
    rw [show -n - 2 = -(n + 2 * 1) by ring, zSignPow_neg, zSignPow_add (by norm_num),
      zSignPow_two_mul, mul_one]
  by_cases hn0 : 0 ≤ n
  · unfold h0Coeff
    rw [ite_eq_left hn0, ite_eq_right (by omega : ¬ 0 ≤ -n - 2), ite_eq_left (by omega : -n - 2 ≤ -2),
      hsign, show -(-n - 2) - 1 = n + 1 by ring, show (n + 1).toNat = n.toNat + 1 by omega]
    have hsum : ∑ k ∈ Finset.range (n.toNat + 1),
        qPow (2 * (-n - 2) * (-n - 2 - 1) + 2 * ((k : ℤ) + 1) * (n + 1 - (k : ℤ))) =
        qPow (14 * (n + 1)) * ∑ r ∈ Finset.range (n.toNat + 1),
          qPow (2 * n * (n - 1) + 2 * (r : ℤ) * (n - (r : ℤ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [qPow_mul_qPow]; congr 1; ring
    rw [hsum]; ring
  · by_cases hnm1 : n = -1
    · subst hnm1; simp [h0Coeff]
    · have hle : n ≤ -2 := by omega
      have hge : 0 ≤ -n - 2 := by omega
      unfold h0Coeff
      rw [ite_eq_right hn0, ite_eq_left hle, ite_eq_left hge, hsign,
        show (-n - 2).toNat + 1 = (-n - 1).toNat by omega]
      have hsum : qPow (14 * (n + 1)) * ∑ k ∈ Finset.range (-n - 1).toNat,
          qPow (2 * n * (n - 1) + 2 * ((k : ℤ) + 1) * (-n - 1 - (k : ℤ))) =
          ∑ r ∈ Finset.range (-n - 1).toNat,
            qPow (2 * (-n - 2) * (-n - 2 - 1) + 2 * (r : ℤ) * (-n - 2 - (r : ℤ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [qPow_mul_qPow]; congr 1; ring
      rw [← hsum]; ring

/-- `H₀(±q⁷) = 0` by a 3-line involution `n ↦ -n - 2`. -/
lemma H0_at_seven {sx : ℤ} (hsx : sx ^ 2 = 1) : H0 sx 7 = 0 := by
  unfold H0 evalX
  have hsum := isQuadSeries_h0Coeff.summable_evalX sx 7
  have hneg : lsSum (fun n : ℤ ↦ h0Coeff n * zSignPow sx n * qPow (7 * n)) hsum =
      -(lsSum (fun n : ℤ ↦ h0Coeff n * zSignPow sx n * qPow (7 * n)) hsum) := by
    rw [← lsSum_neg, ← lsSum_neg_idx hsum, ← lsSum_shift (isSummableLS_neg_idx hsum) 2]
    refine lsSum_congr _ _ fun n ↦ ?_
    rw [show -(n + 2) = -n - 2 by ring, h0Coeff_neg_sub_two n]
    have hsign : zSignPow sx (-n - 2) = zSignPow sx n := by
      rw [show -n - 2 = -(n + 2 * 1) by ring, zSignPow_neg, zSignPow_add hsx, zSignPow_two_mul, mul_one]
    rw [hsign]
    calc -qPow (14 * (n + 1)) * h0Coeff n * zSignPow sx n * qPow (7 * (-n - 2))
        = -(h0Coeff n * zSignPow sx n * (qPow (14 * (n + 1)) * qPow (7 * (-n - 2)))) := by ring
      _ = -(h0Coeff n * zSignPow sx n * qPow (7 * n)) := by
            rw [qPow_mul_qPow, show 14 * (n + 1) + 7 * (-n - 2) = 7 * n by ring]
  have h2 : (2 : LSQ) * lsSum (fun n : ℤ ↦ h0Coeff n * zSignPow sx n * qPow (7 * n)) hsum = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (zC_ne_zero (by decide : (2 : ℤ) ≠ 0))

/-- `H₀(q²) = φ(-q²) = j(q²; q⁴)` by pairing `n` with `-n` (only boundary `r = 0` / `r = n` survives). -/
lemma H0_at_two : H0 1 2 = jTheta 1 2 4 (by omega) := by
  -- Use h0Coeff_shift + involution! Even simpler: compare n and -n directly!
  have hsym : ∀ n : ℤ, 0 < n →
      h0Coeff n * qPow (2 * n) + h0Coeff (-n) * qPow (2 * (-n)) =
        2 * zSignPow (-1) n * qPow (2 * n * n) := by
    intro n hn
    have hshift := h0Coeff_shift n
    -- Wait: h0Coeff (-n) = h0Coeff (-(n - 2) - 2) = -q^{14(n-1)} * h0Coeff (n - 2)!
    have hinv := h0Coeff_neg_sub_two (n - 2)
    rw [show -(n - 2) - 2 = -n by ring, show n - 2 + 1 = n - 1 by ring] at hinv
    rw [hinv]
    have hq1 : qPow (14 * (n - 1)) * qPow (2 * (-n)) = qPow (10 * n - 14) * qPow (2 * n) := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    have hj : jCoeff 1 0 4 n * qPow (2 * n) = zSignPow (-1) n * qPow (2 * n * n) := by
      unfold jCoeff jExp
      have h2 := two_mul_div_two_mul_pred n
      have : 4 * (n * (n - 1) / 2) + 0 * n + 2 * n = 2 * n * n := by linarith
      rw [mul_assoc, qPow_mul_qPow, this]
    calc h0Coeff n * qPow (2 * n) + -qPow (14 * (n - 1)) * h0Coeff (n - 2) * qPow (2 * (-n))
        = h0Coeff n * qPow (2 * n) - h0Coeff (n - 2) * (qPow (14 * (n - 1)) * qPow (2 * (-n))) := by ring
      _ = (h0Coeff n - qPow (10 * n - 14) * h0Coeff (n - 2)) * qPow (2 * n) := by rw [hq1]; ring
      _ = 2 * (jCoeff 1 0 4 n * qPow (2 * n)) := by rw [hshift]; ring
      _ = 2 * zSignPow (-1) n * qPow (2 * n * n) := by rw [hj]; ring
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
      have h1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
        Finset.sum_range_succ]; ring
  rw [hsplit, hsplit]
  congr 1
  · simp [h0Coeff, jExp]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    set n : ℤ := ((s + 1 : ℕ) : ℤ)
    have hL : (h0Coeff n * zSignPow 1 n * qPow (2 * n)).coeff d +
        (h0Coeff (-n) * zSignPow 1 (-n) * qPow (2 * (-n))).coeff d =
        (2 * zSignPow (-1) n * qPow (2 * n * n)).coeff d := by
      rw [zSignPow_one_base, zSignPow_one_base, mul_one, mul_one, ← HahnSeries.coeff_add,
        hsym n (by omega)]
    have hR : (zSignPow (-1) n * qPow (jExp 4 2 n)).coeff d +
        (zSignPow (-1) (-n) * qPow (jExp 4 2 (-n))).coeff d =
        (2 * zSignPow (-1) n * qPow (2 * n * n)).coeff d := by
      have h1 := two_mul_div_two_mul_pred n
      have h2 := two_mul_div_two_mul_pred (-n)
      have he1 : jExp 4 2 n = 2 * n * n := by unfold jExp; linarith
      have he2 : jExp 4 2 (-n) = 2 * n * n := by unfold jExp; linarith
      rw [he1, he2, zSignPow_neg, ← HahnSeries.coeff_add]
      congr 1; ring
    rw [hL, hR]

/-- `x^n`-coefficient of `S_{20}(q^a x⁻¹)`: `q^{10 n(n-1) - a n} / (1 + q^{-20 n})`. -/
noncomputable def sInvCoeff (a n : ℤ) : LSQ :=
  qPow (10 * n * (n - 1) - a * n) * invOneSub (-1) (-20 * n)

lemma isQuadSeries_sInvCoeff (a : ℤ) : IsQuadSeries (sInvCoeff a) := by
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  refine ⟨1, (a.natAbs : ℤ) ^ 2 + 20, by omega, fun n d hd ↦ ?_⟩
  unfold sInvCoeff
  rw [coeff_qPow_mul]
  apply coeff_invOneSub_eq_zero_of_lt_zero hm1
  have hsq : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by cases n <;> simp [Int.negSucc_eq]
  have ha : -((a.natAbs : ℤ) * (n.natAbs : ℤ)) ≤ -a * n := by
    have h0 := neg_abs_le (-a * n)
    rw [show -a * n = -(a * n) by ring, abs_neg, abs_mul, ← Int.natCast_natAbs, ← Int.natCast_natAbs] at h0
    linarith
  have hnn1 : 0 ≤ (2 * (a.natAbs : ℤ) - (n.natAbs : ℤ)) ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ ((n.natAbs : ℤ) - 1) ^ 2 := sq_nonneg _
  have h1 : -(n.natAbs : ℤ) ≤ -n := by omega
  have hd' : d < n * n - ((a.natAbs : ℤ) ^ 2 + 20) := by
    have : ((1 : ℕ) : ℤ) * d = d := by norm_num
    linarith
  nlinarith

lemma evalX_sInvCoeff (a : ℤ) {sx : ℤ} (_hsx : sx ^ 2 = 1) (ax : ℤ) :
    evalX (sInvCoeff a) (isQuadSeries_sInvCoeff a) sx ax = sSum 20 sx (a - ax) (by omega) := by
  unfold evalX sSum
  rw [← lsSum_neg_idx ((isQuadSeries_sInvCoeff a).summable_evalX sx ax)]
  refine lsSum_congr _ _ fun m ↦ ?_
  unfold sInvCoeff
  have h1 := two_mul_div_two_mul_pred (m + 1)
  have hm : (m + 1) * (m + 1 - 1) = m * (m + 1) := by ring
  rw [hm] at h1
  have h20 : 20 * (m * (m + 1) / 2) = 10 * m * (m + 1) := by linarith
  have hexp : 10 * (-m) * (-m - 1) - a * (-m) + ax * (-m) = 20 * (m * (m + 1) / 2) + (a - ax) * m := by
    rw [h20]; ring
  rw [show -20 * (-m) = 20 * m by ring, zSignPow_neg]
  calc qPow (10 * (-m) * (-m - 1) - a * (-m)) * invOneSub (-1) (20 * m) * zSignPow sx m * qPow (ax * (-m))
      = (qPow (10 * (-m) * (-m - 1) - a * (-m)) * qPow (ax * (-m))) * invOneSub (-1) (20 * m) * zSignPow sx m := by ring
    _ = qPow (20 * (m * (m + 1) / 2) + (a - ax) * m) * invOneSub (-1) (20 * m) * zSignPow sx m := by
          rw [qPow_mul_qPow, hexp]
    _ = _ := by rw [qPow_add]; ring

lemma sInvCoeff_shift10_12 (n : ℤ) :
    qPow (10 * n) * sInvCoeff 12 n = sInvCoeff 2 n := by
  unfold sInvCoeff
  rw [← mul_assoc, qPow_mul_qPow]; congr 2; ring

lemma sInvCoeff_shift10_2 (n : ℤ) :
    qPow (10 * n) * sInvCoeff 2 n + sInvCoeff 12 n = jCoeff (-1) 8 20 n := by
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  unfold sInvCoeff jCoeff jExp
  have h1 := two_mul_div_two_mul_pred n
  have h20 : 20 * (n * (n - 1) / 2) + 8 * n = 10 * n * (n - 1) + 8 * n := by linarith
  have hne : ¬ ((-1 : ℤ) = 1 ∧ -20 * n = 0) := by omega
  have hmul := mul_invOneSub hm1 (-20 * n) hne
  rw [zC_neg, zC_one, neg_mul, one_mul, sub_neg_eq_add] at hmul
  rw [neg_neg, zSignPow_one_base, one_mul, h20]
  calc qPow (10 * n) * (qPow (10 * n * (n - 1) - 2 * n) * invOneSub (-1) (-20 * n)) +
        qPow (10 * n * (n - 1) - 12 * n) * invOneSub (-1) (-20 * n)
      = (qPow (10 * n * (n - 1) + 8 * n) + qPow (10 * n * (n - 1) + 8 * n) * qPow (-20 * n)) *
          invOneSub (-1) (-20 * n) := by
          rw [← mul_assoc, qPow_mul_qPow, qPow_mul_qPow,
            show 10 * n + (10 * n * (n - 1) - 2 * n) = 10 * n * (n - 1) + 8 * n by ring,
            show 10 * n * (n - 1) + 8 * n + -20 * n = 10 * n * (n - 1) - 12 * n by ring]
          ring
    _ = qPow (10 * n * (n - 1) + 8 * n) * ((1 + qPow (-20 * n)) * invOneSub (-1) (-20 * n)) := by ring
    _ = qPow (10 * n * (n - 1) + 8 * n) := by rw [hmul, mul_one]

/-- Exact convolution identity corresponding to `J₁₀ · j(-q⁻² x; q²⁰) j(-q⁸ x; q²⁰) = J₂₀² · j(-q⁻² x; q¹⁰)`. -/
lemma J10_mul_conv_j20 (n : ℤ) :
    toLSQ (eulerProdPow ℤ 10) *
      conv (jCoeff (-1) (-2) 20) (jCoeff (-1) 8 20)
        (isQuadSeries_jCoeff (-1) (-2) (by omega)) (isQuadSeries_jCoeff (-1) 8 (by omega)) n =
      (toLSQ (eulerProdPow ℤ 20)) ^ 2 * jCoeff (-1) (-2) 10 n := by
  -- Both sides equal (J₁₀ * ψ(q¹⁰)) * jCoeff (-1) (-2) 10 n, and J₁₀ * ψ(q¹⁰) = J₂₀²!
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
      have hpsi : jTheta (-1) 0 10 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) :=
        jTheta_psi (k := 10) (by omega)
      change jTheta (-1) 0 10 (by omega) =
        jTheta (-1) 10 40 (by omega) - zC (-1) * qPow 0 * jTheta (-1) 30 40 (by omega) at h2
      rw [hpsi, zC_neg, zC_one, qPow_zero, mul_one, neg_mul, one_mul, sub_neg_eq_add] at h2
      have h30_10 : jTheta (-1) 30 40 (by omega) = jTheta (-1) 10 40 (by omega) := by
        have hs := jTheta_sub (by norm_num : (-1 : ℤ) ^ 2 = 1) 10 (Q := 40) (by omega)
        simpa [show (40 : ℤ) - 10 = 30 by norm_num] using hs
      rw [h30_10] at h2
      have : (2 : LSQ) * jTheta (-1) 10 40 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) := by
        linear_combination -h2
      exact mul_left_cancel₀ (zC_ne_zero (by decide : (2 : ℤ) ≠ 0)) this
    rw [hj40]; exact h1
  have hconv : conv (jCoeff (-1) (-2) 20) (jCoeff (-1) 8 20)
      (isQuadSeries_jCoeff (-1) (-2) (by omega)) (isQuadSeries_jCoeff (-1) 8 (by omega)) n =
      jTheta (-1) 10 40 (by omega) * jCoeff (-1) (-2) 10 n := by
    unfold TenthOrder.conv jTheta
    rw [← lsSum_mul_right]
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← lsSum_shift _ m]
      refine lsSum_congr _ _ fun r ↦ ?_
      unfold jCoeff
      simp only [neg_neg, zSignPow_one_base, one_mul, qPow_mul_qPow]
      congr 1
      have h2 := two_mul_div_two_mul_pred (r + m)
      have h3 := two_mul_div_two_mul_pred (m + m - (r + m))
      have h4 := two_mul_div_two_mul_pred r
      have h5 := two_mul_div_two_mul_pred (m + m)
      unfold jExp
      linarith
    · rw [← lsSum_neg_idx _, ← lsSum_shift _ (-(m + 1))]
      refine lsSum_congr _ _ fun r ↦ ?_
      unfold jCoeff
      simp only [neg_neg, zSignPow_one_base, one_mul, qPow_mul_qPow]
      congr 1
      have hk : -(r + -(m + 1)) = m + 1 - r := by ring
      rw [hk]
      have h2 := two_mul_div_two_mul_pred (m + 1 - r)
      have h3 := two_mul_div_two_mul_pred (2 * m + 1 - (m + 1 - r))
      have h4 := two_mul_div_two_mul_pred r
      have h5 := two_mul_div_two_mul_pred (2 * m + 1)
      unfold jExp
      linarith
  rw [hconv, ← mul_assoc, hpsi10]

/-! ### Section 6: Proof of the Tenth-Order Master Identity `master_H0_eq` -/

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
  -- Define the 4 quadratic-growth coefficient families for t0, t1, t2, and R
  let cJ10m := jCoeff (-1) (-2) 10
  let cJ10p := jCoeff 1 (-2) 10
  let cJ20a := jCoeff (-1) (-2) 20
  let cJ20b := jCoeff (-1) 8 20
  let cJ4a  := jCoeff 1 0 4
  let cJ4b  := jCoeff 1 2 4
  let cS12  := sInvCoeff 12
  let cS2   := sInvCoeff 2
  have hcJ10m : IsQuadSeries cJ10m := isQuadSeries_jCoeff (-1) (-2) h10
  have hcJ10p : IsQuadSeries cJ10p := isQuadSeries_jCoeff 1 (-2) h10
  have hcJ20a : IsQuadSeries cJ20a := isQuadSeries_jCoeff (-1) (-2) h20
  have hcJ20b : IsQuadSeries cJ20b := isQuadSeries_jCoeff (-1) 8 h20
  have hcJ4a  : IsQuadSeries cJ4a  := isQuadSeries_jCoeff 1 0 h4
  have hcJ4b  : IsQuadSeries cJ4b  := isQuadSeries_jCoeff 1 2 h4
  have hcS12  : IsQuadSeries cS12  := isQuadSeries_sInvCoeff 12
  have hcS2   : IsQuadSeries cS2   := isQuadSeries_sInvCoeff 2
  -- Build t0, t1, t2, R as quadratic-growth coefficient families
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
  -- Step 1: Evaluation of Δc at any (s, a) with s² = 1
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
    calc j20 * (J20 ^ 2 * (jTheta (-s) (a - 2) 10 h10 * H0 s a) -
            2 * J10 * (jTheta (-s) (a - 2) 20 h20 * jTheta s a 4 h4 * sSum 20 s (12 - a) h20) -
            2 * qPow (-4) * J10 * (zC s * qPow a *
              (jTheta (-s) (a + 8) 20 h20 * jTheta s (a + 2) 4 h4 * sSum 20 s (2 - a) h20))) -
          CR * (jTheta s (a - 2) 10 h10 * jTheta 1 (6 + 2 * a) 20 h20)
        = j20 * (J20 ^ 2 * jTheta (-s) (a - 2) 10 h10 * H0 s a -
            2 * J10 * jTheta (-s) (a - 2) 20 h20 * jTheta s a 4 h4 * sSum 20 s (12 - a) h20 -
            2 * zC s * (qPow (-4) * qPow a) * J10 * jTheta (-s) (a + 8) 20 h20 *
              jTheta s (a + 2) 4 h4 * sSum 20 s (2 - a) h20) -
          CR * jTheta s (a - 2) 10 h10 * jTheta 1 (6 + 2 * a) 20 h20 := by ring
      _ = _ := by rw [hq4]
  -- Step 2: Degree-3 shift recurrence Δc (n + 3) = qPow (10 * n + 4) * Δc n
  have hrec : ∀ n : ℤ, Δc (n + 3) = qPow (10 * n + 4) * Δc n := by
    -- Equivalently: qPow (10 * n) * Δc n = qPow (-4) * Δc (n + 3)
    intro n
    suffices hsh : qPow (10 * n) * Δc n = qPow (-4) * Δc (n + 3) by
      calc Δc (n + 3) = qPow 4 * (qPow (-4) * Δc (n + 3)) := by
            rw [← mul_assoc, qPow_mul_qPow]; norm_num
        _ = qPow 4 * (qPow (10 * n) * Δc n) := by rw [← hsh]
        _ = qPow (10 * n + 4) * Δc n := by
            rw [← mul_assoc, qPow_mul_qPow, add_comm]
    -- 2a) Rc shift: qPow (10 * n) * Rc n = qPow (-4) * Rc (n + 3)
    have hR_sh : qPow (10 * n) * Rc n = qPow (-4) * Rc (n + 3) := by
      dsimp only [Rc]
      rw [mul_left_comm, conv_shift 10 hcJ10p isQuadSeries_j2Coeff n]
      have h1' : ∀ k, qPow (10 * k) * cJ10p k = -qPow 2 * cJ10p (k - -1) := fun k ↦ by
        have := jCoeff_shift h1 (-2) 10 k
        rw [zC_one, neg_mul, one_mul, neg_neg] at this; simpa [sub_neg_eq_add] using this
      have h2' : ∀ k, qPow (10 * k) * j2Coeff k = -qPow (-6) * j2Coeff (k - -2) := fun k ↦ by
        simpa [sub_neg_eq_add] using j2Coeff_shift10 k
      rw [conv_congr (hcJ10p.shift 10) ((hcJ10p.mulX (-1)).smul_lsq (-qPow 2))
            (isQuadSeries_j2Coeff.shift 10) ((isQuadSeries_j2Coeff.mulX (-2)).smul_lsq (-qPow (-6)))
            h1' h2',
        conv_smul_left (-qPow 2) (hcJ10p.mulX (-1)),
        conv_smul_right (-qPow (-6)) (hcJ10p.mulX (-1)) (isQuadSeries_j2Coeff.mulX (-2)),
        conv_mulX_left (-1) hcJ10p (isQuadSeries_j2Coeff.mulX (-2)),
        conv_mulX_right (-2) hcJ10p isQuadSeries_j2Coeff,
        show n - -1 - -2 = n + 3 by ring]
      have hq : (-qPow 2) * (-qPow (-6)) = qPow (-4) := by
        rw [neg_mul_neg, qPow_mul_qPow]; norm_num
      calc CR * (-qPow 2 * (-qPow (-6) * conv cJ10p j2Coeff hcJ10p isQuadSeries_j2Coeff (n + 3)))
          = ((-qPow 2) * (-qPow (-6))) * (CR * conv cJ10p j2Coeff hcJ10p isQuadSeries_j2Coeff (n + 3)) := by ring
        _ = qPow (-4) * (CR * conv cJ10p j2Coeff hcJ10p isQuadSeries_j2Coeff (n + 3)) := by rw [hq]
    -- 2b) t0 shift: qPow (10 * n) * t0 n = qPow (-4) * (t0 (n + 3) - 2 * J20² * conv cJ10m cJ4a (n + 3))
    have ht0_sh : qPow (10 * n) * t0 n =
        qPow (-4) * (t0 (n + 3) - 2 * J20 ^ 2 * conv cJ10m cJ4a hcJ10m hcJ4a (n + 3)) := by
      dsimp only [t0]
      rw [mul_left_comm, conv_shift 10 hcJ10m isQuadSeries_h0Coeff n]
      have h1' : ∀ k, qPow (10 * k) * cJ10m k = qPow 2 * cJ10m (k - -1) := fun k ↦ by
        have := jCoeff_shift hm1 (-2) 10 k
        rw [zC_neg, zC_one, neg_neg, one_mul, neg_neg] at this; simpa [sub_neg_eq_add] using this
      have h2' : ∀ k, qPow (10 * k) * h0Coeff k =
          qPow (-6) * (h0Coeff (k - -2) - 2 * cJ4a (k - -2)) := fun k ↦ by
        have hs := h0Coeff_shift (k + 2)
        rw [show k + 2 - 2 = k by ring, show 10 * (k + 2) - 14 = 10 * k + 6 by ring] at hs
        have hq : qPow (10 * k) = qPow (-6) * qPow (10 * k + 6) := by
          rw [qPow_mul_qPow]; congr 1; ring
        rw [sub_neg_eq_add]
        calc qPow (10 * k) * h0Coeff k
            = qPow (-6) * (qPow (10 * k + 6) * h0Coeff k) := by rw [hq, mul_assoc]
          _ = qPow (-6) * (h0Coeff (k + 2) - 2 * cJ4a (k + 2)) := by
                congr 1; linear_combination -hs
      rw [conv_congr (hcJ10m.shift 10) ((hcJ10m.mulX (-1)).smul_lsq (qPow 2))
            (isQuadSeries_h0Coeff.shift 10)
            (((isQuadSeries_h0Coeff.mulX (-2)).sub ((hcJ4a.mulX (-2)).smul_lsq 2)).smul_lsq (qPow (-6)))
            h1' h2',
        conv_smul_left (qPow 2) (hcJ10m.mulX (-1)),
        conv_smul_right (qPow (-6)) (hcJ10m.mulX (-1))
          ((isQuadSeries_h0Coeff.mulX (-2)).sub ((hcJ4a.mulX (-2)).smul_lsq 2)),
        conv_sub_right (hcJ10m.mulX (-1)) (isQuadSeries_h0Coeff.mulX (-2)) ((hcJ4a.mulX (-2)).smul_lsq 2),
        conv_smul_right 2 (hcJ10m.mulX (-1)) (hcJ4a.mulX (-2)),
        conv_mulX_left (-1) hcJ10m (isQuadSeries_h0Coeff.mulX (-2)),
        conv_mulX_left (-1) hcJ10m (hcJ4a.mulX (-2)),
        conv_mulX_right (-2) hcJ10m isQuadSeries_h0Coeff,
        conv_mulX_right (-2) hcJ10m hcJ4a,
        show n - -1 - -2 = n + 3 by ring]
      have hq : qPow 2 * qPow (-6) = qPow (-4) := by rw [qPow_mul_qPow]; norm_num
      calc J20 ^ 2 * (qPow 2 * (qPow (-6) *
            (conv cJ10m h0Coeff hcJ10m isQuadSeries_h0Coeff (n + 3) -
             2 * conv cJ10m cJ4a hcJ10m hcJ4a (n + 3))))
          = (qPow 2 * qPow (-6)) *
              (J20 ^ 2 * conv cJ10m h0Coeff hcJ10m isQuadSeries_h0Coeff (n + 3) -
               2 * J20 ^ 2 * conv cJ10m cJ4a hcJ10m hcJ4a (n + 3)) := by ring
        _ = _ := by rw [hq]
    -- 2c) t1 shift: qPow (10 * n) * t1 n = qPow (-4) * t2 (n + 3)
    have ht1_sh : qPow (10 * n) * t1 n = qPow (-4) * t2 (n + 3) := by
      dsimp only [t1, t2, t2raw]
      rw [mul_left_comm, conv_shift 10 (hcJ20a.conv hcJ4a) hcS12 n]
      have h12 : ∀ k, qPow (10 * k) * conv cJ20a cJ4a hcJ20a hcJ4a k =
          qPow (-8) * conv cJ20b cJ4b hcJ20b hcJ4b (k - -2) := fun k ↦ by
        rw [conv_shift 10 hcJ20a hcJ4a k]
        rw [conv_congr (hcJ20a.shift 10) hcJ20b
              (hcJ4a.shift 10) ((hcJ4b.mulX (-2)).smul_lsq (qPow (-8)))
              jCoeff_shift10_20_m2 (fun m ↦ by simpa [sub_neg_eq_add] using jCoeff_shift10_4_0 m),
          conv_smul_right (qPow (-8)) hcJ20b (hcJ4b.mulX (-2)),
          conv_mulX_right (-2) hcJ20b hcJ4b]
      rw [conv_congr ((hcJ20a.conv hcJ4a).shift 10) (((hcJ20b.conv hcJ4b).mulX (-2)).smul_lsq (qPow (-8)))
            (hcS12.shift 10) hcS2 h12 sInvCoeff_shift10_12,
        conv_smul_left (qPow (-8)) ((hcJ20b.conv hcJ4b).mulX (-2)) hcS2,
        conv_mulX_left (-2) (hcJ20b.conv hcJ4b) hcS2, show n - -2 = n + 3 - 1 by ring]
      have hq : qPow (-8) = qPow (-4) * qPow (-4) := by rw [qPow_mul_qPow]; norm_num
      rw [hq]; ring
    -- 2d) t2 shift: qPow (10 * n) * t2 n = qPow (-4) * (t1 (n + 3) - 2 * J20² * conv cJ10m cJ4a (n + 3))
    have ht2_sh : qPow (10 * n) * t2 n =
        qPow (-4) * (t1 (n + 3) - 2 * J20 ^ 2 * conv cJ10m cJ4a hcJ10m hcJ4a (n + 3)) := by
      dsimp only [t2, t2raw, t1]
      have hq10 : qPow (10 * n) * (2 * qPow (-4) * J10 *
          conv (conv cJ20b cJ4b hcJ20b hcJ4b) cS2 (hcJ20b.conv hcJ4b) hcS2 (n - 1)) =
          2 * qPow 6 * J10 * (qPow (10 * (n - 1)) *
            conv (conv cJ20b cJ4b hcJ20b hcJ4b) cS2 (hcJ20b.conv hcJ4b) hcS2 (n - 1)) := by
        have hq : qPow (10 * n) * qPow (-4) = qPow 6 * qPow (10 * (n - 1)) := by
          rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
        set X2 := conv (conv cJ20b cJ4b hcJ20b hcJ4b) cS2 (hcJ20b.conv hcJ4b) hcS2 (n - 1)
        calc qPow (10 * n) * (2 * qPow (-4) * J10 * X2)
            = 2 * (qPow (10 * n) * qPow (-4)) * J10 * X2 := by ring
          _ = 2 * (qPow 6 * qPow (10 * (n - 1))) * J10 * X2 := by rw [hq]
          _ = 2 * qPow 6 * J10 * (qPow (10 * (n - 1)) * X2) := by ring
      rw [hq10, conv_shift 10 (hcJ20b.conv hcJ4b) hcS2 (n - 1)]
      have h12 : ∀ k, qPow (10 * k) * conv cJ20b cJ4b hcJ20b hcJ4b k =
          -qPow (-10) * conv cJ20a cJ4a hcJ20a hcJ4a (k - -4) := fun k ↦ by
        rw [conv_shift 10 hcJ20b hcJ4b k]
        rw [conv_congr (hcJ20b.shift 10) ((hcJ20a.mulX (-1)).smul_lsq (qPow 2))
              (hcJ4b.shift 10) ((hcJ4a.mulX (-3)).smul_lsq (-qPow (-12)))
              (fun m ↦ by simpa [sub_neg_eq_add] using jCoeff_shift10_20_8 m)
              (fun m ↦ by simpa [sub_neg_eq_add] using jCoeff_shift10_4_2 m),
          conv_smul_left (qPow 2) (hcJ20a.mulX (-1)),
          conv_smul_right (-qPow (-12)) (hcJ20a.mulX (-1)) (hcJ4a.mulX (-3)),
          conv_mulX_left (-1) hcJ20a (hcJ4a.mulX (-3)),
          conv_mulX_right (-3) hcJ20a hcJ4a,
          show k - -1 - -3 = k - -4 by ring]
        have hq : qPow 2 * (-qPow (-12)) = -qPow (-10) := by
          rw [mul_neg, qPow_mul_qPow]; norm_num
        calc qPow 2 * (-qPow (-12) * conv cJ20a cJ4a hcJ20a hcJ4a (k - -4))
            = (qPow 2 * (-qPow (-12))) * conv cJ20a cJ4a hcJ20a hcJ4a (k - -4) := by ring
          _ = -qPow (-10) * conv cJ20a cJ4a hcJ20a hcJ4a (k - -4) := by rw [hq]
      have hs2' : ∀ k, qPow (10 * k) * cS2 k = cJ20b k - cS12 k := fun k ↦ by
        have := sInvCoeff_shift10_2 k; linear_combination this
      rw [conv_congr ((hcJ20b.conv hcJ4b).shift 10) (((hcJ20a.conv hcJ4a).mulX (-4)).smul_lsq (-qPow (-10)))
            (hcS2.shift 10) (hcJ20b.sub hcS12) h12 hs2',
        conv_smul_left (-qPow (-10)) ((hcJ20a.conv hcJ4a).mulX (-4)) (hcJ20b.sub hcS12),
        conv_sub_right ((hcJ20a.conv hcJ4a).mulX (-4)) hcJ20b hcS12,
        conv_mulX_left (-4) (hcJ20a.conv hcJ4a) hcJ20b,
        conv_mulX_left (-4) (hcJ20a.conv hcJ4a) hcS12,
        show n - 1 - -4 = n + 3 by ring]
      -- Identify J10 * conv (conv cJ20a cJ4a) cJ20b (n + 3) = J20² * conv cJ10m cJ4a (n + 3)!
      -- Wait: by associativity & commutativity of conv (checked via evalX or directly via lsSum!):
      -- Even simpler: prove conv (conv cJ20a cJ4a) cJ20b m = conv (conv cJ20a cJ20b) cJ4a m!
      have hassoc : J10 * conv (conv cJ20a cJ4a hcJ20a hcJ4a) cJ20b (hcJ20a.conv hcJ4a) hcJ20b (n + 3) =
          J20 ^ 2 * conv cJ10m cJ4a hcJ10m hcJ4a (n + 3) := by
        -- Prove J10 * conv (conv cJ20a cJ4a) cJ20b m = J20^2 * conv cJ10m cJ4a m by direct double sum!
        have hcomm_assoc : conv (conv cJ20a cJ4a hcJ20a hcJ4a) cJ20b (hcJ20a.conv hcJ4a) hcJ20b (n + 3) =
            conv (conv cJ20a cJ20b hcJ20a hcJ20b) cJ4a (hcJ20a.conv hcJ20b) hcJ4a (n + 3) := by
          -- Both equal ∑_{a, b} cJ20a a * cJ4a b * cJ20b (n + 3 - a - b)!
          ext d
          set m := n + 3
          obtain ⟨L1, hL1⟩ := hcJ20a.bddBelow
          obtain ⟨L2, hL2⟩ := hcJ4a.bddBelow
          obtain ⟨L3, hL3⟩ := hcJ20b.bddBelow
          obtain ⟨N1, hN1⟩ := ((hcJ20a.conv hcJ4a).summable_conv hcJ20b m).finCutoff d
          obtain ⟨N2, hN2⟩ := ((hcJ20a.conv hcJ20b).summable_conv hcJ4a m).finCutoff d
          obtain ⟨β1, B1, hβ1, hb1⟩ := id hcJ20a
          obtain ⟨β2, B2, hβ2, hb2⟩ := id hcJ4a
          obtain ⟨β3, B3, hβ3, hb3⟩ := id hcJ20b
          set D := d.natAbs + L1.natAbs + L2.natAbs + L3.natAbs
          set M : ℕ := max N1 N2 + (β1 + β2 + β3) * D + B1.natAbs + B2.natAbs + B3.natAbs + m.natAbs + 6
          set K : ℕ := 3 * M + 4
          have htri_zero : ∀ a b c : ℤ, a + b + c = m →
              (M < a.natAbs ∨ M < b.natAbs ∨ M < c.natAbs) →
              (cJ20a a * cJ4a b * cJ20b c).coeff d = 0 := by
            intro a b c habc hbig
            have hstep : ∀ (f g : LSQ) (Lf Lg : ℤ), (∀ e < Lf, f.coeff e = 0) → (∀ e < Lg, g.coeff e = 0) →
                (∀ e ≤ d - Lg, f.coeff e = 0) → (f * g).coeff d = 0 := by
              intro f g Lf Lg hf hg h0
              rw [coeff_mul_eq_sum_Icc f g hf hg d]
              exact Finset.sum_eq_zero fun e he ↦ by simp only [Finset.mem_Icc] at he; rw [h0 e he.2, zero_mul]
            have hqbound : ∀ (β : ℕ) (B : ℤ) (f : ℤ → LSQ), 0 < β →
                (∀ u v, (β : ℤ) * v < u * u - B → (f u).coeff v = 0) →
                β ≤ β1 + β2 + β3 → B.natAbs ≤ B1.natAbs + B2.natAbs + B3.natAbs →
                ∀ u v : ℤ, M < u.natAbs → v ≤ (D : ℤ) → (f u).coeff v = 0 := by
              intro β B f hβ hf hβle hBle u v hu hv
              apply hf u v
              have hsq : (u.natAbs : ℤ) * (u.natAbs : ℤ) = u * u := by cases u <;> simp [Int.negSucc_eq]
              have hB : B ≤ (B.natAbs : ℤ) := le_trans (le_abs_self B) (by rw [Int.abs_eq_natAbs])
              have huM : (M : ℤ) < (u.natAbs : ℤ) := by exact_mod_cast hu
              have hM_nat : β * D + B.natAbs + 4 ≤ M := by
                have h1 : β * D ≤ (β1 + β2 + β3) * D := Nat.mul_le_mul_right D hβle
                dsimp only [M]; omega
              have hM_ge : (β : ℤ) * (D : ℤ) + (B.natAbs : ℤ) + 4 ≤ (M : ℤ) := by
                have h' : ((β * D + B.natAbs + 4 : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_nat
                simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
                exact h'
              have h1' : (β : ℤ) * v ≤ (β : ℤ) * (D : ℤ) := mul_le_mul_of_nonneg_left hv (by positivity)
              nlinarith
            have hlow_mul : ∀ (f g : LSQ) (Lf Lg : ℤ), (∀ e < Lf, f.coeff e = 0) →
                (∀ e < Lg, g.coeff e = 0) → ∀ e < Lf + Lg, (f * g).coeff e = 0 := by
              intro f g Lf Lg hf hg e he
              rw [coeff_mul_eq_sum_Icc f g hf hg e]
              exact Finset.sum_eq_zero fun x hx ↦ by simp only [Finset.mem_Icc] at hx; omega
            rcases hbig with ha | hb | hc
            · rw [mul_assoc]
              exact hstep (cJ20a a) (cJ4a b * cJ20b c) L1 (L2 + L3) (hL1 a)
                (hlow_mul _ _ L2 L3 (hL2 b) (hL3 c))
                (fun e he ↦ hqbound β1 B1 cJ20a hβ1 hb1 (by omega) (by omega) a e ha (by dsimp only [D]; omega))
            · rw [show cJ20a a * cJ4a b * cJ20b c = cJ4a b * (cJ20a a * cJ20b c) by ring]
              exact hstep (cJ4a b) (cJ20a a * cJ20b c) L2 (L1 + L3) (hL2 b)
                (hlow_mul _ _ L1 L3 (hL1 a) (hL3 c))
                (fun e he ↦ hqbound β2 B2 cJ4a hβ2 hb2 (by omega) (by omega) b e hb (by dsimp only [D]; omega))
            · rw [mul_comm]
              exact hstep (cJ20b c) (cJ20a a * cJ4a b) L3 (L1 + L2) (hL3 c)
                (hlow_mul _ _ L1 L2 (hL1 a) (hL2 b))
                (fun e he ↦ hqbound β3 B3 cJ20b hβ3 hb3 (by omega) (by omega) c e hc (by dsimp only [D]; omega))
          have hL_eq : (conv (conv cJ20a cJ4a hcJ20a hcJ4a) cJ20b (hcJ20a.conv hcJ4a) hcJ20b m).coeff d =
              ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                (cJ20a a * cJ4a b * cJ20b (m - a - b)).coeff d := by
            change (lsSum (fun k ↦ conv cJ20a cJ4a hcJ20a hcJ4a k * cJ20b (m - k)) _).coeff d = _
            rw [coeff_lsSum_eq_Icc _ (M := K) (fun k hk ↦ hN1 k (by omega))]
            have hinner : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
                (conv cJ20a cJ4a hcJ20a hcJ4a k * cJ20b (m - k)).coeff d =
                ∑ a ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (cJ20a a * cJ4a (k - a) * cJ20b (m - k)).coeff d := by
              intro k _
              unfold TenthOrder.conv
              rw [← lsSum_mul_right]
              exact coeff_lsSum_eq_Icc _ (M := K) fun a ha ↦
                htri_zero a (k - a) (m - k) (by ring) (Or.inl (by omega))
            rw [Finset.sum_congr rfl hinner]
            let S₁ := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
            let S₂ := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
            let F : ℤ × ℤ → ℚ := fun p ↦ (cJ20a p.2 * cJ4a (p.1 - p.2) * cJ20b (m - p.1)).coeff d
            have h1' : (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ a ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
                (cJ20a a * cJ4a (k - a) * cJ20b (m - k)).coeff d) = ∑ p ∈ S₂, F p := by
              simp only [S₂, F, Finset.sum_product]
            have h2' : (∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                (cJ20a a * cJ4a b * cJ20b (m - a - b)).coeff d) =
                ∑ p ∈ S₁.image (fun q : ℤ × ℤ ↦ (q.1 + q.2, q.1)), F p := by
              rw [Finset.sum_image (by rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; ext <;> omega)]
              simp only [S₁, F, Finset.sum_product, add_sub_cancel_left, sub_add_eq_sub_sub]
            rw [h1', h2']; symm
            refine Finset.sum_subset (fun p hp ↦ ?_) (fun p _ hnot ↦ ?_)
            · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
              simp only [S₁, S₂, Finset.mem_product, Finset.mem_Icc] at hab ⊢; omega
            · rcases p with ⟨k, a⟩
              have hbig : M < a.natAbs ∨ M < (k - a).natAbs := by
                by_contra hle; push Not at hle; apply hnot
                refine Finset.mem_image.mpr ⟨(a, k - a), ?_, by simp⟩
                simp only [S₁, Finset.mem_product, Finset.mem_Icc]; omega
              rcases hbig with ha | hb
              · exact htri_zero a (k - a) (m - k) (by ring) (Or.inl ha)
              · exact htri_zero a (k - a) (m - k) (by ring) (Or.inr (Or.inl hb))
          have hR_eq : (conv (conv cJ20a cJ20b hcJ20a hcJ20b) cJ4a (hcJ20a.conv hcJ20b) hcJ4a m).coeff d =
              ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                (cJ20a a * cJ4a b * cJ20b (m - a - b)).coeff d := by
            change (lsSum (fun k ↦ conv cJ20a cJ20b hcJ20a hcJ20b k * cJ4a (m - k)) _).coeff d = _
            rw [coeff_lsSum_eq_Icc _ (M := K) (fun k hk ↦ hN2 k (by omega))]
            have hinner : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
                (conv cJ20a cJ20b hcJ20a hcJ20b k * cJ4a (m - k)).coeff d =
                ∑ a ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (cJ20a a * cJ4a (m - k) * cJ20b (k - a)).coeff d := by
              intro k _
              unfold TenthOrder.conv
              rw [← lsSum_mul_right]
              rw [coeff_lsSum_eq_Icc _ (M := K) fun a ha ↦ by
                rw [show cJ20a a * cJ20b (k - a) * cJ4a (m - k) = cJ20a a * cJ4a (m - k) * cJ20b (k - a) by ring]
                exact htri_zero a (m - k) (k - a) (by ring) (Or.inl (by omega))]
              exact Finset.sum_congr rfl fun a _ ↦ by congr 1; ring
            rw [Finset.sum_congr rfl hinner]
            let S₁ := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
            let S₂ := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
            let F : ℤ × ℤ → ℚ := fun p ↦ (cJ20a p.2 * cJ4a (m - p.1) * cJ20b (p.1 - p.2)).coeff d
            have h1' : (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ a ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
                (cJ20a a * cJ4a (m - k) * cJ20b (k - a)).coeff d) = ∑ p ∈ S₂, F p := by
              simp only [S₂, F, Finset.sum_product]
            have h2' : (∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                (cJ20a a * cJ4a b * cJ20b (m - a - b)).coeff d) =
                ∑ p ∈ S₁.image (fun q : ℤ × ℤ ↦ (m - q.2, q.1)), F p := by
              rw [Finset.sum_image (by rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; ext <;> omega)]
              simp only [S₁, F, Finset.sum_product, sub_sub_cancel, show ∀ a b : ℤ, m - b - a = m - a - b by intros; ring]
            rw [h1', h2']; symm
            refine Finset.sum_subset (fun p hp ↦ ?_) (fun p _ hnot ↦ ?_)
            · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
              simp only [S₁, S₂, Finset.mem_product, Finset.mem_Icc] at hab ⊢; omega
            · rcases p with ⟨k, a⟩
              have hbig : M < a.natAbs ∨ M < (m - k).natAbs := by
                by_contra hle; push Not at hle; apply hnot
                refine Finset.mem_image.mpr ⟨(a, m - k), ?_, by simp⟩
                simp only [S₁, Finset.mem_product, Finset.mem_Icc]; omega
              rcases hbig with ha | hb
              · exact htri_zero a (m - k) (k - a) (by ring) (Or.inl ha)
              · exact htri_zero a (m - k) (k - a) (by ring) (Or.inr (Or.inl hb))
          rw [hL_eq, hR_eq]
        rw [hcomm_assoc, ← conv_smul_left J10 (hcJ20a.conv hcJ20b) hcJ4a,
          conv_congr ((hcJ20a.conv hcJ20b).smul_lsq J10) (hcJ10m.smul_lsq (J20 ^ 2)) hcJ4a hcJ4a
            J10_mul_conv_j20 (fun _ ↦ rfl),
          conv_smul_left]
      have hq : qPow 6 * (-qPow (-10)) = -qPow (-4) := by rw [mul_neg, qPow_mul_qPow]; norm_num
      linear_combination
        2 * qPow 6 * (-qPow (-10)) * hassoc +
        2 * (J20 ^ 2 * conv cJ10m cJ4a hcJ10m hcJ4a (n + 3) -
          J10 * conv (conv cJ20a cJ4a hcJ20a hcJ4a) cS12 (hcJ20a.conv hcJ4a) hcS12 (n + 3)) * hq
    have hΔ_sh : qPow (10 * n) * Δc n = qPow (-4) * Δc (n + 3) := by
      dsimp only [Δc, Lc]
      linear_combination j20 * (ht0_sh - ht1_sh - ht2_sh) - hR_sh
    exact hΔ_sh
  -- Step 3: Evaluate Δc at the 3 points: x = q², x = q⁷, x = -q²!
  -- Point 1: x = q² (s = 1, a = 2)
  have hpt0 : evalX Δc hΔc 1 2 = 0 := by
    rw [heval_Δ h1 2]
    have hj10_0 : jTheta 1 (2 - 2) 10 h10 = 0 := by rw [sub_self, jTheta_zero_one h10]
    have hj4_4 : jTheta 1 (2 + 2) 4 h4 = 0 := by
      rw [show (2 : ℤ) + 2 = 0 + 4 by norm_num, jTheta_shift h1 0 h4, jTheta_zero_one h4, mul_zero]
    have hS10 : j20 * sSum 20 1 (12 - 2) h20 = jTheta (-1) 10 20 h20 * appellM h1 10 20 hm1 0 h20 := by
      rw [show (12 : ℤ) - 2 = 10 by norm_num]
      exact (jTheta_neg_mul_appellM_neg_one h1 10 h20 (by omega)).symm
    -- Show 2 * appellM 1 10 20 (-1) 0 = j20 (by appellM_inv + appellM_shift_x!)
    have hM10 : 2 * appellM h1 10 20 hm1 0 h20 = j20 := by
      have hi := appellM_inv h1 10 hm1 0 h20
      have hs := appellM_shift_x h1 (-10) hm1 0 h20 (by intro ⟨h, _⟩; omega)
      rw [show (-10 : ℤ) + 20 = 10 by norm_num, zC_one, one_mul] at hs
      rw [neg_zero, show (1 : ℤ) * (-1) = -1 by norm_num, zC_neg, zC_one, neg_neg, one_mul,
        sub_zero] at hi
      rw [hi] at hs
      have hq : qPow (-10) * qPow 10 = 1 := by rw [qPow_mul_qPow]; norm_num
      have : appellM h1 10 20 hm1 0 h20 = j20 - appellM h1 10 20 hm1 0 h20 := by
        calc appellM h1 10 20 hm1 0 h20
            = j20 - (qPow (-10) * qPow 10) * appellM h1 10 20 hm1 0 h20 := by linear_combination hs
          _ = j20 - appellM h1 10 20 hm1 0 h20 := by rw [hq, one_mul]
      linear_combination this
    have hsp : J20 ^ 2 * jTheta (-1) 0 10 h10 =
        J10 * jTheta (-1) 0 20 h20 * jTheta (-1) 10 20 h20 := by
      have h := jTheta_split2 hm1 0 h10
      change J20 ^ 2 * jTheta (-1) 0 10 h10 =
        J10 * jTheta (-1) 0 20 h20 * jTheta (-1) (0 + 10) 20 h20 at h
      rwa [zero_add] at h
    rw [hj10_0, hj4_4, H0_at_two, show (2 : ℤ) - 2 = 0 by norm_num, mul_zero, zero_mul, sub_zero,
      mul_zero, zero_mul, sub_zero]
    calc j20 * (J20 ^ 2 * jTheta (-1) 0 10 h10 * jTheta 1 2 4 h4 -
          2 * J10 * jTheta (-1) 0 20 h20 * jTheta 1 2 4 h4 * sSum 20 1 (12 - 2) h20)
        = j20 * (J20 ^ 2 * jTheta (-1) 0 10 h10) * jTheta 1 2 4 h4 -
          2 * J10 * jTheta (-1) 0 20 h20 * jTheta 1 2 4 h4 * (j20 * sSum 20 1 (12 - 2) h20) := by ring
      _ = j20 * (J10 * jTheta (-1) 0 20 h20 * jTheta (-1) 10 20 h20) * jTheta 1 2 4 h4 -
          J10 * jTheta (-1) 0 20 h20 * jTheta 1 2 4 h4 * jTheta (-1) 10 20 h20 *
            (2 * appellM h1 10 20 hm1 0 h20) := by rw [hsp, hS10]; ring
      _ = 0 := by rw [hM10]; ring
  -- Point 2: x = q⁷ (s = 1, a = 7)
  have hpt1 : evalX Δc hΔc 1 7 = 0 := by
    rw [heval_Δ h1 7, H0_at_seven h1]
    have hj20_0 : jTheta 1 (6 + 2 * 7) 20 h20 = 0 := by
      rw [show (6 : ℤ) + 2 * 7 = 0 + 20 by norm_num, jTheta_shift h1 0 h20, jTheta_zero_one h20, mul_zero]
    have hS5 : j20 * sSum 20 1 (12 - 7) h20 = jTheta (-1) 5 20 h20 * appellM h1 5 20 hm1 0 h20 := by
      rw [show (12 : ℤ) - 7 = 5 by norm_num]
      exact (jTheta_neg_mul_appellM_neg_one h1 5 h20 (by omega)).symm
    have hSm5 : j20 * sSum 20 1 (2 - 7) h20 = jTheta (-1) (-5) 20 h20 * appellM h1 (-5) 20 hm1 0 h20 := by
      rw [show (2 : ℤ) - 7 = -5 by norm_num]
      exact (jTheta_neg_mul_appellM_neg_one h1 (-5) h20 (by omega)).symm
    have hMm5 : appellM h1 (-5) 20 hm1 0 h20 = qPow 5 * appellM h1 5 20 hm1 0 h20 := by
      have hi := appellM_inv h1 5 hm1 0 h20
      rw [neg_zero, show (1 : ℤ) * (-1) = -1 by norm_num, zC_neg, zC_one, neg_neg, one_mul,
        sub_zero] at hi
      exact hi
    have hj20_m5 : jTheta (-1) (-5) 20 h20 = qPow (-5) * jTheta (-1) 5 20 h20 := by
      have hn := jTheta_neg hm1 5 h20; rw [zC_neg, zC_one, neg_neg, one_mul] at hn; exact hn
    have hj20_15 : jTheta (-1) (7 + 8) 20 h20 = jTheta (-1) 5 20 h20 := by
      have hs := jTheta_sub hm1 5 h20; simpa [show (20 : ℤ) - 5 = 15 by norm_num] using hs
    have hj4_9 : jTheta 1 (7 + 2) 4 h4 = -qPow (-3) * jTheta 1 7 4 h4 := by
      have h1' := jTheta_shift h1 5 h4
      have h2' := jTheta_shift h1 3 h4
      have h3' := jTheta_sub h1 3 h4
      have h4' := jTheta_shift h1 1 h4
      rw [show (5 : ℤ) + 4 = 9 by norm_num, zC_one] at h1'
      rw [show (3 : ℤ) + 4 = 7 by norm_num, zC_one] at h2'
      rw [show (4 : ℤ) - 3 = 1 by norm_num] at h3'
      rw [show (1 : ℤ) + 4 = 5 by norm_num, zC_one] at h4'
      rw [show (7 : ℤ) + 2 = 9 by norm_num, h1', h4', h3', h2']
      have hq : qPow (-5) * qPow (-1) = qPow (-3) * qPow (-3) := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
      calc -1 * qPow (-5) * (-1 * qPow (-1) * jTheta 1 3 4 h4)
          = (qPow (-5) * qPow (-1)) * jTheta 1 3 4 h4 := by ring
        _ = (qPow (-3) * qPow (-3)) * jTheta 1 3 4 h4 := by rw [hq]
        _ = -qPow (-3) * (-1 * qPow (-3) * jTheta 1 3 4 h4) := by ring
    rw [hj20_0, mul_zero, mul_zero, sub_zero, zero_sub, zC_one, mul_one,
      show (7 : ℤ) - 2 = 5 by norm_num, show (7 : ℤ) - 4 = 3 by norm_num]
    calc j20 * (-(2 * J10 * jTheta (-1) 5 20 h20 * jTheta 1 7 4 h4 * sSum 20 1 (12 - 7) h20) -
          2 * qPow 3 * J10 * jTheta (-1) (7 + 8) 20 h20 * jTheta 1 (7 + 2) 4 h4 * sSum 20 1 (2 - 7) h20)
        = -2 * J10 * jTheta (-1) 5 20 h20 * jTheta 1 7 4 h4 * (j20 * sSum 20 1 (12 - 7) h20) -
          2 * qPow 3 * J10 * jTheta (-1) (7 + 8) 20 h20 * jTheta 1 (7 + 2) 4 h4 *
            (j20 * sSum 20 1 (2 - 7) h20) := by ring
      _ = -2 * J10 * jTheta (-1) 5 20 h20 * jTheta 1 7 4 h4 *
            (jTheta (-1) 5 20 h20 * appellM h1 5 20 hm1 0 h20) -
          2 * qPow 3 * J10 * jTheta (-1) 5 20 h20 * (-qPow (-3) * jTheta 1 7 4 h4) *
            (qPow (-5) * jTheta (-1) 5 20 h20 * (qPow 5 * appellM h1 5 20 hm1 0 h20)) := by
            rw [hS5, hSm5, hMm5, hj20_m5, hj20_15, hj4_9]
      _ = 2 * J10 * (jTheta (-1) 5 20 h20) ^ 2 * jTheta 1 7 4 h4 * appellM h1 5 20 hm1 0 h20 *
            (-1 + (qPow 3 * qPow (-3)) * (qPow (-5) * qPow 5)) := by ring
      _ = 0 := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
  -- Point 3: x = -q² (s = -1, a = 2)
  have hpt2 : evalX Δc hΔc (-1) 2 = 0 := by
    rw [heval_Δ hm1 2]
    have hj10_0 : jTheta (-(-1)) (2 - 2) 10 h10 = 0 := by rw [neg_neg, sub_self, jTheta_zero_one h10]
    have hj20_0 : jTheta (-(-1)) (2 - 2) 20 h20 = 0 := by rw [neg_neg, sub_self, jTheta_zero_one h20]
    have hj4_sh : jTheta (-1) (2 + 2) 4 h4 = jTheta (-1) 0 4 h4 := by
      have hs := jTheta_shift hm1 0 h4
      rw [zero_add, zC_neg, zC_one, neg_neg, neg_zero, qPow_zero, one_mul, one_mul] at hs
      exact hs
    have hkron : j20 * sSum 20 (-1) 0 h20 = J20 ^ 3 :=
      jTheta_neg_one_mul_sSum_neg_one (k := 20) (by decide)
    -- 2 * J10 * J20 = j(-1; 10) * j(q^{10}; 20)
    have hprod10 : jTheta (-1) 0 10 h10 * jTheta 1 10 20 h20 = 2 * J10 * J20 := by
      have hpsi : jTheta (-1) 0 10 h10 = 2 * toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) :=
        jTheta_psi (k := 10) (by decide)
      have hphi : jTheta 1 10 20 h20 = toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide)) :=
        jTheta_phi_neg (k := 10) (by decide)
      rw [hpsi, hphi]
      have h1' : ramanujanPsi ℤ * negSubst ℤ (ramanujanPhi ℤ) = eulerProd ℤ * eulerProdPow ℤ 2 := by
        have ha := ramanujanPsi_mul_eulerProd ℤ
        have hb : negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2 = (eulerProd ℤ) ^ 2 := by
          calc negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2
              = (eulerProd ℤ * qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2)) *
                  (eulerProd ℤ * qPochhammerInf (-X : ℤ⟦X⟧) X) := by
                  rw [negSubst_ramanujanPhi_eq_prod ℤ, ← eulerProd_mul_neg ℤ]
            _ = (eulerProd ℤ) ^ 2 * (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * qPochhammerInf (-X : ℤ⟦X⟧) X) := by ring
            _ = (eulerProd ℤ) ^ 2 := by rw [euler_odd_distinct ℤ, mul_one]
        have hmul : (eulerProd ℤ * eulerProdPow ℤ 2) * (ramanujanPsi ℤ * negSubst ℤ (ramanujanPhi ℤ)) =
            (eulerProd ℤ * eulerProdPow ℤ 2) * (eulerProd ℤ * eulerProdPow ℤ 2) := by
          calc _ = (eulerProd ℤ * ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2) := by ring
            _ = (eulerProdPow ℤ 2) ^ 2 * (eulerProd ℤ) ^ 2 := by rw [ha, hb]
            _ = _ := by ring
        have hu : IsUnit (eulerProd ℤ * eulerProdPow ℤ 2) := by
          rw [PowerSeries.isUnit_iff_constantCoeff]
          simp [constantCoeff_eulerProd, constantCoeff_eulerProdPow]
        exact hu.mul_left_cancel hmul
      have hexp := congrArg (fun f ↦ toLSQ (PowerSeries.expand 10 (by decide) f)) h1'
      simp only [map_mul] at hexp
      rw [← eulerProdPow_eq_expand ℤ (by decide : 10 ≠ 0),
        eulerProdPow_eq_expand ℤ (by decide : 2 ≠ 0), expand_expand_eq] at hexp
      change toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) *
          toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide)) =
        toLSQ (eulerProdPow ℤ 10) * toLSQ ((eulerProd ℤ).expand 20 (by decide)) at hexp
      rw [← eulerProdPow_eq_expand ℤ (by decide : 20 ≠ 0)] at hexp
      calc 2 * toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) *
            toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide))
          = 2 * (toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) *
              toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide))) := by ring
        _ = 2 * (J10 * J20) := by rw [hexp]
        _ = 2 * J10 * J20 := by ring
    rw [hj10_0, hj20_0, hj4_sh, mul_zero, zero_mul, mul_zero, zero_mul, zero_mul, sub_zero, zero_sub,
      zC_neg, zC_one, neg_neg, show (2 : ℤ) - 4 = -2 by norm_num,
      show (2 : ℤ) + 8 = 10 by norm_num, show (2 : ℤ) - 2 = 0 by norm_num,
      show (6 : ℤ) + 2 * 2 = 10 by norm_num]
    calc j20 * -(2 * -1 * qPow (-2) * J10 * jTheta 1 10 20 h20 * jTheta (-1) 0 4 h4 * sSum 20 (-1) 0 h20) -
          CR * jTheta (-1) 0 10 h10 * jTheta 1 10 20 h20
        = 2 * qPow (-2) * J10 * jTheta 1 10 20 h20 * jTheta (-1) 0 4 h4 * (j20 * sSum 20 (-1) 0 h20) -
          J20 ^ 2 * qPow (-2) * jTheta (-1) 0 4 h4 * jTheta 1 10 20 h20 *
            (jTheta (-1) 0 10 h10 * jTheta 1 10 20 h20) := by dsimp only [CR]; ring
      _ = 2 * qPow (-2) * J10 * jTheta 1 10 20 h20 * jTheta (-1) 0 4 h4 * J20 ^ 3 -
          J20 ^ 2 * qPow (-2) * jTheta (-1) 0 4 h4 * jTheta 1 10 20 h20 * (2 * J10 * J20) := by
            rw [hkron, hprod10]
      _ = 0 := by ring
  -- Step 4: Conclude by Degree-3 Formal Theta Uniqueness!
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
  have hnsx : (-sx) ^ 2 = 1 := by ring_nf; exact hsx
  have hnd1 : ¬ (20 ∣ (12 - ax)) := fun ⟨k, hk⟩ ↦ hnd ⟨1 - 2 * k, by linarith⟩
  have hnd2 : ¬ (20 ∣ (2 - ax)) := fun ⟨k, hk⟩ ↦ hnd ⟨-2 * k, by linarith⟩
  have hS1 := jTheta_neg_mul_appellM_neg_one hsx (12 - ax) h20 hnd1
  have hS2 := jTheta_neg_mul_appellM_neg_one hsx (2 - ax) h20 hnd2
  have hj_sub : jTheta (-sx) (12 - ax) 20 h20 = jTheta (-sx) (ax + 8) 20 h20 := by
    have h := jTheta_sub hnsx (12 - ax) h20
    simpa [show (20 : ℤ) - (12 - ax) = ax + 8 by ring] using h.symm
  have hj_neg : jTheta (-sx) (ax - 2) 20 h20 = zC sx * qPow (ax - 2) * jTheta (-sx) (2 - ax) 20 h20 := by
    have h := jTheta_neg hnsx (2 - ax) h20
    rw [zC_neg, neg_neg, show -(2 - ax) = ax - 2 by ring] at h
    exact h
  have hsp : (toLSQ (eulerProdPow ℤ 20)) ^ 2 * jTheta (-sx) (ax - 2) 10 h10 =
      toLSQ (eulerProdPow ℤ 10) * jTheta (-sx) (ax - 2) 20 h20 * jTheta (-sx) (ax + 8) 20 h20 := by
    have h := jTheta_split2 hnsx (ax - 2) h10
    change (toLSQ (eulerProdPow ℤ 20)) ^ 2 * jTheta (-sx) (ax - 2) 10 h10 =
      toLSQ (eulerProdPow ℤ 10) * jTheta (-sx) (ax - 2) 20 h20 * jTheta (-sx) (ax - 2 + 10) 20 h20 at h
    rwa [show ax - 2 + 10 = ax + 8 by ring] at h
  have hpf := master_H0_poleFree_eq hsx ax
  set J10 := toLSQ (eulerProdPow ℤ 10)
  set J20 := toLSQ (eulerProdPow ℤ 20)
  have hJ20_ne : J20 ^ 2 ≠ 0 := pow_ne_zero 2 (by
    intro h0
    have hc := congrArg (fun f : LSQ ↦ f.coeff 0) h0
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeff_toLSQ_ofNat,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProdPow ℤ (by decide : 20 ≠ 0)] at hc
    norm_num at hc)
  have hq : qPow (-2) * qPow (ax - 2) = qPow (ax - 4) := by rw [qPow_mul_qPow]; congr 1; ring
  have hmul : J20 ^ 2 *
      (jTheta (-1) 0 20 h20 * jTheta (-sx) (ax - 2) 10 h10 * H0 sx ax -
       2 * jTheta (-sx) (ax - 2) 10 h10 * jTheta sx ax 4 (by omega) * appellM hsx (12 - ax) 20 hm1 0 h20 -
       2 * qPow (-2) * jTheta (-sx) (ax - 2) 10 h10 * jTheta sx (ax + 2) 4 (by omega) *
         appellM hsx (2 - ax) 20 hm1 0 h20) =
      J20 ^ 2 * (qPow (-2) * jTheta (-1) 0 4 (by omega) * jTheta 1 10 20 h20 *
        jTheta sx (ax - 2) 10 h10 * jTheta 1 (6 + 2 * ax) 20 h20) := by
    calc J20 ^ 2 * _
        = jTheta (-1) 0 20 h20 * (J20 ^ 2 * jTheta (-sx) (ax - 2) 10 h10 * H0 sx ax) -
          2 * (J20 ^ 2 * jTheta (-sx) (ax - 2) 10 h10) * jTheta sx ax 4 (by omega) *
            appellM hsx (12 - ax) 20 hm1 0 h20 -
          2 * qPow (-2) * (J20 ^ 2 * jTheta (-sx) (ax - 2) 10 h10) * jTheta sx (ax + 2) 4 (by omega) *
            appellM hsx (2 - ax) 20 hm1 0 h20 := by ring
      _ = jTheta (-1) 0 20 h20 * (J20 ^ 2 * jTheta (-sx) (ax - 2) 10 h10 * H0 sx ax) -
          2 * J10 * jTheta (-sx) (ax - 2) 20 h20 * jTheta sx ax 4 (by omega) *
            (jTheta (-sx) (12 - ax) 20 h20 * appellM hsx (12 - ax) 20 hm1 0 h20) -
          2 * zC sx * (qPow (-2) * qPow (ax - 2)) * J10 * jTheta (-sx) (ax + 8) 20 h20 *
            jTheta sx (ax + 2) 4 (by omega) *
            (jTheta (-sx) (2 - ax) 20 h20 * appellM hsx (2 - ax) 20 hm1 0 h20) := by
            conv_lhs => arg 1; arg 2; rw [hsp, ← hj_sub]
            conv_lhs => arg 2; rw [hsp, hj_neg]
            ring
      _ = jTheta (-1) 0 20 h20 *
            (J20 ^ 2 * jTheta (-sx) (ax - 2) 10 h10 * H0 sx ax -
             2 * J10 * jTheta (-sx) (ax - 2) 20 h20 * jTheta sx ax 4 (by omega) *
               sSum 20 sx (12 - ax) h20 -
             2 * zC sx * qPow (ax - 4) * J10 * jTheta (-sx) (ax + 8) 20 h20 *
               jTheta sx (ax + 2) 4 (by omega) * sSum 20 sx (2 - ax) h20) := by
            rw [hS1, hS2, hq]; ring
      _ = _ := by rw [hpf]; ring
  exact mul_left_cancel₀ hJ20_ne hmul

end LostNotebook.MockTheta.TenthOrder
