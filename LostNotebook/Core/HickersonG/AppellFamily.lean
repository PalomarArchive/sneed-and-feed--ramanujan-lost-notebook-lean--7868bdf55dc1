/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG.AppellLerchM

/-!
# Hickerson–Mortenson Appell–Lerch `appellM` and Change-of-`z` Theorem

Defines the cleared-denominator Appell–Lerch numerator
$$M(x, Q, z) = \sum_{r \in \mathbb{Z}} \frac{(-z)^r q^{Q r(r-1)/2}}{1 - x z q^{Q(r-1)}}$$
over `LSQ = HahnSeries ℤ ℚ` and proves:
* `appellM_shift_z`, `appellM_at_one`, `appellM_inv`: fundamental functional equations.
* `jTheta_mul_appellM_eq_basis`: degree-2 theta basis expansion valid for ALL `(sz, az)` with
  `¬(sx * sz = 1 ∧ Q ∣ (ax + az))`, including the critical boundary case `x z = -q^{k Q}`.
* `appellM_change_z`: Hickerson–Mortenson's cleared-denominator change-of-`z` theorem:
  $$j(x z_1; q^Q) j(x z_2; q^Q) \bigl(j(z_2; q^Q) M(x, Q, z_1) - j(z_1; q^Q) M(x, Q, z_2)\bigr)
    = z_2 (q^Q; q^Q)_\infty^3 j(z_1/z_2; q^Q) j(x z_1 z_2; q^Q).$$
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.Core.HickersonG

lemma quad_exp_ge_linear_jExp' {Q : ℤ} (hQ : 0 < Q) (a : ℤ) :
    ∃ (B : ℤ) (C : ℕ), ∀ n : ℤ,
      B ≤ jExp Q a n ∧ ∀ d : ℤ, d < (n.natAbs : ℤ) - C → d < jExp Q a n :=
  quad_exp_ge_linear hQ a

lemma coeff_zSignPow_qPow_zero' (s n e d : ℤ) (h : e ≠ d) :
    (zSignPow s n * qPow e).coeff d = 0 := by
  rw [coeff_zSignPow_mul, coeff_qPow, show (if e = d then (1 : ℚ) else 0) = 0 from ite_eq_right h,
    mul_zero]

private lemma two_mul_div_two_mul_succ (r : ℤ) : 2 * (r * (r + 1) / 2) = r * (r + 1) := by
  have h := two_mul_div_two_mul_pred (r + 1)
  have hev : 2 ∣ r * (r + 1) := by
    have : (r + 1) * (r + 1 - 1) = r * (r + 1) := by ring
    rw [← this]; exact ⟨(r + 1) * (r + 1 - 1) / 2, h.symm⟩
  exact Int.mul_ediv_cancel' hev

/-! ### Section 1: Appell–Lerch Sum `appellM` and Functional Equations -/

lemma isSummableLS_appellM {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    IsSummableLS (fun r : ℤ ↦
      zSignPow (-sz) r * qPow (jExp Q az r) * invOneSub (sx * sz) (ax + az + Q * (r - 1))) := by
  have hsxz : (sx * sz) ^ 2 = 1 := by
    calc (sx * sz) ^ 2 = sx ^ 2 * sz ^ 2 := by ring
      _ = 1 := by rw [hsx, hsz, mul_one]
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear_jExp' hQ az
  refine ⟨⟨B, fun r d hd ↦ ?_⟩, fun d ↦ ⟨d.natAbs + C + 1, fun r hr ↦ ?_⟩⟩
  · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
      coeff_invOneSub_eq_zero_of_lt_zero hsxz _ _ (by have := (hBC r).1; omega), mul_zero]
  · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
      coeff_invOneSub_eq_zero_of_lt_zero hsxz _ _ (by have := (hBC r).2 d (by omega); omega), mul_zero]

/-- Cleared-denominator Appell–Lerch numerator over `LSQ`:
`appellM hsx ax Q hsz az hQ = ∑_{r ∈ ℤ} (-sz)^r q^{Q r(r-1)/2 + az r} / (1 - sx sz q^{ax + az + Q(r-1)})`. -/
noncomputable def appellM {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) (Q : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) (hQ : 0 < Q) : LSQ :=
  lsSum (fun r : ℤ ↦
    zSignPow (-sz) r * qPow (jExp Q az r) * invOneSub (sx * sz) (ax + az + Q * (r - 1)))
    (isSummableLS_appellM hsx ax hsz az hQ)

lemma appellM_shift_z {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    appellM hsx ax Q hsz (az + Q) hQ = -zC sz * qPow (-az) * appellM hsx ax Q hsz az hQ := by
  unfold appellM
  rw [← lsSum_shift (isSummableLS_appellM hsx ax hsz (az + Q) hQ) (-1), ← lsSum_mul_left]
  refine lsSum_congr _ _ fun u ↦ ?_
  have hnsz : (-sz) ^ 2 = 1 := by
    calc (-sz) ^ 2 = sz ^ 2 := by ring
      _ = 1 := hsz
  have harg : ax + (az + Q) + Q * (u + -1 - 1) = ax + az + Q * (u - 1) := by ring
  have hexp : jExp Q (az + Q) (u + -1) = -az + jExp Q az u := by
    unfold jExp
    have h1 := two_mul_div_two_mul_pred (u + -1)
    have h2 := two_mul_div_two_mul_pred u
    have hmul : 2 * (Q * ((u + -1) * (u + -1 - 1) / 2) + (az + Q) * (u + -1)) =
        2 * (-az + (Q * (u * (u - 1) / 2) + az * u)) := by
      linear_combination Q * h1 - Q * h2
    omega
  have hsign : zSignPow (-sz) (u + -1) = -zC sz * zSignPow (-sz) u := by
    have hm1 : zSignPow (-sz) (-1) = -zC sz := by rw [zSignPow_neg, zSignPow_one, zC_neg]
    rw [zSignPow_add hnsz, hm1]; ring
  rw [harg, hexp, hsign, ← qPow_mul_qPow]; ring

lemma appellM_at_one {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    appellM hsx ax Q (by norm_num : (1 : ℤ) ^ 2 = 1) 0 hQ = -kroneckerSum hsx ax Q hQ := by
  unfold appellM kroneckerSum
  rw [← lsSum_shift (isSummableLS_appellM hsx ax (by norm_num) 0 hQ) 1, ← lsSum_neg]
  refine lsSum_congr _ _ fun u ↦ ?_
  have harg : ax + 0 + Q * (u + 1 - 1) = ax + Q * u := by ring
  have hexp : jExp Q 0 (u + 1) = jExp Q Q u := by
    simpa [add_sub_cancel_right] using (jExp_Q_pred Q (u + 1)).symm
  have hsign : zSignPow (-1 : ℤ) (u + 1) = -zSignPow (-1 : ℤ) u := by
    rw [zSignPow_add (by norm_num), zSignPow_one, zC_neg, zC_one]; ring
  rw [harg, hexp, hsign, mul_one]; ring

lemma appellM_inv {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    appellM hsx (-ax) Q hsz (-az) hQ =
      -zC (sx * sz) * qPow (ax - az) * appellM hsx ax Q hsz az hQ := by
  have hsxz : (sx * sz) ^ 2 = 1 := by
    calc (sx * sz) ^ 2 = sx ^ 2 * sz ^ 2 := by ring
      _ = 1 := by rw [hsx, hsz, mul_one]
  have hnsz : (-sz) ^ 2 = 1 := by
    calc (-sz) ^ 2 = sz ^ 2 := by ring
      _ = 1 := hsz
  unfold appellM
  rw [← lsSum_neg_idx (isSummableLS_appellM hsx (-ax) hsz (-az) hQ),
    ← lsSum_shift (isSummableLS_neg_idx (isSummableLS_appellM hsx (-ax) hsz (-az) hQ)) (-2),
    ← lsSum_mul_left]
  refine lsSum_congr _ _ fun u ↦ ?_
  have hidx : -(u + -2) = 2 - u := by ring
  rw [hidx]
  have harg : -ax + -az + Q * (2 - u - 1) = -(ax + az + Q * (u - 1)) := by ring
  rw [harg, invOneSub_neg_arg hsxz]
  have hexp : jExp Q (-az) (2 - u) + (ax + az + Q * (u - 1)) = (ax - az) + jExp Q az u := by
    unfold jExp
    have h1 := two_mul_div_two_mul_pred (2 - u)
    have h2 := two_mul_div_two_mul_pred u
    have hmul : 2 * (Q * ((2 - u) * (2 - u - 1) / 2) + -az * (2 - u) + (ax + az + Q * (u - 1))) =
        2 * (ax - az + (Q * (u * (u - 1) / 2) + az * u)) := by
      linear_combination Q * h1 - Q * h2
    omega
  have hsign : zSignPow (-sz) (2 - u) = zSignPow (-sz) u := by
    rw [show 2 - u = 2 * 1 + (-u) by ring, zSignPow_add hnsz, zSignPow_two_mul, zSignPow_neg, one_mul]
  rw [hsign]
  calc zSignPow (-sz) u * qPow (jExp Q (-az) (2 - u)) *
        (-zC (sx * sz) * qPow (ax + az + Q * (u - 1)) * invOneSub (sx * sz) (ax + az + Q * (u - 1)))
      = -zC (sx * sz) * zSignPow (-sz) u *
          (qPow (jExp Q (-az) (2 - u)) * qPow (ax + az + Q * (u - 1))) *
          invOneSub (sx * sz) (ax + az + Q * (u - 1)) := by ring
    _ = -zC (sx * sz) * zSignPow (-sz) u * (qPow (ax - az) * qPow (jExp Q az u)) *
          invOneSub (sx * sz) (ax + az + Q * (u - 1)) := by
          rw [qPow_mul_qPow, hexp, ← qPow_mul_qPow]
    _ = -zC (sx * sz) * qPow (ax - az) *
          (zSignPow (-sz) u * qPow (jExp Q az u) * invOneSub (sx * sz) (ax + az + Q * (u - 1))) := by ring

lemma jTheta_mul_appellM_shift_z {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta (sx * sz) (ax + (az + Q)) Q hQ * appellM hsx ax Q hsz (az + Q) hQ =
      zC sx * qPow (-ax - 2 * az) *
        (jTheta (sx * sz) (ax + az) Q hQ * appellM hsx ax Q hsz az hQ) := by
  have hsxz : (sx * sz) ^ 2 = 1 := by
    calc (sx * sz) ^ 2 = sx ^ 2 * sz ^ 2 := by ring
      _ = 1 := by rw [hsx, hsz, mul_one]
  have hsz2 : zC sz * zC sz = 1 := by rw [← zC_mul, ← sq, hsz, zC_one]
  rw [show ax + (az + Q) = (ax + az) + Q by ring, jTheta_shift hsxz (ax + az) hQ,
    appellM_shift_z hsx ax hsz az hQ]
  calc -zC (sx * sz) * qPow (-(ax + az)) * jTheta (sx * sz) (ax + az) Q hQ *
        (-zC sz * qPow (-az) * appellM hsx ax Q hsz az hQ)
      = zC sx * (zC sz * zC sz) * (qPow (-(ax + az)) * qPow (-az)) *
          (jTheta (sx * sz) (ax + az) Q hQ * appellM hsx ax Q hsz az hQ) := by rw [zC_mul]; ring
    _ = zC sx * qPow (-ax - 2 * az) *
          (jTheta (sx * sz) (ax + az) Q hQ * appellM hsx ax Q hsz az hQ) := by
          rw [hsz2, mul_one, qPow_mul_qPow, show -(ax + az) + -az = -ax - 2 * az by ring]

/-! ### Section 2: Degree-2 Coefficient Family `cH` and Recurrence -/

/-- Exponent appearing in the `(r, k)`-th term of `cH sx ax Q n`. -/
def cHExp (Q ax n r k : ℤ) : ℤ :=
  Q * ((n - 1 - r - k) * (n - 1 - r - k - 1) / 2 + r * (r + 1) / 2 + r * k) + ax * (n - 1 - r)

lemma cHExp_bounds {Q : ℤ} (hQ : 0 < Q) (ax n : ℤ) :
    ∃ (B : ℤ) (C : ℕ), ∀ r k : ℤ, ((0 ≤ r ∧ 0 ≤ k) ∨ (r < 0 ∧ k < 0)) →
      B ≤ cHExp Q ax n r k ∧
      ∀ d : ℤ, d < (r.natAbs : ℤ) + (k.natAbs : ℤ) - C → d < cHExp Q ax n r k := by
  set A : ℤ := ((n - 1).natAbs : ℤ)
  set X : ℤ := (ax.natAbs : ℤ)
  set K : ℕ := (n - 1).natAbs + ax.natAbs + 2
  refine ⟨-((K : ℤ) * K + (2 * X + 1) * A + 1), K * K + (2 * ax.natAbs + 1) * (n - 1).natAbs + 2,
    fun r k hrk ↦ ?_⟩
  set S : ℤ := (r.natAbs : ℤ) + (k.natAbs : ℤ)
  set m : ℤ := n - 1 - r - k
  have h1 := two_mul_div_two_mul_pred m
  have h2 := two_mul_div_two_mul_succ r
  have h2c : 2 * cHExp Q ax n r k =
      Q * (m * (m - 1) + r * (r + 1) + 2 * r * k) + 2 * ax * (n - 1 - r) := by
    unfold cHExp; linear_combination Q * h1 + Q * h2
  have hm_nn : 0 ≤ m * (m - 1) := by rcases le_or_gt m 0 with h | h <;> nlinarith
  have hr_nn : 0 ≤ r * (r + 1) := by rcases le_or_gt r (-1) with h | h <;> nlinarith
  have hrk_nn : 0 ≤ 2 * r * k := by rcases hrk with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> nlinarith
  have hQ_ge : m * (m - 1) ≤ Q * (m * (m - 1) + r * (r + 1) + 2 * r * k) := by nlinarith
  have habs_rk : S = ((r + k).natAbs : ℤ) := by rcases hrk with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
  have hm_sq : (S - A) ^ 2 - A ^ 2 ≤ m * m := by
    have hm_abs : S - A ≤ (m.natAbs : ℤ) := by
      have : ((r + k).natAbs : ℤ) ≤ A + (m.natAbs : ℤ) := by omega
      omega
    have hm2 : (m.natAbs : ℤ) * (m.natAbs : ℤ) = m * m := by cases m <;> simp [Int.negSucc_eq]
    rcases le_or_gt 0 (S - A) with hpos | hneg
    · rw [← hm2]; nlinarith
    · have : -(S - A) ≤ A := by omega
      nlinarith
  have hm_lin : -(S + A) ≤ -m := by
    have : (m.natAbs : ℤ) ≤ A + S := by omega
    omega
  have hax_lin : -2 * X * (A + S) ≤ 2 * ax * (n - 1 - r) := by
    have h1' : ((n - 1 - r).natAbs : ℤ) ≤ A + S := by omega
    have h2' : -((ax.natAbs : ℤ) * ((n - 1 - r).natAbs : ℤ)) ≤ ax * (n - 1 - r) := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, ← abs_mul]
      exact neg_abs_le (ax * (n - 1 - r))
    nlinarith
  have hK_ge : 2 * A + 2 * X + 3 ≤ 2 * (K : ℤ) := by
    have : (K : ℤ) = A + X + 2 := by simp [K, A, X]
    omega
  have hquad : 2 * cHExp Q ax n r k ≥ (S - (K : ℤ)) ^ 2 + 2 * S - (K : ℤ) * K - (2 * X + 1) * A := by
    have hS_nn : 0 ≤ S := by omega
    nlinarith
  have hS_nn : 0 ≤ S := by omega
  have hsq_nn : 0 ≤ (S - (K : ℤ)) ^ 2 := sq_nonneg _
  have hK_nn : 0 ≤ (K : ℤ) * K := by positivity
  have hXA_nn : 0 ≤ (2 * X + 1) * A := by positivity
  constructor
  · linarith
  · intro d hd
    have hCcast : ((K * K + (2 * ax.natAbs + 1) * (n - 1).natAbs + 2 : ℕ) : ℤ) =
        (K : ℤ) * K + (2 * X + 1) * A + 2 := by push_cast [X, A]; ring
    linarith

lemma isSummableLS_cHRow {Q : ℤ} (hQ : 0 < Q) (sx ax n r : ℤ) :
    IsSummableLS (fun k : ℤ ↦
      if 0 ≤ r then
        if 0 ≤ k then -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r) * qPow (cHExp Q ax n r k))
        else 0
      else
        if k < 0 then zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r) * qPow (cHExp Q ax n r k)
        else 0) := by
  obtain ⟨B, C, hBC⟩ := cHExp_bounds hQ ax n
  refine ⟨⟨B, fun k d hd ↦ ?_⟩, fun d ↦ ⟨d.natAbs + C + 1, fun k hk ↦ ?_⟩⟩
  · split_ifs with hr hkp hkn
    · rw [HahnSeries.coeff_neg, mul_assoc, coeff_zSignPow_mul,
        coeff_zSignPow_qPow_zero' sx _ _ d (by have := (hBC r k (Or.inl ⟨hr, hkp⟩)).1; omega),
        mul_zero, neg_zero]
    · simp
    · rw [mul_assoc, coeff_zSignPow_mul,
        coeff_zSignPow_qPow_zero' sx _ _ d (by have := (hBC r k (Or.inr ⟨by omega, hkn⟩)).1; omega),
        mul_zero]
    · simp
  · split_ifs with hr hkp hkn
    · rw [HahnSeries.coeff_neg, mul_assoc, coeff_zSignPow_mul,
        coeff_zSignPow_qPow_zero' sx _ _ d (by have := (hBC r k (Or.inl ⟨hr, hkp⟩)).2 d (by omega); omega),
        mul_zero, neg_zero]
    · simp
    · rw [mul_assoc, coeff_zSignPow_mul,
        coeff_zSignPow_qPow_zero' sx _ _ d (by have := (hBC r k (Or.inr ⟨by omega, hkn⟩)).2 d (by omega); omega),
        mul_zero]
    · simp

/-- Fixed-`r` slice of `cH sx ax Q n`. -/
noncomputable def cHRow (sx ax Q : ℤ) (hQ : 0 < Q) (n r : ℤ) : LSQ :=
  lsSum (fun k : ℤ ↦
    if 0 ≤ r then
      if 0 ≤ k then -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r) * qPow (cHExp Q ax n r k))
      else 0
    else
      if k < 0 then zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r) * qPow (cHExp Q ax n r k)
      else 0) (isSummableLS_cHRow hQ sx ax n r)

lemma isSummableLS_cH (sx ax Q : ℤ) (hQ : 0 < Q) (n : ℤ) :
    IsSummableLS (cHRow sx ax Q hQ n) := by
  obtain ⟨B, C, hBC⟩ := cHExp_bounds hQ ax n
  refine ⟨⟨B, fun r d hd ↦ ?_⟩, fun d ↦ ⟨d.natAbs + C + 1, fun r hr ↦ ?_⟩⟩
  · unfold cHRow
    rw [coeff_lsSum_eq_Icc (isSummableLS_cHRow hQ sx ax n r) (M := 0) (fun k _ ↦ by
      split_ifs with h1 h2 h3
      · rw [HahnSeries.coeff_neg, mul_assoc, coeff_zSignPow_mul,
          coeff_zSignPow_qPow_zero' sx _ _ d (by have := (hBC r k (Or.inl ⟨h1, h2⟩)).1; omega),
          mul_zero, neg_zero]
      · simp
      · rw [mul_assoc, coeff_zSignPow_mul,
          coeff_zSignPow_qPow_zero' sx _ _ d (by have := (hBC r k (Or.inr ⟨by omega, h3⟩)).1; omega),
          mul_zero]
      · simp)]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    split_ifs with h1 h2 h3
    · rw [HahnSeries.coeff_neg, mul_assoc, coeff_zSignPow_mul,
        coeff_zSignPow_qPow_zero' sx _ _ d (by have := (hBC r 0 (Or.inl ⟨h1, h2⟩)).1; omega),
        mul_zero, neg_zero]
    · simp
    · omega
    · simp
  · unfold cHRow
    rw [coeff_lsSum_eq_Icc (isSummableLS_cHRow hQ sx ax n r) (M := 0) (fun k _ ↦ by
      split_ifs with h1 h2 h3
      · rw [HahnSeries.coeff_neg, mul_assoc, coeff_zSignPow_mul,
          coeff_zSignPow_qPow_zero' sx _ _ d (by have := (hBC r k (Or.inl ⟨h1, h2⟩)).2 d (by omega); omega),
          mul_zero, neg_zero]
      · simp
      · rw [mul_assoc, coeff_zSignPow_mul,
          coeff_zSignPow_qPow_zero' sx _ _ d (by have := (hBC r k (Or.inr ⟨by omega, h3⟩)).2 d (by omega); omega),
          mul_zero]
      · simp)]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    split_ifs with h1 h2 h3
    · rw [HahnSeries.coeff_neg, mul_assoc, coeff_zSignPow_mul,
        coeff_zSignPow_qPow_zero' sx _ _ d (by have := (hBC r 0 (Or.inl ⟨h1, h2⟩)).2 d (by omega); omega),
        mul_zero, neg_zero]
    · simp
    · omega
    · simp

/-- Explicit degree-2 coefficient family `c_H(n)` of `j(x z; q^Q) * appellM(x, Q, z)`. -/
noncomputable def cH (sx ax Q : ℤ) (hQ : 0 < Q) (n : ℤ) : LSQ :=
  lsSum (cHRow sx ax Q hQ n) (isSummableLS_cH sx ax Q hQ n)

lemma cHExp_step (Q ax n r k : ℤ) :
    cHExp Q ax (n + 2) (r + 1) k = (ax + Q * n) + cHExp Q ax n r k := by
  unfold cHExp
  set m := n - 1 - r - k
  have hm_eq : n + 2 - 1 - (r + 1) - k = m + 1 := by ring
  rw [hm_eq]
  have h1 := two_mul_div_two_mul_pred (m + 1)
  have h2 := two_mul_div_two_mul_pred m
  have h3 := two_mul_div_two_mul_succ (r + 1)
  have h4 := two_mul_div_two_mul_succ r
  have hmul : 2 * (Q * ((m + 1) * (m + 1 - 1) / 2 + (r + 1) * (r + 1 + 1) / 2 + (r + 1) * k) +
      ax * (n + 2 - 1 - (r + 1))) =
      2 * ((ax + Q * n) + (Q * (m * (m - 1) / 2 + r * (r + 1) / 2 + r * k) + ax * (n - 1 - r))) := by
    have hmn : m + r + k + 1 = n := by dsimp only [m]; ring
    linear_combination Q * h1 - Q * h2 + Q * h3 - Q * h4 + 2 * Q * hmn
  omega

lemma cH_rec {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) {Q : ℤ} (hQ : 0 < Q) (n : ℤ) :
    cH sx ax Q hQ (n + 2) = zC sx * qPow (ax + Q * n) * cH sx ax Q hQ n := by
  suffices hsub : cH sx ax Q hQ (n + 2) - zC sx * qPow (ax + Q * n) * cH sx ax Q hQ n = 0 by
    linear_combination hsub
  unfold cH
  rw [← lsSum_shift (isSummableLS_cH sx ax Q hQ (n + 2)) 1, ← lsSum_mul_left, ← lsSum_sub]
  -- Every r ≠ -1 cancels identically; at r = -1 the sum over k ∈ ℤ is a multiple of j(1; Q) = 0!
  have hterm : ∀ r : ℤ, cHRow sx ax Q hQ (n + 2) (r + 1) - zC sx * qPow (ax + Q * n) * cHRow sx ax Q hQ n r = 0 := by
    intro r
    have hsign_eq : ∀ k : ℤ,
        zSignPow (-1) (n + 2 - 1 - k) * zSignPow sx (n + 2 - 1 - (r + 1)) * qPow (cHExp Q ax (n + 2) (r + 1) k) =
        zC sx * qPow (ax + Q * n) *
          (zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r) * qPow (cHExp Q ax n r k)) := by
      intro k
      have h1 : zSignPow (-1) (n + 2 - 1 - k) = zSignPow (-1) (n - 1 - k) := by
        rw [show n + 2 - 1 - k = (n - 1 - k) + 2 * 1 by ring, zSignPow_add (by norm_num),
          zSignPow_two_mul, mul_one]
      have h2 : zSignPow sx (n + 2 - 1 - (r + 1)) = zC sx * zSignPow sx (n - 1 - r) := by
        rw [show n + 2 - 1 - (r + 1) = (n - 1 - r) + 1 by ring, zSignPow_add hsx, zSignPow_one]; ring
      rw [h1, h2, cHExp_step, qPow_add]; ring
    by_cases hr0 : 0 ≤ r
    · unfold cHRow
      rw [← lsSum_mul_left, ← lsSum_sub]
      refine lsSum_eq_zero_of_forall _ fun k ↦ ?_
      rw [ite_eq_left (by omega : 0 ≤ r + 1), ite_eq_left hr0]
      split_ifs with hk
      · rw [hsign_eq k]; ring
      · simp
    · by_cases hr2 : r ≤ -2
      · unfold cHRow
        rw [← lsSum_mul_left, ← lsSum_sub]
        refine lsSum_eq_zero_of_forall _ fun k ↦ ?_
        rw [ite_eq_right (by omega : ¬ (0 ≤ r + 1)), ite_eq_right hr0]
        split_ifs with hk
        · rw [hsign_eq k]; ring
        · simp
      · have hr1 : r = -1 := by omega
        subst hr1
        unfold cHRow
        rw [← lsSum_mul_left, ← lsSum_sub]
        have hshift_j : IsSummableLS (fun k : ℤ ↦
            zSignPow (-1) (-(k + -(n + 1))) * qPow (jExp Q 0 (-(k + -(n + 1))))) :=
          isSummableLS_shift (isSummableLS_neg_idx (isSummableLS_jTheta 1 0 hQ)) (-(n + 1))
        have hsum_j : IsSummableLS (fun k : ℤ ↦
            (-(zSignPow sx (n + 1) * qPow (ax * (n + 1)))) *
              (zSignPow (-1) (-(k + -(n + 1))) * qPow (jExp Q 0 (-(k + -(n + 1)))))) :=
          isSummableLS_mul_left _ hshift_j
        have hcongr : lsSum (fun k : ℤ ↦
            (if (0 : ℤ) ≤ -1 + 1 then
              if 0 ≤ k then -(zSignPow (-1) (n + 2 - 1 - k) * zSignPow sx (n + 2 - 1 - (-1 + 1)) * qPow (cHExp Q ax (n + 2) (-1 + 1) k)) else 0
            else if k < 0 then zSignPow (-1) (n + 2 - 1 - k) * zSignPow sx (n + 2 - 1 - (-1 + 1)) * qPow (cHExp Q ax (n + 2) (-1 + 1) k) else 0) -
            zC sx * qPow (ax + Q * n) * (if (0 : ℤ) ≤ -1 then
              if 0 ≤ k then -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - -1) * qPow (cHExp Q ax n (-1) k)) else 0
            else if k < 0 then zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - -1) * qPow (cHExp Q ax n (-1) k) else 0))
            (isSummableLS_sub (isSummableLS_cHRow hQ sx ax (n + 2) (-1 + 1))
              (isSummableLS_mul_left _ (isSummableLS_cHRow hQ sx ax n (-1)))) =
            lsSum (fun k : ℤ ↦
              (-(zSignPow sx (n + 1) * qPow (ax * (n + 1)))) *
                (zSignPow (-1) (-(k + -(n + 1))) * qPow (jExp Q 0 (-(k + -(n + 1)))))) hsum_j := by
          refine lsSum_congr _ _ fun k ↦ ?_
          rw [ite_eq_left (by omega : (0 : ℤ) ≤ -1 + 1), ite_eq_right (by omega : ¬ ((0 : ℤ) ≤ -1))]
          have hexp0 : cHExp Q ax (n + 2) (-1 + 1) k = ax * (n + 1) + jExp Q 0 (n + 1 - k) := by
            unfold cHExp jExp
            have : (-1 + 1 : ℤ) = 0 := by ring
            simp only [this, zero_mul, Int.zero_ediv, add_zero, zero_add]
            rw [show n + 2 - 1 - 0 - k = n + 1 - k by ring, show n + 2 - 1 - 0 = n + 1 by ring]; ring
          have hidx : -(k + -(n + 1)) = n + 1 - k := by ring
          by_cases hk : 0 ≤ k
          · rw [ite_eq_left hk, ite_eq_right (by omega : ¬ (k < 0)), mul_zero, sub_zero,
              hidx, hexp0, qPow_add, show n + 2 - 1 - k = n + 1 - k by ring,
              show n + 2 - 1 - (-1 + 1) = n + 1 by ring]; ring
          · rw [ite_eq_right hk, ite_eq_left (by omega : k < 0), zero_sub, ← hsign_eq k,
              hidx, hexp0, qPow_add, show n + 2 - 1 - k = n + 1 - k by ring,
              show n + 2 - 1 - (-1 + 1) = n + 1 by ring]; ring
        rw [hcongr, lsSum_mul_left _ hshift_j,
          lsSum_shift (f := fun k : ℤ ↦ zSignPow (-1) (-k) * qPow (jExp Q 0 (-k)))
            (isSummableLS_neg_idx (isSummableLS_jTheta 1 0 hQ)) (-(n + 1)),
          lsSum_neg_idx (f := fun k : ℤ ↦ zSignPow (-1) k * qPow (jExp Q 0 k))
            (isSummableLS_jTheta 1 0 hQ)]
        change (-(zSignPow sx (n + 1) * qPow (ax * (n + 1)))) * jTheta 1 0 Q hQ = 0
        rw [jTheta_zero_one hQ, mul_zero]
  exact lsSum_eq_zero_of_forall _ hterm

lemma isSummableLS_cH_evalZ {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) {Q : ℤ} (hQ : 0 < Q)
    {sz : ℤ} (_hsz : sz ^ 2 = 1) (az : ℤ) :
    IsSummableLS (fun n : ℤ ↦ cH sx ax Q hQ n * zSignPow sz n * qPow (az * n)) := by
  -- Use exact even/odd closed forms from cH_rec + support lower bounds of cH 0 and cH 1
  have heven : ∀ k : ℤ,
      cH sx ax Q hQ (2 * k) =
        cH sx ax Q hQ 0 * zSignPow sx k * qPow (Q * k * (k - 1) + ax * k) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show 2 * ((m : ℤ) + 1) = 2 * (m : ℤ) + 2 by ring, cH_rec hsx ax hQ, ih,
        zSignPow_add hsx, zSignPow_one]
      have hq : qPow (ax + Q * (2 * (m : ℤ))) * qPow (Q * (m : ℤ) * ((m : ℤ) - 1) + ax * (m : ℤ)) =
          qPow (Q * ((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) + ax * ((m : ℤ) + 1)) := by
        rw [qPow_mul_qPow]; congr 1; ring
      linear_combination (cH sx ax Q hQ 0 * zC sx * zSignPow sx (m : ℤ)) * hq
    | pred m ih =>
      have hstep := cH_rec hsx ax hQ (2 * (-(m : ℤ) - 1))
      rw [show 2 * (-(m : ℤ) - 1) + 2 = 2 * (-(m : ℤ)) by ring, ih] at hstep
      have hsx2 : zC sx * zC sx = 1 := by rw [← zC_mul, ← sq, hsx, zC_one]
      have hsign : zSignPow sx (-(m : ℤ) - 1) = zC sx * zSignPow sx (-(m : ℤ)) := by
        have hm1 : zSignPow sx (-1) = zC sx := by rw [zSignPow_neg, zSignPow_one]
        rw [show -(m : ℤ) - 1 = -(m : ℤ) + (-1) by ring, zSignPow_add hsx, hm1]; ring
      have hq : qPow (-(ax + Q * (2 * (-(m : ℤ) - 1)))) * qPow (Q * (-(m : ℤ)) * (-(m : ℤ) - 1) + ax * (-(m : ℤ))) =
          qPow (Q * (-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) + ax * (-(m : ℤ) - 1)) := by
        rw [qPow_mul_qPow]; congr 1; ring
      calc cH sx ax Q hQ (2 * (-(m : ℤ) - 1))
          = (zC sx * zC sx) * (qPow (-(ax + Q * (2 * (-(m : ℤ) - 1)))) * qPow (ax + Q * (2 * (-(m : ℤ) - 1)))) *
              cH sx ax Q hQ (2 * (-(m : ℤ) - 1)) := by
                rw [hsx2, qPow_mul_qPow, neg_add_cancel, qPow_zero, one_mul, one_mul]
        _ = zC sx * qPow (-(ax + Q * (2 * (-(m : ℤ) - 1)))) *
              (zC sx * qPow (ax + Q * (2 * (-(m : ℤ) - 1))) * cH sx ax Q hQ (2 * (-(m : ℤ) - 1))) := by ring
        _ = zC sx * qPow (-(ax + Q * (2 * (-(m : ℤ) - 1)))) *
              (cH sx ax Q hQ 0 * zSignPow sx (-(m : ℤ)) * qPow (Q * (-(m : ℤ)) * (-(m : ℤ) - 1) + ax * (-(m : ℤ)))) := by
                rw [← hstep]
        _ = cH sx ax Q hQ 0 * (zC sx * zSignPow sx (-(m : ℤ))) *
              (qPow (-(ax + Q * (2 * (-(m : ℤ) - 1)))) * qPow (Q * (-(m : ℤ)) * (-(m : ℤ) - 1) + ax * (-(m : ℤ)))) := by ring
        _ = _ := by rw [← hsign, hq]
  have hodd : ∀ k : ℤ,
      cH sx ax Q hQ (2 * k + 1) =
        cH sx ax Q hQ 1 * zSignPow sx k * qPow (Q * k * k + ax * k) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show 2 * ((m : ℤ) + 1) + 1 = (2 * (m : ℤ) + 1) + 2 by ring, cH_rec hsx ax hQ, ih,
        zSignPow_add hsx, zSignPow_one]
      have hq : qPow (ax + Q * (2 * (m : ℤ) + 1)) * qPow (Q * (m : ℤ) * (m : ℤ) + ax * (m : ℤ)) =
          qPow (Q * ((m : ℤ) + 1) * ((m : ℤ) + 1) + ax * ((m : ℤ) + 1)) := by
        rw [qPow_mul_qPow]; congr 1; ring
      linear_combination (cH sx ax Q hQ 1 * zC sx * zSignPow sx (m : ℤ)) * hq
    | pred m ih =>
      have hstep := cH_rec hsx ax hQ (2 * (-(m : ℤ) - 1) + 1)
      rw [show 2 * (-(m : ℤ) - 1) + 1 + 2 = 2 * (-(m : ℤ)) + 1 by ring, ih] at hstep
      have hsx2 : zC sx * zC sx = 1 := by rw [← zC_mul, ← sq, hsx, zC_one]
      have hsign : zSignPow sx (-(m : ℤ) - 1) = zC sx * zSignPow sx (-(m : ℤ)) := by
        have hm1 : zSignPow sx (-1) = zC sx := by rw [zSignPow_neg, zSignPow_one]
        rw [show -(m : ℤ) - 1 = -(m : ℤ) + (-1) by ring, zSignPow_add hsx, hm1]; ring
      have hq : qPow (-(ax + Q * (2 * (-(m : ℤ) - 1) + 1))) * qPow (Q * (-(m : ℤ)) * (-(m : ℤ)) + ax * (-(m : ℤ))) =
          qPow (Q * (-(m : ℤ) - 1) * (-(m : ℤ) - 1) + ax * (-(m : ℤ) - 1)) := by
        rw [qPow_mul_qPow]; congr 1; ring
      calc cH sx ax Q hQ (2 * (-(m : ℤ) - 1) + 1)
          = (zC sx * zC sx) * (qPow (-(ax + Q * (2 * (-(m : ℤ) - 1) + 1))) * qPow (ax + Q * (2 * (-(m : ℤ) - 1) + 1))) *
              cH sx ax Q hQ (2 * (-(m : ℤ) - 1) + 1) := by
                rw [hsx2, qPow_mul_qPow, neg_add_cancel, qPow_zero, one_mul, one_mul]
        _ = zC sx * qPow (-(ax + Q * (2 * (-(m : ℤ) - 1) + 1))) *
              (zC sx * qPow (ax + Q * (2 * (-(m : ℤ) - 1) + 1)) * cH sx ax Q hQ (2 * (-(m : ℤ) - 1) + 1)) := by ring
        _ = zC sx * qPow (-(ax + Q * (2 * (-(m : ℤ) - 1) + 1))) *
              (cH sx ax Q hQ 1 * zSignPow sx (-(m : ℤ)) * qPow (Q * (-(m : ℤ)) * (-(m : ℤ)) + ax * (-(m : ℤ)))) := by
                rw [← hstep]
        _ = cH sx ax Q hQ 1 * (zC sx * zSignPow sx (-(m : ℤ))) *
              (qPow (-(ax + Q * (2 * (-(m : ℤ) - 1) + 1))) * qPow (Q * (-(m : ℤ)) * (-(m : ℤ)) + ax * (-(m : ℤ)))) := by ring
        _ = _ := by rw [← hsign, hq]
  obtain ⟨B0, hB0⟩ := exists_bddBelow_ls (cH sx ax Q hQ 0)
  obtain ⟨B1, hB1⟩ := exists_bddBelow_ls (cH sx ax Q hQ 1)
  have h2Q : 0 < 2 * Q := by omega
  obtain ⟨Be, Ce, hBe⟩ := quad_exp_ge_linear_jExp' h2Q (ax + 2 * az)
  obtain ⟨Bo, Co, hBo⟩ := quad_exp_ge_linear_jExp' h2Q (Q + ax + 2 * az)
  have hcheck : ∀ n d : ℤ,
      (d < min (B0 + Be) (B1 + Bo + az) ∨
        2 * (d.natAbs + B0.natAbs + B1.natAbs + az.natAbs + Ce + Co + 2) < n.natAbs) →
      (cH sx ax Q hQ n * zSignPow sz n * qPow (az * n)).coeff d = 0 := by
    intro n d hcase
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring, heven k, zSignPow_two_mul, mul_one]
      have hexp : Q * k * (k - 1) + ax * k + az * (2 * k) = jExp (2 * Q) (ax + 2 * az) k := by
        unfold jExp; have := two_mul_div_two_mul_pred k; nlinarith
      rw [show cH sx ax Q hQ 0 * zSignPow sx k * qPow (Q * k * (k - 1) + ax * k) * qPow (az * (2 * k)) =
          zSignPow sx k * (qPow (jExp (2 * Q) (ax + 2 * az) k) * cH sx ax Q hQ 0) by
            rw [← hexp, ← qPow_mul_qPow (Q * k * (k - 1) + ax * k) (az * (2 * k))]; ring,
        coeff_zSignPow_mul, coeff_qPow_mul]
      have hlt : d - jExp (2 * Q) (ax + 2 * az) k < B0 := by
        rcases hcase with hlow | hbig
        · have := (hBe k).1; omega
        · have hk : d.natAbs + B0.natAbs + Ce + 1 < k.natAbs := by omega
          have := (hBe k).2 (d - B0) (by omega)
          omega
      rw [hB0 _ hlt, mul_zero]
    · rw [hodd k, zSignPow_two_mul_add_one]
      have hexp : Q * k * k + ax * k + az * (2 * k + 1) = az + jExp (2 * Q) (Q + ax + 2 * az) k := by
        unfold jExp; have := two_mul_div_two_mul_pred k; nlinarith
      rw [show cH sx ax Q hQ 1 * zSignPow sx k * qPow (Q * k * k + ax * k) * zC sz * qPow (az * (2 * k + 1)) =
          zC sz * (zSignPow sx k * (qPow (az + jExp (2 * Q) (Q + ax + 2 * az) k) * cH sx ax Q hQ 1)) by
            rw [← hexp, ← qPow_mul_qPow (Q * k * k + ax * k) (az * (2 * k + 1))]; ring,
        coeff_zC_mul, coeff_zSignPow_mul, coeff_qPow_mul]
      have hlt : d - (az + jExp (2 * Q) (Q + ax + 2 * az) k) < B1 := by
        rcases hcase with hlow | hbig
        · have := (hBo k).1; omega
        · have hk : d.natAbs + B1.natAbs + az.natAbs + Co + 1 < k.natAbs := by omega
          have := (hBo k).2 (d - az - B1) (by omega)
          omega
      rw [hB1 _ hlt, mul_zero, mul_zero]
  exact ⟨⟨min (B0 + Be) (B1 + Bo + az), fun n d hd ↦ hcheck n d (Or.inl hd)⟩,
    fun d ↦ ⟨2 * (d.natAbs + B0.natAbs + B1.natAbs + az.natAbs + Ce + Co + 2),
      fun n hn ↦ hcheck n d (Or.inr hn)⟩⟩

/-! ### Section 3: Matching `j(x z; q^Q) * appellM(x, Q, z)` to `cH` -/

lemma cHExp_eq_appell {Q ax az n r k : ℤ} :
    cHExp Q ax n r k + az * n =
      jExp Q (ax + az) (n - 1 - r - k) + jExp Q az (r + 1) + (ax + az + Q * r) * k := by
  unfold cHExp jExp
  have h1 := two_mul_div_two_mul_succ r
  have h2 := two_mul_div_two_mul_pred (r + 1)
  have hmul : 2 * (Q * ((n - 1 - r - k) * (n - 1 - r - k - 1) / 2 + r * (r + 1) / 2 + r * k) +
      ax * (n - 1 - r) + az * n) =
      2 * (Q * ((n - 1 - r - k) * (n - 1 - r - k - 1) / 2) + (ax + az) * (n - 1 - r - k) +
        (Q * ((r + 1) * (r + 1 - 1) / 2) + az * (r + 1)) + (ax + az + Q * r) * k) := by
    linear_combination Q * h1 - Q * h2
  omega

lemma cH_sign_eq_appell {sx sz : ℤ} (hsx : sx ^ 2 = 1) (hsz : sz ^ 2 = 1) (n r k : ℤ) :
    -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r) * zSignPow sz n) =
      zSignPow (-(sx * sz)) (n - 1 - r - k) * zSignPow (-sz) (r + 1) * zSignPow (sx * sz) k := by
  have h1 : zSignPow (-(sx * sz)) (n - 1 - r - k) =
      zSignPow (-1) (n - 1 - r - k) * zSignPow sx (n - 1 - r - k) * zSignPow sz (n - 1 - r - k) := by
    rw [show -(sx * sz) = ((-1) * sx) * sz by ring, zSignPow_mul_sign, zSignPow_mul_sign]
  have h2 : zSignPow (-sz) (r + 1) = zSignPow (-1) (r + 1) * zSignPow sz (r + 1) := by
    rw [show -sz = (-1) * sz by ring, zSignPow_mul_sign]
  have h3 : zSignPow (sx * sz) k = zSignPow sx k * zSignPow sz k := zSignPow_mul_sign sx sz k
  rw [h1, h2, h3]
  have hm1 : zSignPow (-1) (n - 1 - r - k) * zSignPow (-1) (r + 1) = -zSignPow (-1) (n - 1 - k) := by
    rw [← zSignPow_add (by norm_num), show (n - 1 - r - k) + (r + 1) = (n - 1 - k) + 1 by ring,
      zSignPow_add (by norm_num), zSignPow_one, zC_neg, zC_one]; ring
  have hsx' : zSignPow sx (n - 1 - r - k) * zSignPow sx k = zSignPow sx (n - 1 - r) := by
    rw [← zSignPow_add hsx, show (n - 1 - r - k) + k = n - 1 - r by ring]
  have hsz' : zSignPow sz (n - 1 - r - k) * zSignPow sz (r + 1) * zSignPow sz k = zSignPow sz n := by
    rw [← zSignPow_add hsz, ← zSignPow_add hsz, show (n - 1 - r - k) + (r + 1) + k = n by ring]
  calc -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r) * zSignPow sz n)
      = (-zSignPow (-1) (n - 1 - k)) * zSignPow sx (n - 1 - r) * zSignPow sz n := by ring
    _ = (zSignPow (-1) (n - 1 - r - k) * zSignPow (-1) (r + 1)) *
        (zSignPow sx (n - 1 - r - k) * zSignPow sx k) *
        (zSignPow sz (n - 1 - r - k) * zSignPow sz (r + 1) * zSignPow sz k) := by
          rw [hm1, hsx', hsz']
    _ = _ := by ring

/-- Tail sum `∑_{m ≤ n - 1} (-1)^m q^{Q m(m-1)/2}` used for the `r = 0` slice at `x z = -1`. -/
lemma isSummableLS_tailJ (Q : ℤ) (hQ : 0 < Q) (n : ℤ) :
    IsSummableLS (fun m : ℤ ↦ if m ≤ n - 1 then zSignPow (-1) m * qPow (jExp Q 0 m) else 0) := by
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear_jExp' hQ 0
  refine ⟨⟨B, fun m d hd ↦ ?_⟩, fun d ↦ ⟨d.natAbs + C + 1, fun m hm ↦ ?_⟩⟩
  · split_ifs with h
    · exact coeff_zSignPow_qPow_zero' (-1) m _ d (by have := (hBC m).1; omega)
    · simp
  · split_ifs with h
    · exact coeff_zSignPow_qPow_zero' (-1) m _ d (by have := (hBC m).2 d (by omega); omega)
    · simp

noncomputable def tailJ (Q : ℤ) (hQ : 0 < Q) (n : ℤ) : LSQ :=
  lsSum (fun m : ℤ ↦ if m ≤ n - 1 then zSignPow (-1) m * qPow (jExp Q 0 m) else 0)
    (isSummableLS_tailJ Q hQ n)

lemma isSummableLS_upperJ (Q : ℤ) (hQ : 0 < Q) (n : ℤ) :
    IsSummableLS (fun m : ℤ ↦ if n ≤ m then zSignPow (-1) m * qPow (jExp Q 0 m) else 0) := by
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear_jExp' hQ 0
  refine ⟨⟨B, fun m d hd ↦ ?_⟩, fun d ↦ ⟨d.natAbs + C + 1, fun m hm ↦ ?_⟩⟩
  · split_ifs with h
    · exact coeff_zSignPow_qPow_zero' (-1) m _ d (by have := (hBC m).1; omega)
    · simp
  · split_ifs with h
    · exact coeff_zSignPow_qPow_zero' (-1) m _ d (by have := (hBC m).2 d (by omega); omega)
    · simp

lemma tailJ_eq_neg_upper (Q : ℤ) (hQ : 0 < Q) (n : ℤ) :
    tailJ Q hQ n =
      -lsSum (fun m : ℤ ↦ if n ≤ m then zSignPow (-1) m * qPow (jExp Q 0 m) else 0)
        (isSummableLS_upperJ Q hQ n) := by
  suffices hadd : tailJ Q hQ n +
      lsSum (fun m : ℤ ↦ if n ≤ m then zSignPow (-1) m * qPow (jExp Q 0 m) else 0)
        (isSummableLS_upperJ Q hQ n) = 0 by
    linear_combination hadd
  unfold tailJ
  rw [← lsSum_add (isSummableLS_tailJ Q hQ n) (isSummableLS_upperJ Q hQ n)]
  have hcongr : lsSum (fun m : ℤ ↦
        (if m ≤ n - 1 then zSignPow (-1) m * qPow (jExp Q 0 m) else 0) +
        (if n ≤ m then zSignPow (-1) m * qPow (jExp Q 0 m) else 0))
      (isSummableLS_add (isSummableLS_tailJ Q hQ n) (isSummableLS_upperJ Q hQ n)) =
      jTheta 1 0 Q hQ := by
    unfold jTheta
    refine lsSum_congr _ _ fun m ↦ ?_
    by_cases hm : m ≤ n - 1
    · rw [ite_eq_left hm, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right hm, ite_eq_left (by omega), zero_add]
  rw [hcongr, jTheta_zero_one hQ]

lemma tailJ_succ_sub (Q : ℤ) (hQ : 0 < Q) (n : ℤ) :
    tailJ Q hQ (n + 1) - tailJ Q hQ n = zSignPow (-1) n * qPow (jExp Q 0 n) := by
  unfold tailJ
  rw [← lsSum_sub]
  ext d
  rw [coeff_lsSum_eq_Icc (isSummableLS_sub (isSummableLS_tailJ Q hQ (n + 1)) (isSummableLS_tailJ Q hQ n))
    (M := n.natAbs + 1) (fun m hm ↦ by
      have hne : m ≠ n := by omega
      by_cases h1 : m ≤ n - 1
      · rw [ite_eq_left (by omega : m ≤ n + 1 - 1), ite_eq_left h1, sub_self, HahnSeries.coeff_zero]
      · rw [ite_eq_right (by omega : ¬ (m ≤ n + 1 - 1)), ite_eq_right h1, sub_self, HahnSeries.coeff_zero])]
  have hmem : n ∈ Finset.Icc (-((n.natAbs + 1 : ℕ) : ℤ)) ((n.natAbs + 1 : ℕ) : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  rw [Finset.sum_eq_single n]
  · rw [ite_eq_left (by omega : n ≤ n + 1 - 1), ite_eq_right (by omega : ¬ (n ≤ n - 1)), sub_zero]
  · intro m _ hne
    by_cases h1 : m ≤ n - 1
    · rw [ite_eq_left (by omega : m ≤ n + 1 - 1), ite_eq_left h1, sub_self, HahnSeries.coeff_zero]
    · rw [ite_eq_right (by omega : ¬ (m ≤ n + 1 - 1)), ite_eq_right h1, sub_self, HahnSeries.coeff_zero]
  · intro hnot; exact absurd hmem hnot

lemma isSummableLS_alt_tailJ (Q : ℤ) (hQ : 0 < Q) :
    IsSummableLS (fun n : ℤ ↦ -(zSignPow (-1) n * tailJ Q hQ n)) := by
  have hj_nn : ∀ m : ℤ, 0 ≤ jExp Q 0 m := fun m ↦ by
    unfold jExp
    have h2 := two_mul_div_two_mul_pred m
    have : 0 ≤ m * (m - 1) := by rcases le_or_gt m 0 with h | h <;> nlinarith
    have : 0 ≤ m * (m - 1) / 2 := by omega
    nlinarith
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear_jExp' hQ 0
  refine ⟨⟨0, fun n d hd ↦ ?_⟩, fun d ↦ ⟨d.natAbs + C + 2, fun n hn ↦ ?_⟩⟩
  · rw [HahnSeries.coeff_neg, coeff_zSignPow_mul]
    unfold tailJ
    have h0 : ∀ m : ℤ, (if m ≤ n - 1 then zSignPow (-1) m * qPow (jExp Q 0 m) else 0).coeff d = 0 := fun m ↦ by
      split_ifs with hm
      · exact coeff_zSignPow_qPow_zero' (-1) m _ d (by have := hj_nn m; omega)
      · simp
    rw [coeff_lsSum_eq_Icc (isSummableLS_tailJ Q hQ n) (M := 0) (fun m _ ↦ h0 m)]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    rw [h0 0, mul_zero, neg_zero]
  · rw [HahnSeries.coeff_neg, coeff_zSignPow_mul]
    by_cases hn0 : n ≤ 0
    · unfold tailJ
      have h0 : ∀ m : ℤ, (if m ≤ n - 1 then zSignPow (-1) m * qPow (jExp Q 0 m) else 0).coeff d = 0 := fun m ↦ by
        split_ifs with hm
        · have : (d.natAbs : ℤ) + C + 2 < m.natAbs := by omega
          exact coeff_zSignPow_qPow_zero' (-1) m _ d (by have := (hBC m).2 d (by omega); omega)
        · simp
      rw [coeff_lsSum_eq_Icc (isSummableLS_tailJ Q hQ n) (M := 0) (fun m _ ↦ h0 m)]
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
      rw [h0 0, mul_zero, neg_zero]
    · rw [tailJ_eq_neg_upper Q hQ n, HahnSeries.coeff_neg]
      have h0 : ∀ m : ℤ, (if n ≤ m then zSignPow (-1) m * qPow (jExp Q 0 m) else 0).coeff d = 0 := fun m ↦ by
        split_ifs with hm
        · have : (d.natAbs : ℤ) + C + 2 < m.natAbs := by omega
          exact coeff_zSignPow_qPow_zero' (-1) m _ d (by have := (hBC m).2 d (by omega); omega)
        · simp
      rw [coeff_lsSum_eq_Icc (isSummableLS_upperJ Q hQ n) (M := 0) (fun m _ ↦ h0 m)]
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
      rw [h0 0, neg_zero, mul_zero, neg_zero]

lemma lsSum_alt_tailJ (Q : ℤ) (hQ : 0 < Q) :
    lsSum (fun n : ℤ ↦ -(zSignPow (-1) n * tailJ Q hQ n)) (isSummableLS_alt_tailJ Q hQ) =
      invOneSub (-1) 0 * jTheta (-1) 0 Q hQ := by
  have h1 := lsSum_even_add_odd (isSummableLS_alt_tailJ Q hQ)
  rw [h1, ← lsSum_add (isSummableLS_even (isSummableLS_alt_tailJ Q hQ))
    (isSummableLS_odd (isSummableLS_alt_tailJ Q hQ))]
  have hsum_ev : IsSummableLS (fun k : ℤ ↦ qPow (jExp Q 0 (2 * k))) := by
    have h := isSummableLS_even (isSummableLS_jTheta (-1) 0 hQ)
    convert h using 1; funext k; rw [neg_neg, zSignPow_one_base, one_mul]
  have hcongr : lsSum (fun k : ℤ ↦
        -(zSignPow (-1) (2 * k) * tailJ Q hQ (2 * k)) +
        -(zSignPow (-1) (2 * k + 1) * tailJ Q hQ (2 * k + 1)))
      (isSummableLS_add (isSummableLS_even (isSummableLS_alt_tailJ Q hQ))
        (isSummableLS_odd (isSummableLS_alt_tailJ Q hQ))) =
      lsSum (fun k : ℤ ↦ qPow (jExp Q 0 (2 * k))) hsum_ev := by
    refine lsSum_congr _ _ fun k ↦ ?_
    rw [zSignPow_two_mul, one_mul, zSignPow_two_mul_add_one, zC_neg, zC_one, neg_one_mul, neg_neg,
      show -tailJ Q hQ (2 * k) + tailJ Q hQ (2 * k + 1) = tailJ Q hQ (2 * k + 1) - tailJ Q hQ (2 * k) by ring,
      tailJ_succ_sub Q hQ (2 * k), zSignPow_two_mul, one_mul]
  rw [hcongr]
  -- Show 2 * ∑_k q^{jExp Q 0 (2k)} = jTheta (-1) 0 Q hQ
  have h2 : (2 : LSQ) * lsSum (fun k : ℤ ↦ qPow (jExp Q 0 (2 * k))) hsum_ev = jTheta (-1) 0 Q hQ := by
    unfold jTheta
    rw [lsSum_even_add_odd (isSummableLS_jTheta (-1) 0 hQ), two_mul]
    congr 1
    · refine lsSum_congr _ _ fun k ↦ by rw [neg_neg, zSignPow_one_base, one_mul]
    · rw [← lsSum_neg_idx (isSummableLS_odd (isSummableLS_jTheta (-1) 0 hQ))]
      refine lsSum_congr _ _ fun k ↦ ?_
      rw [neg_neg, zSignPow_one_base, one_mul]
      congr 1
      unfold jExp
      have h1' := two_mul_div_two_mul_pred (2 * k)
      have h2' := two_mul_div_two_mul_pred (2 * -k + 1)
      have hmul : 2 * (Q * (2 * k * (2 * k - 1) / 2) + 0 * (2 * k)) =
          2 * (Q * ((2 * -k + 1) * (2 * -k + 1 - 1) / 2) + 0 * (2 * -k + 1)) := by
        linear_combination Q * h1' - Q * h2'
      omega
  have hhalf : invOneSub (-1) 0 * (2 : LSQ) = 1 := by
    rw [invOneSub_neg_one_zero, show (2 : LSQ) = HahnSeries.C (2 : ℚ) by
      rw [← map_ofNat HahnSeries.C 2], ← map_mul]; norm_num
  calc lsSum (fun k : ℤ ↦ qPow (jExp Q 0 (2 * k))) hsum_ev
      = (invOneSub (-1) 0 * (2 : LSQ)) * lsSum (fun k : ℤ ↦ qPow (jExp Q 0 (2 * k))) hsum_ev := by
          rw [hhalf, one_mul]
    _ = invOneSub (-1) 0 * ((2 : LSQ) * lsSum (fun k : ℤ ↦ qPow (jExp Q 0 (2 * k))) hsum_ev) := by ring
    _ = invOneSub (-1) 0 * jTheta (-1) 0 Q hQ := by rw [h2]

lemma cHRow_zero_eq_tailJ (sx ax Q : ℤ) (hQ : 0 < Q) (n : ℤ) :
    cHRow sx ax Q hQ n 0 = -(zSignPow sx (n - 1) * qPow (ax * (n - 1))) * tailJ Q hQ n := by
  unfold cHRow tailJ
  rw [← lsSum_mul_left, ← lsSum_neg_idx (isSummableLS_cHRow hQ sx ax n 0),
    ← lsSum_shift (isSummableLS_neg_idx (isSummableLS_cHRow hQ sx ax n 0)) (-(n - 1))]
  refine lsSum_congr _ _ fun m ↦ ?_
  have hidx : -(m + -(n - 1)) = n - 1 - m := by ring
  rw [hidx, ite_eq_left le_rfl]
  by_cases hm : m ≤ n - 1
  · rw [ite_eq_left (by omega : 0 ≤ n - 1 - m), ite_eq_left hm]
    have hexp : cHExp Q ax n 0 (n - 1 - m) = ax * (n - 1) + jExp Q 0 m := by
      unfold cHExp jExp
      simp only [sub_zero, zero_mul, Int.zero_ediv, add_zero, zero_add]
      rw [show n - 1 - (n - 1 - m) = m by ring]; ring
    rw [hexp, qPow_add, show n - 1 - (n - 1 - m) = m by ring, sub_zero]; ring
  · rw [ite_eq_right (by omega : ¬ (0 ≤ n - 1 - m)), ite_eq_right hm, mul_zero]


end LostNotebook.Core.HickersonG
