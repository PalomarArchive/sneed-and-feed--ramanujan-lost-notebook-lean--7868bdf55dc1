/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch

/-!
# Book p. 34 Theta-Quotient Eulerian Series (`LN_p034_qs_01`–`LN_p034_qs_04`)

Formal proofs of Ramanujan's four Eulerian expansions for the Jacobi theta quotients
`φ(-q^3)/φ(-q)`, `φ(-q^2)/φ(-q)`, `φ(-q^4)/φ(-q)`, and `φ(q)/φ(-q)` from Book p. 34
of the Lost Notebook (Andrews & Berndt, Part II, Ch. 7), over any commutative ring `R`
(cleared-denominator form) and any field `K` (division form with `⁻¹`).
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook.Wave3.ThetaEulerian

open LostNotebook

local notation:max "inv₁ " u:max => PowerSeries.invOfUnit u 1

/-! ### Section 1: Helpers and Expanded Unit Bailey Pair -/

section Helpers

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma div_negSubst_phi {K : Type*} [Field K] {a b : K⟦X⟧}
    (h : negSubst K (ramanujanPhi K) * a = b) : b * (negSubst K (ramanujanPhi K))⁻¹ = a := by
  have hc : (negSubst K (ramanujanPhi K)).constantCoeff ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp
  rw [← h, mul_comm _ a, mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one]

private lemma inv1_mul_eq_of_eq {A B : R⟦X⟧} (C : R⟦X⟧) (hA : A.constantCoeff = 1) (hB : B = A * C) :
    inv₁ A * B = C := by
  rw [hB, ← mul_assoc, invOfUnit_mul_of_eq_one hA, one_mul]

private lemma inv1_mul_cancel_right {w d : R⟦X⟧} (hw : w.constantCoeff = 1) (hd : d.constantCoeff = 1) :
    inv₁ (w * d) * d = inv₁ w := by
  rw [← invOfUnit_mul_invOfUnit hw hd, mul_assoc, invOfUnit_mul_of_eq_one hd, mul_one]

private lemma expand_invOfUnit_of_eq_one {k : ℕ} (hk : k ≠ 0) {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    (inv₁ u).expand k hk = inv₁ (u.expand k hk) := by
  have hku : (u.expand k hk).constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, hu]
  apply (isUnit_of_constantCoeff_eq_one hku).mul_right_cancel
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one hku]

private lemma map_negSubst (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (negSubst R f) = negSubst S (PowerSeries.map φ f) := by
  ext n; simp [PowerSeries.coeff_map, coeff_negSubst]

private lemma map_expand (φ : R →+* S) {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (f.expand k hk) = (PowerSeries.map φ f).expand k hk := by
  ext n; by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv; simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]

private lemma expand_negSubst_ramanujanPhi (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    (negSubst R (ramanujanPhi R)).expand k hk =
      eulerProdPow R k * qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ (2 * k)) := by
  rw [negSubst_ramanujanPhi_eq_prod, map_mul, ← eulerProdPow_eq_expand R hk,
    expand_qPochhammerInf hk (by simp), PowerSeries.expand_X, map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm k 2]

private lemma qPochhammer_neg_one_succ (q : R⟦X⟧) (n : ℕ) :
    qPochhammer (-1 : R⟦X⟧) q (n + 1) = (2 : R⟦X⟧) * qPochhammer (-q) q n := by
  rw [qPochhammer_succ', show (1 : R⟦X⟧) - (-1) = 2 by ring, neg_one_mul]

private lemma qPochhammer_self_succ (q : R⟦X⟧) (n : ℕ) :
    qPochhammer q q (n + 1) = qPochhammer q q n * (1 - q ^ (n + 1)) := by
  rw [qPochhammer_succ, ← pow_succ']

private lemma qPochhammer_self_pred (q : R⟦X⟧) {n : ℕ} (hn : 1 ≤ n) :
    qPochhammer q q n = qPochhammer q q (n - 1) * (1 - q ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [qPochhammer_self_succ]

private lemma qPochhammer_odd_succ (q : R⟦X⟧) (n : ℕ) :
    qPochhammer q (q ^ 2) (n + 1) = qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1)) := by
  rw [qPochhammer_succ, ← pow_mul, ← pow_succ']

private lemma qPochhammer_sq_pred (q : R⟦X⟧) {n : ℕ} (hn : 1 ≤ n) :
    qPochhammer (q ^ 2) (q ^ 2) n = qPochhammer (q ^ 2) (q ^ 2) (n - 1) * (1 - q ^ (2 * n)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [qPochhammer_succ, ← pow_mul, ← pow_add]; simp [show 2 + 2 * k = 2 * (k + 1) by omega]

private lemma qPochhammer_neg_one_div_neg {q : R⟦X⟧} (hq : q.constantCoeff = 0) (n : ℕ) :
    qPochhammer (-1 : R⟦X⟧) q (n + 1) * inv₁ (qPochhammer (-q) q (n + 1)) =
      (2 : R⟦X⟧) * inv₁ (1 + q ^ (n + 1)) := by
  have h1 : (qPochhammer (-q) q n).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one (by simp [hq]) n
  have h2 : (1 + q ^ (n + 1)).constantCoeff = 1 := by simp [map_pow, hq, zero_pow (Nat.succ_ne_zero n)]
  have hden : qPochhammer (-q) q (n + 1) = qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
    rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_succ']
  rw [qPochhammer_neg_one_succ, hden, ← invOfUnit_mul_invOfUnit h1 h2]
  linear_combination 2 * inv₁ (1 + q ^ (n + 1)) * mul_invOfUnit_of_eq_one h1

private lemma qPochhammer_neg_one_div_neg_even {q : R⟦X⟧} (hq : q.constantCoeff = 0) (m : ℕ) :
    qPochhammer (-1 : R⟦X⟧) q (2 * (m + 1)) * inv₁ (qPochhammer (-q) q (2 * (m + 1))) =
      (2 : R⟦X⟧) * inv₁ (1 + q ^ (2 * (m + 1))) := by
  simpa [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] using qPochhammer_neg_one_div_neg hq (2 * m + 1)

private lemma coeff_mul_X_pow_mul_zero {a b : R⟦X⟧} {k d : ℕ} (h : d < k) :
    (a * (X : R⟦X⟧) ^ k * b).coeff d = 0 := by
  rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X h

private lemma psSum_eq_one_add_mul {f g : ℕ → R⟦X⟧} (c : R⟦X⟧)
    (hf : ∀ n d, d < n → (f n).coeff d = 0) (hg : ∀ n d, d < n → (g n).coeff d = 0)
    (h0 : f 0 = 1) (hsucc : ∀ n, f (n + 1) = c * g n) :
    psSum f = 1 + c * psSum g := by
  rw [psSum_succ hf, h0, ← psSum_mul_left c hg]; exact congrArg (1 + ·) (psSum_congr hsucc)

private lemma two_mul_half_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' <| by
    cases n with | zero => simp | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd

private lemma half_succ_pred (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  have h1 := two_mul_half_pred (j + 1); have h2 := two_mul_half_pred j
  have : (j + 1) * j = j * (j - 1) + 2 * j := by cases j <;> simp; ring
  simp only [Nat.add_sub_cancel] at h1; omega

private lemma add_half_pred_eq_triNat (n : ℕ) : n + 1 + (n + 1) * n / 2 = triNat (n + 1) := by
  have h1 := two_mul_triNat (n + 1); have h2 := two_mul_half_pred (n + 1)
  simp only [Nat.add_sub_cancel] at h2; nlinarith

private lemma sum_range_triangle {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (k + 1), f r (k - r) =
      ∑ r ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - r + 1), f r m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n + 1),
      Finset.sum_range_succ (f := fun r ↦ ∑ m ∈ Finset.range (n + 1 - r + 1), f r m),
      Nat.sub_self, Finset.range_one, Finset.sum_singleton, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    conv_rhs => rw [show n + 1 - r + 1 = (n - r + 1) + 1 by omega, Finset.sum_range_succ]
    congr 1; congr 1; omega

private noncomputable def unitBaileyAlphaQ (q : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | n + 1 => (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * n / 2) * (1 + q ^ (n + 1))

private noncomputable def unitBaileyBetaQ : ℕ → R⟦X⟧
  | 0 => 1
  | _ + 1 => 0

private lemma isBaileyPair_unit_expand {k : ℕ} (hk : k ≠ 0) :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ k)
      (unitBaileyAlphaQ ((X : R⟦X⟧) ^ k)) unitBaileyBetaQ := fun n ↦ by
  have h := congrArg (PowerSeries.expand k hk) (unitBaileyPair R n)
  rw [show (unitBaileyBeta R n).expand k hk = unitBaileyBetaQ n by cases n <;> simp [unitBaileyBeta, unitBaileyBetaQ],
    map_sum] at h
  rw [h]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, show (unitBaileyAlpha R r).expand k hk = unitBaileyAlphaQ ((X : R⟦X⟧) ^ k) r by
      cases r <;> simp [unitBaileyAlpha, unitBaileyAlphaQ],
    expand_invOfUnit_of_eq_one hk (by simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X])]
  simp [qPochhammer, map_prod]

end Helpers

/-! ### Section 2: Lebesgue's Identity and `LN_p034_qs_02` (`φ(-q²)/φ(-q)`) -/

section LebesgueAndQS02

variable {R : Type*} [CommRing R]

private lemma qBinom_finite_alt (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) *
          inv₁ (qPochhammer q q k * qPochhammer q q (n - k)) =
      qPochhammer a q n * inv₁ (qPochhammer q q n) := by
  let P := qPochhammer q q
  let D : ℕ → ℕ → R⟦X⟧ := fun i j ↦ P i * P j
  let f : ℕ → R⟦X⟧ := fun k ↦ (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2)
  have hcc : ∀ i j, (D i j).constantCoeff = 1 := fun _ _ ↦ by simp [D, P, constantCoeff_qPochhammer_eq_one hq]
  change ∑ k ∈ Finset.range (n + 1), f k * inv₁ (D k (n - k)) = qPochhammer a q n * inv₁ (P n)
  induction n with
  | zero => simp [f, D, P, invOfUnit_one_eq_one]
  | succ n ih =>
    apply (isUnit_of_constantCoeff_eq_one (by simp [map_pow, hq, zero_pow (Nat.succ_ne_zero n)] :
      (1 - q ^ (n + 1)).constantCoeff = 1)).mul_left_cancel
    rw [Finset.mul_sum]
    let A : ℕ → R⟦X⟧ := fun k ↦ if k ≤ n then f k * inv₁ (D k (n - k)) else 0
    let B : ℕ → R⟦X⟧ := fun k ↦ if 1 ≤ k then q ^ (n + 1 - k) * (f k * inv₁ (D (k - 1) (n + 1 - k))) else 0
    have hsplit : ∀ k ∈ Finset.range (n + 2),
        (1 - q ^ (n + 1)) * (f k * inv₁ (D k (n + 1 - k))) = A k + B k := fun k hk ↦ by
      have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      apply (isUnit_of_constantCoeff_eq_one (hcc k (n + 1 - k))).mul_right_cancel
      rw [mul_assoc (1 - q ^ (n + 1)), mul_assoc (f k), invOfUnit_mul_of_eq_one (hcc k (n + 1 - k)), mul_one, add_mul]
      have hA : A k * D k (n + 1 - k) = (1 - q ^ (n + 1 - k)) * f k := by
        dsimp only [A]; by_cases hkn : k ≤ n
        · rw [ite_eq_left hkn, mul_assoc (f k), inv1_mul_eq_of_eq (1 - q ^ (n + 1 - k)) (hcc k (n - k)) (by
            dsimp [D, P]; rw [qPochhammer_self_pred q (by omega : 1 ≤ n + 1 - k), show n + 1 - k - 1 = n - k by omega]; ring)]; ring
        · rw [ite_eq_right hkn, show k = n + 1 by omega]; simp
      have hB : B k * D k (n + 1 - k) = q ^ (n + 1 - k) * (1 - q ^ k) * f k := by
        dsimp only [B]; by_cases hk1 : 1 ≤ k
        · rw [ite_eq_left hk1, mul_assoc (q ^ (n + 1 - k)), mul_assoc (f k),
            inv1_mul_eq_of_eq (1 - q ^ k) (hcc (k - 1) (n + 1 - k)) (by dsimp [D, P]; rw [qPochhammer_self_pred q hk1]; ring)]; ring
        · rw [ite_eq_right hk1, show k = 0 by omega]; simp
      rw [hA, hB]
      have hqadd : q ^ (n + 1 - k) * q ^ k = q ^ (n + 1) := by rw [← pow_add, Nat.sub_add_cancel hkle]
      linear_combination f k * hqadd
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 : ∑ k ∈ Finset.range (n + 2), A k = qPochhammer a q n * inv₁ (P n) := by
      rw [Finset.sum_range_succ, show A (n + 1) = 0 from ite_eq_right (by omega), add_zero, ← ih]
      exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hsum2 : ∑ k ∈ Finset.range (n + 2), B k = -(a * q ^ n) * (qPochhammer a q n * inv₁ (P n)) := by
      rw [Finset.sum_range_succ', show B 0 = 0 from ite_eq_right (by omega), add_zero, ← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [B, f, show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ]
      rw [half_succ_pred, pow_add, show q ^ n = q ^ (n - j) * q ^ j by rw [← pow_add, Nat.sub_add_cancel hjle]]; ring
    rw [hsum1, hsum2]
    apply (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hq (n + 1))).mul_right_cancel
    change _ * P (n + 1) = _ * P (n + 1)
    rw [show qPochhammer a q n * inv₁ (P n) + -(a * q ^ n) * (qPochhammer a q n * inv₁ (P n)) =
        qPochhammer a q (n + 1) * inv₁ (P n) by rw [qPochhammer_succ]; ring,
      mul_assoc (qPochhammer a q (n + 1)), inv1_mul_eq_of_eq (1 - q ^ (n + 1)) (constantCoeff_qPochhammer_eq_one hq n)
        (qPochhammer_self_succ q n),
      mul_assoc (1 - q ^ (n + 1)), mul_assoc (qPochhammer a q (n + 1)),
      invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one hq (n + 1))]; ring

/-- **Lebesgue's Identity** over any commutative ring `R`:
`∑_{n ≥ 0} (a; q)_n q^{n(n+1)/2} / (q; q)_n = (-q; q)_∞ (a q; q²)_∞`. -/
theorem lebesgue_identity (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ qPochhammer a q n * q ^ triNat n *
        PowerSeries.invOfUnit (qPochhammer q q n) 1) =
      qPochhammerInf (-q) q * qPochhammerInf (a * q) (q ^ 2) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have haq : (a * q).constantCoeff = 0 := by simp [hq]
  let P := qPochhammer q q
  let F : ℕ → ℕ → R⟦X⟧ := fun k m ↦
    (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2 + triNat (k + m)) * inv₁ (P k * P m)
  have hRHS : qPochhammerInf (-q) q * qPochhammerInf (a * q) (q ^ 2) = psSum fun k ↦ psSum fun m ↦ F k m := by
    rw [← euler_qBinom_alt hq2 haq, ← psSum_mul_left (qPochhammerInf (-q) q)
      (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt haq hd)]
    refine psSum_congr fun k ↦ ?_
    have hcc1 : (P k).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq k
    have hcc2 : (qPochhammer (-q) q k).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one (by simp [hq]) k
    have hnqk : (-q * q ^ k).constantCoeff = 0 := by simp [hq]
    have hcancel : qPochhammerInf (-q) q * inv₁ (qPochhammer (q ^ 2) (q ^ 2) k) =
        qPochhammerInf (-q * q ^ k) q * inv₁ (P k) := by
      rw [qPochhammerInf_eq_qPochhammer_mul_shift (a := -q) hq k, ← qPochhammer_neg_mul q q k,
        ← invOfUnit_mul_invOfUnit hcc1 hcc2]
      linear_combination (qPochhammerInf (-q * q ^ k) q * inv₁ (P k)) * mul_invOfUnit_of_eq_one hcc2
    have hexp1 : 2 * (k * (k - 1) / 2) + k = k * k := by
      have := two_mul_half_pred k; cases k <;> simp at this ⊢; nlinarith
    have hstep1 : qPochhammerInf (-q) q * ((-1 : R⟦X⟧) ^ k * (q ^ 2) ^ (k * (k - 1) / 2) *
          inv₁ (qPochhammer (q ^ 2) (q ^ 2) k) * (a * q) ^ k) =
        ((-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * k) * inv₁ (P k)) * qPochhammerInf (-q * q ^ k) q := by
      rw [mul_pow, ← pow_mul, ← hexp1, pow_add]
      linear_combination ((-1 : R⟦X⟧) ^ k * a ^ k * (q ^ (2 * (k * (k - 1) / 2)) * q ^ k)) * hcancel
    rw [hstep1, ← euler_qBinom_alt hq hnqk, ← psSum_mul_left _ (fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt hnqk hd)]
    refine psSum_congr fun m ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ m * (-q * q ^ k) ^ m = q ^ ((k + 1) * m) := by
      rw [← mul_pow, show -1 * (-q * q ^ k) = q ^ (k + 1) by rw [pow_succ']; ring, ← pow_mul]
    have hexp2 : k * k + (m * (m - 1) / 2 + (k + 1) * m) = k * (k - 1) / 2 + triNat (k + m) := by
      have := two_mul_half_pred k; have := two_mul_half_pred m; have := two_mul_triNat (k + m)
      have : k * (k - 1) + k = k * k := by cases k <;> simp; ring
      have : m * (m - 1) + 2 * m = m * (m + 1) := by cases m <;> simp; ring
      nlinarith
    dsimp only [F]
    rw [← hexp2, pow_add, pow_add, ← hsign, ← invOfUnit_mul_invOfUnit hcc1 (constantCoeff_qPochhammer_eq_one hq m)]; ring
  rw [hRHS]; ext d; rw [coeff_psSum, coeff_psSum, map_sum, map_sum]
  have hLHS_exp : ∑ n ∈ Finset.range (d + 1), (qPochhammer a q n * q ^ triNat n * inv₁ (P n)).coeff d =
      ∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (n + 1), (F k (n - k)).coeff d := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← map_sum]; congr 1
    rw [mul_right_comm, ← qBinom_finite_alt a hq n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [F, P]; rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), pow_add]; ring
  rw [hLHS_exp, sum_range_triangle d fun k m ↦ (F k m).coeff d]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [coeff_psSum, map_sum]
  refine Finset.sum_subset (Finset.range_mono (by omega : d - k + 1 ≤ d + 1)) fun m _ hnot ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.mem_range, not_lt] at hnot
  dsimp only [F]; rw [mul_right_comm]
  have htri : k + m ≤ triNat (k + m) := by have := two_mul_triNat (k + m); nlinarith
  exact coeff_mul_pow_eq_zero_of_lt hq (by omega)

/-- RHS Eulerian series of `LN_p034_qs_02`:
`1 + 2 ∑_{n ≥ 0} (-q; q)_n q^{(n+1)(n+2)/2} / (q; q)_{n+1}`. -/
noncomputable def thetaEulerianRHS2 (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 + (2 : R⟦X⟧) * psSum fun n ↦
    qPochhammer (-X : R⟦X⟧) X n * (X : R⟦X⟧) ^ triNat (n + 1) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1)) 1

/-- Catalog ID: LN_p034_qs_02
Book p. 34, Eulerian expansion of `φ(-q²)/φ(-q)` (cleared-denominator form over any
commutative ring `R`):
`φ(-q) * (1 + 2 ∑_{n ≥ 0} (-q; q)_n q^{(n+1)(n+2)/2} / (q; q)_{n+1}) = φ(-q²)`. -/
theorem LN_p034_qs_02_cleared (R : Type*) [CommRing R] :
    negSubst R (ramanujanPhi R) * thetaEulerianRHS2 R =
      (negSubst R (ramanujanPhi R)).expand 2 (by decide) := by
  have hrhs2 : psSum (fun n ↦ qPochhammer (-1 : R⟦X⟧) X n * (X : R⟦X⟧) ^ triNat n *
        inv₁ (qPochhammer (X : R⟦X⟧) X n)) = thetaEulerianRHS2 R :=
    psSum_eq_one_add_mul 2
      (fun n d hd ↦ coeff_mul_X_pow_mul_zero (by have := two_mul_triNat n; nlinarith))
      (fun n d hd ↦ coeff_mul_X_pow_mul_zero (by have := two_mul_triNat (n + 1); nlinarith))
      (by simp [triNat, invOfUnit_one_eq_one]) fun n ↦ by rw [qPochhammer_neg_one_succ]; ring
  have h2 : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    have h := ramanujanChi_mul_negSubst R; rw [negSubst_ramanujanChi, ramanujanChi, mul_comm] at h; exact h
  rw [← hrhs2, lebesgue_identity (-1 : R⟦X⟧) PowerSeries.constantCoeff_X, neg_one_mul,
    expand_negSubst_ramanujanPhi R (by decide), negSubst_ramanujanPhi_eq_prod, ← eulerProd_mul_neg, ← h2]
  ring

/-- Catalog ID: LN_p034_qs_02
Book p. 34, Eulerian expansion of `φ(-q²)/φ(-q)` over any field `K`. -/
theorem LN_p034_qs_02 {K : Type*} [Field K] :
    (negSubst K (ramanujanPhi K)).expand 2 (by decide) *
      (negSubst K (ramanujanPhi K))⁻¹ = thetaEulerianRHS2 K :=
  div_negSubst_phi (LN_p034_qs_02_cleared K)

end LebesgueAndQS02

/-! ### Section 3: Doubling Bailey Pair (`thetaBaileyPair`) via 1-Term Gosper Certificate -/

section DoublingBaileyPair

variable {R : Type*} [CommRing R]

private lemma doubling_kernel {q : R⟦X⟧} (hq : q.constantCoeff = 0) (k N : ℕ) :
    ∑ j ∈ Finset.range (N / 2 + 1),
        q ^ ((N - 2 * j) * (N - 2 * j - 1) / 2) *
          inv₁ (qPochhammer q q (N - 2 * j) * qPochhammer (q ^ 2) (q ^ 2) j *
            qPochhammer (q ^ 2) (q ^ 2) (j + 2 * k)) =
      qPochhammer q (q ^ 2) (N + 2 * k) *
        inv₁ (qPochhammer q q N * qPochhammer q q (N + 4 * k)) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  let P := qPochhammer q q; let Q := qPochhammer (q ^ 2) (q ^ 2)
  have hccD : ∀ a b c, (P a * Q b * Q c).constantCoeff = 1 := fun _ _ _ ↦ by
    simp [P, Q, constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hq2]
  have hcc2 : ∀ a b, (P a * P b).constantCoeff = 1 := fun _ _ ↦ by simp [P, constantCoeff_qPochhammer_eq_one hq]
  let T : ℕ → ℕ → R⟦X⟧ := fun M j ↦
    if 2 * j ≤ M then q ^ ((M - 2 * j) * (M - 2 * j - 1) / 2) * inv₁ (P (M - 2 * j) * Q j * Q (j + 2 * k)) else 0
  have hsum_T : ∑ j ∈ Finset.range (N / 2 + 1), q ^ ((N - 2 * j) * (N - 2 * j - 1) / 2) *
        inv₁ (P (N - 2 * j) * Q j * Q (j + 2 * k)) = ∑ j ∈ Finset.range (N / 2 + 1), T N j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [T, show 2 * j ≤ N by have := Finset.mem_range.mp hj; omega]
  change _ = qPochhammer q (q ^ 2) (N + 2 * k) * inv₁ (P N * P (N + 4 * k))
  rw [hsum_T]; clear hsum_T
  induction N with
  | zero =>
    have hsplit : P (4 * k) = qPochhammer q (q ^ 2) (2 * k) * Q (2 * k) := by
      simpa [P, Q, show 2 * (2 * k) = 4 * k by omega, sq] using qPochhammer_mul_two q q (2 * k)
    have hcc1 : (qPochhammer q (q ^ 2) (2 * k)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq _
    simp [T, P, Q, hsplit, ← invOfUnit_mul_invOfUnit hcc1 (constantCoeff_qPochhammer_eq_one hq2 _),
      ← mul_assoc, mul_invOfUnit_of_eq_one hcc1]
  | succ N ih =>
    let c1 := (1 - q ^ (N + 1)) * (1 - q ^ (N + 4 * k + 1))
    let c2 := 1 - q ^ (2 * N + 4 * k + 1)
    have hU : c1.constantCoeff = 1 := by
      simp [c1, map_pow, hq, zero_pow (Nat.succ_ne_zero N), zero_pow (by omega : N + 4 * k + 1 ≠ 0)]
    apply (isUnit_of_constantCoeff_eq_one hU).mul_left_cancel
    have hpad : ∑ j ∈ Finset.range ((N + 1) / 2 + 1), T N j = ∑ j ∈ Finset.range (N / 2 + 1), T N j :=
      (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ by
        rw [Finset.mem_range, not_lt] at hnot; exact ite_eq_right (by omega)).symm
    have hRHS_rec : c1 * (qPochhammer q (q ^ 2) (N + 1 + 2 * k) * inv₁ (P (N + 1) * P (N + 1 + 4 * k))) =
        c2 * (qPochhammer q (q ^ 2) (N + 2 * k) * inv₁ (P N * P (N + 4 * k))) := by
      apply (isUnit_of_constantCoeff_eq_one (hcc2 (N + 1) (N + 1 + 4 * k))).mul_right_cancel
      rw [mul_assoc c1, mul_assoc (qPochhammer q (q ^ 2) _), invOfUnit_mul_of_eq_one (hcc2 (N + 1) (N + 1 + 4 * k)), mul_one,
        mul_assoc c2, mul_assoc (qPochhammer q (q ^ 2) _),
        inv1_mul_eq_of_eq c1 (hcc2 N (N + 4 * k)) (by
          dsimp [P, c1]; rw [qPochhammer_self_succ, show N + 1 + 4 * k = N + 4 * k + 1 by omega, qPochhammer_self_succ]; ring),
        show N + 1 + 2 * k = N + 2 * k + 1 by omega, qPochhammer_odd_succ,
        show 2 * (N + 2 * k) + 1 = 2 * N + 4 * k + 1 by omega]; dsimp [c1, c2]; ring
    rw [hRHS_rec, ← ih, ← hpad]
    let H : ℕ → R⟦X⟧ := fun j ↦
      if 1 ≤ j ∧ 2 * j ≤ N + 1 then
        q ^ ((N + 1 - 2 * j) * (N + 1 - 2 * j + 1) / 2) * inv₁ (P (N + 1 - 2 * j) * Q (j - 1) * Q (j - 1 + 2 * k))
      else 0
    have htele : ∀ j ∈ Finset.range ((N + 1) / 2 + 1), c1 * T (N + 1) j - c2 * T N j = H j - H (j + 1) := by
      intro j hj
      have h2j : 2 * j ≤ N + 1 := by have := Finset.mem_range.mp hj; omega
      set r := N + 1 - 2 * j with hr_def
      set D := P r * Q j * Q (j + 2 * k)
      apply (isUnit_of_constantCoeff_eq_one (hccD r j (j + 2 * k))).mul_right_cancel
      change _ * D = _ * D
      conv_lhs => rw [sub_mul]
      conv_rhs => rw [sub_mul]
      have hT1 : c1 * T (N + 1) j * D = c1 * q ^ (r * (r - 1) / 2) := by
        dsimp only [T]; rw [ite_eq_left h2j, ← hr_def, mul_assoc c1, mul_assoc (q ^ _),
          invOfUnit_mul_of_eq_one (hccD r j (j + 2 * k)), mul_one]
      have hT2 : c2 * T N j * D = if 1 ≤ r then c2 * (1 - q ^ r) * q ^ ((r - 1) * (r - 2) / 2) else 0 := by
        dsimp only [T]; by_cases hr1 : 1 ≤ r
        · rw [ite_eq_left (by omega), ite_eq_left hr1, show N - 2 * j = r - 1 by omega, show r - 1 - 1 = r - 2 by omega,
            mul_assoc c2, mul_assoc (q ^ _),
            inv1_mul_eq_of_eq (1 - q ^ r) (hccD (r - 1) j (j + 2 * k)) (by dsimp [D, P]; rw [qPochhammer_self_pred q hr1]; ring)]; ring
        · rw [ite_eq_right (by omega), ite_eq_right hr1]; simp
      have hH1 : H j * D = (1 - q ^ (2 * j)) * (1 - q ^ (2 * j + 4 * k)) * q ^ (r * (r + 1) / 2) := by
        dsimp only [H]; by_cases hj1 : 1 ≤ j
        · rw [ite_eq_left ⟨hj1, h2j⟩, ← hr_def, mul_assoc (q ^ _),
            inv1_mul_eq_of_eq ((1 - q ^ (2 * j)) * (1 - q ^ (2 * j + 4 * k))) (hccD r (j - 1) (j - 1 + 2 * k)) (by
              dsimp [D, Q]; rw [qPochhammer_sq_pred q hj1, qPochhammer_sq_pred q (by omega : 1 ≤ j + 2 * k),
                show j + 2 * k - 1 = j - 1 + 2 * k by omega, show 2 * (j + 2 * k) = 2 * j + 4 * k by omega]; ring)]; ring
        · rw [ite_eq_right (by omega), show j = 0 by omega]; simp
      have hH2 : H (j + 1) * D = if 2 ≤ r then (1 - q ^ r) * (1 - q ^ (r - 1)) * q ^ ((r - 2) * (r - 1) / 2) else 0 := by
        dsimp only [H]; by_cases hr2 : 2 ≤ r
        · rw [ite_eq_left (by omega), ite_eq_left hr2, show N + 1 - 2 * (j + 1) = r - 2 by omega,
            show j + 1 - 1 = j by omega, show r - 2 + 1 = r - 1 by omega, mul_assoc (q ^ _),
            inv1_mul_eq_of_eq ((1 - q ^ r) * (1 - q ^ (r - 1))) (hccD (r - 2) j (j + 2 * k)) (by
              dsimp [D, P]; rw [qPochhammer_self_pred q (by omega : 1 ≤ r),
                qPochhammer_self_pred q (by omega : 1 ≤ r - 1), show r - 1 - 1 = r - 2 by omega]; ring)]; ring
        · rw [ite_eq_right (by omega), ite_eq_right hr2]; simp
      rw [hT1, hT2, hH1, hH2]; dsimp only [c1, c2]
      rcases r with _ | _ | s
      · simp [show N + 1 = 2 * j by omega, show N + 4 * k + 1 = 2 * j + 4 * k by omega]
      · simp only [show N + 1 = 2 * j + 1 by omega, show N + 4 * k + 1 = 2 * j + 4 * k + 1 by omega,
          show 2 * N + 4 * k + 1 = 2 * j + (2 * j + 4 * k) + 1 by omega, Nat.reduceLeDiff, ↓reduceIte,
          Nat.sub_self, zero_mul, Nat.zero_div, pow_zero, mul_one, sub_zero, show 1 * (1 + 1) / 2 = 1 by decide,
          pow_add, pow_one]; ring
      · have he1 : (s + 2) * (s + 1) / 2 = triNat s + (s + 1) := by
          have h1 := two_mul_triNat s; have h2 := two_mul_half_pred (s + 2); rw [show s + 2 - 1 = s + 1 by omega] at h2; nlinarith
        have he2 : (s + 2) * (s + 3) / 2 = triNat s + s + s + 3 := by
          have h1 := two_mul_triNat s; have h2 := two_mul_triNat (s + 2); unfold triNat at h2; rw [show s + 2 + 1 = s + 3 by omega] at h2; nlinarith
        simp only [Nat.add_assoc, show 1 ≤ s + 2 by omega, show 2 ≤ s + 2 by omega, ↓reduceIte,
          show s + 2 - 1 = s + 1 by omega, show s + 2 - 2 = s by omega,
          show (s + 1) * s / 2 = triNat s by rw [mul_comm]; rfl, show s * (s + 1) / 2 = triNat s from rfl, he1, he2,
          show N + 1 = s + 2 + 2 * j by omega, show N + 4 * k + 1 = s + 2 + 2 * j + 4 * k by omega,
          show 2 * N + 4 * k + 1 = s + s + 3 + 2 * j + 2 * j + 4 * k by omega, pow_add, pow_one]; ring
    have hdiff : ∑ j ∈ Finset.range ((N + 1) / 2 + 1), (c1 * T (N + 1) j - c2 * T N j) = 0 := by
      rw [Finset.sum_congr rfl htele, Finset.sum_range_sub']; simp [H]; intro h; omega
    rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sub_eq_zero] at hdiff

private noncomputable def thetaBaileyAlpha (q : R⟦X⟧) (r : ℕ) : R⟦X⟧ :=
  if r % 2 = 0 then unitBaileyAlphaQ (q ^ 2) (r / 2) else 0

private noncomputable def thetaBaileyBeta (q : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  q ^ (n * (n - 1) / 2) * inv₁ (qPochhammer q q n * qPochhammer q (q ^ 2) n)

private theorem thetaBaileyPair (R : Type*) [CommRing R] :
    IsBaileyPair (1 : R⟦X⟧) (X : R⟦X⟧) (thetaBaileyAlpha X) (thetaBaileyBeta X) := by
  intro n
  have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  let P := qPochhammer (X : R⟦X⟧) X; let Q := qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2)
  have hunit2 := isBaileyPair_unit_expand (R := R) (k := 2) (by decide)
  have heven : ∑ r ∈ Finset.range (n + 1), thetaBaileyAlpha (X : R⟦X⟧) r * inv₁ (P (n - r) * qPochhammer (1 * X) X (n + r)) =
      ∑ k ∈ Finset.range (n / 2 + 1), unitBaileyAlphaQ ((X : R⟦X⟧) ^ 2) k * inv₁ (P (n - 2 * k) * P (n + 2 * k)) := by
    rw [← Finset.sum_filter_of_ne (p := fun r ↦ r % 2 = 0)
      (fun r _ hne ↦ by by_contra h; exact hne (by simp [thetaBaileyAlpha, h]))]
    refine Finset.sum_bij (fun r _ ↦ r / 2)
      (fun r hr ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega)
      (fun r1 hr1 r2 hr2 h ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2; omega)
      (fun k hk ↦ ⟨2 * k, by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega, by omega⟩)
      fun r hr ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hr; simp [P, thetaBaileyAlpha, hr.2, show 2 * (r / 2) = r by omega]
  change thetaBaileyBeta X n = _; rw [heven]
  let G : ℕ → ℕ → R⟦X⟧ := fun k j ↦
    unitBaileyAlphaQ ((X : R⟦X⟧) ^ 2) k * ((X : R⟦X⟧) ^ ((n - 2 * (k + j)) * (n - 2 * (k + j) - 1) / 2) *
      inv₁ (P (n - 2 * (k + j)) * Q j * Q (j + 2 * k)))
  have hstep : ∑ k ∈ Finset.range (n / 2 + 1), unitBaileyAlphaQ ((X : R⟦X⟧) ^ 2) k * inv₁ (P (n - 2 * k) * P (n + 2 * k)) =
      inv₁ (qPochhammer (X : R⟦X⟧) (X ^ 2) n) * ∑ k ∈ Finset.range (n / 2 + 1), ∑ j ∈ Finset.range (n / 2 - k + 1), G k j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h2kn : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
    have hdk := doubling_kernel hq k (n - 2 * k)
    rw [show n - 2 * k + 2 * k = n by omega, show n - 2 * k + 4 * k = n + 2 * k by omega,
      show (n - 2 * k) / 2 = n / 2 - k by omega] at hdk
    have hinv_odd := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hq n)
    rw [show inv₁ (P (n - 2 * k) * P (n + 2 * k)) = inv₁ (qPochhammer (X : R⟦X⟧) (X ^ 2) n) *
        (qPochhammer X (X ^ 2) n * inv₁ (P (n - 2 * k) * P (n + 2 * k))) by rw [← mul_assoc, hinv_odd, one_mul],
      ← hdk, mul_left_comm, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [G, P, Q]; rw [show n - 2 * k - 2 * j = n - 2 * (k + j) by omega]
  rw [hstep, ← sum_range_triangle (n / 2) G]
  have hinner : ∀ m ∈ Finset.range (n / 2 + 1),
      ∑ k ∈ Finset.range (m + 1), G k (m - k) =
        (X : R⟦X⟧) ^ ((n - 2 * m) * (n - 2 * m - 1) / 2) * inv₁ (P (n - 2 * m)) * unitBaileyBetaQ m := by
    intro m _; rw [hunit2 m, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [G, P, Q]
    rw [one_mul, show k + (m - k) = m by omega, show m - k + 2 * k = m + k by omega,
      mul_assoc (qPochhammer (X : R⟦X⟧) X (n - 2 * m)),
      ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _) (by simp [constantCoeff_qPochhammer_eq_one hq2])]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 0]
  · simp only [Nat.mul_zero, Nat.sub_zero, unitBaileyBetaQ, mul_one, thetaBaileyBeta, P]
    rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq n) (constantCoeff_qPochhammer_eq_one hq n)]; ring
  · intro m _ hm0; cases m with | zero => exact absurd rfl hm0 | succ _ => simp [unitBaileyBetaQ]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot

end DoublingBaileyPair

/-! ### Section 4: Unit 2-Parameter Bailey Lemma and Limit (`a = 1, w = q, ρ₁ * ρ₂ = 1`) -/

section UnitTwoParamBailey

variable {R : Type*} [CommRing R]

private lemma qPfaff_unit_r0 {ρ₁ ρ₂ q : R⟦X⟧} (hq : q.constantCoeff = 0) (hρ : ρ₁ * ρ₂ = 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        qPochhammer ρ₁ q m * qPochhammer ρ₂ q m * q ^ m * inv₁ (qPochhammer q q m * qPochhammer q q m) =
      qPochhammer (ρ₁ * q) q n * qPochhammer (ρ₂ * q) q n * inv₁ (qPochhammer q q n * qPochhammer q q n) := by
  let P := qPochhammer q q
  have hcc : ∀ m, (P m * P m).constantCoeff = 1 := fun _ ↦ by simp [P, constantCoeff_qPochhammer_eq_one hq]
  induction n with
  | zero => simp [invOfUnit_one_eq_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    apply (isUnit_of_constantCoeff_eq_one (hcc (n + 1))).mul_right_cancel
    change _ * (P (n + 1) * P (n + 1)) = _ * (P (n + 1) * P (n + 1))
    rw [add_mul, mul_assoc (qPochhammer (ρ₁ * q) q n * qPochhammer (ρ₂ * q) q n),
      inv1_mul_eq_of_eq ((1 - q ^ (n + 1)) ^ 2) (hcc n) (by dsimp [P]; rw [qPochhammer_self_succ]; ring),
      mul_assoc (qPochhammer ρ₁ q (n + 1) * qPochhammer ρ₂ q (n + 1) * q ^ (n + 1)), invOfUnit_mul_of_eq_one (hcc (n + 1)), mul_one,
      mul_assoc (qPochhammer (ρ₁ * q) q (n + 1) * qPochhammer (ρ₂ * q) q (n + 1)), invOfUnit_mul_of_eq_one (hcc (n + 1)), mul_one,
      qPochhammer_succ (ρ₁ * q), qPochhammer_succ (ρ₂ * q), mul_assoc ρ₁, mul_assoc ρ₂, ← pow_succ',
      qPochhammer_succ' ρ₁, qPochhammer_succ' ρ₂]
    linear_combination qPochhammer (ρ₁ * q) q n * qPochhammer (ρ₂ * q) q n * (q ^ (n + 1) - q ^ (n + 1) * q ^ (n + 1)) * hρ

private theorem bailey_lemma_two_param_unit {ρ₁ ρ₂ q : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hρ : ρ₁ * ρ₂ = 1)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair (1 : R⟦X⟧) q α β) :
    IsBaileyPair (1 : R⟦X⟧) q
      (fun r ↦ qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
        inv₁ (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) * α r)
      (fun n ↦ inv₁ (qPochhammer (ρ₂ * q) q n * qPochhammer (ρ₁ * q) q n) *
        ∑ k ∈ Finset.range (n + 1), qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k) := by
  intro n; dsimp only
  have hρ₁q : (ρ₁ * q).constantCoeff = 0 := by simp [hq]
  have hρ₂q : (ρ₂ * q).constantCoeff = 0 := by simp [hq]
  let P := qPochhammer q q; let W : ℕ → R⟦X⟧ := fun k ↦ qPochhammer (ρ₂ * q) q k * qPochhammer (ρ₁ * q) q k
  let F : ℕ → R⟦X⟧ := fun k ↦ qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k
  have hsub : ∑ k ∈ Finset.range (n + 1), F k * β k =
      ∑ r ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - r + 1), α r * (F (r + m) * inv₁ (P m * P (2 * r + m))) := by
    rw [← sum_range_triangle n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hpair k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [one_mul, show r + (k - r) = k by omega, show 2 * r + (k - r) = k + r by omega]; ring
  change inv₁ (W n) * (∑ k ∈ Finset.range (n + 1), F k * β k) =
    ∑ r ∈ Finset.range (n + 1), F r * inv₁ (W r) * α r * inv₁ (P (n - r) * qPochhammer (1 * q) q (n + r))
  rw [hsub, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [one_mul]
  cases r with
  | zero =>
    simp only [F, W, Nat.sub_zero, zero_add, add_zero, Nat.mul_zero, qPochhammer_zero, pow_zero, one_mul, mul_one, invOfUnit_one_eq_one]
    rw [← Finset.mul_sum, qPfaff_unit_r0 hq hρ n]
    have hinv := invOfUnit_mul_of_eq_one (u := W n) (by simp [W, constantCoeff_qPochhammer_eq_one hρ₂q, constantCoeff_qPochhammer_eq_one hρ₁q])
    linear_combination (α 0 * inv₁ (P n * P n)) * hinv
  | succ r' =>
    set r := r' + 1; set v := ρ₁ * q ^ r; set d := ρ₂ * q ^ r
    have hv_cc : (q * v).constantCoeff = 0 := by simp [hq]
    have hd_cc : d.constantCoeff = 0 := by simp [d, hq]
    have hqvd : (q * v * d).constantCoeff = 0 := by simp [hq]
    have hprod_eq : q * v * d = q * q ^ (2 * r) := by
      dsimp only [v, d]; rw [two_mul, pow_add]; linear_combination q * q ^ r * q ^ r * hρ
    let V := qPochhammer (q * v * d) q
    have hreindex : ∑ m ∈ Finset.range (n - r + 1), α r * (F (r + m) * inv₁ (P m * P (2 * r + m))) =
        (F r * α r * inv₁ (P (2 * r))) * ∑ m ∈ Finset.range (n - r + 1),
          qPochhammer v q m * qPochhammer d q m * P (n - r - m) * q ^ m * inv₁ (P m * P (n - r - m) * V m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hinv_eq : inv₁ (P (2 * r)) * (P (n - r - m) * inv₁ (P m * P (n - r - m) * V m)) = inv₁ (P m * P (2 * r + m)) := by
        rw [show P m * P (n - r - m) * V m = (P m * V m) * P (n - r - m) by ring, mul_comm (P (n - r - m)),
          inv1_mul_cancel_right (by simp [P, V, constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hqvd])
            (constantCoeff_qPochhammer_eq_one hq _),
          invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
            (by simp [P, V, constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hqvd])]
        congr 1; dsimp [P, V]; rw [qPochhammer_add, hprod_eq]; ring
      dsimp only [F]; rw [qPochhammer_add ρ₁ q r m, qPochhammer_add ρ₂ q r m, pow_add q r m, ← hinv_eq]; dsimp only [v, d]; ring
    rw [hreindex, qPfaffSaalschutz (u := q) (v := v) (d := d) hv_cc hd_cc hq (n - r)]
    have hinv_q : inv₁ (P (2 * r)) * inv₁ (P (n - r) * V (n - r)) = inv₁ (P (n - r) * P (n + r)) := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
        (by simp [P, V, constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hqvd])]
      congr 1; dsimp [P, V]; rw [show n + r = 2 * r + (n - r) by omega, qPochhammer_add, hprod_eq]; ring
    have hinv_den : inv₁ (W n) * (qPochhammer (d * q) q (n - r) * qPochhammer (q * v) q (n - r)) = inv₁ (W r) := by
      have hsplit : W n = W r * (qPochhammer (d * q) q (n - r) * qPochhammer (q * v) q (n - r)) := by
        have hadd : n = r + (n - r) := by omega
        dsimp [W]; conv_lhs => rw [hadd, qPochhammer_add (ρ₂ * q), qPochhammer_add (ρ₁ * q)]
        rw [show ρ₂ * q * q ^ r = d * q by dsimp [d]; ring, show ρ₁ * q * q ^ r = q * v by dsimp [v]; ring]; ring
      rw [hsplit]
      exact inv1_mul_cancel_right (by simp [W, constantCoeff_qPochhammer_eq_one hρ₂q, constantCoeff_qPochhammer_eq_one hρ₁q])
        (by simp [constantCoeff_qPochhammer_eq_one (by simp [hq] : (d * q).constantCoeff = 0), constantCoeff_qPochhammer_eq_one hv_cc])
    rw [← hinv_den, ← hinv_q]; ring

private lemma coeff_qPochhammerInf_mul_inv_eq_one {a b q : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) (hq : q.constantCoeff = 0)
    {M N d : ℕ} (hM : d < M) (hN : d < N) :
    ∀ j ≤ d, (qPochhammerInf a q * qPochhammerInf b q *
      inv₁ (qPochhammer a q M * qPochhammer b q N)).coeff j = (1 : R⟦X⟧).coeff j := fun j hj ↦ by
  have hPQ : ∀ s ≤ j, (qPochhammerInf a q * qPochhammerInf b q).coeff s =
      (qPochhammer a q M * qPochhammer b q N).coeff s := fun s hs ↦
    coeff_mul_eq_of_forall_coeff_eq
      (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
      (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
  rw [coeff_mul_eq_of_forall_coeff_eq hPQ (fun _ _ ↦ rfl),
    mul_invOfUnit_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one ha, constantCoeff_qPochhammer_eq_one hb])]

private theorem bailey_pair_limit_two_param_unit {ρ₁ ρ₂ q : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hρ : ρ₁ * ρ₂ = 1)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair (1 : R⟦X⟧) q α β) :
    qPochhammerInf q q ^ 2 *
        psSum (fun k ↦ qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k) =
      qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q *
        psSum (fun r ↦ qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
          inv₁ (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) * α r) := by
  have h2 := bailey_lemma_two_param_unit hq hρ hpair
  have hρ₁q : (ρ₁ * q).constantCoeff = 0 := by simp [hq]
  have hρ₂q : (ρ₂ * q).constantCoeff = 0 := by simp [hq]
  let Q := qPochhammerInf q q
  let P := qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q
  let B : ℕ → R⟦X⟧ := fun k ↦ qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k
  let A : ℕ → R⟦X⟧ := fun r ↦ qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
    inv₁ (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) * α r
  have hord_k : ∀ k d, d < k → (B k).coeff d = 0 := fun k d hd ↦ by
    dsimp only [B]; rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hq hd
  have hord_r : ∀ r d, d < r → (A r).coeff d = 0 := fun r d hd ↦ by
    dsimp only [A]; rw [mul_assoc (_ * _ * _), mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hq hd
  ext d; set N := 2 * d + 1
  have hN := congrArg (fun f ↦ (Q ^ 2 * P * f).coeff d) (h2 N)
  let DN := qPochhammer (ρ₂ * q) q N * qPochhammer (ρ₁ * q) q N
  have hLHS_N : (Q ^ 2 * P * (inv₁ DN * ∑ k ∈ Finset.range (N + 1), B k)).coeff d = (Q ^ 2 * psSum B).coeff d := by
    rw [show Q ^ 2 * P * (inv₁ DN * ∑ k ∈ Finset.range (N + 1), B k) =
      (P * inv₁ DN) * (Q ^ 2 * ∑ k ∈ Finset.range (N + 1), B k) by ring]
    simpa [one_mul] using coeff_mul_eq_of_forall_coeff_eq
      (coeff_qPochhammerInf_mul_inv_eq_one hρ₂q hρ₁q hq (by omega) (by omega))
      (fun j hj ↦ coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun s hs ↦ (coeff_psSum_eq_sum hord_k (by omega)).symm)
  have hRHS_N : (Q ^ 2 * P * ∑ r ∈ Finset.range (N + 1),
        A r * inv₁ (qPochhammer q q (N - r) * qPochhammer (1 * q) q (N + r))).coeff d = (P * psSum A).coeff d := by
    let E : ℕ → R⟦X⟧ := fun r ↦ qPochhammer q q (N - r) * qPochhammer q q (N + r)
    rw [Finset.mul_sum, map_sum,
      show (P * psSum A).coeff d = ∑ r ∈ Finset.range (d + 1), (P * A r).coeff d by
        rw [← map_sum, ← Finset.mul_sum]
        exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ coeff_psSum_eq_sum hord_r (by omega)]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) fun r _ hnot ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun r hr ↦ ?_)
    · rw [Finset.mem_range, not_lt] at hnot
      rw [one_mul, show Q ^ 2 * P * (A r * inv₁ (E r)) = (Q ^ 2 * P * inv₁ (E r)) * A r by ring]
      exact coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ hord_r r j (by omega)
    · have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [one_mul, show Q ^ 2 * P * (A r * inv₁ (E r)) = (Q * Q * inv₁ (E r)) * (P * A r) by ring]
      simpa [one_mul] using coeff_mul_eq_of_forall_coeff_eq
        (coeff_qPochhammerInf_mul_inv_eq_one hq hq hq (by omega) (by omega)) (fun _ _ ↦ rfl)
  change (Q ^ 2 * psSum B).coeff d = (P * psSum A).coeff d
  rw [← hLHS_N, hN, hRHS_N]

end UnitTwoParamBailey

/-! ### Section 5: Proofs of `LN_p034_qs_01`, `LN_p034_qs_03`, and `LN_p034_qs_04` -/

section RemainingP34

private lemma psSum_even_of_odd_zero {R : Type*} [CommRing R] {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) (hodd : ∀ k, f (2 * k + 1) = 0) :
    psSum f = psSum (fun k ↦ f (2 * k)) := by
  ext d
  rw [coeff_psSum_eq_sum hf (N := 2 * (d + 1)) (by omega),
    coeff_psSum_eq_sum (fun k d hd ↦ hf (2 * k) d (by omega)) (N := d + 1) (by omega), map_sum, map_sum]
  induction (d + 1) with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      hodd m, map_zero, add_zero, ih, Finset.sum_range_succ]

/-- RHS Eulerian series of `LN_p034_qs_01`:
`1 + 2 ∑_{n ≥ 0} (-q; q)_n q^{(n+1)²} / ((q; q)_{n+1} (q; q²)_{n+1})`. -/
noncomputable def thetaEulerianRHS1 (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 + (2 : R⟦X⟧) * psSum fun n ↦
    qPochhammer (-X : R⟦X⟧) X n * (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1) *
        qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

/-- RHS Eulerian series of `LN_p034_qs_03`:
`1 + 2 ∑_{n ≥ 0} (-q²; q²)_n q^{(n+1)(n+2)/2} / ((q; q)_{n+1} (q; q²)_{n+1})`. -/
noncomputable def thetaEulerianRHS3 (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 + (2 : R⟦X⟧) * psSum fun n ↦
    qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n * (X : R⟦X⟧) ^ triNat (n + 1) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1) *
        qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

/-- RHS Eulerian series of `LN_p034_qs_04`:
`1 + 4 ∑_{n ≥ 0} (-q; q)_n² q^{(n+1)(n+2)/2} / ((q; q)_{n+1} (q; q²)_{n+1})`. -/
noncomputable def thetaEulerianRHS4 (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 + (4 : R⟦X⟧) * psSum fun n ↦
    qPochhammer (-X : R⟦X⟧) X n ^ 2 * (X : R⟦X⟧) ^ triNat (n + 1) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1) *
        qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

private lemma map_thetaEulerianRHS3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (thetaEulerianRHS3 R) = thetaEulerianRHS3 S := by
  unfold thetaEulerianRHS3
  rw [map_add, map_one, map_mul, map_ofNat, map_psSum]
  congr 2; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : R⟦X⟧) X (n + 1) * qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X]
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

/-- Catalog ID: LN_p034_qs_01
Book p. 34, Eulerian expansion of `φ(-q³)/φ(-q)` (cleared-denominator form over any
commutative ring `R`). -/
theorem LN_p034_qs_01_cleared (R : Type*) [CommRing R] :
    negSubst R (ramanujanPhi R) * thetaEulerianRHS1 R =
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) := by
  have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hlim := bailey_pair_limit_one_param (a := (1 : R⟦X⟧)) (ρ := (-1 : R⟦X⟧))
    (c := (-X : R⟦X⟧)) (q := X) (by simp) hq (by ring) (thetaBaileyPair R)
  have hLHS_sum : psSum (fun k ↦ qPochhammer (-1 : R⟦X⟧) X k * (-(-X : R⟦X⟧)) ^ k *
        X ^ (k * (k - 1) / 2) * thetaBaileyBeta X k) = thetaEulerianRHS1 R :=
    psSum_eq_one_add_mul 2
      (fun k d hd ↦ by rw [neg_neg, mul_assoc]; exact coeff_mul_X_pow_mul_zero hd)
      (fun n d hd ↦ coeff_mul_X_pow_mul_zero (by nlinarith))
      (by simp [thetaBaileyBeta, invOfUnit_one_eq_one]) fun n ↦ by
        dsimp only [thetaBaileyBeta]
        have hexp : n + 1 + (n + 1) * n / 2 + (n + 1) * n / 2 = (n + 1) * (n + 1) := by
          have := two_mul_half_pred (n + 1); simp at this; nlinarith
        rw [neg_neg, qPochhammer_neg_one_succ, Nat.add_sub_cancel, ← hexp, pow_add, pow_add]; ring
  have hRHS_sum : psSum (fun r ↦ qPochhammer (-1 : R⟦X⟧) X r * (-(-X : R⟦X⟧)) ^ r *
        X ^ (r * (r - 1) / 2) * inv₁ (qPochhammer (-X) X r) * thetaBaileyAlpha X r) =
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) := by
    rw [psSum_even_of_odd_zero (fun r d hd ↦ by
      rw [neg_neg, mul_assoc, mul_assoc]; exact coeff_mul_X_pow_mul_zero hd) (fun k ↦ by simp [thetaBaileyAlpha])]
    have hterm : ∀ k, qPochhammer (-1 : R⟦X⟧) X (2 * k) * (-(-X : R⟦X⟧)) ^ (2 * k) *
        X ^ (2 * k * (2 * k - 1) / 2) * inv₁ (qPochhammer (-X) X (2 * k)) * thetaBaileyAlpha X (2 * k) =
        if k = 0 then 1 else PowerSeries.C ((2 : R) * (-1 : R) ^ k) * X ^ (3 * (k * k)) := fun k ↦ by
      cases k with
      | zero => simp [thetaBaileyAlpha, unitBaileyAlphaQ, invOfUnit_one_eq_one]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, thetaBaileyAlpha, Nat.mul_mod_right,
          Nat.mul_div_cancel_left (m + 1) (by decide : 0 < 2), unitBaileyAlphaQ, neg_neg]
        have hrat : qPochhammer (-1 : R⟦X⟧) X (2 * (m + 1)) * (1 + (X ^ 2) ^ (m + 1)) *
            inv₁ (qPochhammer (-X) X (2 * (m + 1))) = 2 := by
          have hcc : (1 + (X : R⟦X⟧) ^ (2 * (m + 1))).constantCoeff = 1 := by simp [map_pow, zero_pow (by omega : 2 * (m + 1) ≠ 0)]
          rw [← pow_mul, mul_right_comm, qPochhammer_neg_one_div_neg_even hq m, mul_assoc, invOfUnit_mul_of_eq_one hcc, mul_one]
        have hexp : 2 * (m + 1) + 2 * (m + 1) * (2 * (m + 1) - 1) / 2 + 2 * ((m + 1) * m / 2) = 3 * ((m + 1) * (m + 1)) := by
          have h1 := two_mul_half_pred (2 * (m + 1)); have h2 := two_mul_half_pred (m + 1)
          have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          simp only [Nat.add_sub_cancel] at h2; rw [hsub] at h1 ⊢; nlinarith
        have hC : (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ (m + 1) = PowerSeries.C ((2 : R) * (-1 : R) ^ (m + 1)) := by
          rw [map_mul, map_pow, map_neg, map_one]; rfl
        rw [← hexp, pow_add (X : R⟦X⟧), pow_add (X : R⟦X⟧), ← hC, ← hrat, ← pow_mul]; ring
    rw [psSum_congr hterm]; ext d; rw [coeff_psSum, map_sum]
    have hcoeff : ∀ k, (if k = 0 then (1 : R⟦X⟧) else PowerSeries.C ((2 : R) * (-1 : R) ^ k) * X ^ (3 * (k * k))).coeff d =
        if d = 3 * (k * k) then (if k = 0 then 1 else 2 * (-1 : R) ^ k) else 0 := fun k ↦ by
      by_cases hk : k = 0
      · subst hk; simp [PowerSeries.coeff_one]
      · rw [ite_eq_right hk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
    simp_rw [hcoeff]
    by_cases h : ∃ m : ℕ, d = 3 * (m * m)
    · obtain ⟨m, rfl⟩ := h
      rw [Finset.sum_eq_single m (fun k _ hkm ↦ ite_eq_right (by rcases lt_or_gt_of_ne hkm with h | h <;> nlinarith))
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by nlinarith)) hnot), ite_eq_left rfl,
        PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_ramanujanPhi]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hpar : (-1 : R) ^ (m * m) = (-1 : R) ^ m := by
          rw [show m * m = m + 2 * (m * (m - 1) / 2) by have := two_mul_half_pred m; cases m <;> simp at this ⊢; nlinarith,
            pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        simp [hm0, show IsSquare (m * m) from ⟨m, rfl⟩, hpar, mul_comm]
    · rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun heq ↦ h ⟨k, heq⟩]
      by_cases h3 : 3 ∣ d
      · obtain ⟨t, rfl⟩ := h3
        simp [PowerSeries.coeff_expand_mul, show t ≠ 0 from fun ht ↦ h ⟨0, by simp [ht]⟩,
          show ¬ IsSquare t from fun ⟨m, hm⟩ ↦ h ⟨m, by rw [hm]⟩]
      · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
  rw [one_mul, hLHS_sum, hRHS_sum] at hlim
  have hmul := congrArg (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ·) hlim
  conv_lhs => rw [negSubst_ramanujanPhi_eq_prod, eulerProd]
  linear_combination hmul + (negSubst R (ramanujanPhi R)).expand 3 (by decide) * euler_odd_distinct R

/-- Catalog ID: LN_p034_qs_01
Book p. 34, Eulerian expansion of `φ(-q³)/φ(-q)` over any field `K`. -/
theorem LN_p034_qs_01 {K : Type*} [Field K] :
    (negSubst K (ramanujanPhi K)).expand 3 (by decide) * (negSubst K (ramanujanPhi K))⁻¹ = thetaEulerianRHS1 K :=
  div_negSubst_phi (LN_p034_qs_01_cleared K)

private lemma two_param_doubling_elim {R : Type*} [CommRing R] {ρ₁ ρ₂ : R⟦X⟧} (hρ : ρ₁ * ρ₂ = 1)
    (hmatch : ∀ k : ℕ, qPochhammer ρ₁ X (2 * k) * qPochhammer ρ₂ X (2 * k) *
        inv₁ (qPochhammer (ρ₂ * X) X (2 * k) * qPochhammer (ρ₁ * X) X (2 * k)) =
      qPochhammer ρ₁ (X ^ 2) k * qPochhammer ρ₂ (X ^ 2) k *
        inv₁ (qPochhammer (ρ₂ * X ^ 2) (X ^ 2) k * qPochhammer (ρ₁ * X ^ 2) (X ^ 2) k)) :
    eulerProd R ^ 2 * qPochhammerInf (ρ₂ * X ^ 2) (X ^ 2) * qPochhammerInf (ρ₁ * X ^ 2) (X ^ 2) *
        psSum (fun n ↦ qPochhammer ρ₁ X n * qPochhammer ρ₂ X n * X ^ n * thetaBaileyBeta X n) =
      qPochhammerInf (ρ₂ * X) X * qPochhammerInf (ρ₁ * X) X * eulerProdPow R 2 ^ 2 := by
  have hlim1 := bailey_pair_limit_two_param_unit PowerSeries.constantCoeff_X hρ (thetaBaileyPair R)
  have hlim2 := bailey_pair_limit_two_param_unit (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0) hρ
    (isBaileyPair_unit_expand (R := R) (k := 2) (by decide))
  have hS_eq : psSum (fun r ↦ qPochhammer ρ₁ X r * qPochhammer ρ₂ X r * X ^ r *
        inv₁ (qPochhammer (ρ₂ * X) X r * qPochhammer (ρ₁ * X) X r) * thetaBaileyAlpha X r) =
      psSum (fun k ↦ qPochhammer ρ₁ (X ^ 2) k * qPochhammer ρ₂ (X ^ 2) k * (X ^ 2) ^ k *
        inv₁ (qPochhammer (ρ₂ * X ^ 2) (X ^ 2) k * qPochhammer (ρ₁ * X ^ 2) (X ^ 2) k) * unitBaileyAlphaQ (X ^ 2) k) := by
    rw [psSum_even_of_odd_zero (fun r d hd ↦ by
        rw [mul_assoc (qPochhammer ρ₁ X r * qPochhammer ρ₂ X r * X ^ r)]; exact coeff_mul_X_pow_mul_zero hd)
        (fun k ↦ by simp [thetaBaileyAlpha])]
    refine psSum_congr fun k ↦ ?_
    simp only [thetaBaileyAlpha, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
    rw [pow_mul, mul_right_comm (_ * _) ((X ^ 2) ^ k), hmatch k]; ring
  have hunit_sum : psSum (fun k ↦ qPochhammer ρ₁ (X ^ 2) k * qPochhammer ρ₂ (X ^ 2) k * (X ^ 2) ^ k * unitBaileyBetaQ k) = 1 := by
    ext d; rw [coeff_psSum, map_sum, Finset.sum_eq_single 0]
    · simp [unitBaileyBetaQ]
    · intro k _ hk; cases k with | zero => exact absurd rfl hk | succ _ => simp [unitBaileyBetaQ]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) hnot
  rw [hunit_sum, mul_one] at hlim2; rw [hS_eq] at hlim1; rw [eulerProd, eulerProdPow]
  linear_combination (qPochhammerInf (ρ₂ * X ^ 2) (X ^ 2) * qPochhammerInf (ρ₁ * X ^ 2) (X ^ 2)) * hlim1 -
    (qPochhammerInf (ρ₂ * X) X * qPochhammerInf (ρ₁ * X) X) * hlim2

/-- Catalog ID: LN_p034_qs_04
Book p. 34, Eulerian expansion of `φ(q)/φ(-q)` (cleared-denominator form over any commutative ring `R`). -/
theorem LN_p034_qs_04_cleared (R : Type*) [CommRing R] :
    negSubst R (ramanujanPhi R) * thetaEulerianRHS4 R = ramanujanPhi R := by
  have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hmatch : ∀ k : ℕ, qPochhammer (-1 : R⟦X⟧) X (2 * k) * qPochhammer (-1) X (2 * k) *
        inv₁ (qPochhammer (-1 * X) X (2 * k) * qPochhammer (-1 * X) X (2 * k)) =
      qPochhammer (-1 : R⟦X⟧) (X ^ 2) k * qPochhammer (-1) (X ^ 2) k *
        inv₁ (qPochhammer (-1 * X ^ 2) (X ^ 2) k * qPochhammer (-1 * X ^ 2) (X ^ 2) k) := fun k ↦ by
    cases k with
    | zero => simp [invOfUnit_one_eq_one]
    | succ m =>
      have hcc1 : (qPochhammer (-X : R⟦X⟧) X (2 * (m + 1))).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one (by simp) _
      have hcc2 : (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one (by simp) _
      have hr2 := qPochhammer_neg_one_div_neg hq2 m
      rw [show ((X : R⟦X⟧) ^ 2) ^ (m + 1) = X ^ (2 * (m + 1)) by rw [← pow_mul]] at hr2
      rw [neg_one_mul, neg_one_mul, ← invOfUnit_mul_invOfUnit hcc1 hcc1, ← invOfUnit_mul_invOfUnit hcc2 hcc2]
      simp_rw [show ∀ a b : R⟦X⟧, a * a * (b * b) = (a * b) ^ 2 from fun _ _ ↦ by ring]
      rw [qPochhammer_neg_one_div_neg_even hq m, hr2]
  have helim := two_param_doubling_elim (R := R) (ρ₁ := (-1 : R⟦X⟧)) (ρ₂ := (-1 : R⟦X⟧)) (by ring) hmatch
  have hsum4 : psSum (fun n ↦ qPochhammer (-1 : R⟦X⟧) X n * qPochhammer (-1) X n * X ^ n * thetaBaileyBeta X n) =
      thetaEulerianRHS4 R :=
    psSum_eq_one_add_mul 4 (fun n d hd ↦ coeff_mul_X_pow_mul_zero hd)
      (fun n d hd ↦ coeff_mul_X_pow_mul_zero (by have := two_mul_triNat (n + 1); nlinarith))
      (by simp [thetaBaileyBeta, invOfUnit_one_eq_one]) fun n ↦ by
        dsimp only [thetaBaileyBeta]; rw [qPochhammer_neg_one_succ, Nat.add_sub_cancel, ← add_half_pred_eq_triNat n, pow_add]; ring
  rw [hsum4, neg_one_mul, neg_one_mul] at helim
  apply ((isUnit_eulerProd R).mul ((isUnit_qPochhammerInf (a := -((X : R⟦X⟧) ^ 2)) (q := X ^ 2) (by simp)).pow 2)).mul_left_cancel
  have hsplit_neg : qPochhammerInf (-X : R⟦X⟧) X = ramanujanChi R * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) := by
    simpa [sq, neg_mul, ramanujanChi] using qPochhammerInf_split_even_odd (a := (-X : R⟦X⟧)) (q := X) hq
  rw [negSubst_ramanujanPhi_eq_prod, ramanujanPhi_eq_prod]
  linear_combination qPochhammerInf (X : R⟦X⟧) (X ^ 2) * helim +
    (qPochhammerInf (-X : R⟦X⟧) X * eulerProdPow R 2 ^ 2) * euler_odd_distinct R -
    (qPochhammerInf (-X : R⟦X⟧) X * eulerProdPow R 2) * eulerProd_mul_neg R +
    (eulerProd R * eulerProdPow R 2 * (qPochhammerInf (-X : R⟦X⟧) X + ramanujanChi R *
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2))) * hsplit_neg

/-- Catalog ID: LN_p034_qs_04
Book p. 34, Eulerian expansion of `φ(q)/φ(-q)` over any field `K`. -/
theorem LN_p034_qs_04 {K : Type*} [Field K] :
    ramanujanPhi K * (negSubst K (ramanujanPhi K))⁻¹ = thetaEulerianRHS4 K :=
  div_negSubst_phi (LN_p034_qs_04_cleared K)

private lemma qPochhammer_I_mul {G : Type*} [CommRing G] {i : G} (hi : i ^ 2 = -1) (a q : G⟦X⟧) (n : ℕ) :
    qPochhammer (PowerSeries.C i * a) q n * qPochhammer (PowerSeries.C (-i) * a) q n =
      qPochhammer (-(a ^ 2)) (q ^ 2) n := by
  have h1 := qPochhammer_neg_mul (PowerSeries.C i * a) q n
  rwa [show -(PowerSeries.C i * a) = PowerSeries.C (-i) * a by rw [map_neg]; ring,
    show (PowerSeries.C i * a) ^ 2 = -(a ^ 2) by rw [mul_pow, ← map_pow, hi, map_neg, map_one]; ring] at h1

private lemma qPochhammerInf_I_mul {G : Type*} [CommRing G] {i : G} (hi : i ^ 2 = -1)
    {a q : G⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf (PowerSeries.C i * a) q * qPochhammerInf (PowerSeries.C (-i) * a) q =
      qPochhammerInf (-(a ^ 2)) (q ^ 2) := by
  have h1 := qPochhammerInf_neg_mul (a := PowerSeries.C i * a) hq
  rwa [show -(PowerSeries.C i * a) = PowerSeries.C (-i) * a by rw [map_neg]; ring,
    show (PowerSeries.C i * a) ^ 2 = -(a ^ 2) by rw [mul_pow, ← map_pow, hi, map_neg, map_one]; ring] at h1

private lemma LN_p034_qs_03_of_sq_eq_neg_one {G : Type*} [CommRing G] (i : G) (hi : i ^ 2 = -1) :
    negSubst G (ramanujanPhi G) * thetaEulerianRHS3 G =
      (negSubst G (ramanujanPhi G)).expand 4 (by decide) := by
  set I_ps : G⟦X⟧ := PowerSeries.C i; set nI_ps : G⟦X⟧ := PowerSeries.C (-i)
  have hρ : I_ps * nI_ps = 1 := by
    dsimp only [I_ps, nI_ps]; rw [← map_mul, show i * -i = 1 by linear_combination -hi, map_one]
  have hq : (X : G⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hq2 : ((X : G⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hq4 : ((X : G⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have hX4 : ((X : G⟦X⟧) ^ 2) ^ 2 = X ^ 4 := by ring
  have hI1 : ∀ n, qPochhammer I_ps X n * qPochhammer nI_ps X n = qPochhammer (-1) (X ^ 2) n := fun n ↦ by
    have h := qPochhammer_I_mul hi 1 (X : G⟦X⟧) n; rwa [mul_one, mul_one, one_pow] at h
  have hmatch : ∀ k : ℕ,
      qPochhammer I_ps X (2 * k) * qPochhammer nI_ps X (2 * k) *
        inv₁ (qPochhammer (nI_ps * X) X (2 * k) * qPochhammer (I_ps * X) X (2 * k)) =
      qPochhammer I_ps (X ^ 2) k * qPochhammer nI_ps (X ^ 2) k *
        inv₁ (qPochhammer (nI_ps * X ^ 2) (X ^ 2) k * qPochhammer (I_ps * X ^ 2) (X ^ 2) k) := fun k ↦ by
    rw [hI1, mul_comm (qPochhammer (nI_ps * X) X _), qPochhammer_I_mul hi (X : G⟦X⟧) X _,
      show qPochhammer I_ps (X ^ 2) k * qPochhammer nI_ps (X ^ 2) k = qPochhammer (-1) (X ^ 4) k by
        have h := qPochhammer_I_mul hi 1 ((X : G⟦X⟧) ^ 2) k; rwa [mul_one, mul_one, one_pow, hX4] at h,
      mul_comm (qPochhammer (nI_ps * X ^ 2) _ _), qPochhammer_I_mul hi ((X : G⟦X⟧) ^ 2) (X ^ 2) _, hX4]
    cases k with
    | zero => simp [invOfUnit_one_eq_one]
    | succ m =>
      have hr1 := qPochhammer_neg_one_div_neg_even hq2 m; have hr2 := qPochhammer_neg_one_div_neg hq4 m
      rw [show ((X : G⟦X⟧) ^ 2) ^ (2 * (m + 1)) = X ^ (4 * (m + 1)) by rw [← pow_mul]; congr 1; omega] at hr1
      rw [show ((X : G⟦X⟧) ^ 4) ^ (m + 1) = X ^ (4 * (m + 1)) by rw [← pow_mul]] at hr2
      rw [hr1, hr2]
  have helim := two_param_doubling_elim (R := G) hρ hmatch
  have hsum3 : psSum (fun n ↦ qPochhammer I_ps X n * qPochhammer nI_ps X n * X ^ n * thetaBaileyBeta X n) =
      thetaEulerianRHS3 G :=
    psSum_eq_one_add_mul 2 (fun n d hd ↦ coeff_mul_X_pow_mul_zero hd)
      (fun n d hd ↦ coeff_mul_X_pow_mul_zero (by have := two_mul_triNat (n + 1); nlinarith))
      (by simp [thetaBaileyBeta, invOfUnit_one_eq_one]) fun n ↦ by
        dsimp only [thetaBaileyBeta]; rw [hI1, qPochhammer_neg_one_succ, Nat.add_sub_cancel, ← add_half_pred_eq_triNat n, pow_add]; ring
  rw [hsum3, mul_assoc (eulerProd G ^ 2), mul_comm (qPochhammerInf (nI_ps * X ^ 2) _),
    qPochhammerInf_I_mul hi (a := (X : G⟦X⟧) ^ 2) hq2, hX4,
    mul_comm (qPochhammerInf (nI_ps * X) _), qPochhammerInf_I_mul hi hq] at helim
  have he4 : eulerProdPow G 2 * qPochhammerInf (-((X : G⟦X⟧) ^ 2)) (X ^ 2) = eulerProdPow G 4 := by
    have h := qPochhammerInf_neg_mul (a := (X : G⟦X⟧) ^ 2) (q := X ^ 2) hq2; rwa [hX4] at h
  have hodd4 : qPochhammerInf ((X : G⟦X⟧) ^ 4) (X ^ 8) * qPochhammerInf (-((X : G⟦X⟧) ^ 4)) (X ^ 4) = 1 := by
    have h := congrArg (PowerSeries.expand 4 (by decide)) (euler_odd_distinct G)
    rwa [map_mul, map_one, expand_qPochhammerInf (by decide) hq2, expand_qPochhammerInf (by decide) hq,
      map_pow, map_neg, PowerSeries.expand_X, ← pow_mul] at h
  apply ((isUnit_eulerProd G).mul (isUnit_qPochhammerInf (a := -((X : G⟦X⟧) ^ 4)) (q := X ^ 4) (by simp))).mul_left_cancel
  rw [expand_negSubst_ramanujanPhi G (by decide), negSubst_ramanujanPhi_eq_prod]
  linear_combination qPochhammerInf (X : G⟦X⟧) (X ^ 2) * helim -
    (eulerProdPow G 2 * qPochhammerInf (-((X : G⟦X⟧) ^ 2)) (X ^ 2)) * eulerProd_split_even_odd G +
    eulerProd G * he4 - eulerProd G * eulerProdPow G 4 * hodd4

private lemma LN_p034_qs_03_cleared_int :
    negSubst ℤ (ramanujanPhi ℤ) * thetaEulerianRHS3 ℤ =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide) := by
  have hC := LN_p034_qs_03_of_sq_eq_neg_one Complex.I Complex.I_sq
  ext d; apply Int.cast_injective (α := ℂ)
  change (Int.castRingHom ℂ) _ = (Int.castRingHom ℂ) _
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, map_mul, map_negSubst, map_ramanujanPhi,
    map_thetaEulerianRHS3, map_expand, map_negSubst, map_ramanujanPhi]
  exact congrArg (PowerSeries.coeff d) hC

/-- Catalog ID: LN_p034_qs_03
Book p. 34, Eulerian expansion of `φ(-q⁴)/φ(-q)` (cleared-denominator form over any
commutative ring `R`). -/
theorem LN_p034_qs_03_cleared (R : Type*) [CommRing R] :
    negSubst R (ramanujanPhi R) * thetaEulerianRHS3 R =
      (negSubst R (ramanujanPhi R)).expand 4 (by decide) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) LN_p034_qs_03_cleared_int
  simpa [map_mul, map_expand, map_negSubst, map_ramanujanPhi, map_thetaEulerianRHS3] using h

/-- Catalog ID: LN_p034_qs_03
Book p. 34, Eulerian expansion of `φ(-q⁴)/φ(-q)` over any field `K`. -/
theorem LN_p034_qs_03 {K : Type*} [Field K] :
    (negSubst K (ramanujanPhi K)).expand 4 (by decide) *
      (negSubst K (ramanujanPhi K))⁻¹ = thetaEulerianRHS3 K :=
  div_negSubst_phi (LN_p034_qs_03_cleared K)

end RemainingP34

end LostNotebook.Wave3.ThetaEulerian
