/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Wave3.PartialThetaExtra.Part1

/-!
# Remaining Tier-1 Partial & False Theta Identities (Wave 3A, Slice 7 — Part 2)

This module formalizes the remaining four Tier-1 identities from
`catalog/pages/lost_notebook_partial_theta.json` over any commutative ring `R`:

* **`LN_p006_pt_02`** (Book p. 6, bottom entry; p. 12, third entry):
  `φ(-q) * ∑_{n≥0} (-q²; q²)_n / (q; q)_{2n+1} * q^n = ∑_{n≥0} (-1)^n (q^{6n²+4n} - q^{6n²+8n+2})`,
  proved via `heine_transform₁`, `bailey_lemma_weak` on `scaledUnitBaileyPair_qq`, and
  `bailey_pair_limit_two_param_gen`.
* **`LN_p006_pt_01`** (Book p. 6, penultimate entry; p. 12, second entry):
  `φ(-q) * ∑_{n≥0} (-q; q²)_n / (q; q)_{2n} * q^n = f(-q⁵, -q⁷) - q ∑_{n≥0} (-1)^n q^{6n²+5n} + q² ∑_{n≥0} (-1)^n q^{6n²+7n}`,
  proved via `heine_transform₁`, `bailey_lemma_weak` on `unitBaileyPair_sq`,
  `bailey_pair_limit_two_param_gen`, and `f(-q, q²) = (q; q²)_∞ (-q²; q²)_∞ φ(q³)`.
* **`LN_p012_pt_03`** (Book p. 12, sixth entry; Rogers false theta series II):
  `∑_{n≥0} (-1)^n q^{n(n+3)/2} (-q; q²)_n (q; q)_n / (q; q)_{2n+1} = ∑_{n≥0} (-1)^n (q^{n(4n+3)} + q^{(n+1)(4n+1)})`,
  proved from a new Bailey pair relative to `(q², q)` established via `bailey_inversion_of_constantCoeff_zero`
  and a 1-term Gosper telescoping certificate.
* **`LN_p012_pt_02`** (Book p. 12, fifth entry; Rogers false theta series I):
  `∑_{n≥0} (-1)^n q^{n(n+1)/2} (-q; q²)_n (q; q)_n / (q; q)_{2n+1} = ∑_{n≥0} (-1)^n (q^{n(4n+1)} + q^{(n+1)(4n+3)})`,
  deduced directly from the `(q², q)` Bailey pair via `isBaileyPair_a_of_a_mul_q` and
  `bailey_pair_limit_one_param`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.Wave3.PartialThetaExtra

open LostNotebook LostNotebook.Core.BilateralTheta LostNotebook.Wave3.FalseTheta

section Part2LocalHelpers

variable {R : Type*} [CommRing R]

private lemma two_mul_triPred' (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (two_dvd_mul_pred n)

private lemma psSum_pair_even_odd' {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum f = psSum (fun m ↦ f (2 * m) + f (2 * m + 1)) := by
  ext d
  rw [coeff_psSum_eq_sum hf (N := 2 * (d + 1)) (by omega), coeff_psSum, map_sum, map_sum]
  induction (d + 1) with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      map_add, add_assoc]

private lemma expand_psSum' {k : ℕ} (hk : k ≠ 0) {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    (psSum f).expand k hk = psSum (fun n ↦ (f n).expand k hk) := by
  ext d
  rw [coeff_psSum, map_sum]
  by_cases hdiv : k ∣ d
  · obtain ⟨m, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul, coeff_psSum, map_sum]
    simp only [PowerSeries.coeff_expand_mul]
    have hle : m + 1 ≤ k * m + 1 := by
      have := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hk); omega
    exact Finset.sum_subset (Finset.range_mono hle) fun n _ hn ↦
      hf n m (by simp only [Finset.mem_range, not_lt] at hn; omega)
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]
    exact (Finset.sum_eq_zero fun n _ ↦ PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv).symm

private lemma ramanujanPsi_expand_eq (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    psSum (fun r ↦ (X : R⟦X⟧) ^ (k * triNat r)) = (ramanujanPsi R).expand k hk := by
  have hpsi : ramanujanPsi R = psSum (fun r ↦ (X : R⟦X⟧) ^ triNat r) := by
    ext d
    rw [coeff_ramanujanPsi, coeff_psSum, map_sum]
    by_cases h : ∃ m, triNat m = d
    · obtain ⟨m, rfl⟩ := h
      rw [ite_eq_left ⟨m, rfl⟩, Finset.sum_eq_single m]
      · simp [PowerSeries.coeff_X_pow]
      · intro r _ hne
        rw [PowerSeries.coeff_X_pow, ite_eq_right fun heq ↦ hne (triNat_injective heq.symm)]
      · intro hnot; have := two_mul_triNat m; exact absurd (Finset.mem_range.mpr (by nlinarith)) hnot
    · rw [ite_eq_right h]
      exact (Finset.sum_eq_zero fun r _ ↦ by
        rw [PowerSeries.coeff_X_pow, ite_eq_right fun heq ↦ h ⟨r, heq.symm⟩]).symm
  rw [hpsi, expand_psSum' hk]
  · exact psSum_congr fun r ↦ by simp [PowerSeries.expand_X, ← pow_mul]
  · intro n d hd; have := two_mul_triNat n; rw [PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith)]

private lemma ramanujanPhi_expand_eq (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    psSum (fun r ↦ if r = 0 then (1 : R⟦X⟧) else 2 * (X : R⟦X⟧) ^ (k * (r * r))) =
      (ramanujanPhi R).expand k hk := by
  have hphi : ramanujanPhi R = psSum (fun r ↦ if r = 0 then (1 : R⟦X⟧) else 2 * (X : R⟦X⟧) ^ (r * r)) := by
    ext d
    rw [coeff_ramanujanPhi, coeff_psSum, map_sum]
    cases d with
    | zero => simp
    | succ d' =>
      set n := d' + 1
      rw [ite_eq_right (Nat.succ_ne_zero d')]
      by_cases hsq : IsSquare n
      · obtain ⟨m, hm⟩ := hsq
        have hm0 : m ≠ 0 := fun h ↦ by subst h; omega
        rw [ite_eq_left ⟨m, hm⟩, Finset.sum_eq_single m]
        · rw [ite_eq_right hm0, show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left hm, mul_one]
        · intro r _ hne
          rcases eq_or_ne r 0 with rfl | hr0
          · simp [PowerSeries.coeff_one, show n ≠ 0 by omega]
          · rw [ite_eq_right hr0, show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl,
              PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
              ite_eq_right fun heq ↦ hne (by nlinarith), mul_zero]
        · exact fun h ↦ absurd (Finset.mem_range.mpr (by nlinarith)) h
      · rw [ite_eq_right hsq]
        refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
        rcases eq_or_ne r 0 with rfl | hr0
        · simp [PowerSeries.coeff_one, show n ≠ 0 by omega]
        · rw [ite_eq_right hr0, show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            ite_eq_right fun h ↦ hsq ⟨r, h⟩, mul_zero]
  rw [hphi, expand_psSum' hk]
  · refine psSum_congr fun r ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · simp [hr0, map_ofNat, PowerSeries.expand_X, ← pow_mul]
  · intro r d hd
    rcases eq_or_ne r 0 with rfl | hr0
    · omega
    · rw [ite_eq_right hr0, show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith), mul_zero]

end Part2LocalHelpers

/-! ### Section 1: Book p. 6 / p. 12 Theta-Quotient Identities (`LN_p006_pt_02` and `LN_p006_pt_01`) -/

section BookP06Entries0102

variable (R : Type*) [CommRing R]

/-- The Book p. 6 bottom (and p. 12 third) Eulerian series:
`∑_{n≥0} (-q²; q²)_n / (q; q)_{2n+1} * q^n`. -/
noncomputable def p006Pt02Series : R⟦X⟧ :=
  psSum fun n ↦ qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n * (X : R⟦X⟧) ^ n *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1

/-- Catalog ID: LN_p006_pt_02
Lost Notebook p. 6, bottom entry (and p. 12, third entry), division-free form over any
commutative ring `R`:
$$\varphi(-q) \cdot \sum_{n=0}^{\infty} \frac{(-q^2; q^2)_n}{(q; q)_{2n+1}} q^n
  = \sum_{n=0}^{\infty} (-1)^n \left(q^{6n^2+4n} - q^{6n^2+8n+2}\right)
  = f(-q^2, -q^{10}).$$ -/
theorem LN_p006_pt_02 :
    negSubst R (ramanujanPhi R) * p006Pt02Series R =
      psSum fun n ↦ (-1 : R⟦X⟧) ^ n *
        ((X : R⟦X⟧) ^ (6 * n * n + 4 * n) - (X : R⟦X⟧) ^ (6 * n * n + 8 * n + 2)) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX3 : ((X : R⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  have hnX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hnX2 : (-((X : R⟦X⟧) ^ 2)).constantCoeff = 0 := by simp
  have hnX3 : (-((X : R⟦X⟧) ^ 3)).constantCoeff = 0 := by simp
  have h21 : (1 - (X : R⟦X⟧)) * p006Pt02Series R =
      qHypergeom₂₁ (0 : R⟦X⟧) (-((X : R⟦X⟧) ^ 2)) ((X : R⟦X⟧) ^ 3) (X ^ 2) X := by
    have hord : ∀ n d, d < n →
        (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n * (X : R⟦X⟧) ^ n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1).coeff d = 0 := fun n d hd ↦ by
      rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hX hd
    rw [p006Pt02Series, qHypergeom₂₁, ← psSum_mul_left (1 - X) hord]
    refine psSum_congr fun n ↦ ?_
    unfold qHypergeom₂₁Term
    rw [qPochhammer_zero_left, one_mul]
    have hpoch : (1 - (X : R⟦X⟧)) * (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n *
          qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n) = qPochhammer (X : R⟦X⟧) X (2 * n + 1) := by
      have h1 : (1 - (X : R⟦X⟧)) * qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n =
          qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) := by
        rw [qPochhammer_succ', show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring]
      rw [mul_left_comm, h1, mul_comm (qPochhammer ((X : R⟦X⟧) ^ 2) _ n),
        qPochhammer_succ, qPochhammer_succ (X : R⟦X⟧) X (2 * n), ← pow_mul, mul_right_comm,
        qPochhammer_mul_two, sq]
    have hcc1 := constantCoeff_qPochhammer_eq_one hX (q := (X : R⟦X⟧)) (2 * n + 1)
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n *
        qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hX2, constantCoeff_qPochhammer_eq_one hX3]
    have hinv : (1 - X) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1 =
        PowerSeries.invOfUnit
          (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n) 1 := by
      apply (isUnit_of_constantCoeff_eq_one hcc1).mul_right_cancel
      rw [mul_assoc, invOfUnit_mul_of_eq_one hcc1, mul_one, ← hpoch, mul_left_comm,
        invOfUnit_mul_of_eq_one hcc2, mul_one]
    calc _ = qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n *
          ((1 - X) * PowerSeries.invOfUnit (qPochhammer X X (2 * n + 1)) 1) * X ^ n := by ring
      _ = _ := by rw [hinv]
  have hheine := heine_transform₁ (a := (0 : R⟦X⟧)) (d := (-X : R⟦X⟧)) (b := -((X : R⟦X⟧) ^ 2))
    (q := (X : R⟦X⟧) ^ 2) (z := X) hnX2 hX2 hX
  rw [show -((X : R⟦X⟧) ^ 2) * (-X : R⟦X⟧) = X ^ 3 by ring, zero_mul, qPochhammerInf_zero_left,
    mul_one] at hheine
  have hstep1 : negSubst R (ramanujanPhi R) * p006Pt02Series R =
      eulerProdPow R 2 * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
        qHypergeom₂₁ (X : R⟦X⟧) (-X) 0 (X ^ 2) (-((X : R⟦X⟧) ^ 2)) := by
    have hshift : (1 - (X : R⟦X⟧)) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 2) =
        qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
      symm; rw [qPochhammerInf_shift hX2, show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring]
    rw [negSubst_ramanujanPhi_eq_sq_mul_e2 R, qHypergeom₂₁_comm (X : R⟦X⟧) (-X)]
    calc _ = eulerProdPow R 2 * (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 2) *
          qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ((1 - X) * p006Pt02Series R)) := by
            rw [← hshift]; ring
      _ = _ := by rw [h21, hheine]; ring
  have hlim := bailey_pair_limit_two_param_gen (a := (X : R⟦X⟧) ^ 2) (ρ₁ := (X : R⟦X⟧))
    (ρ₂ := (-X : R⟦X⟧)) (w := -((X : R⟦X⟧) ^ 2)) (q := (X : R⟦X⟧) ^ 2)
    hnX hnX2 hX2 (by ring) (bailey_lemma_weak hX2 (scaledUnitBaileyPair_qq (R := R) hX2))
  have hLHS_lim :
      qPochhammerInf ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2) (X ^ 2) *
          qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
          psSum (fun k ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
            (-((X : R⟦X⟧) ^ 2)) ^ k *
            ∑ j ∈ Finset.range (k + 1),
              ((X : R⟦X⟧) ^ 2) ^ j * ((X : R⟦X⟧) ^ 2) ^ (j * j) *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (k - j)) 1 *
                (if j = 0 then 1 - (X : R⟦X⟧) ^ 2 else 0)) =
      eulerProdPow R 2 * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
        qHypergeom₂₁ (X : R⟦X⟧) (-X) 0 (X ^ 2) (-((X : R⟦X⟧) ^ 2)) := by
    have hsum : psSum (fun k ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
          (-((X : R⟦X⟧) ^ 2)) ^ k *
          ∑ j ∈ Finset.range (k + 1),
            ((X : R⟦X⟧) ^ 2) ^ j * ((X : R⟦X⟧) ^ 2) ^ (j * j) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (k - j)) 1 *
              (if j = 0 then 1 - (X : R⟦X⟧) ^ 2 else 0)) =
        (1 - (X : R⟦X⟧) ^ 2) * qHypergeom₂₁ (X : R⟦X⟧) (-X) 0 (X ^ 2) (-((X : R⟦X⟧) ^ 2)) := by
      rw [qHypergeom₂₁, ← psSum_mul_left (1 - (X : R⟦X⟧) ^ 2)
        (coeff_qHypergeom₂₁Term_eq_zero_of_lt _ _ _ _ hnX2)]
      refine psSum_congr fun k ↦ ?_
      rw [Finset.sum_eq_single 0]
      · unfold qHypergeom₂₁Term; simp [qPochhammer_zero_left]; ring
      · intro j _ hj0; rw [ite_eq_right hj0, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
    have hshift : (1 - (X : R⟦X⟧) ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2) (X ^ 2) =
        eulerProdPow R 2 := (qPochhammerInf_shift hX2).symm
    rw [hsum]
    linear_combination qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
      qHypergeom₂₁ (X : R⟦X⟧) (-X) 0 (X ^ 2) (-((X : R⟦X⟧) ^ 2)) * hshift
  have hRHS_lim :
      qPochhammerInf ((X : R⟦X⟧) * -((X : R⟦X⟧) ^ 2)) (X ^ 2) *
          qPochhammerInf ((-X : R⟦X⟧) * -((X : R⟦X⟧) ^ 2)) (X ^ 2) *
          psSum (fun r ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) r * qPochhammer (-X : R⟦X⟧) (X ^ 2) r *
            (-((X : R⟦X⟧) ^ 2)) ^ r *
            PowerSeries.invOfUnit
              (qPochhammer ((-X : R⟦X⟧) * -((X : R⟦X⟧) ^ 2)) (X ^ 2) r *
                qPochhammer ((X : R⟦X⟧) * -((X : R⟦X⟧) ^ 2)) (X ^ 2) r) 1 *
            (((X : R⟦X⟧) ^ 2) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * r) *
              ((-1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
                (1 - ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1))))) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (ramanujanPsi R).expand 6 (by decide) := by
    have hord_psi6 : ∀ r d, d < r → ((X : R⟦X⟧) ^ (6 * triNat r)).coeff d = 0 := fun r d hd ↦ by
      have := two_mul_triNat r; rw [PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith)]
    have hsum : psSum (fun r ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) r * qPochhammer (-X : R⟦X⟧) (X ^ 2) r *
          (-((X : R⟦X⟧) ^ 2)) ^ r *
          PowerSeries.invOfUnit
            (qPochhammer ((-X : R⟦X⟧) * -((X : R⟦X⟧) ^ 2)) (X ^ 2) r *
              qPochhammer ((X : R⟦X⟧) * -((X : R⟦X⟧) ^ 2)) (X ^ 2) r) 1 *
          (((X : R⟦X⟧) ^ 2) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * r) *
            ((-1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
              (1 - ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1))))) =
        (1 - (X : R⟦X⟧) ^ 2) * (ramanujanPsi R).expand 6 (by decide) := by
      rw [← ramanujanPsi_expand_eq R (k := 6) (by decide), ← psSum_mul_left (1 - (X : R⟦X⟧) ^ 2) hord_psi6]
      refine psSum_congr fun r ↦ ?_
      rw [show (-X : R⟦X⟧) * -((X : R⟦X⟧) ^ 2) = X ^ 3 by ring,
        show (X : R⟦X⟧) * -((X : R⟦X⟧) ^ 2) = -(X ^ 3) by ring]
      have hinv := mul_invOfUnit_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one hX3,
        constantCoeff_qPochhammer_eq_one hnX3] :
        (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r * qPochhammer (-((X : R⟦X⟧) ^ 3)) (X ^ 2) r).constantCoeff = 1)
      have hpoch1 : qPochhammer (X : R⟦X⟧) (X ^ 2) r * (1 - (X : R⟦X⟧) ^ (2 * r + 1)) =
          (1 - X) * qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r := by
        have ha : qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1) =
            qPochhammer (X : R⟦X⟧) (X ^ 2) r * (1 - (X : R⟦X⟧) ^ (2 * r + 1)) := by
          rw [qPochhammer_succ, ← pow_mul, ← pow_succ']
        rw [← ha, qPochhammer_succ', show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring]
      have hpoch2 : qPochhammer (-X : R⟦X⟧) (X ^ 2) r * (1 + (X : R⟦X⟧) ^ (2 * r + 1)) =
          (1 + X) * qPochhammer (-((X : R⟦X⟧) ^ 3)) (X ^ 2) r := by
        have ha : qPochhammer (-X : R⟦X⟧) (X ^ 2) (r + 1) =
            qPochhammer (-X : R⟦X⟧) (X ^ 2) r * (1 + (X : R⟦X⟧) ^ (2 * r + 1)) := by
          rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
        rw [← ha, qPochhammer_succ', sub_neg_eq_add, show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring]
      have hdiff : 1 - ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1) =
          (1 - (X : R⟦X⟧) ^ (2 * r + 1)) * (1 + (X : R⟦X⟧) ^ (2 * r + 1)) := by
        rw [← pow_mul, show 2 * (2 * r + 1) = (2 * r + 1) + (2 * r + 1) by omega, pow_add]; ring
      have hsign : (-((X : R⟦X⟧) ^ 2)) ^ r * (-1 : R⟦X⟧) ^ r = X ^ (2 * r) := by
        rw [← mul_pow, show -((X : R⟦X⟧) ^ 2) * (-1 : R⟦X⟧) = X ^ 2 by ring, ← pow_mul]
      have hexp : 2 * r + 2 * r + 2 * (r * r) + 2 * (r * (r - 1) / 2) = 6 * triNat r := by
        have h1 := two_mul_triPred' r; have h2 := two_mul_triNat r
        cases r with
        | zero => simp [triNat]
        | succ m => simp only [Nat.add_sub_cancel] at h1 ⊢; nlinarith
      rw [hdiff, ← pow_mul, ← pow_mul, ← pow_mul]
      calc _ = ((qPochhammer (X : R⟦X⟧) (X ^ 2) r * (1 - X ^ (2 * r + 1))) *
            (qPochhammer (-X : R⟦X⟧) (X ^ 2) r * (1 + X ^ (2 * r + 1))) *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r * qPochhammer (-((X : R⟦X⟧) ^ 3)) (X ^ 2) r) 1) *
            (((-((X : R⟦X⟧) ^ 2)) ^ r * (-1 : R⟦X⟧) ^ r) *
              X ^ (2 * r) * X ^ (2 * (r * r)) * X ^ (2 * (r * (r - 1) / 2))) := by ring
        _ = (1 - X) * (1 + X) *
            ((qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r * qPochhammer (-((X : R⟦X⟧) ^ 3)) (X ^ 2) r) *
              PowerSeries.invOfUnit
                (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r * qPochhammer (-((X : R⟦X⟧) ^ 3)) (X ^ 2) r) 1) *
            X ^ (6 * triNat r) := by
              rw [hpoch1, hpoch2, hsign, ← pow_add, ← pow_add, ← pow_add, hexp]; ring
        _ = _ := by rw [hinv, mul_one]; ring
    rw [hsum, show (X : R⟦X⟧) * -((X : R⟦X⟧) ^ 2) = -(X ^ 3) by ring,
      show (-X : R⟦X⟧) * -((X : R⟦X⟧) ^ 2) = X ^ 3 by ring]
    have hprod : qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 2) *
          qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 2) * (1 - X ^ 2) =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
      rw [mul_comm (qPochhammerInf (-((X : R⟦X⟧) ^ 3)) _), qPochhammerInf_neg_mul hX2,
        show ((X : R⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring,
        mul_comm]
      symm
      rw [qPochhammerInf_shift (by simp : ((X : R⟦X⟧) ^ 4).constantCoeff = 0),
        show (X : R⟦X⟧) ^ 2 * X ^ 4 = X ^ 6 by ring]
    linear_combination (ramanujanPsi R).expand 6 (by decide) * hprod
  have hprod_f : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (ramanujanPsi R).expand 6 (by decide) =
      fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 10)) := by
    have hmulti := qPochhammerInf_multisection (a := (X : R⟦X⟧) ^ 2) (q := (X : R⟦X⟧) ^ 4)
      (by simp) (m := 3) (by decide)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
      pow_one] at hmulti
    rw [show (X : R⟦X⟧) ^ 2 * X ^ 4 = X ^ 6 by ring,
      show (X : R⟦X⟧) ^ 2 * (X ^ 4) ^ 2 = X ^ 10 by ring,
      show ((X : R⟦X⟧) ^ 4) ^ 3 = X ^ 12 by ring] at hmulti
    have hpsi_e12 : qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 12) *
        (ramanujanPsi R).expand 6 (by decide) = eulerProdPow R 12 := by
      have h := congrArg (PowerSeries.expand 6 (by decide)) (ramanujanPsi_mul_qPochhammerInf R)
      rw [map_mul, show eulerProdPow R 2 = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) from rfl,
        expand_qPochhammerInf (by decide) hX2, expand_qPochhammerInf (by decide) hX2,
        map_pow, PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 6) ^ 2 = X ^ 12 by ring] at h
      exact h
    unfold fTheta
    rw [show (-((X : R⟦X⟧) ^ 2)) * (-((X : R⟦X⟧) ^ 10)) = X ^ 12 by ring, neg_neg, neg_neg, hmulti]
    calc _ = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 12) * qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 12) *
          (qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 12) * (ramanujanPsi R).expand 6 (by decide)) := by ring
      _ = _ := by rw [hpsi_e12]; rfl
  have hf_sum : fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 10)) =
      psSum fun n ↦ (-1 : R⟦X⟧) ^ n *
        ((X : R⟦X⟧) ^ (6 * n * n + 4 * n) - (X : R⟦X⟧) ^ (6 * n * n + 8 * n + 2)) := by
    have hjtp := jacobi_triple_product_neg_pow R (k := 12) (r := 2) (by decide) (by decide)
    rw [show 12 - 2 = 10 by rfl] at hjtp
    rw [hjtp, jtpPowSeries_eq_psBilateralSum R (k := 12) (r := 2) (by decide) (by decide),
      psBilateralSum, ← psSum_add]
    refine psSum_congr fun n ↦ ?_
    have ht : (2 : ℤ) * (triNat n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
      exact_mod_cast two_mul_triNat n
    have hpos : jtpPowExp 12 2 (n : ℤ) = 6 * n * n + 4 * n := by
      have hc := jtpPowExp_cast (k := 12) (r := 2) (by decide) (by decide) (n : ℤ)
      rw [triInt_ofNat] at hc; norm_num at hc
      have hlin : (jtpPowExp 12 2 (n : ℤ) : ℤ) = 6 * (n : ℤ) * (n : ℤ) + 4 * (n : ℤ) := by nlinarith
      exact_mod_cast hlin
    have hneg : jtpPowExp 12 2 (-(n + 1 : ℤ)) = 6 * n * n + 8 * n + 2 := by
      have hc := jtpPowExp_cast (k := 12) (r := 2) (by decide) (by decide) (-(n + 1 : ℤ))
      rw [triInt_neg_succ] at hc; simp only [Nat.cast_ofNat] at hc
      have hlin : (jtpPowExp 12 2 (-(n + 1 : ℤ)) : ℤ) = 6 * (n : ℤ) * (n : ℤ) + 8 * (n : ℤ) + 2 := by
        nlinarith
      exact_mod_cast hlin
    have hnat : ∀ k : ℕ, ((k : ℤ).negOnePow : R⟦X⟧) = (-1 : R⟦X⟧) ^ k := fun k ↦ by
      rw [Int.negOnePow_def]; simp
    have hs2 : ((-(n + 1 : ℤ)).negOnePow : R⟦X⟧) = -((-1 : R⟦X⟧) ^ n) := by
      rw [show -(n + 1 : ℤ) = -(((n + 1 : ℕ) : ℤ)) by push_cast; rfl,
        Int.negOnePow_neg, hnat (n + 1), pow_succ]; ring
    rw [hpos, hneg, hnat n, hs2]; ring
  rw [hLHS_lim, hRHS_lim] at hlim
  rw [hstep1, hlim, hprod_f, hf_sum]

/-- Catalog ID: LN_p006_pt_02
Unit-inverse form of Book p. 6, bottom entry (and p. 12, third entry) over any `CommRing R`. -/
theorem LN_p006_pt_02_invOfUnit :
    p006Pt02Series R =
      (psSum fun n ↦ (-1 : R⟦X⟧) ^ n *
          ((X : R⟦X⟧) ^ (6 * n * n + 4 * n) - (X : R⟦X⟧) ^ (6 * n * n + 8 * n + 2))) *
        PowerSeries.invOfUnit (negSubst R (ramanujanPhi R)) 1 := by
  have hcc := constantCoeff_negSubst_ramanujanPhi R
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  rw [LN_p006_pt_02 R, mul_left_comm, mul_invOfUnit_of_eq_one hcc, mul_one]

/-- The Book p. 6 penultimate (and p. 12 second) Eulerian series:
`∑_{n≥0} (-q; q²)_n / (q; q)_{2n} * q^n`. -/
noncomputable def p006Pt01Series : R⟦X⟧ :=
  psSum fun n ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) n * (X : R⟦X⟧) ^ n *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * n)) 1

/-- Catalog ID: LN_p006_pt_01
Lost Notebook p. 6, penultimate entry (and p. 12, second entry), division-free form over any
commutative ring `R`:
$$\varphi(-q) \cdot \sum_{n=0}^{\infty} \frac{(-q; q^2)_n}{(q; q)_{2n}} q^n
  = f(-q^5, -q^7) - q \sum_{n=0}^{\infty} (-1)^n q^{6n^2+5n}
    + q^2 \sum_{n=0}^{\infty} (-1)^n q^{6n^2+7n} = f(-q, q^2).$$ -/
theorem LN_p006_pt_01 :
    negSubst R (ramanujanPhi R) * p006Pt01Series R =
      fTheta (-((X : R⟦X⟧) ^ 5)) (-((X : R⟦X⟧) ^ 7)) -
        X * psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 5 * n)) +
        X ^ 2 * psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 7 * n)) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hnX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hnX2 : (-((X : R⟦X⟧) ^ 2)).constantCoeff = 0 := by simp
  have h21 : p006Pt01Series R = qHypergeom₂₁ (0 : R⟦X⟧) (-X) X (X ^ 2) X := by
    rw [p006Pt01Series, qHypergeom₂₁]
    refine psSum_congr fun n ↦ ?_
    unfold qHypergeom₂₁Term
    have hm : qPochhammer (X : R⟦X⟧) X (2 * n) =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n * qPochhammer (X : R⟦X⟧) (X ^ 2) n := by
      rw [qPochhammer_mul_two, sq, mul_comm]
    rw [qPochhammer_zero_left, one_mul, hm]; ring
  have hheine := heine_transform₁ (a := (0 : R⟦X⟧)) (d := (-1 : R⟦X⟧)) (b := (-X : R⟦X⟧))
    (q := (X : R⟦X⟧) ^ 2) (z := X) hnX hX2 hX
  rw [show (-X : R⟦X⟧) * (-1 : R⟦X⟧) = X by ring, zero_mul, qPochhammerInf_zero_left,
    mul_one] at hheine
  have hstep1 : negSubst R (ramanujanPhi R) * p006Pt01Series R =
      eulerProdPow R 2 * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
        qHypergeom₂₁ (-1 : R⟦X⟧) X 0 (X ^ 2) (-X) := by
    rw [negSubst_ramanujanPhi_eq_sq_mul_e2 R, h21]
    linear_combination eulerProdPow R 2 * hheine
  have hlim := bailey_pair_limit_two_param_gen (a := (1 : R⟦X⟧)) (ρ₁ := (-1 : R⟦X⟧))
    (ρ₂ := (X : R⟦X⟧)) (w := (-X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2)
    hX hnX hX2 (by ring) (bailey_lemma_weak hX2 (unitBaileyPair_sq R))
  have hLHS_lim :
      qPochhammerInf ((1 : R⟦X⟧) * (X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
          psSum (fun k ↦ qPochhammer (-1 : R⟦X⟧) (X ^ 2) k * qPochhammer (X : R⟦X⟧) (X ^ 2) k *
            (-X : R⟦X⟧) ^ k *
            ∑ j ∈ Finset.range (k + 1),
              (1 : R⟦X⟧) ^ j * ((X : R⟦X⟧) ^ 2) ^ (j * j) *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (k - j)) 1 *
                unitBaileyBeta R j) =
      eulerProdPow R 2 * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
        qHypergeom₂₁ (-1 : R⟦X⟧) X 0 (X ^ 2) (-X) := by
    rw [one_mul]; congr 1
    rw [qHypergeom₂₁]
    refine psSum_congr fun k ↦ ?_
    rw [Finset.sum_eq_single 0]
    · unfold qHypergeom₂₁Term; simp [unitBaileyBeta, qPochhammer_zero_left]; ring
    · intro j _ hj; cases j <;> simp_all [unitBaileyBeta]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
  have hRHS_lim :
      qPochhammerInf ((-1 : R⟦X⟧) * (-X : R⟦X⟧)) (X ^ 2) *
          qPochhammerInf ((X : R⟦X⟧) * (-X : R⟦X⟧)) (X ^ 2) *
          psSum (fun r ↦ qPochhammer (-1 : R⟦X⟧) (X ^ 2) r * qPochhammer (X : R⟦X⟧) (X ^ 2) r *
            (-X : R⟦X⟧) ^ r *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) * (-X : R⟦X⟧)) (X ^ 2) r *
                qPochhammer ((-1 : R⟦X⟧) * (-X : R⟦X⟧)) (X ^ 2) r) 1 *
            ((1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * r) *
              (unitBaileyAlpha R r).expand 2 (by decide))) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
        (ramanujanPhi R).expand 3 (by decide) := by
    rw [show (-1 : R⟦X⟧) * (-X : R⟦X⟧) = X by ring, show (X : R⟦X⟧) * (-X : R⟦X⟧) = -(X ^ 2) by ring]
    congr 1
    rw [← ramanujanPhi_expand_eq R (k := 3) (by decide)]
    refine psSum_congr fun r ↦ ?_
    cases r with
    | zero => simp [unitBaileyAlpha, invOfUnit_one_eq_one]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m)]
      have hunit : (unitBaileyAlpha R (m + 1)).expand 2 (by decide) =
          (-1 : R⟦X⟧) ^ (m + 1) * ((X : R⟦X⟧) ^ 2) ^ ((m + 1) * m / 2) *
            (1 + ((X : R⟦X⟧) ^ 2) ^ (m + 1)) := by simp [unitBaileyAlpha, PowerSeries.expand_X]
      have hsucc1 : qPochhammer (-1 : R⟦X⟧) (X ^ 2) (m + 1) =
          2 * qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m := by rw [qPochhammer_succ']; norm_num
      have hsucc2 : qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1) =
          qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m * (1 + (X : R⟦X⟧) ^ (2 * (m + 1))) := by
        rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_succ', ← pow_mul]
      have hinv := mul_invOfUnit_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one hnX2,
        constantCoeff_qPochhammer_eq_one hX] :
        (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1) * qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)).constantCoeff = 1)
      have hsign : (-X : R⟦X⟧) ^ (m + 1) * (-1 : R⟦X⟧) ^ (m + 1) = X ^ (m + 1) := by
        rw [← mul_pow]; ring
      have hexp : (m + 1) + 2 * ((m + 1) * (m + 1)) + 2 * ((m + 1) * m / 2) =
          3 * ((m + 1) * (m + 1)) := by
        have := two_mul_triPred' (m + 1); simp only [Nat.add_sub_cancel] at this; nlinarith
      rw [hunit, one_pow, one_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      calc _ = 2 * ((qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1) *
              qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) *
            PowerSeries.invOfUnit
              (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1) *
                qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) 1) *
            (((-X : R⟦X⟧) ^ (m + 1) * (-1 : R⟦X⟧) ^ (m + 1)) *
              X ^ (2 * ((m + 1) * (m + 1))) * X ^ (2 * ((m + 1) * m / 2))) := by
              rw [hsucc1, hsucc2]; ring
        _ = _ := by rw [hinv, mul_one, hsign, ← pow_add, ← pow_add, hexp]
  have hf_split : fTheta (-X : R⟦X⟧) (X ^ 2) =
      fTheta (-((X : R⟦X⟧) ^ 5)) (-((X : R⟦X⟧) ^ 7)) -
        X * psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 5 * n)) +
        X ^ 2 * psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 7 * n)) := by
    have hneg_f : fTheta (-X : R⟦X⟧) (X ^ 2) = negSubst R (fTheta (X : R⟦X⟧) (X ^ 2)) := by
      rw [negSubst_fTheta, negSubst_X, map_pow, negSubst_X, neg_sq]
    rw [hneg_f, fTheta_X_X_sq_eq_bilat R, jtpPosPowSeries,
      show negSubst R (psBilateralSum fun m ↦ (X : R⟦X⟧) ^ jtpPowExp 3 1 m) =
        psBilateralSum fun m ↦ (-1 : R⟦X⟧) ^ jtpPowExp 3 1 m * (X : R⟦X⟧) ^ jtpPowExp 3 1 m by
          unfold psBilateralSum; rw [map_add, negSubst_psSum, negSubst_psSum]
          congr 1 <;> exact psSum_congr fun k ↦ by
            rw [map_pow, negSubst_X, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]]
    have hord31 : ∀ (m : ℤ) (d : ℕ), d < m.natAbs →
        ((-1 : R⟦X⟧) ^ jtpPowExp 3 1 m * (X : R⟦X⟧) ^ jtpPowExp 3 1 m).coeff d = 0 := by
      intro m d hd
      have hc := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) m
      have ht := two_mul_triInt m
      have h2 : (2 : ℤ) * (jtpPowExp 3 1 m : ℤ) = 3 * m * m + m := by norm_num at hc; nlinarith
      have hle : m.natAbs ≤ jtpPowExp 3 1 m := by
        have : (m.natAbs : ℤ) ≤ (jtpPowExp 3 1 m : ℤ) := by
          rcases le_or_gt 0 m with h0 | h0
          · rw [Int.natAbs_of_nonneg h0]; nlinarith
          · rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h0)]; nlinarith
        exact_mod_cast this
      exact coeff_mul_pow_eq_zero_of_lt hX (by omega)
    rw [psBilateralSum_even_odd hord31]
    have heven : psBilateralSum (fun m ↦ (-1 : R⟦X⟧) ^ jtpPowExp 3 1 (2 * m) *
          (X : R⟦X⟧) ^ jtpPowExp 3 1 (2 * m)) =
        fTheta (-((X : R⟦X⟧) ^ 5)) (-((X : R⟦X⟧) ^ 7)) := by
      have hjtp := jacobi_triple_product_neg_pow R (k := 12) (r := 5) (by decide) (by decide)
      rw [show 12 - 5 = 7 by rfl] at hjtp
      rw [hjtp, jtpPowSeries_eq_psBilateralSum R (k := 12) (r := 5) (by decide) (by decide)]
      refine psBilateralSum_congr fun m ↦ ?_
      have h1 := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) (2 * m)
      have h2 := jtpPowExp_cast (k := 12) (r := 5) (by decide) (by decide) m
      have ht1 := two_mul_triInt (2 * m); have ht2 := two_mul_triInt m
      have hexp : jtpPowExp 3 1 (2 * m) = jtpPowExp 12 5 m := by
        norm_num at h1 h2
        have hlin : (jtpPowExp 3 1 (2 * m) : ℤ) = (jtpPowExp 12 5 m : ℤ) := by nlinarith
        exact_mod_cast hlin
      have hlin : (jtpPowExp 12 5 m : ℤ) = 6 * m * m + m := by norm_num at h2; nlinarith
      have hsign : (-1 : R⟦X⟧) ^ jtpPowExp 12 5 m = (m.negOnePow : R⟦X⟧) := by
        rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hev : Even (jtpPowExp 12 5 (k + k)) := by
            rw [← Int.even_natCast]; exact ⟨12 * k * k + k, by linarith⟩
          rw [hev.neg_one_pow, Int.negOnePow_even _ ⟨k, rfl⟩]; simp
        · have hodd : Odd (jtpPowExp 12 5 (2 * k + 1)) := by
            rw [← Int.odd_natCast]; exact ⟨12 * k * k + 13 * k + 3, by nlinarith⟩
          rw [hodd.neg_one_pow, Int.negOnePow_odd _ ⟨k, rfl⟩]; simp
      rw [hexp, hsign]
    have hodd : psBilateralSum (fun m ↦ (-1 : R⟦X⟧) ^ jtpPowExp 3 1 (2 * m + 1) *
          (X : R⟦X⟧) ^ jtpPowExp 3 1 (2 * m + 1)) =
        X ^ 2 * psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 7 * n)) -
        X * psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 5 * n)) := by
      unfold psBilateralSum
      rw [← psSum_mul_left (X ^ 2) (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hX (by nlinarith)),
        ← psSum_mul_left X (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hX (by nlinarith)),
        sub_eq_add_neg, ← psSum_neg]
      congr 1
      · refine psSum_congr fun n ↦ ?_
        have h1 := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) (2 * (n : ℤ) + 1)
        have ht1 := two_mul_triInt (2 * (n : ℤ) + 1)
        have hexp : jtpPowExp 3 1 (2 * (n : ℤ) + 1) = 6 * n * n + 7 * n + 2 := by
          norm_num at h1
          have hlin : (jtpPowExp 3 1 (2 * (n : ℤ) + 1) : ℤ) = 6 * (n : ℤ) * (n : ℤ) + 7 * (n : ℤ) + 2 := by
            nlinarith
          exact_mod_cast hlin
        have hsign : (-1 : R⟦X⟧) ^ (6 * n * n + 7 * n + 2) = (-1 : R⟦X⟧) ^ n := by
          rw [show 6 * n * n + 7 * n + 2 = 2 * (3 * n * n + 3 * n + 1) + n by ring, pow_add,
            pow_mul, neg_one_sq, one_pow, one_mul]
        dsimp only
        rw [hexp, hsign, pow_add]; ring
      · refine psSum_congr fun n ↦ ?_
        have h1 := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) (2 * -(n + 1 : ℤ) + 1)
        have ht1 := two_mul_triInt (2 * -(n + 1 : ℤ) + 1)
        have hexp : jtpPowExp 3 1 (2 * -(n + 1 : ℤ) + 1) = 6 * n * n + 5 * n + 1 := by
          simp only [Nat.cast_ofNat, Nat.cast_one] at h1
          have hlin : (jtpPowExp 3 1 (2 * -(n + 1 : ℤ) + 1) : ℤ) = 6 * (n : ℤ) * (n : ℤ) + 5 * (n : ℤ) + 1 := by
            nlinarith
          exact_mod_cast hlin
        have hsign : (-1 : R⟦X⟧) ^ (6 * n * n + 5 * n + 1) = -((-1 : R⟦X⟧) ^ n) := by
          rw [show 6 * n * n + 5 * n + 1 = 2 * (3 * n * n + 2 * n) + n + 1 by ring, pow_succ,
            pow_add, pow_mul, neg_one_sq, one_pow, one_mul]; ring
        dsimp only
        rw [hexp, hsign, pow_succ]; ring
    rw [heven, hodd]; ring
  rw [hLHS_lim, hRHS_lim] at hlim
  rw [hstep1, hlim, fTheta_neg_X_X_sq_eq_prod R, hf_split]

/-- Catalog ID: LN_p006_pt_01
Unit-inverse form of Book p. 6, penultimate entry (and p. 12, second entry) over any `CommRing R`. -/
theorem LN_p006_pt_01_invOfUnit :
    p006Pt01Series R =
      (fTheta (-((X : R⟦X⟧) ^ 5)) (-((X : R⟦X⟧) ^ 7)) -
        X * psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 5 * n)) +
        X ^ 2 * psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 7 * n))) *
        PowerSeries.invOfUnit (negSubst R (ramanujanPhi R)) 1 := by
  have hcc := constantCoeff_negSubst_ramanujanPhi R
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  rw [LN_p006_pt_01 R, mul_left_comm, mul_invOfUnit_of_eq_one hcc, mul_one]

end BookP06Entries0102

/-! ### Section 2: Rogers `(q², q)` Bailey Pair & Book p. 12 False Theta Series (`LN_p012_pt_03`, `LN_p012_pt_02`) -/

section BookP12Entries0203

variable {R : Type*} [CommRing R]

private lemma qPochhammer_self_succ' (q : R⟦X⟧) (n : ℕ) :
    qPochhammer q q (n + 1) = qPochhammer q q n * (1 - q ^ (n + 1)) := by
  rw [qPochhammer_succ, ← pow_succ']

private lemma qPochhammer_neg_odd_succ (q : R⟦X⟧) (j : ℕ) :
    qPochhammer (-q) (q ^ 2) (j + 1) = qPochhammer (-q) (q ^ 2) j * (1 + q ^ (2 * j + 1)) := by
  rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']

/-- **Rogers False-Theta Bailey Pair relative to `(q², q)`**:
`α_{2m} = (1 - q^{4m+2}) (-1)^m q^{2m²}`, `α_{2m+1} = 0`, and
`β_n = (1 - q)(1 - q²) (-q; q²)_n / (q; q)_{2n+1}`.
Proved via `bailey_inversion_of_constantCoeff_zero` and an explicit 1-term Gosper telescoping
certificate for the 2-step recurrence `S(r + 2) + q^{2r + 2} S(r) = 0`. -/
theorem baileyPair_rogers_q2_q {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair (q ^ 2) q
      (fun r ↦ (1 - q ^ (2 * r + 2)) *
        (if r % 2 = 0 then (-1 : R⟦X⟧) ^ (r / 2) * q ^ (2 * (r / 2) * (r / 2)) else 0))
      (fun n ↦ (1 - q) * (1 - q ^ 2) * qPochhammer (-q) (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer q q (2 * n + 1)) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have h1q2 : (1 - q ^ 2).constantCoeff = 1 := by simp [hq]
  have hbase := bailey_inversion_of_constantCoeff_zero hq2 hq
    (fun n ↦ (1 - q) * (1 - q ^ 2) * qPochhammer (-q) (q ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer q q (2 * n + 1)) 1)
  let T : ℕ → ℕ → R⟦X⟧ := fun r j ↦
    qPochhammer q q (r + j + 1) * (-1 : R⟦X⟧) ^ (r - j) * q ^ ((r - j) * (r - j - 1) / 2) *
      qPochhammer (-q) (q ^ 2) j *
      PowerSeries.invOfUnit (qPochhammer q q (r - j) * qPochhammer q q (2 * j + 1)) 1
  let S : ℕ → R⟦X⟧ := fun r ↦ ∑ j ∈ Finset.range (r + 1), T r j
  have hS0 : S 0 = 1 := by
    dsimp only [S, T]
    rw [Finset.range_one, Finset.sum_singleton]
    simp only [Nat.add_zero, Nat.sub_zero, pow_zero, Nat.zero_mul, Nat.zero_div,
      qPochhammer_zero, one_mul, mul_one]
    exact mul_invOfUnit_of_eq_one (by simp [hq])
  have hS1 : S 1 = 0 := by
    simp only [S, T, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      show 1 + 0 + 1 = 2 by rfl, show 1 + 1 + 1 = 3 by rfl, show 2 * 0 + 1 = 1 by rfl,
      Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, Nat.zero_mul, Nat.zero_div,
      qPochhammer_zero, qPochhammer_one, one_mul, mul_one, sub_neg_eq_add]
    have hq2_eq : qPochhammer q q 2 = (1 - q) * (1 - q ^ 2) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, qPochhammer_self_succ', qPochhammer_one]
    have hterm0 : qPochhammer q q 2 * (-1 : R⟦X⟧) * PowerSeries.invOfUnit ((1 - q) * (1 - q)) 1 = -(1 + q) := by
      have hcc : ((1 - q) * (1 - q)).constantCoeff = 1 := by simp [hq]
      apply (isUnit_of_constantCoeff_eq_one hcc).mul_right_cancel
      rw [mul_assoc, invOfUnit_mul_of_eq_one hcc, mul_one, hq2_eq]; ring
    rw [hterm0, mul_right_comm, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq 3)]; ring
  have hrec : ∀ r : ℕ, S (r + 2) + q ^ (2 * r + 2) * S r = 0 := by
    intro r
    let G : ℕ → R⟦X⟧ := fun k ↦
      if 1 ≤ k ∧ k ≤ r + 2 then
        qPochhammer q q (r + k + 1) * (-1 : R⟦X⟧) ^ (r + 2 - k) *
          q ^ ((r + 3 - k) * (r + 2 - k) / 2) * qPochhammer (-q) (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (r + 2 - k) * qPochhammer q q (2 * k - 1)) 1
      else 0
    have hSr_pad : q ^ (2 * r + 2) * S r =
        ∑ j ∈ Finset.range (r + 3), if j ≤ r then q ^ (2 * r + 2) * T r j else 0 := by
      rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero,
        Finset.sum_range_succ, ite_eq_right (by omega), add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).symm
    dsimp only [S]
    rw [hSr_pad, ← Finset.sum_add_distrib]
    have htele : ∀ j ∈ Finset.range (r + 3),
        T (r + 2) j + (if j ≤ r then q ^ (2 * r + 2) * T r j else 0) = G j - G (j + 1) := by
      intro j hj
      have hjle : j ≤ r + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hD_cc : (qPochhammer q q (r + 2 - j) * qPochhammer q q (2 * j + 1)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq]
      apply (isUnit_of_constantCoeff_eq_one hD_cc).mul_right_cancel
      set C := (-1 : R⟦X⟧) ^ (r + 2 - j) * q ^ ((r + 2 - j) * (r + 1 - j) / 2) *
        qPochhammer q q (r + j + 1) * qPochhammer (-q) (q ^ 2) j
      have hT2_mul : T (r + 2) j * (qPochhammer q q (r + 2 - j) * qPochhammer q q (2 * j + 1)) =
          C * ((1 - q ^ (r + j + 2)) * (1 - q ^ (r + j + 3))) := by
        dsimp only [T, C]
        have hp : qPochhammer q q (r + 2 + j + 1) =
            qPochhammer q q (r + j + 1) * (1 - q ^ (r + j + 2)) * (1 - q ^ (r + j + 3)) := by
          rw [show r + 2 + j + 1 = (r + j + 1 + 1) + 1 by omega,
            qPochhammer_self_succ', qPochhammer_self_succ']
        rw [show r + 2 - j - 1 = r + 1 - j by omega, mul_assoc _ (PowerSeries.invOfUnit _ 1),
          invOfUnit_mul_of_eq_one hD_cc, mul_one, hp]; ring
      have hTr_mul : (if j ≤ r then q ^ (2 * r + 2) * T r j else 0) *
            (qPochhammer q q (r + 2 - j) * qPochhammer q q (2 * j + 1)) =
          C * (q ^ (2 * j + 1) * (1 - q ^ (r + 1 - j)) * (1 - q ^ (r + 2 - j))) := by
        by_cases hjr : j ≤ r
        · rw [ite_eq_left hjr]; dsimp only [T, C]
          have hinv := invOfUnit_mul_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one hq] :
            (qPochhammer q q (r - j) * qPochhammer q q (2 * j + 1)).constantCoeff = 1)
          have hp : qPochhammer q q (r + 2 - j) =
              qPochhammer q q (r - j) * (1 - q ^ (r + 1 - j)) * (1 - q ^ (r + 2 - j)) := by
            rw [show r + 2 - j = (r - j + 1) + 1 by omega, qPochhammer_self_succ',
              qPochhammer_self_succ', show r - j + 1 = r + 1 - j by omega,
              show r + 1 - j + 1 = r + 2 - j by omega]
          have hsign : (-1 : R⟦X⟧) ^ (r + 2 - j) = (-1 : R⟦X⟧) ^ (r - j) := by
            rw [show r + 2 - j = (r - j) + 2 by omega, pow_add, neg_one_sq, mul_one]
          have hexp : 2 * r + 2 + (r - j) * (r - j - 1) / 2 =
              (r + 2 - j) * (r + 1 - j) / 2 + (2 * j + 1) := by
            have h1 := two_mul_triPred' (r - j); have h2 := two_mul_triPred' (r + 2 - j)
            rw [show r + 2 - j - 1 = r + 1 - j by omega] at h2
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjr
            have : j + t + 2 - j = t + 2 := by omega
            have : j + t + 1 - j = t + 1 := by omega
            have : j + t - j = t := by omega
            cases t <;> simp_all <;> nlinarith
          have hqpow : q ^ (2 * r + 2) * q ^ ((r - j) * (r - j - 1) / 2) =
              q ^ ((r + 2 - j) * (r + 1 - j) / 2) * q ^ (2 * j + 1) := by
            rw [← pow_add, hexp, pow_add]
          rw [hp, hsign]
          linear_combination (q ^ (2 * r + 2) * q ^ ((r - j) * (r - j - 1) / 2) *
            (-1 : R⟦X⟧) ^ (r - j) * qPochhammer q q (r + j + 1) * qPochhammer (-q) (q ^ 2) j *
            ((1 - q ^ (r + 1 - j)) * (1 - q ^ (r + 2 - j)))) * hinv +
            ((-1 : R⟦X⟧) ^ (r - j) * qPochhammer q q (r + j + 1) * qPochhammer (-q) (q ^ 2) j *
              ((1 - q ^ (r + 1 - j)) * (1 - q ^ (r + 2 - j)))) * hqpow
        · rw [ite_eq_right hjr, zero_mul]
          have h0 : (1 - q ^ (r + 1 - j)) * (1 - q ^ (r + 2 - j)) = 0 := by
            rcases (by omega : j = r + 1 ∨ j = r + 2) with rfl | rfl <;> simp
          rw [mul_assoc (q ^ (2 * j + 1)), h0, mul_zero, mul_zero]
      have hGj_mul : G j * (qPochhammer q q (r + 2 - j) * qPochhammer q q (2 * j + 1)) =
          C * (q ^ (r + 2 - j) * (1 - q ^ (2 * j)) * (1 - q ^ (2 * j + 1))) := by
        dsimp only [G, C]
        by_cases hj1 : 1 ≤ j
        · rw [ite_eq_left ⟨hj1, hjle⟩]
          have hinv := invOfUnit_mul_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one hq] :
            (qPochhammer q q (r + 2 - j) * qPochhammer q q (2 * j - 1)).constantCoeff = 1)
          have hp : qPochhammer q q (2 * j + 1) =
              qPochhammer q q (2 * j - 1) * (1 - q ^ (2 * j)) * (1 - q ^ (2 * j + 1)) := by
            rw [show 2 * j + 1 = (2 * j - 1 + 1) + 1 by omega, qPochhammer_self_succ',
              qPochhammer_self_succ', show 2 * j - 1 + 1 = 2 * j by omega]
          have hexp : (r + 3 - j) * (r + 2 - j) / 2 =
              (r + 2 - j) * (r + 1 - j) / 2 + (r + 2 - j) := by
            have h1 := two_mul_triPred' (r + 2 - j); have h2 := two_mul_triPred' (r + 3 - j)
            rw [show r + 2 - j - 1 = r + 1 - j by omega] at h1
            rw [show r + 3 - j - 1 = r + 2 - j by omega] at h2
            cases h : r + 2 - j with
            | zero => simp
            | succ t =>
              have : r + 3 - j = t + 2 := by omega
              have : r + 1 - j = t := by omega
              simp_all; nlinarith
          rw [hp, hexp, pow_add]
          linear_combination ((-1 : R⟦X⟧) ^ (r + 2 - j) *
            (q ^ ((r + 2 - j) * (r + 1 - j) / 2) * q ^ (r + 2 - j)) *
            qPochhammer q q (r + j + 1) * qPochhammer (-q) (q ^ 2) j *
            ((1 - q ^ (2 * j)) * (1 - q ^ (2 * j + 1)))) * hinv
        · have : j = 0 := by omega
          subst this; rw [ite_eq_right (by omega), zero_mul]; simp
      have hGj1_mul : G (j + 1) * (qPochhammer q q (r + 2 - j) * qPochhammer q q (2 * j + 1)) =
          -(C * ((1 - q ^ (r + j + 2)) * (1 + q ^ (2 * j + 1)) * (1 - q ^ (r + 2 - j)))) := by
        dsimp only [G, C]
        by_cases hjlt : j + 1 ≤ r + 2
        · rw [ite_eq_left ⟨by omega, hjlt⟩]
          have hinv := invOfUnit_mul_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one hq] :
            (qPochhammer q q (r + 1 - j) * qPochhammer q q (2 * j + 1)).constantCoeff = 1)
          have hp_den : qPochhammer q q (r + 2 - j) =
              qPochhammer q q (r + 1 - j) * (1 - q ^ (r + 2 - j)) := by
            rw [show r + 2 - j = (r + 1 - j) + 1 by omega, qPochhammer_self_succ',
              show r + 1 - j + 1 = r + 2 - j by omega]
          have hp_num : qPochhammer q q (r + (j + 1) + 1) =
              qPochhammer q q (r + j + 1) * (1 - q ^ (r + j + 2)) := by
            rw [show r + (j + 1) + 1 = (r + j + 1) + 1 by omega, qPochhammer_self_succ']
          have hsign : (-1 : R⟦X⟧) ^ (r + 2 - j) = -((-1 : R⟦X⟧) ^ (r + 1 - j)) := by
            rw [show r + 2 - j = (r + 1 - j) + 1 by omega, pow_succ]; ring
          rw [show r + 3 - (j + 1) = r + 2 - j by omega, show r + 2 - (j + 1) = r + 1 - j by omega,
            show 2 * (j + 1) - 1 = 2 * j + 1 by omega, hp_num, qPochhammer_neg_odd_succ, hp_den,
            hsign]
          linear_combination ((-1 : R⟦X⟧) ^ (r + 1 - j) * q ^ ((r + 2 - j) * (r + 1 - j) / 2) *
            qPochhammer q q (r + j + 1) * qPochhammer (-q) (q ^ 2) j *
            ((1 - q ^ (r + j + 2)) * (1 + q ^ (2 * j + 1)) * (1 - q ^ (r + 2 - j)))) * hinv
        · have : j = r + 2 := by omega
          subst this; rw [ite_eq_right (by omega), zero_mul]; simp
      rw [add_mul, sub_mul, hT2_mul, hTr_mul, hGj_mul, hGj1_mul, sub_neg_eq_add]
      have hpoly : (1 - q ^ (r + j + 2)) * (1 - q ^ (r + j + 3)) +
            q ^ (2 * j + 1) * (1 - q ^ (r + 1 - j)) * (1 - q ^ (r + 2 - j)) =
          q ^ (r + 2 - j) * (1 - q ^ (2 * j)) * (1 - q ^ (2 * j + 1)) +
            (1 - q ^ (r + j + 2)) * (1 + q ^ (2 * j + 1)) * (1 - q ^ (r + 2 - j)) := by
        by_cases hjr : j ≤ r + 1
        · rw [show q ^ (r + 2 - j) = q ^ (r + 1 - j) * q by
                rw [show r + 2 - j = (r + 1 - j) + 1 by omega, pow_succ],
              show q ^ (r + j + 2) = q ^ (r + 1 - j) * q ^ (2 * j) * q by
                rw [← pow_add, ← pow_succ]; congr 1; omega,
              show q ^ (r + j + 3) = q ^ (r + 1 - j) * q ^ (2 * j) * q ^ 2 by
                rw [← pow_add, ← pow_add]; congr 1; omega,
              show q ^ (2 * j + 1) = q ^ (2 * j) * q by rw [pow_succ]]
          ring
        · have : j = r + 2 := by omega
          subst this
          simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, add_zero, one_mul,
            show r + (r + 2) + 2 = 2 * (r + 2) by omega,
            show r + (r + 2) + 3 = 2 * (r + 2) + 1 by omega]
      linear_combination C * hpoly
    rw [Finset.sum_congr rfl htele, Finset.sum_range_sub']
    simp [G]
  have hS_eq : ∀ r : ℕ,
      S r = if r % 2 = 0 then (-1 : R⟦X⟧) ^ (r / 2) * q ^ (2 * (r / 2) * (r / 2)) else 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      match r with
      | 0 => simp [hS0]
      | 1 => simp [hS1]
      | r + 2 =>
        have hS2 : S (r + 2) = -(q ^ (2 * r + 2) * S r) := by linear_combination hrec r
        rw [hS2, ih r (by omega)]
        by_cases hmod : r % 2 = 0
        · rw [ite_eq_left hmod, ite_eq_left (by omega : (r + 2) % 2 = 0),
            show (r + 2) / 2 = r / 2 + 1 by omega]
          have : r = 2 * (r / 2) := by omega
          have hexp : 2 * r + 2 + 2 * (r / 2) * (r / 2) = 2 * (r / 2 + 1) * (r / 2 + 1) := by nlinarith
          rw [pow_succ (-1 : R⟦X⟧), mul_left_comm (q ^ (2 * r + 2)), ← pow_add, hexp]; ring
        · rw [ite_eq_right hmod, ite_eq_right (by omega : (r + 2) % 2 ≠ 0), mul_zero, neg_zero]
  intro n
  rw [hbase n]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  dsimp only
  rw [← hS_eq r]
  dsimp only [S, T]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinv12 := invOfUnit_mul_of_eq_one h1q2
  have hpoch : (1 - q) * qPochhammer (q ^ 2) q (r + j) = qPochhammer q q (r + j + 1) := by
    rw [qPochhammer_succ', sq]
  have hinv_comb := invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq (q := q) (r - j))
    (constantCoeff_qPochhammer_eq_one hq (q := q) (2 * j + 1))
  rw [show q ^ 2 * q ^ (2 * r) = q ^ (2 * r + 2) by rw [← pow_add]; congr 1; omega, ← hinv_comb,
    ← hpoch]
  linear_combination ((1 - q ^ (2 * r + 2)) * ((1 - q) * qPochhammer (q ^ 2) q (r + j)) *
    (-1 : R⟦X⟧) ^ (r - j) * q ^ ((r - j) * (r - j - 1) / 2) * qPochhammer (-q) (q ^ 2) j *
    (PowerSeries.invOfUnit (qPochhammer q q (r - j)) 1 *
      PowerSeries.invOfUnit (qPochhammer q q (2 * j + 1)) 1)) * hinv12

/-- Catalog ID: LN_p012_pt_03
Lost Notebook p. 12, sixth entry (Rogers false theta series II; Andrews & Berndt, Part II, Ch. 6)
over any commutative ring `R` and any `q` with `q.constantCoeff = 0`:
$$\sum_{n=0}^{\infty} \frac{(-1)^n q^{n(n+3)/2} (-q; q^2)_n (q; q)_n}{(q; q)_{2n+1}}
  = \sum_{n=0}^{\infty} (-1)^n \left(q^{n(4n+3)} + q^{(n+1)(4n+1)}\right).$$ -/
theorem LN_p012_pt_03 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (n * (n + 3) / 2) *
        qPochhammer (-q) (q ^ 2) n * qPochhammer q q n *
        PowerSeries.invOfUnit (qPochhammer q q (2 * n + 1)) 1) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n *
        (q ^ (n * (4 * n + 3)) + q ^ ((n + 1) * (4 * n + 1)))) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hlim := bailey_pair_limit_one_param (a := q ^ 2) (ρ := q) (c := q ^ 2) (q := q)
    hq2 hq (by ring) (baileyPair_rogers_q2_q hq)
  have hLHS_ord : ∀ k d, d < k →
      ((-1 : R⟦X⟧) ^ k * q ^ (k * (k + 3) / 2) * qPochhammer (-q) (q ^ 2) k * qPochhammer q q k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1).coeff d = 0 := fun k d hd ↦ by
    have : 2 * k ≤ k * (k + 3) := by nlinarith
    rw [show (-1 : R⟦X⟧) ^ k * q ^ (k * (k + 3) / 2) * qPochhammer (-q) (q ^ 2) k *
        qPochhammer q q k * PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1 =
      ((-1 : R⟦X⟧) ^ k * qPochhammer (-q) (q ^ 2) k * qPochhammer q q k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1) * q ^ (k * (k + 3) / 2) by ring]
    exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
  have hLHS_eq :
      qPochhammerInf (q ^ 2 * q) q *
          psSum (fun k ↦ qPochhammer q q k * (-(q ^ 2)) ^ k * q ^ (k * (k - 1) / 2) *
            ((1 - q) * (1 - q ^ 2) * qPochhammer (-q) (q ^ 2) k *
              PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1)) =
      qPochhammerInf q q *
        psSum (fun k ↦ (-1 : R⟦X⟧) ^ k * q ^ (k * (k + 3) / 2) *
          qPochhammer (-q) (q ^ 2) k * qPochhammer q q k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1) := by
    have hsum : psSum (fun k ↦ qPochhammer q q k * (-(q ^ 2)) ^ k * q ^ (k * (k - 1) / 2) *
          ((1 - q) * (1 - q ^ 2) * qPochhammer (-q) (q ^ 2) k *
            PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1)) =
        ((1 - q) * (1 - q ^ 2)) *
          psSum (fun k ↦ (-1 : R⟦X⟧) ^ k * q ^ (k * (k + 3) / 2) *
            qPochhammer (-q) (q ^ 2) k * qPochhammer q q k *
            PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1) := by
      rw [← psSum_mul_left ((1 - q) * (1 - q ^ 2)) hLHS_ord]
      refine psSum_congr fun k ↦ ?_
      have hexp : 2 * k + k * (k - 1) / 2 = k * (k + 3) / 2 := by
        have h1 := two_mul_triPred' k
        have h2b : 2 * (k * (k + 3) / 2) = k * (k + 3) := Nat.mul_div_cancel' <| by
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (t + t + 3), by ring⟩
          · exact ⟨(2 * t + 1) * (t + 2), by ring⟩
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel] at h1 ⊢; nlinarith
      rw [show -(q ^ 2) = (-1 : R⟦X⟧) * q ^ 2 by ring, mul_pow, ← pow_mul]
      calc _ = ((1 - q) * (1 - q ^ 2)) * ((-1 : R⟦X⟧) ^ k * (q ^ (2 * k) * q ^ (k * (k - 1) / 2)) *
            qPochhammer (-q) (q ^ 2) k * qPochhammer q q k *
            PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1) := by ring
        _ = _ := by rw [← pow_add, hexp]
    have hshift : qPochhammerInf q q = (1 - q) * (1 - q ^ 2) * qPochhammerInf (q ^ 2 * q) q := by
      rw [qPochhammerInf_shift hq, qPochhammerInf_shift hq, show q * q = q ^ 2 by ring]; ring
    rw [hsum, hshift]; ring
  have hRHS_eq :
      qPochhammerInf (q ^ 2) q *
          psSum (fun r ↦ qPochhammer q q r * (-(q ^ 2)) ^ r * q ^ (r * (r - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) q r) 1 *
            ((1 - q ^ (2 * r + 2)) *
              (if r % 2 = 0 then (-1 : R⟦X⟧) ^ (r / 2) * q ^ (2 * (r / 2) * (r / 2)) else 0))) =
      qPochhammerInf q q *
        psSum (fun n ↦ (-1 : R⟦X⟧) ^ n *
          (q ^ (n * (4 * n + 3)) + q ^ ((n + 1) * (4 * n + 1)))) := by
    have hterm_r : ∀ r : ℕ,
        qPochhammer q q r * (-(q ^ 2)) ^ r * q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) q r) 1 *
          ((1 - q ^ (2 * r + 2)) *
            (if r % 2 = 0 then (-1 : R⟦X⟧) ^ (r / 2) * q ^ (2 * (r / 2) * (r / 2)) else 0)) =
        (1 - q) * (if r % 2 = 0 then
          (-1 : R⟦X⟧) ^ (r / 2) *
            (q ^ ((r / 2) * (4 * (r / 2) + 3)) + q ^ ((r / 2 + 1) * (4 * (r / 2) + 1)))
        else 0) := by
      intro r
      by_cases hmod : r % 2 = 0
      · rw [ite_eq_left hmod, ite_eq_left hmod]
        set m := r / 2
        rw [show r = 2 * m by omega]
        have hpoch : qPochhammer q q (2 * m) * (1 - q ^ (2 * m + 1)) =
            (1 - q) * qPochhammer (q ^ 2) q (2 * m) := by rw [← qPochhammer_self_succ', qPochhammer_succ', sq]
        have hdiff : 1 - q ^ (2 * (2 * m) + 2) = (1 - q ^ (2 * m + 1)) * (1 + q ^ (2 * m + 1)) := by
          rw [show 2 * (2 * m) + 2 = (2 * m + 1) + (2 * m + 1) by omega, pow_add]; ring
        have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq2 (q := q) (2 * m))
        have hsign : (-(q ^ 2)) ^ (2 * m) = q ^ (4 * m) := by
          rw [show -(q ^ 2) = (-1 : R⟦X⟧) * q ^ 2 by ring, mul_pow, pow_mul (-1 : R⟦X⟧) 2 m,
            neg_one_sq, one_pow, one_mul, ← pow_mul, show 2 * (2 * m) = 4 * m by ring]
        have hexp : 4 * m + (2 * m) * (2 * m - 1) / 2 + 2 * m * m = m * (4 * m + 3) := by
          clear_value m
          cases m with
          | zero => simp
          | succ t =>
            have h2 := two_mul_triPred' (2 * (t + 1))
            rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega] at h2 ⊢
            nlinarith
        rw [hdiff, hsign]
        calc _ = ((qPochhammer q q (2 * m) * (1 - q ^ (2 * m + 1))) *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) q (2 * m)) 1) * (-1 : R⟦X⟧) ^ m *
              (q ^ (4 * m) * q ^ ((2 * m) * (2 * m - 1) / 2) * q ^ (2 * m * m)) *
              (1 + q ^ (2 * m + 1)) := by ring
          _ = (1 - q) * (-1 : R⟦X⟧) ^ m * q ^ (m * (4 * m + 3)) * (1 + q ^ (2 * m + 1)) := by
                rw [hpoch, mul_assoc (1 - q), hinv, mul_one, ← pow_add, ← pow_add, hexp]
          _ = _ := by
                rw [mul_add, mul_one, mul_assoc ((1 - q) * (-1 : R⟦X⟧) ^ m), ← pow_add,
                  show m * (4 * m + 3) + (2 * m + 1) = (m + 1) * (4 * m + 1) by ring]; ring
      · rw [ite_eq_right hmod, ite_eq_right hmod, mul_zero, mul_zero, mul_zero]
    have hord_r : ∀ r d, d < r →
        (if r % 2 = 0 then (-1 : R⟦X⟧) ^ (r / 2) *
          (q ^ ((r / 2) * (4 * (r / 2) + 3)) + q ^ ((r / 2 + 1) * (4 * (r / 2) + 1)))
        else 0).coeff d = 0 := by
      intro r d hd
      by_cases hmod : r % 2 = 0
      · rw [ite_eq_left hmod, mul_add, map_add]
        have : r = 2 * (r / 2) := by omega
        have h1 : d < (r / 2) * (4 * (r / 2) + 3) := by
          cases hm : r / 2 with
          | zero => omega
          | succ t => nlinarith
        rw [coeff_mul_pow_eq_zero_of_lt hq h1, coeff_mul_pow_eq_zero_of_lt hq (by nlinarith), add_zero]
      · rw [ite_eq_right hmod, map_zero]
    rw [psSum_congr hterm_r, psSum_mul_left (1 - q) hord_r, psSum_pair_even_odd' hord_r,
      ← mul_assoc, mul_comm (qPochhammerInf (q ^ 2) q),
      show (1 - q) * qPochhammerInf (q ^ 2) q = qPochhammerInf q q by symm; rw [qPochhammerInf_shift hq, sq]]
    congr 1
    exact psSum_congr fun m ↦ by
      rw [ite_eq_left (by omega : (2 * m) % 2 = 0), ite_eq_right (by omega : (2 * m + 1) % 2 ≠ 0),
        add_zero, show 2 * m / 2 = m by omega]
  rw [hLHS_eq, hRHS_eq] at hlim
  exact (isUnit_qPochhammerInf hq).mul_left_cancel hlim

/-- Catalog ID: LN_p012_pt_02
Lost Notebook p. 12, fifth entry (Rogers false theta series I; Andrews & Berndt, Part II, Ch. 6)
over any commutative ring `R` and any `q` with `q.constantCoeff = 0`:
$$\sum_{n=0}^{\infty} \frac{(-1)^n q^{n(n+1)/2} (-q; q^2)_n (q; q)_n}{(q; q)_{2n+1}}
  = \sum_{n=0}^{\infty} (-1)^n \left(q^{n(4n+1)} + q^{(n+1)(4n+3)}\right).$$ -/
theorem LN_p012_pt_02 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (n * (n + 1) / 2) *
        qPochhammer (-q) (q ^ 2) n * qPochhammer q q n *
        PowerSeries.invOfUnit (qPochhammer q q (2 * n + 1)) 1) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n *
        (q ^ (n * (4 * n + 1)) + q ^ ((n + 1) * (4 * n + 3)))) := by
  have h1q2 : (1 - q ^ 2).constantCoeff = 1 := by simp [hq]
  let P : ℕ → R⟦X⟧ := fun r ↦
    if r % 2 = 0 then (-1 : R⟦X⟧) ^ (r / 2) * q ^ (2 * (r / 2) * (r / 2)) else 0
  have hpair_q2 : IsBaileyPair (q * q) q
      (fun r ↦ (1 - q * q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q * q) 1 * P r)
      (fun n ↦ (1 - q) * qPochhammer (-q) (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer q q (2 * n + 1)) 1) := by
    intro n
    have h := congrArg (PowerSeries.invOfUnit (1 - q ^ 2) 1 * ·) (baileyPair_rogers_q2_q hq n)
    dsimp only at h ⊢
    rw [Finset.mul_sum] at h
    have hL : PowerSeries.invOfUnit (1 - q ^ 2) 1 *
          ((1 - q) * (1 - q ^ 2) * qPochhammer (-q) (q ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer q q (2 * n + 1)) 1) =
        (1 - q) * qPochhammer (-q) (q ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer q q (2 * n + 1)) 1 := by
      linear_combination ((1 - q) * qPochhammer (-q) (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer q q (2 * n + 1)) 1) * invOfUnit_mul_of_eq_one h1q2
    rw [hL] at h
    rw [h, show q * q = q ^ 2 by ring]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [P]
    rw [show q * q ^ (2 * r + 1) = q ^ (2 * r + 2) by rw [← pow_succ']]; ring
  have hlim := bailey_pair_limit_one_param (a := q) (ρ := q) (c := q) (q := q)
    hq hq rfl (isBaileyPair_a_of_a_mul_q (a := q) (q := q) (by simp [hq]) hq hpair_q2)
  have hexp_k : ∀ k : ℕ, k + k * (k - 1) / 2 = k * (k + 1) / 2 := fun k ↦ by
    have h1 := two_mul_triPred' k; have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel] at h1 ⊢; nlinarith
  have hLHS_ord : ∀ k d, d < k →
      ((-1 : R⟦X⟧) ^ k * q ^ (k * (k + 1) / 2) * qPochhammer (-q) (q ^ 2) k * qPochhammer q q k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1).coeff d = 0 := fun k d hd ↦ by
    have hle : k ≤ k * (k + 1) / 2 := by
      cases k with
      | zero => simp
      | succ m =>
        have : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
        omega
    rw [show (-1 : R⟦X⟧) ^ k * q ^ (k * (k + 1) / 2) * qPochhammer (-q) (q ^ 2) k *
        qPochhammer q q k * PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1 =
      ((-1 : R⟦X⟧) ^ k * qPochhammer (-q) (q ^ 2) k * qPochhammer q q k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1) * q ^ (k * (k + 1) / 2) by ring]
    exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
  have hLHS_eq :
      qPochhammerInf (q * q) q *
          psSum (fun k ↦ qPochhammer q q k * (-q) ^ k * q ^ (k * (k - 1) / 2) *
            ((1 - q) * qPochhammer (-q) (q ^ 2) k *
              PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1)) =
      qPochhammerInf q q *
        psSum (fun k ↦ (-1 : R⟦X⟧) ^ k * q ^ (k * (k + 1) / 2) *
          qPochhammer (-q) (q ^ 2) k * qPochhammer q q k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1) := by
    have hsum : psSum (fun k ↦ qPochhammer q q k * (-q) ^ k * q ^ (k * (k - 1) / 2) *
          ((1 - q) * qPochhammer (-q) (q ^ 2) k *
            PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1)) =
        (1 - q) *
          psSum (fun k ↦ (-1 : R⟦X⟧) ^ k * q ^ (k * (k + 1) / 2) *
            qPochhammer (-q) (q ^ 2) k * qPochhammer q q k *
            PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1) := by
      rw [← psSum_mul_left (1 - q) hLHS_ord]
      refine psSum_congr fun k ↦ ?_
      rw [show (-q) ^ k = (-1 : R⟦X⟧) ^ k * q ^ k by rw [show -q = (-1 : R⟦X⟧) * q by ring, mul_pow]]
      calc _ = (1 - q) * ((-1 : R⟦X⟧) ^ k * (q ^ k * q ^ (k * (k - 1) / 2)) *
            qPochhammer (-q) (q ^ 2) k * qPochhammer q q k *
            PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1)) 1) := by ring
        _ = _ := by rw [← pow_add, hexp_k k]
    rw [hsum, ← mul_assoc, mul_comm (qPochhammerInf (q * q) q), ← qPochhammerInf_shift hq]
  have hRHS_eq :
      psSum (fun r ↦ qPochhammer q q r * (-q) ^ r * q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q r) 1 *
          (P r - if r = 0 then 0 else q * q ^ (2 * r - 1) * P (r - 1))) =
      psSum (fun m ↦ (-1 : R⟦X⟧) ^ m *
        (q ^ (m * (4 * m + 1)) + q ^ ((m + 1) * (4 * m + 3)))) := by
    have hterm_r : ∀ r : ℕ,
        qPochhammer q q r * (-q) ^ r * q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q r) 1 *
          (P r - if r = 0 then 0 else q * q ^ (2 * r - 1) * P (r - 1)) =
        if r % 2 = 0 then (-1 : R⟦X⟧) ^ (r / 2) * q ^ ((r / 2) * (4 * (r / 2) + 1))
        else (-1 : R⟦X⟧) ^ (r / 2) * q ^ ((r / 2 + 1) * (4 * (r / 2) + 3)) := by
      intro r
      have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq (q := q) r)
      have hcancel : qPochhammer q q r * (-q) ^ r * q ^ (r * (r - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q r) 1 = (-1 : R⟦X⟧) ^ r * q ^ (r * (r + 1) / 2) := by
        rw [show (-q) ^ r = (-1 : R⟦X⟧) ^ r * q ^ r by rw [show -q = (-1 : R⟦X⟧) * q by ring, mul_pow]]
        calc _ = (qPochhammer q q r * PowerSeries.invOfUnit (qPochhammer q q r) 1) *
              (-1 : R⟦X⟧) ^ r * (q ^ r * q ^ (r * (r - 1) / 2)) := by ring
          _ = _ := by rw [hinv, one_mul, ← pow_add, hexp_k r]
      rw [hcancel]
      by_cases hmod : r % 2 = 0
      · rw [ite_eq_left hmod]; set m := r / 2; rw [show r = 2 * m by omega]
        have hPm : P (2 * m) = (-1 : R⟦X⟧) ^ m * q ^ (2 * m * m) := by
          dsimp only [P]; rw [ite_eq_left (by omega : (2 * m) % 2 = 0), show 2 * m / 2 = m by omega]
        have hprev : (if 2 * m = 0 then 0 else q * q ^ (2 * (2 * m) - 1) * P (2 * m - 1)) = 0 := by
          by_cases hm0 : m = 0
          · rw [hm0]; simp
          · rw [ite_eq_right (by omega)]; dsimp only [P]
            rw [ite_eq_right (by omega : (2 * m - 1) % 2 ≠ 0), mul_zero]
        have hexp : (2 * m) * (2 * m + 1) / 2 + 2 * m * m = m * (4 * m + 1) := by
          rw [show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
            Nat.mul_div_cancel_left _ (by decide)]; ring
        rw [hPm, hprev, sub_zero, pow_mul (-1 : R⟦X⟧) 2 m, neg_one_sq, one_pow, one_mul,
          mul_left_comm, ← pow_add, hexp]
      · rw [ite_eq_right hmod]; set m := r / 2; rw [show r = 2 * m + 1 by omega]
        have hPm : P (2 * m + 1) = 0 := by dsimp only [P]; rw [ite_eq_right (by omega : (2 * m + 1) % 2 ≠ 0)]
        have hprev : (if 2 * m + 1 = 0 then 0 else
              q * q ^ (2 * (2 * m + 1) - 1) * P (2 * m + 1 - 1)) =
            (-1 : R⟦X⟧) ^ m * q ^ (2 * m * m + 4 * m + 2) := by
          rw [ite_eq_right (by omega), Nat.add_sub_cancel]; dsimp only [P]
          rw [ite_eq_left (by omega : (2 * m) % 2 = 0), show 2 * m / 2 = m by omega,
            show 2 * (2 * m + 1) - 1 = 4 * m + 1 by omega, ← pow_succ', mul_left_comm, ← pow_add,
            show 4 * m + 1 + 1 + 2 * m * m = 2 * m * m + 4 * m + 2 by ring]
        have hsign : (-1 : R⟦X⟧) ^ (2 * m + 1) = -1 := by
          rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring
        have hexp : (2 * m + 1) * (2 * m + 1 + 1) / 2 + (2 * m * m + 4 * m + 2) =
            (m + 1) * (4 * m + 3) := by
          rw [show (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) by ring,
            Nat.mul_div_cancel_left _ (by decide)]; ring
        rw [hPm, hprev, zero_sub, hsign, neg_one_mul, neg_mul_neg, mul_left_comm, ← pow_add, hexp]
    have hord_r : ∀ r d, d < r →
        (if r % 2 = 0 then (-1 : R⟦X⟧) ^ (r / 2) * q ^ ((r / 2) * (4 * (r / 2) + 1))
        else (-1 : R⟦X⟧) ^ (r / 2) * q ^ ((r / 2 + 1) * (4 * (r / 2) + 3))).coeff d = 0 := by
      intro r d hd
      by_cases hmod : r % 2 = 0
      · rw [ite_eq_left hmod]
        have : r = 2 * (r / 2) := by omega
        have h1 : d < (r / 2) * (4 * (r / 2) + 1) := by
          cases hm : r / 2 with
          | zero => omega
          | succ t => nlinarith
        exact coeff_mul_pow_eq_zero_of_lt hq h1
      · rw [ite_eq_right hmod]
        have : r = 2 * (r / 2) + 1 := by omega
        exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
    rw [psSum_congr hterm_r, psSum_pair_even_odd' hord_r]
    exact psSum_congr fun m ↦ by
      rw [ite_eq_left (by omega : (2 * m) % 2 = 0), ite_eq_right (by omega : (2 * m + 1) % 2 ≠ 0),
        show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, ← mul_add]
  rw [hLHS_eq, hRHS_eq] at hlim
  exact (isUnit_qPochhammerInf hq).mul_left_cancel hlim

end BookP12Entries0203

end LostNotebook.Wave3.PartialThetaExtra
