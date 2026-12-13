/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.AppellForms
public import LostNotebook.ContinuedFractions.RogersRamanujanCF.Modular

/-!
# `LSQ` Sign Substitution `lsNeg`, `PowerSeries.map` Helpers, and Level-5 Watson/Piece-A Lemmas

Provides:
1. `lsNeg : LSQ →+* LSQ` (the sign substitution `q ↦ -q` on `LSQ = HahnSeries ℤ ℚ`) together
   with its action on `qPow`, `toLSQ`, `jTheta`, and `appellM`, plus `PowerSeries.map` lemmas for
   `phi10`, `psi10`, `X10`, and `chi10`.
2. Level-5 Watson & Euler-product lemmas (`watson_G_Hm`, `watson_Gm_H`, `watson_G_G4_sum`,
   `watson_H_H4_diff`, `miracle5_int`, `miracle6_int`, `piece5A_lsq`) shared across
   `Theta56.lean` and `Identities56.lean`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.HickersonG
open LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: `LSQ` Sign Substitution `lsNeg` (`q ↦ -q`) and `PowerSeries.map` Helpers -/

/-- Ring homomorphism `q ↦ -q` on `LSQ = HahnSeries ℤ ℚ`. -/
noncomputable def lsNeg : LSQ →+* LSQ where
  toFun f :=
    { coeff := fun d ↦ if Even d then f.coeff d else -f.coeff d
      isPWO_support' := f.isPWO_support'.mono fun d hd ↦ by
        simp only [Function.mem_support, ne_eq] at hd ⊢
        intro h0; apply hd; split_ifs <;> simp [h0] }
  map_one' := by
    ext d
    change (if Even d then (1 : LSQ).coeff d else -(1 : LSQ).coeff d) = (1 : LSQ).coeff d
    by_cases hd : d = 0
    · subst hd; simp
    · simp [HahnSeries.coeff_one, hd]
  map_mul' f g := by
    let nf : LSQ :=
      { coeff := fun k ↦ if Even k then f.coeff k else -f.coeff k
        isPWO_support' := f.isPWO_support'.mono fun k hk ↦ by
          simp only [Function.mem_support, ne_eq] at hk ⊢
          intro h0; apply hk; split_ifs <;> simp [h0] }
    let ng : LSQ :=
      { coeff := fun k ↦ if Even k then g.coeff k else -g.coeff k
        isPWO_support' := g.isPWO_support'.mono fun k hk ↦ by
          simp only [Function.mem_support, ne_eq] at hk ⊢
          intro h0; apply hk; split_ifs <;> simp [h0] }
    ext d
    change (if Even d then (f * g).coeff d else -(f * g).coeff d) = (nf * ng).coeff d
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul]
    have hpar : ∀ a b : ℤ,
        (if Even (a + b) then (1 : ℚ) else -1) =
          (if Even a then (1 : ℚ) else -1) * (if Even b then (1 : ℚ) else -1) := fun a b ↦ by
      by_cases ha : Even a <;> by_cases hb : Even b
      · have hab : Even (a + b) := ha.add hb
        simp [ha, hb, hab]
      · have hab : ¬ Even (a + b) := by rw [Int.even_add]; tauto
        simp [ha, hb, hab]
      · have hab : ¬ Even (a + b) := by rw [Int.even_add]; tauto
        simp [ha, hb, hab]
      · have hab : Even (a + b) := by rw [Int.even_add]; tauto
        simp [ha, hb, hab]
    have hsupp_f : nf.support = f.support := by
      ext x; simp only [HahnSeries.mem_support, nf, ne_eq]; split_ifs <;> simp
    have hsupp_g : ng.support = g.support := by
      ext x; simp only [HahnSeries.mem_support, ng, ne_eq]; split_ifs <;> simp
    have hset : Finset.antidiagonal nf.isPWO_support ng.isPWO_support d =
        Finset.antidiagonal f.isPWO_support g.isPWO_support d := by
      ext x; simp only [Finset.mem_antidiagonal, hsupp_f, hsupp_g]
    rw [hset]
    have hfac : (if Even d then
        ∑ x ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support d, f.coeff x.1 * g.coeff x.2
      else
        -∑ x ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support d, f.coeff x.1 * g.coeff x.2) =
        ∑ x ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support d,
          (if Even d then (1 : ℚ) else -1) * (f.coeff x.1 * g.coeff x.2) := by
      rw [← Finset.mul_sum]; split_ifs <;> ring
    rw [hfac]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' : x.1 + x.2 = d := (Finset.mem_antidiagonal.mp hx).2.2
    rw [← hx', hpar x.1 x.2]
    change (if Even x.1 then (1 : ℚ) else -1) * (if Even x.2 then (1 : ℚ) else -1) *
        (f.coeff x.1 * g.coeff x.2) =
      (if Even x.1 then f.coeff x.1 else -f.coeff x.1) *
        (if Even x.2 then g.coeff x.2 else -g.coeff x.2)
    by_cases h1 : Even x.1 <;> by_cases h2 : Even x.2 <;> simp [h1, h2]
  map_zero' := by
    ext d; change (if Even d then (0 : ℚ) else -(0 : ℚ)) = 0; split_ifs <;> simp
  map_add' f g := by
    ext d
    change (if Even d then f.coeff d + g.coeff d else -(f.coeff d + g.coeff d)) =
      (if Even d then f.coeff d else -f.coeff d) + (if Even d then g.coeff d else -g.coeff d)
    split_ifs <;> ring

lemma coeff_lsNeg (f : LSQ) (d : ℤ) :
    (lsNeg f).coeff d = if Even d then f.coeff d else -f.coeff d := rfl

lemma lsNeg_zC (c : ℤ) : lsNeg (zC c) = zC c := by
  ext d; rw [coeff_lsNeg]
  by_cases hd : d = 0
  · subst hd; simp
  · have hc : (zC c).coeff d = 0 := by
      unfold zC; rw [HahnSeries.coeff_single_of_ne hd]
    rw [hc]; split_ifs <;> simp

lemma lsNeg_zSignPow (s a : ℤ) : lsNeg (zSignPow s a) = zSignPow s a := by
  unfold zSignPow; split_ifs <;> simp [lsNeg_zC]

lemma lsNeg_qPow (a : ℤ) : lsNeg (qPow a) = zSignPow (-1) a * qPow a := by
  ext d
  rw [coeff_lsNeg, coeff_zSignPow_mul, coeff_qPow]
  by_cases h : a = d
  · subst h
    simp only [↓reduceIte, mul_one]
    by_cases he : Even a
    · have hm : a % 2 = 0 := Int.even_iff.mp he
      simp [he, hm]
    · have hm : a % 2 ≠ 0 := fun h0 ↦ he (Int.even_iff.mpr h0)
      simp [he, hm]
  · simp [h]

lemma lsNeg_toLSQ (f : ℤ⟦X⟧) : lsNeg (toLSQ f) = toLSQ (negSubst ℤ f) := by
  ext d; rw [coeff_lsNeg]
  cases d with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, coeff_toLSQ_ofNat, coeff_negSubst]
    have hev : Even (n : ℤ) ↔ Even n := Int.even_natCast n
    by_cases h : Even n
    · rw [ite_eq_left (hev.mpr h), h.neg_one_pow, one_mul]
    · rw [ite_eq_right (mt hev.mp h), (Nat.not_even_iff_odd.mp h).neg_one_pow, neg_one_mul, Int.cast_neg]
  | negSucc m =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero m), coeff_toLSQ_neg _ (Int.negSucc_lt_zero m)]
    split_ifs <;> simp

lemma isSummableLS_lsNeg {f : ℤ → LSQ} (hf : IsSummableLS f) :
    IsSummableLS (fun n ↦ lsNeg (f n)) := by
  rcases hf with ⟨⟨B, hB⟩, hfin⟩
  refine ⟨⟨B, fun n d hd ↦ ?_⟩, fun d ↦ ?_⟩
  · rw [coeff_lsNeg, hB n d hd]; split_ifs <;> simp
  · obtain ⟨M, hM⟩ := hfin d
    exact ⟨M, fun n hn ↦ by rw [coeff_lsNeg, hM n hn]; split_ifs <;> simp⟩

lemma lsNeg_lsSum {f : ℤ → LSQ} (hf : IsSummableLS f) :
    lsNeg (lsSum f hf) = lsSum (fun n ↦ lsNeg (f n)) (isSummableLS_lsNeg hf) := by
  ext d
  obtain ⟨M, hM⟩ := hf.2 d
  have hM' : ∀ n : ℤ, M < n.natAbs → (lsNeg (f n)).coeff d = 0 := fun n hn ↦ by
    rw [coeff_lsNeg, hM n hn]; split_ifs <;> simp
  rw [coeff_lsNeg, coeff_lsSum_eq_Icc hf hM, coeff_lsSum_eq_Icc (isSummableLS_lsNeg hf) hM']
  split_ifs with he
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [coeff_lsNeg, ite_eq_left he]
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [coeff_lsNeg, ite_eq_right he]

private lemma zSignPow_neg_one_eq (a : ℤ) :
    zSignPow (-1) a = if Even a then 1 else -1 := by
  unfold zSignPow
  by_cases ha : Even a
  · have hm : a % 2 = 0 := Int.even_iff.mp ha
    simp [ha, hm]
  · have hm : a % 2 ≠ 0 := fun h0 ↦ ha (Int.even_iff.mpr h0)
    simp [ha, hm, zC_neg, zC_one]

lemma lsNeg_invOneSub {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) :
    lsNeg (invOneSub s a) = invOneSub (if Even a then s else -s) a := by
  have hs' : (if Even a then s else -s) ^ 2 = 1 := by
    split_ifs <;> [exact hs; (rw [neg_sq]; exact hs)]
  by_cases h0 : s = 1 ∧ a = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have he0 : Even (0 : ℤ) := ⟨0, rfl⟩
    rw [ite_eq_left he0]
    unfold invOneSub; simp
  · have hnd' : ¬ ((if Even a then s else -s) = 1 ∧ a = 0) := by
      intro ⟨h1, h2⟩
      subst h2
      have he0 : Even (0 : ℤ) := ⟨0, rfl⟩
      rw [ite_eq_left he0] at h1
      exact h0 ⟨h1, rfl⟩
    have h1 := congrArg lsNeg (mul_invOneSub hs a h0)
    rw [map_mul, map_sub, map_one, map_mul, lsNeg_zC, lsNeg_qPow] at h1
    have hsign : zC s * zSignPow (-1) a = zC (if Even a then s else -s) := by
      rw [zSignPow_neg_one_eq]; split_ifs <;> simp [zC_neg]
    have hmul : (1 - zC (if Even a then s else -s) * qPow a) * lsNeg (invOneSub s a) = 1 := by
      simpa only [mul_assoc, ← mul_assoc (zC s), hsign] using h1
    have hne : (1 - zC (if Even a then s else -s) * qPow a) ≠ 0 := by
      intro hz
      have := congrArg (· * invOneSub (if Even a then s else -s) a) hz
      rw [zero_mul, mul_invOneSub hs' a hnd'] at this
      exact one_ne_zero this
    exact mul_left_cancel₀ hne (hmul.trans (mul_invOneSub hs' a hnd').symm)

private lemma zSignPow_mul_neg_one_jExp (s a K n : ℤ) :
    zSignPow (-s) n * zSignPow (-1) (jExp (K + K) a n) =
      zSignPow (-(if Even a then s else -s)) n := by
  have hpar : Even (jExp (K + K) a n) ↔ Even (a * n) := by
    unfold jExp
    have : (K + K) * (n * (n - 1) / 2) = 2 * (K * (n * (n - 1) / 2)) := by ring
    rw [this, Int.even_add]; simp
  rw [zSignPow_neg_one_eq]
  unfold zSignPow
  by_cases ha : Even a <;> by_cases hn : Even n
  · have hm : n % 2 = 0 := Int.even_iff.mp hn
    simp [hm, hpar.mpr (ha.mul_right n)]
  · have hm : n % 2 ≠ 0 := fun h0 ↦ hn (Int.even_iff.mpr h0)
    simp [ha, hm, hpar.mpr (ha.mul_right n)]
  · have hm : n % 2 = 0 := Int.even_iff.mp hn
    simp [hm, hpar.mpr (hn.mul_left a)]
  · have hm : n % 2 ≠ 0 := fun h0 ↦ hn (Int.even_iff.mpr h0)
    have hnot : ¬ Even (a * n) := by rw [Int.even_mul]; tauto
    simp [ha, hm, mt hpar.mp hnot, zC_neg]

lemma lsNeg_jTheta {s : ℤ} (_hs : s ^ 2 = 1) (a Q : ℤ) (hQ : 0 < Q) (hQe : Even Q) :
    lsNeg (jTheta s a Q hQ) = jTheta (if Even a then s else -s) a Q hQ := by
  unfold jTheta
  rw [lsNeg_lsSum]
  refine lsSum_congr _ _ fun n ↦ ?_
  rw [map_mul, lsNeg_zSignPow, lsNeg_qPow]
  obtain ⟨K, rfl⟩ := hQe
  calc zSignPow (-s) n * (zSignPow (-1) (jExp (K + K) a n) * qPow (jExp (K + K) a n))
      = (zSignPow (-s) n * zSignPow (-1) (jExp (K + K) a n)) * qPow (jExp (K + K) a n) := by ring
    _ = _ := by rw [zSignPow_mul_neg_one_jExp]

lemma lsNeg_appellM {sx : ℤ} (hsx : sx ^ 2 = 1) (ax Q : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) (hQ : 0 < Q) (hQe : Even Q) :
    lsNeg (appellM hsx ax Q hsz az hQ) =
      appellM (by split_ifs <;> [exact hsx; (rw [neg_sq]; exact hsx)] :
          (if Even ax then sx else -sx) ^ 2 = 1)
        ax Q
        (by split_ifs <;> [exact hsz; (rw [neg_sq]; exact hsz)] :
          (if Even az then sz else -sz) ^ 2 = 1)
        az hQ := by
  unfold appellM
  rw [lsNeg_lsSum]
  refine lsSum_congr _ _ fun r ↦ ?_
  have hsxz : (sx * sz) ^ 2 = 1 := by
    calc (sx * sz) ^ 2 = sx ^ 2 * sz ^ 2 := by ring
      _ = 1 := by rw [hsx, hsz, mul_one]
  rw [map_mul, map_mul, lsNeg_zSignPow, lsNeg_qPow, lsNeg_invOneSub hsxz]
  obtain ⟨K, rfl⟩ := hQe
  have hpar_a : Even (ax + az + (K + K) * (r - 1)) ↔ Even (ax + az) := by
    have : (K + K) * (r - 1) = 2 * (K * (r - 1)) := by ring
    rw [this, Int.even_add]; simp
  have hsign2 : (if Even (ax + az + (K + K) * (r - 1)) then sx * sz else -(sx * sz)) =
      (if Even ax then sx else -sx) * (if Even az then sz else -sz) := by
    by_cases hax : Even ax <;> by_cases haz : Even az
    · have h : Even (ax + az + (K + K) * (r - 1)) := hpar_a.mpr (hax.add haz)
      simp [hax, haz, h]
    · have h : ¬ Even (ax + az + (K + K) * (r - 1)) := by rw [hpar_a, Int.even_add]; tauto
      simp [hax, haz, h]
    · have h : ¬ Even (ax + az + (K + K) * (r - 1)) := by rw [hpar_a, Int.even_add]; tauto
      simp [hax, haz, h]
    · have h : Even (ax + az + (K + K) * (r - 1)) := by rw [hpar_a, Int.even_add]; tauto
      simp [hax, haz, h]
  rw [hsign2]
  calc zSignPow (-sz) r * (zSignPow (-1) (jExp (K + K) az r) * qPow (jExp (K + K) az r)) *
        invOneSub ((if Even ax then sx else -sx) * (if Even az then sz else -sz))
          (ax + az + (K + K) * (r - 1))
      = (zSignPow (-sz) r * zSignPow (-1) (jExp (K + K) az r)) * qPow (jExp (K + K) az r) *
        invOneSub ((if Even ax then sx else -sx) * (if Even az then sz else -sz))
          (ax + az + (K + K) * (r - 1)) := by ring
    _ = _ := by rw [zSignPow_mul_neg_one_jExp]

lemma map_phi10 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (phi10 R) = phi10 S := by
  unfold phi10
  rw [map_psSum]
  refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (n + 1)
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

lemma map_psi10 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (psi10 R) = psi10 S := by
  unfold psi10
  rw [map_psSum]
  refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (n + 1)
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

lemma map_X10 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (X10 R) = X10 S := by
  unfold X10
  rw [map_psSum]
  refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (-X : R⟦X⟧) X (2 * n)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) (2 * n)
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

lemma map_chi10 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (chi10 R) = chi10 S := by
  unfold chi10
  rw [map_psSum]
  refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) (2 * n + 1)
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

/-! ### Section 2: Level-5 Watson & Euler-Product Identities (`miracle5/6`, `piece5A`) -/

lemma toLSQ_eulerProd_ne_zero : toLSQ (eulerProd ℤ) ≠ 0 := by
  rw [← eulerProdPow_one ℤ]
  exact toLSQ_eulerProdPow_ne_zero 1 (by decide)

lemma negSubst_phi_mul_euler_expand (k : ℕ) (hk : k ≠ 0) :
    (negSubst ℤ (ramanujanPhi ℤ)).expand k hk * eulerProdPow ℤ (2 * k) =
      (eulerProdPow ℤ k) ^ 2 := by
  have h := congrArg (PowerSeries.expand k hk) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
  simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := k) (by decide) hk,
    ← eulerProdPow_eq_expand ℤ hk] using h

lemma psi_mul_euler_expand (k : ℕ) (hk : k ≠ 0) :
    eulerProdPow ℤ k * (ramanujanPsi ℤ).expand k hk = (eulerProdPow ℤ (2 * k)) ^ 2 := by
  have h := congrArg (PowerSeries.expand k hk) (ramanujanPsi_mul_eulerProd ℤ)
  simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := k) (by decide) hk,
    ← eulerProdPow_eq_expand ℤ hk] using h

lemma negSubst_eulerProdPow_even (k : ℕ) (hk : k ≠ 0) (he : Even k) :
    negSubst ℤ (eulerProdPow ℤ k) = eulerProdPow ℤ k := by
  rw [eulerProdPow_eq_expand ℤ hk]
  exact negSubst_expand_even ℤ hk he (eulerProd ℤ)

private lemma watson_psi_sum :
    eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ) =
      2 * (ramanujanPsi ℤ).expand 2 (by decide) := by
  have hid1 := LN_p237_id01_cleared ℤ
  have hid2 := LN_p237_id02_cleared ℤ
  have hu : IsUnit (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2) :=
    ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2
  apply hu.mul_left_cancel
  calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
          (eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ))
      = eulerProdPow ℤ 2 * (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
          (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ)) := by ring
    _ = eulerProdPow ℤ 2 * 2 := by rw [hid1]
    _ = 2 * eulerProdPow ℤ 2 := by ring
    _ = ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
          (2 * (ramanujanPsi ℤ).expand 2 (by decide)) := by linear_combination -hid2

lemma watson_G_Hm :
    eulerProdPow ℤ 2 * rogersG ℤ * negSubst ℤ (rogersH ℤ) =
      (ramanujanPsi ℤ).expand 2 (by decide) + X * (ramanujanPsi ℤ).expand 10 (by decide) := by
  refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
  have h1 := watson_psi_sum
  have h2 := LN_p237_id03_cleared ℤ
  simp only [Int.cast_ofNat]
  linear_combination h1 + h2

lemma watson_Gm_H :
    eulerProdPow ℤ 2 * negSubst ℤ (rogersG ℤ) * rogersH ℤ =
      (ramanujanPsi ℤ).expand 2 (by decide) - X * (ramanujanPsi ℤ).expand 10 (by decide) := by
  refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
  have h1 := watson_psi_sum
  have h2 := LN_p237_id03_cleared ℤ
  simp only [Int.cast_ofNat]
  linear_combination h1 - h2

lemma watson_G_G4_sum :
    2 * eulerProdPow ℤ 2 * rogersG ℤ * (rogersG ℤ).expand 4 (by decide) =
      ramanujanPhi ℤ + (ramanujanPhi ℤ).expand 5 (by decide) := by
  have h1 : eulerProdPow ℤ 2 * (rogersG ℤ * (rogersG ℤ).expand 4 (by decide) +
      X * (rogersH ℤ * (rogersH ℤ).expand 4 (by decide))) = ramanujanPhi ℤ := by
    rw [LN_p236_id02 ℤ, LN_p236_id03_cleared ℤ]
  have h2 := LN_p236_id04_cleared ℤ
  linear_combination h1 + h2

lemma watson_H_H4_diff :
    2 * X * eulerProdPow ℤ 2 * rogersH ℤ * (rogersH ℤ).expand 4 (by decide) =
      ramanujanPhi ℤ - (ramanujanPhi ℤ).expand 5 (by decide) := by
  have h1 : eulerProdPow ℤ 2 * (rogersG ℤ * (rogersG ℤ).expand 4 (by decide) +
      X * (rogersH ℤ * (rogersH ℤ).expand 4 (by decide))) = ramanujanPhi ℤ := by
    rw [LN_p236_id02 ℤ, LN_p236_id03_cleared ℤ]
  have h2 := LN_p236_id04_cleared ℤ
  linear_combination h1 - h2

private lemma negSubst_fTheta_local (a b : ℤ⟦X⟧) :
    negSubst ℤ (fTheta a b) = fTheta (negSubst ℤ a) (negSubst ℤ b) := by
  unfold fTheta
  rw [map_mul, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf,
    negSubst_qPochhammerInf, map_neg, map_neg, map_mul]

private lemma euler_neg_prod_phi :
    eulerProd ℤ * negSubst ℤ (eulerProd ℤ) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 2 := by
  have h1 := eulerProd_mul_negSubst_eulerProd ℤ
  have h2 := negSubst_phi_mul_euler_expand 2 (by decide)
  apply (isUnit_eulerProdPow ℤ (k := 4) (by decide)).mul_right_cancel
  calc eulerProd ℤ * negSubst ℤ (eulerProd ℤ) * eulerProdPow ℤ 4
      = (eulerProdPow ℤ 2) ^ 3 := h1
    _ = (eulerProdPow ℤ 2) ^ 2 * eulerProdPow ℤ 2 := by ring
    _ = ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4) *
          eulerProdPow ℤ 2 := by rw [← h2]
    _ = _ := by ring

/-- `f(-q⁴, -q⁶) f(q², -q⁸) = φ(-q⁴) (ψ(q⁴) + q² ψ(q²⁰))` in `ℤ⟦X⟧`. -/
lemma miracle5_int :
    fTheta (-(X : ℤ⟦X⟧) ^ 4) (-(X : ℤ⟦X⟧) ^ 6) * fTheta ((X : ℤ⟦X⟧) ^ 2) (-(X : ℤ⟦X⟧) ^ 8) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide) *
        ((ramanujanPsi ℤ).expand 4 (by decide) + X ^ 2 * (ramanujanPsi ℤ).expand 20 (by decide)) := by
  have h1 : fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X : ℤ⟦X⟧) ^ 3) * fTheta (X : ℤ⟦X⟧) (-(X : ℤ⟦X⟧) ^ 4) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
        ((ramanujanPsi ℤ).expand 2 (by decide) + X * (ramanujanPsi ℤ).expand 10 (by decide)) := by
    have h23 := fTheta_neg_two_three ℤ
    have h14n := congrArg (negSubst ℤ) (fTheta_neg_one_four ℤ)
    rw [negSubst_fTheta_local, map_mul, map_neg, map_neg, negSubst_X, map_pow, negSubst_X,
      neg_neg, show (-(X : ℤ⟦X⟧)) ^ 4 = X ^ 4 by ring] at h14n
    rw [h23, h14n]
    calc eulerProd ℤ * rogersG ℤ * (negSubst ℤ (eulerProd ℤ) * negSubst ℤ (rogersH ℤ))
        = (eulerProd ℤ * negSubst ℤ (eulerProd ℤ)) * (rogersG ℤ * negSubst ℤ (rogersH ℤ)) := by ring
      _ = ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 2) *
            (rogersG ℤ * negSubst ℤ (rogersH ℤ)) := by rw [euler_neg_prod_phi]
      _ = (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
            (eulerProdPow ℤ 2 * rogersG ℤ * negSubst ℤ (rogersH ℤ)) := by ring
      _ = _ := by rw [watson_G_Hm]
  have h2 := congrArg (PowerSeries.expand 2 (by decide)) h1
  rw [map_mul, map_mul, map_add, map_mul, PowerSeries.expand_X,
    expand_fTheta ℤ (by decide) (by simp), expand_fTheta ℤ (by decide) (by simp),
    expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
    expand_expand_eq ℤ (by decide) (by decide)] at h2
  simp only [map_neg, map_pow, PowerSeries.expand_X] at h2
  rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
    show ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 6 by rw [← pow_mul],
    show ((X : ℤ⟦X⟧) ^ 2) ^ 4 = X ^ 8 by rw [← pow_mul]] at h2
  exact h2

/-- `f(-q², -q⁸) f(-q⁴, q⁶) = φ(-q⁴) (ψ(q⁴) - q² ψ(q²⁰))` in `ℤ⟦X⟧`. -/
lemma miracle6_int :
    fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X : ℤ⟦X⟧) ^ 8) * fTheta (-(X : ℤ⟦X⟧) ^ 4) ((X : ℤ⟦X⟧) ^ 6) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide) *
        ((ramanujanPsi ℤ).expand 4 (by decide) - X ^ 2 * (ramanujanPsi ℤ).expand 20 (by decide)) := by
  have h1 : fTheta (-X : ℤ⟦X⟧) (-(X : ℤ⟦X⟧) ^ 4) * fTheta (-(X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 3) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
        ((ramanujanPsi ℤ).expand 2 (by decide) - X * (ramanujanPsi ℤ).expand 10 (by decide)) := by
    have h14 := fTheta_neg_one_four ℤ
    have h23n := congrArg (negSubst ℤ) (fTheta_neg_two_three ℤ)
    rw [negSubst_fTheta_local, map_mul, map_neg, map_neg, map_pow, map_pow, negSubst_X,
      show (-(X : ℤ⟦X⟧)) ^ 2 = X ^ 2 by ring, show (-(X : ℤ⟦X⟧)) ^ 3 = -(X ^ 3) by ring,
      neg_neg] at h23n
    rw [h14, h23n]
    calc eulerProd ℤ * rogersH ℤ * (negSubst ℤ (eulerProd ℤ) * negSubst ℤ (rogersG ℤ))
        = (eulerProd ℤ * negSubst ℤ (eulerProd ℤ)) * (negSubst ℤ (rogersG ℤ) * rogersH ℤ) := by ring
      _ = ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 2) *
            (negSubst ℤ (rogersG ℤ) * rogersH ℤ) := by rw [euler_neg_prod_phi]
      _ = (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
            (eulerProdPow ℤ 2 * negSubst ℤ (rogersG ℤ) * rogersH ℤ) := by ring
      _ = _ := by rw [watson_Gm_H]
  have h2 := congrArg (PowerSeries.expand 2 (by decide)) h1
  rw [map_mul, map_mul, map_sub, map_mul, PowerSeries.expand_X,
    expand_fTheta ℤ (by decide) (by simp), expand_fTheta ℤ (by decide) (by simp),
    expand_expand_eq ℤ (by decide) (by decide), expand_expand_eq ℤ (by decide) (by decide),
    expand_expand_eq ℤ (by decide) (by decide)] at h2
  simp only [map_neg, map_pow, PowerSeries.expand_X] at h2
  rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
    show ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 6 by rw [← pow_mul],
    show ((X : ℤ⟦X⟧) ^ 2) ^ 4 = X ^ 8 by rw [← pow_mul]] at h2
  exact h2

private lemma psi_sq_sub_X_psi5_sq_int :
    eulerProd ℤ * eulerProdPow ℤ 10 *
        ((ramanujanPsi ℤ) ^ 2 - X * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2) =
      eulerProdPow ℤ 2 * (eulerProdPow ℤ 5) ^ 3 := by
  have hprod : (eulerProdPow ℤ 2) ^ 2 * (rogersG ℤ * rogersH ℤ) *
      (negSubst ℤ (rogersG ℤ) * negSubst ℤ (rogersH ℤ)) =
      ((ramanujanPsi ℤ).expand 2 (by decide)) ^ 2 -
        X ^ 2 * ((ramanujanPsi ℤ).expand 10 (by decide)) ^ 2 := by
    calc (eulerProdPow ℤ 2) ^ 2 * (rogersG ℤ * rogersH ℤ) *
            (negSubst ℤ (rogersG ℤ) * negSubst ℤ (rogersH ℤ))
        = (eulerProdPow ℤ 2 * rogersG ℤ * negSubst ℤ (rogersH ℤ)) *
            (eulerProdPow ℤ 2 * negSubst ℤ (rogersG ℤ) * rogersH ℤ) := by ring
      _ = _ := by rw [watson_G_Hm, watson_Gm_H]; ring
  have hGH1 := rogersG_mul_rogersH_mul_eulerProd ℤ
  have hGHm : negSubst ℤ (rogersG ℤ) * negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ) =
      negSubst ℤ (eulerProdPow ℤ 5) := by
    simpa only [map_mul] using congrArg (negSubst ℤ) hGH1
  have hf1m := eulerProd_mul_negSubst_eulerProd ℤ
  have hf5m : eulerProdPow ℤ 5 * negSubst ℤ (eulerProdPow ℤ 5) * eulerProdPow ℤ 20 =
      (eulerProdPow ℤ 10) ^ 3 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hf1m
    have hfm5 : (negSubst ℤ (eulerProd ℤ)).expand 5 (by decide) = negSubst ℤ (eulerProdPow ℤ 5) := by
      rw [eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
      exact (negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩ _).symm
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 4) (n := 5) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide), hfm5] using h
  have hexp2 : eulerProdPow ℤ 2 * eulerProdPow ℤ 20 *
      (((ramanujanPsi ℤ).expand 2 (by decide)) ^ 2 -
        X ^ 2 * ((ramanujanPsi ℤ).expand 10 (by decide)) ^ 2) =
      eulerProdPow ℤ 4 * (eulerProdPow ℤ 10) ^ 3 := by
    apply ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2).mul_left_cancel
    calc (eulerProdPow ℤ 2) ^ 2 * (eulerProdPow ℤ 2 * eulerProdPow ℤ 20 *
            (((ramanujanPsi ℤ).expand 2 (by decide)) ^ 2 -
              X ^ 2 * ((ramanujanPsi ℤ).expand 10 (by decide)) ^ 2))
        = (eulerProdPow ℤ 2) ^ 3 * eulerProdPow ℤ 20 *
            (((ramanujanPsi ℤ).expand 2 (by decide)) ^ 2 -
              X ^ 2 * ((ramanujanPsi ℤ).expand 10 (by decide)) ^ 2) := by ring
      _ = (eulerProd ℤ * negSubst ℤ (eulerProd ℤ) * eulerProdPow ℤ 4) * eulerProdPow ℤ 20 *
            ((eulerProdPow ℤ 2) ^ 2 * (rogersG ℤ * rogersH ℤ) *
              (negSubst ℤ (rogersG ℤ) * negSubst ℤ (rogersH ℤ))) := by rw [← hf1m, ← hprod]
      _ = (eulerProdPow ℤ 2) ^ 2 * (eulerProdPow ℤ 4 *
            ((rogersG ℤ * rogersH ℤ * eulerProd ℤ) *
              (negSubst ℤ (rogersG ℤ) * negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)) *
              eulerProdPow ℤ 20)) := by ring
      _ = (eulerProdPow ℤ 2) ^ 2 * (eulerProdPow ℤ 4 * (eulerProdPow ℤ 10) ^ 3) := by
            rw [hGH1, hGHm, hf5m]
  refine expand_injective (k := 2) (by decide) ?_
  rw [map_mul, map_mul, map_sub, map_pow, map_mul, map_pow, PowerSeries.expand_X,
    map_mul, map_pow,
    expand_eulerProdPow ℤ (m := 10) (n := 2) (by decide) (by decide),
    expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
    expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
    ← eulerProdPow_eq_expand ℤ (k := 2) (by decide),
    expand_expand_eq ℤ (m := 5) (n := 2) (by decide) (by decide)]
  exact hexp2

lemma euler_phi_rel :
    ramanujanPhi ℤ * (eulerProd ℤ) ^ 2 * (eulerProdPow ℤ 4) ^ 2 = (eulerProdPow ℤ 2) ^ 5 := by
  have h1 := ramanujanPhi_mul_negSubst ℤ
  have h2 := negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ
  have h3 := negSubst_phi_mul_euler_expand 2 (by decide)
  apply ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanPhi ℤ)).mul_left_cancel
  apply (isUnit_eulerProdPow ℤ (k := 2) (by decide)).mul_right_cancel
  calc negSubst ℤ (ramanujanPhi ℤ) *
          (ramanujanPhi ℤ * (eulerProd ℤ) ^ 2 * (eulerProdPow ℤ 4) ^ 2) * eulerProdPow ℤ 2
      = (ramanujanPhi ℤ * negSubst ℤ (ramanujanPhi ℤ)) * (eulerProdPow ℤ 4) ^ 2 *
          ((eulerProd ℤ) ^ 2 * eulerProdPow ℤ 2) := by ring
    _ = ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4) ^ 2 *
          ((eulerProd ℤ) ^ 2 * eulerProdPow ℤ 2) := by rw [h1]; ring
    _ = ((eulerProdPow ℤ 2) ^ 2) ^ 2 * ((negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2) *
          eulerProdPow ℤ 2) := by rw [h3, ← h2]
    _ = _ := by ring

lemma toLSQ_jTheta_2_8 :
    jTheta 1 2 8 (by omega) * toLSQ (eulerProdPow ℤ 4) =
      toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 8) := by
  have h : fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X : ℤ⟦X⟧) ^ 6) * eulerProdPow ℤ 4 =
      eulerProdPow ℤ 2 * eulerProdPow ℤ 8 := by
    have h1 : fTheta (-X : ℤ⟦X⟧) (-(X : ℤ⟦X⟧) ^ 3) * eulerProdPow ℤ 2 =
        eulerProd ℤ * eulerProdPow ℤ 4 := by
      have hmul : (-X : ℤ⟦X⟧) * (-(X : ℤ⟦X⟧) ^ 3) = (X : ℤ⟦X⟧) ^ 4 := by
        rw [neg_mul_neg, ← pow_succ']
      have hsp := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧)) (q := X ^ 2) (by simp)
      have hsp1 := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧))
        PowerSeries.constantCoeff_X
      unfold fTheta eulerProd eulerProdPow
      rw [hmul, neg_neg, neg_neg]
      have hpow : ((X : ℤ⟦X⟧) ^ 2) ^ 2 = (X : ℤ⟦X⟧) ^ 4 := by rw [← pow_mul]
      have hpow3 : (X : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ 2 = (X : ℤ⟦X⟧) ^ 3 := by ring
      rw [hpow, hpow3] at hsp
      have hpow2 : (X : ℤ⟦X⟧) * (X : ℤ⟦X⟧) = (X : ℤ⟦X⟧) ^ 2 := by ring
      rw [hpow2] at hsp1
      calc qPochhammerInf (X : ℤ⟦X⟧) (X ^ 4) * qPochhammerInf (X ^ 3) (X ^ 4) *
              qPochhammerInf (X ^ 4) (X ^ 4) * qPochhammerInf (X ^ 2) (X ^ 2)
          = (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 4) * qPochhammerInf (X ^ 3) (X ^ 4)) *
              qPochhammerInf (X ^ 2) (X ^ 2) * qPochhammerInf (X ^ 4) (X ^ 4) := by ring
        _ = qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * qPochhammerInf (X ^ 2) (X ^ 2) *
              qPochhammerInf (X ^ 4) (X ^ 4) := by rw [← hsp]
        _ = qPochhammerInf (X : ℤ⟦X⟧) X * qPochhammerInf (X ^ 4) (X ^ 4) := by rw [← hsp1]
    have h2 := congrArg (PowerSeries.expand 2 (by decide)) h1
    rw [map_mul, map_mul, expand_fTheta ℤ (by decide) (by simp),
      expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 4) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] at h2
    simp only [map_neg, map_pow, PowerSeries.expand_X] at h2
    rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 6 by rw [← pow_mul]] at h2
    exact h2
  have hj := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 8) (by decide) (by decide)
  rw [show jTheta 1 2 8 (by omega) = toLSQ (fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X : ℤ⟦X⟧) ^ 6)) by simpa using hj,
    ← map_mul, h, map_mul]

lemma jTheta_GH_expand (k : ℕ) (hk : 0 < k) :
    jTheta 1 (k : ℤ) (5 * k : ℤ) (by omega) =
      toLSQ (eulerProdPow ℤ k * (rogersH ℤ).expand k (by omega)) ∧
    jTheta 1 (2 * k : ℤ) (5 * k : ℤ) (by omega) =
      toLSQ (eulerProdPow ℤ k * (rogersG ℤ).expand k (by omega)) := by
  have hk0 : k ≠ 0 := by omega
  constructor
  · have h := congrArg (PowerSeries.expand k hk0) (fTheta_neg_one_four ℤ)
    rw [expand_fTheta ℤ hk0 (by simp)] at h
    simp only [map_mul, map_neg, map_pow, PowerSeries.expand_X,
      ← eulerProdPow_eq_expand ℤ hk0] at h
    have hj := jTheta_one_eq_toLSQ_fTheta (a := k) (Q := 5 * k) hk (by omega)
    have hsub : 5 * k - k = 4 * k := by omega
    rw [hsub] at hj
    have hp4 : ((X : ℤ⟦X⟧) ^ k) ^ 4 = X ^ (4 * k) := by rw [← pow_mul]; ring
    rw [hp4] at h
    simpa [h] using hj
  · have h := congrArg (PowerSeries.expand k hk0) (fTheta_neg_two_three ℤ)
    rw [expand_fTheta ℤ hk0 (by simp)] at h
    simp only [map_mul, map_neg, map_pow, PowerSeries.expand_X,
      ← eulerProdPow_eq_expand ℤ hk0] at h
    have hj := jTheta_one_eq_toLSQ_fTheta (a := 2 * k) (Q := 5 * k) (by omega) (by omega)
    have hsub : 5 * k - 2 * k = 3 * k := by omega
    rw [hsub] at hj
    have hp2 : ((X : ℤ⟦X⟧) ^ k) ^ 2 = X ^ (2 * k) := by rw [← pow_mul]; ring
    have hp3 : ((X : ℤ⟦X⟧) ^ k) ^ 3 = X ^ (3 * k) := by rw [← pow_mul]; ring
    rw [hp2, hp3] at h
    simpa [h] using hj

private lemma jTheta_1_10_mul_3_10 :
    jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) *
        toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) =
      toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 3 := by
  have h1 := jTheta_split2 (by norm_num : (1 : ℤ) ^ 2 = 1) 1 (by omega : (0 : ℤ) < 5)
  have h2 := jTheta_split2 (by norm_num : (1 : ℤ) ^ 2 = 1) 2 (by omega : (0 : ℤ) < 5)
  norm_num at h1 h2
  rw [jTheta_sub_eq (by norm_num) 6 4 10 (by omega) (by omega)] at h1
  rw [jTheta_sub_eq (by norm_num) 7 3 10 (by omega) (by omega)] at h2
  obtain ⟨hj14, hj23⟩ := jTheta_GH_expand 1 (by decide)
  obtain ⟨hj28, hj46⟩ := jTheta_GH_expand 2 (by decide)
  norm_num at hj14 hj23 hj28 hj46
  rw [hj14, hj46] at h1; rw [hj23, hj28] at h2
  have hGH1 : toLSQ (rogersG ℤ) * toLSQ (rogersH ℤ) * toLSQ (eulerProd ℤ) =
      toLSQ (eulerProdPow ℤ 5) := by
    simpa only [map_mul] using congrArg toLSQ (rogersG_mul_rogersH_mul_eulerProd ℤ)
  have hGH2 : toLSQ ((rogersG ℤ).expand 2 (by decide)) * toLSQ ((rogersH ℤ).expand 2 (by decide)) *
      toLSQ (eulerProdPow ℤ 2) = toLSQ (eulerProdPow ℤ 10) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (rogersG_mul_rogersH_mul_eulerProd ℤ)
    simp only [map_mul, expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] at h
    simpa only [map_mul] using congrArg toLSQ h
  have hne : toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10) ≠ 0 :=
    mul_ne_zero (toLSQ_eulerProdPow_ne_zero 5 (by decide)) (toLSQ_eulerProdPow_ne_zero 10 (by decide))
  apply mul_left_cancel₀ hne
  have hmul : (toLSQ (eulerProdPow ℤ 10)) ^ 4 * (toLSQ (eulerProd ℤ)) ^ 2 *
      (toLSQ (rogersG ℤ) * toLSQ (rogersH ℤ)) =
      (toLSQ (eulerProdPow ℤ 5)) ^ 2 * (toLSQ (eulerProdPow ℤ 2)) ^ 2 *
        (toLSQ ((rogersG ℤ).expand 2 (by decide)) * toLSQ ((rogersH ℤ).expand 2 (by decide))) *
        jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) := by
    calc (toLSQ (eulerProdPow ℤ 10)) ^ 4 * (toLSQ (eulerProd ℤ)) ^ 2 *
            (toLSQ (rogersG ℤ) * toLSQ (rogersH ℤ))
        = ((toLSQ (eulerProdPow ℤ 10)) ^ 2 * (toLSQ (eulerProd ℤ) * toLSQ (rogersH ℤ))) *
            ((toLSQ (eulerProdPow ℤ 10)) ^ 2 * (toLSQ (eulerProd ℤ) * toLSQ (rogersG ℤ))) := by ring
      _ = (toLSQ (eulerProdPow ℤ 5) * jTheta 1 1 10 (by omega) *
            (toLSQ (eulerProdPow ℤ 2) * toLSQ ((rogersG ℤ).expand 2 (by decide)))) *
          (toLSQ (eulerProdPow ℤ 5) *
            (toLSQ (eulerProdPow ℤ 2) * toLSQ ((rogersH ℤ).expand 2 (by decide))) *
            jTheta 1 3 10 (by omega)) := by rw [h1, h2]
      _ = _ := by ring
  calc toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10) *
          (jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) *
            toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5))
      = (toLSQ (eulerProdPow ℤ 5)) ^ 2 * toLSQ (eulerProdPow ℤ 2) *
          (toLSQ ((rogersG ℤ).expand 2 (by decide)) * toLSQ ((rogersH ℤ).expand 2 (by decide)) *
            toLSQ (eulerProdPow ℤ 2)) *
          jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) := by rw [hGH2]; ring
    _ = (toLSQ (eulerProdPow ℤ 10)) ^ 4 * (toLSQ (eulerProd ℤ)) ^ 2 *
          (toLSQ (rogersG ℤ) * toLSQ (rogersH ℤ)) := by linear_combination -hmul
    _ = (toLSQ (eulerProdPow ℤ 10)) ^ 4 * toLSQ (eulerProd ℤ) *
          (toLSQ (rogersG ℤ) * toLSQ (rogersH ℤ) * toLSQ (eulerProd ℤ)) := by ring
    _ = (toLSQ (eulerProdPow ℤ 10)) ^ 4 * toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 5) := by
          rw [hGH1]
    _ = _ := by ring

/-- Shared first-half theta identity (`Piece 5A` and `Piece 6A`):
`J₁₀³ j(q²; q⁸) (q j(q; q¹⁰) j(q³; q¹⁰) + j(q⁵; q¹⁰)²)
  = φ(q) φ(-q⁴) ψ(q⁴) j(q⁵; q¹⁰) j(q; q¹⁰) j(q³; q¹⁰)`. -/
lemma piece5A_lsq :
    (toLSQ (eulerProdPow ℤ 10)) ^ 3 * jTheta 1 2 8 (by omega) *
        (qPow 1 * jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) +
          (jTheta 1 5 10 (by omega)) ^ 2) =
      toLSQ (ramanujanPhi ℤ) * toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
        toLSQ ((ramanujanPsi ℤ).expand 4 (by decide)) *
        jTheta 1 5 10 (by omega) * jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) := by
  have hj13 := jTheta_1_10_mul_3_10
  have hj28 := toLSQ_jTheta_2_8
  have hj5 : jTheta 1 5 10 (by omega) * toLSQ (eulerProdPow ℤ 10) =
      (toLSQ (eulerProdPow ℤ 5)) ^ 2 := by
    have h5 : jTheta 1 5 10 (by omega) =
        toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) :=
      jTheta_phi_neg (k := 5) (by decide)
    rw [h5, ← map_mul, ← map_pow, negSubst_phi_mul_euler_expand 5 (by decide)]
  have hphi4 : toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
      toLSQ (eulerProdPow ℤ 8) = (toLSQ (eulerProdPow ℤ 4)) ^ 2 := by
    rw [← map_mul, ← map_pow, negSubst_phi_mul_euler_expand 4 (by decide)]
  have hpsi4 : toLSQ (eulerProdPow ℤ 4) * toLSQ ((ramanujanPsi ℤ).expand 4 (by decide)) =
      (toLSQ (eulerProdPow ℤ 8)) ^ 2 := by
    rw [← map_mul, ← map_pow, psi_mul_euler_expand 4 (by decide)]
  have hphi1 : toLSQ (ramanujanPhi ℤ) * (toLSQ (eulerProd ℤ)) ^ 2 *
      (toLSQ (eulerProdPow ℤ 4)) ^ 2 = (toLSQ (eulerProdPow ℤ 2)) ^ 5 := by
    simpa only [map_mul, map_pow] using congrArg toLSQ euler_phi_rel
  have hpsi_sq : toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 10) *
      ((toLSQ (ramanujanPsi ℤ)) ^ 2 - qPow 1 * (toLSQ ((ramanujanPsi ℤ).expand 5 (by decide))) ^ 2) =
      toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 5)) ^ 3 := by
    simpa only [map_mul, map_sub, map_pow, toLSQ_X] using congrArg toLSQ psi_sq_sub_X_psi5_sq_int
  have hpsi1 : toLSQ (eulerProd ℤ) * toLSQ (ramanujanPsi ℤ) = (toLSQ (eulerProdPow ℤ 2)) ^ 2 := by
    simpa only [map_mul, map_pow] using congrArg toLSQ (ramanujanPsi_mul_eulerProd ℤ)
  have hpsi5 : toLSQ (eulerProdPow ℤ 5) * toLSQ ((ramanujanPsi ℤ).expand 5 (by decide)) =
      (toLSQ (eulerProdPow ℤ 10)) ^ 2 := by
    rw [← map_mul, ← map_pow, psi_mul_euler_expand 5 (by decide)]
  have heul : toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 5)) ^ 5 +
      qPow 1 * (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 10)) ^ 5 =
      (toLSQ (eulerProdPow ℤ 2)) ^ 4 * (toLSQ (eulerProdPow ℤ 5)) ^ 2 *
        toLSQ (eulerProdPow ℤ 10) := by
    have h := congrArg (fun t ↦ toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 5)) ^ 2 * t) hpsi_sq
    have hL : toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 5)) ^ 2 *
        (toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 10) *
          ((toLSQ (ramanujanPsi ℤ)) ^ 2 -
            qPow 1 * (toLSQ ((ramanujanPsi ℤ).expand 5 (by decide))) ^ 2)) =
        toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 5)) ^ 2 *
          (toLSQ (eulerProd ℤ) * toLSQ (ramanujanPsi ℤ)) ^ 2 -
        qPow 1 * (toLSQ (eulerProd ℤ)) ^ 2 * toLSQ (eulerProdPow ℤ 10) *
          (toLSQ (eulerProdPow ℤ 5) * toLSQ ((ramanujanPsi ℤ).expand 5 (by decide))) ^ 2 := by ring
    rw [hL, hpsi1, hpsi5] at h
    linear_combination -h
  have hne : (toLSQ (eulerProd ℤ)) ^ 2 * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 4)) ^ 2 *
      toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 8) * (toLSQ (eulerProdPow ℤ 10)) ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
    · exact pow_ne_zero 2 toLSQ_eulerProd_ne_zero
    · exact toLSQ_eulerProdPow_ne_zero 2 (by decide)
    · exact pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 4 (by decide))
    · exact toLSQ_eulerProdPow_ne_zero 5 (by decide)
    · exact toLSQ_eulerProdPow_ne_zero 8 (by decide)
    · exact pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 10 (by decide))
  apply mul_left_cancel₀ hne
  calc (toLSQ (eulerProd ℤ)) ^ 2 * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 4)) ^ 2 *
          toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 8) * (toLSQ (eulerProdPow ℤ 10)) ^ 2 *
          ((toLSQ (eulerProdPow ℤ 10)) ^ 3 * jTheta 1 2 8 (by omega) *
            (qPow 1 * jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) +
              (jTheta 1 5 10 (by omega)) ^ 2))
      = toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 4) * toLSQ (eulerProdPow ℤ 8) *
          (jTheta 1 2 8 (by omega) * toLSQ (eulerProdPow ℤ 4)) *
          (qPow 1 * toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 5 *
            (jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) *
              toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5)) +
           toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) *
            (toLSQ (eulerProdPow ℤ 10)) ^ 3 *
            (jTheta 1 5 10 (by omega) * toLSQ (eulerProdPow ℤ 10)) ^ 2) := by ring
    _ = toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 4) * toLSQ (eulerProdPow ℤ 8) *
          (toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 8)) *
          (toLSQ (eulerProdPow ℤ 10)) ^ 3 *
          (toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 2) * (toLSQ (eulerProdPow ℤ 5)) ^ 5 +
            qPow 1 * (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 10)) ^ 5) := by
          rw [hj28, hj13, hj5]; ring
    _ = toLSQ (eulerProd ℤ) * toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 4) *
          (toLSQ (eulerProdPow ℤ 8)) ^ 2 * (toLSQ (eulerProdPow ℤ 10)) ^ 3 *
          ((toLSQ (eulerProdPow ℤ 2)) ^ 4 * (toLSQ (eulerProdPow ℤ 5)) ^ 2 *
            toLSQ (eulerProdPow ℤ 10)) := by rw [heul]; ring
    _ = (toLSQ (eulerProdPow ℤ 2)) ^ 5 * toLSQ (eulerProdPow ℤ 4) *
          (toLSQ (eulerProdPow ℤ 8)) ^ 2 * (toLSQ (eulerProdPow ℤ 5)) ^ 2 *
          (toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 10)) ^ 3) *
          toLSQ (eulerProdPow ℤ 10) := by ring
    _ = (toLSQ (ramanujanPhi ℤ) * (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 4)) ^ 2) *
          toLSQ (eulerProdPow ℤ 4) *
          (toLSQ (eulerProdPow ℤ 4) * toLSQ ((ramanujanPsi ℤ).expand 4 (by decide))) *
          (jTheta 1 5 10 (by omega) * toLSQ (eulerProdPow ℤ 10)) *
          (jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) *
            toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5)) *
          toLSQ (eulerProdPow ℤ 10) := by rw [← hphi1, ← hpsi4, ← hj5, ← hj13]
    _ = toLSQ (ramanujanPhi ℤ) * (toLSQ (eulerProd ℤ)) ^ 2 * (toLSQ (eulerProdPow ℤ 4)) ^ 2 *
          (toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) * toLSQ (eulerProdPow ℤ 8)) *
          toLSQ ((ramanujanPsi ℤ).expand 4 (by decide)) *
          jTheta 1 5 10 (by omega) * jTheta 1 1 10 (by omega) * jTheta 1 3 10 (by omega) *
          toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) *
          (toLSQ (eulerProdPow ℤ 10)) ^ 2 := by rw [hphi4]; ring
    _ = _ := by ring

end LostNotebook.MockTheta.TenthOrder
