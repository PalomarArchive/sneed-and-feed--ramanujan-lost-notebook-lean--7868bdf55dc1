/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.LovejoyBailey
public import LostNotebook.MockTheta.SixthOrder.AppellChangeZAx0

/-!
# Sixth-Order Cubic Dissection Identities (`LN_p013_mt6_05` and `LN_p013_mt6_06`)

Complete elementary proof of Ramanujan's Lost Notebook p. 13 cubic dissection identities:
- `LN_p013_mt6_05`: `φ₆(q⁹) - ψ₆(q) - q⁻³ψ₆(q⁹) = ψ(q³) f(-q⁶)² / (ψ(q) ψ(q⁹))`,
- `LN_p013_mt6_06`: `(ψ₆(ωq) - ψ₆(ω²q)) / ((ω - ω²) q) = ψ(q) ψ(q⁹) (q³; q⁶)²_∞ / ψ(q³)`
  (via `LN_p013_mt6_05_implies_06`).

Proof architecture (pure `LSQ` + infinite-product algebra, zero modular forms / Sturm bounds):
1. `lsExpand`: scaling ring homomorphism `q ↦ q^k` on `LSQ = HahnSeries ℤ ℚ` commuting with
   `toLSQ`, `jTheta`, and `appellM`.
2. Step 1 (`appellM_change_z_ax0` at `Q = 3`, `z₁ = -q, z₂ = -1`):
   `2 * appellM(1, 0, 3, -1, 0) = 4 * ψ(q³) ψ₆(q) + φ(-q)²`.
3. Step 2 (`appellM_raw_dissect` at `n = 3` on `appellM(1, 0, 1, -1, 0)`):
   `2 * ψ(q) (q φ₆(q³) - ψ₆(q³)) - q * appellM(1, 0, 1, -1, 0) = (3/2) q φ(-q³)²`.
4. Step 3 (`lsExpand 3` of Step 2 combined with Step 1):
   `4 * ψ(q³) (q³ φ₆(q⁹) - q³ ψ₆(q) - ψ₆(q⁹)) = q³ (φ(-q)² + 3 φ(-q⁹)²)`.
5. Step 4 (pure algebraic cubic norm proof using `ramanujanPsi_dissect_three`,
   `ramanujanPsi_cubic_norm`, `jTheta_dissect3`, and Euler odd-distinct products):
   `ψ(q) ψ(q⁹) (φ(-q)² + 3 φ(-q⁹)²) = 4 ψ(q³)² (q⁶; q⁶)²_∞`.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook.Core.HickersonG

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

/-! ### Section 1: Scaling Homomorphism `lsExpand : LSQ →+* LSQ` (`q ↦ q^k`) -/

section LSExpand

lemma mulLeft_int_injective (k : ℕ) (hk : 0 < k) :
    Function.Injective (AddMonoidHom.mulLeft (k : ℤ)) :=
  fun _ _ h ↦ mul_left_cancel₀ (by omega : (k : ℤ) ≠ 0) h

/-- Ring homomorphism `f(q) ↦ f(q^k)` on `LSQ` via `HahnSeries.embDomainRingHom`. -/
noncomputable def lsExpand (k : ℕ) (hk : 0 < k) : LSQ →+* LSQ :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (k : ℤ)) (mulLeft_int_injective k hk)
    (fun a b ↦ ⟨fun h ↦ by dsimp at h; nlinarith, fun h ↦ by dsimp; nlinarith⟩)

lemma coeff_lsExpand (k : ℕ) (hk : 0 < k) (f : LSQ) (d : ℤ) :
    (lsExpand k hk f).coeff d = if (k : ℤ) ∣ d then f.coeff (d / (k : ℤ)) else 0 := by
  unfold lsExpand
  simp only [HahnSeries.embDomainRingHom_apply]
  by_cases hdiv : (k : ℤ) ∣ d
  · obtain ⟨m, rfl⟩ := hdiv
    rw [ite_eq_left (dvd_mul_right (k : ℤ) m),
      Int.mul_ediv_cancel_left m (by omega : (k : ℤ) ≠ 0)]
    exact HahnSeries.embDomain_coeff (a := m)
  · rw [ite_eq_right hdiv]
    apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨m, hm⟩
    exact hdiv ⟨m, hm.symm⟩

lemma lsExpand_qPow (k : ℕ) (hk : 0 < k) (n : ℤ) :
    lsExpand k hk (qPow n) = qPow ((k : ℤ) * n) := by
  unfold lsExpand qPow
  simp only [HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_single]
  rfl

lemma lsExpand_zC (k : ℕ) (hk : 0 < k) (c : ℤ) :
    lsExpand k hk (zC c) = zC c := by
  ext d
  rw [coeff_lsExpand]
  by_cases hd0 : d = 0
  · subst hd0; simp [zC]
  · rw [show (zC c).coeff d = 0 by simp [zC, hd0]]
    split_ifs with hdiv
    · have hq0 : d / (k : ℤ) ≠ 0 := by
        intro h; have := Int.mul_ediv_cancel' hdiv; rw [h, mul_zero] at this; exact hd0 this.symm
      simp [zC, hq0]
    · rfl

lemma lsExpand_zSignPow (k : ℕ) (hk : 0 < k) (s n : ℤ) :
    lsExpand k hk (zSignPow s n) = zSignPow s n := by
  unfold zSignPow
  split_ifs
  · exact map_one _
  · exact lsExpand_zC k hk s

lemma lsExpand_toLSQ (k : ℕ) (hk : 0 < k) (f : ℤ⟦X⟧) :
    lsExpand k hk (toLSQ f) = toLSQ (f.expand k (by omega)) := by
  ext d
  rw [coeff_lsExpand]
  cases d with
  | negSucc m =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero m)]
    split_ifs with hdiv
    · have hlt : Int.negSucc m / (k : ℤ) < 0 := by
        have h1 : Int.negSucc m < 0 := Int.negSucc_lt_zero m
        have h2 := Int.mul_ediv_cancel' hdiv
        nlinarith
      exact coeff_toLSQ_neg _ hlt
    · rfl
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast]
    rw [coeff_toLSQ_ofNat]
    by_cases hdiv : k ∣ m
    · obtain ⟨r, rfl⟩ := hdiv
      have hdivZ : (k : ℤ) ∣ ((k * r : ℕ) : ℤ) := ⟨(r : ℤ), by push_cast; rfl⟩
      rw [ite_eq_left hdivZ, PowerSeries.coeff_expand_mul k (by omega) f r]
      have heq : ((k * r : ℕ) : ℤ) / (k : ℤ) = (r : ℤ) := by
        push_cast; exact Int.mul_ediv_cancel_left (r : ℤ) (by omega)
      rw [heq, coeff_toLSQ_ofNat]
    · have hndivZ : ¬ ((k : ℤ) ∣ (m : ℤ)) := fun ⟨r, hr⟩ ↦ by
        have hr0 : 0 ≤ r := by nlinarith
        exact hdiv ⟨r.toNat, by omega⟩
      rw [ite_eq_right hndivZ, PowerSeries.coeff_expand_of_not_dvd k (by omega) f hdiv, Int.cast_zero]

lemma lsExpand_invOneSub (k : ℕ) (hk : 0 < k) {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) :
    lsExpand k hk (invOneSub s a) = invOneSub s ((k : ℤ) * a) := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [mul_zero]
    unfold invOneSub
    rw [map_inv₀, map_sub, map_one, map_mul, lsExpand_zC, lsExpand_qPow, mul_zero]
  · have hnd : ¬ (s = 1 ∧ a = 0) := fun h ↦ ha0 h.2
    have hnd' : ¬ (s = 1 ∧ (k : ℤ) * a = 0) := fun h ↦ ha0 (by nlinarith)
    have hmul := invOneSub_mul hs a hnd
    have hmul' := invOneSub_mul hs ((k : ℤ) * a) hnd'
    have h1 : lsExpand k hk (invOneSub s a) * (1 - zC s * qPow ((k : ℤ) * a)) = 1 := by
      calc lsExpand k hk (invOneSub s a) * (1 - zC s * qPow ((k : ℤ) * a))
          = lsExpand k hk (invOneSub s a * (1 - zC s * qPow a)) := by
              rw [map_mul, map_sub, map_one, map_mul, lsExpand_zC, lsExpand_qPow]
        _ = 1 := by rw [hmul, map_one]
    have h2 : (lsExpand k hk (invOneSub s a) - invOneSub s ((k : ℤ) * a)) *
        (1 - zC s * qPow ((k : ℤ) * a)) = 0 := by
      rw [sub_mul, h1, hmul', sub_self]
    have hne : (1 : LSQ) - zC s * qPow ((k : ℤ) * a) ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : LSQ ↦ f.coeff 0) h0
      have hka0 : (k : ℤ) * a ≠ 0 := by intro h; exact ha0 (by nlinarith)
      simp only [HahnSeries.coeff_sub, HahnSeries.coeff_one, ↓reduceIte, coeff_zC_mul,
        coeff_qPow, ite_eq_right hka0, mul_zero, sub_zero, HahnSeries.coeff_zero] at hc
      norm_num at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hne)

lemma isSummableLS_lsExpand (k : ℕ) (hk : 0 < k) {f : ℤ → LSQ} (hf : IsSummableLS f) :
    IsSummableLS (fun n ↦ lsExpand k hk (f n)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB⟩ := hf.1
    refine ⟨min (B * (k : ℤ)) 0, fun n d hd ↦ ?_⟩
    rw [coeff_lsExpand]
    split_ifs with hdiv
    · apply hB n (d / (k : ℤ))
      have h1 := Int.mul_ediv_cancel' hdiv
      nlinarith [min_le_left (B * (k : ℤ)) 0]
    · rfl
  · intro d
    obtain ⟨N, hN⟩ := hf.2 (d / (k : ℤ))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [coeff_lsExpand]
    split_ifs with hdiv
    · exact hN n hn
    · rfl

lemma lsExpand_lsSum (k : ℕ) (hk : 0 < k) {f : ℤ → LSQ} (hf : IsSummableLS f) :
    lsExpand k hk (lsSum f hf) = lsSum (fun n ↦ lsExpand k hk (f n)) (isSummableLS_lsExpand k hk hf) := by
  ext d
  rw [coeff_lsExpand]
  by_cases hdiv : (k : ℤ) ∣ d
  · rw [ite_eq_left hdiv]
    obtain ⟨N, hN⟩ := hf.2 (d / (k : ℤ))
    rw [coeff_lsSum_eq_Icc hf (M := N) hN,
      coeff_lsSum_eq_Icc (isSummableLS_lsExpand k hk hf) (M := N) (fun n hn ↦ by
        rw [coeff_lsExpand, ite_eq_left hdiv]; exact hN n hn)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coeff_lsExpand, ite_eq_left hdiv]
  · rw [ite_eq_right hdiv]
    rw [coeff_lsSum_eq_Icc (isSummableLS_lsExpand k hk hf) (M := 0) (fun n _ ↦ by
      rw [coeff_lsExpand, ite_eq_right hdiv])]
    exact (Finset.sum_eq_zero fun n _ ↦ by rw [coeff_lsExpand, ite_eq_right hdiv]).symm

lemma lsExpand_jTheta (k : ℕ) (hk : 0 < k) (s a Q : ℤ) (hQ : 0 < Q) :
    lsExpand k hk (jTheta s a Q hQ) = jTheta s ((k : ℤ) * a) ((k : ℤ) * Q) (by nlinarith) := by
  unfold jTheta
  rw [lsExpand_lsSum]
  refine lsSum_congr _ _ fun n ↦ ?_
  rw [map_mul, lsExpand_zSignPow, lsExpand_qPow]
  congr 2; unfold jExp; ring

lemma lsExpand_appellM (k : ℕ) (hk : 0 < k) {sx : ℤ} (hsx : sx ^ 2 = 1) (ax Q : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) (hQ : 0 < Q) :
    lsExpand k hk (appellM hsx ax Q hsz az hQ) =
      appellM hsx ((k : ℤ) * ax) ((k : ℤ) * Q) hsz ((k : ℤ) * az) (by nlinarith) := by
  have hsxz : (sx * sz) ^ 2 = 1 := by rw [mul_pow, hsx, hsz, one_mul]
  unfold appellM
  rw [lsExpand_lsSum]
  refine lsSum_congr _ _ fun r ↦ ?_
  rw [map_mul, map_mul, lsExpand_zSignPow, lsExpand_qPow, lsExpand_invOneSub k hk hsxz]
  congr 1
  · congr 2; unfold jExp; ring
  · congr 1; ring

end LSExpand

/-! ### Section 2: Elementary `q`-Product Identities -/

section ProductIdentities

private lemma qPochhammerInf_mod3 {R : Type*} [CommRing R] {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q = qPochhammerInf a (q ^ 3) * qPochhammerInf (a * q) (q ^ 3) * qPochhammerInf (a * q ^ 2) (q ^ 3) := by
  have h := qPochhammerInf_multisection (a := a) hq (m := 3) (by decide)
  simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one] using h

/-- Elementary infinite-product identity for `f(q, q²)`:
`(-q³; q³)_∞ * f(q, q²) = (-q; q)_∞ * (q³; q³)_∞`. -/
lemma qPochhammerInf_neg_X_cube_mul_fTheta12 (R : Type*) [CommRing R] :
    qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) * fTheta (X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf (-X : R⟦X⟧) X * eulerProdPow R 3 := by
  have hm := qPochhammerInf_mod3 (a := (-X : R⟦X⟧)) PowerSeries.constantCoeff_X
  rw [show (-X : R⟦X⟧) * X = -(X ^ 2) by ring, show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring] at hm
  unfold fTheta eulerProdPow
  rw [show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring, hm]; ring

/-- Elementary product relation for `φ(-q)`:
`(-q; q)_∞ * φ(-q) = (q; q)_∞`. -/
lemma qPochhammerInf_neg_X_mul_phiNeg (R : Type*) [CommRing R] :
    qPochhammerInf (-X : R⟦X⟧) X * negSubst R (ramanujanPhi R) = eulerProd R := by
  rw [negSubst_ramanujanPhi_eq_prod R]
  linear_combination eulerProd R * euler_odd_distinct R

/-- Elementary product relation for `ψ(q)`:
`ψ(q) = (-q; q)_∞² * (q; q)_∞`. -/
lemma ramanujanPsi_eq_neg_sq_mul_eulerProd (R : Type*) [CommRing R] :
    ramanujanPsi R = qPochhammerInf (-X : R⟦X⟧) X ^ 2 * eulerProd R := by
  apply (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp : (X : R⟦X⟧).constantCoeff = 0))).mul_left_cancel
  have h2 := (qPochhammerInf_sq_eq_mul_neg (a := (X : R⟦X⟧)) (q := X) PowerSeries.constantCoeff_X).symm
  rw [ramanujanPsi_mul_qPochhammerInf R, show eulerProdPow R 2 = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) from rfl, h2]
  unfold eulerProd
  linear_combination -(qPochhammerInf (-X : R⟦X⟧) X * qPochhammerInf (X : R⟦X⟧) X) * euler_odd_distinct R

/-- Key 4-line product identity for Steps 1 & 2:
`f(q, q²)² * ψ(q³) * φ(-q)² = (q; q)_∞² * (q³; q³)_∞³`. -/
lemma fTheta12_sq_mul_psi3_mul_phiNeg_sq (R : Type*) [CommRing R] :
    fTheta (X : R⟦X⟧) (X ^ 2) ^ 2 * (ramanujanPsi R).expand 3 (by decide) *
      negSubst R (ramanujanPhi R) ^ 2 = eulerProd R ^ 2 * eulerProdPow R 3 ^ 3 := by
  have hpsi3 : (ramanujanPsi R).expand 3 (by decide) =
      qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) ^ 2 * eulerProdPow R 3 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (ramanujanPsi_eq_neg_sq_mul_eulerProd R)
    rw [map_mul, map_pow, expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      map_neg, PowerSeries.expand_X, ← eulerProdPow_eq_expand R (by decide)] at h; exact h
  apply ((isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp : (-(X : R⟦X⟧) ^ 3).constantCoeff = 0))).pow 2).mul_left_cancel
  rw [hpsi3]
  have hf := qPochhammerInf_neg_X_cube_mul_fTheta12 R
  have hphi := qPochhammerInf_neg_X_mul_phiNeg R
  calc qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) ^ 2 *
        (fTheta (X : R⟦X⟧) (X ^ 2) ^ 2 * (qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) ^ 2 * eulerProdPow R 3) *
          negSubst R (ramanujanPhi R) ^ 2)
      = qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) ^ 2 *
          (qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) * fTheta (X : R⟦X⟧) (X ^ 2)) ^ 2 *
          eulerProdPow R 3 * negSubst R (ramanujanPhi R) ^ 2 := by ring
    _ = qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) ^ 2 *
          (qPochhammerInf (-X : R⟦X⟧) X * negSubst R (ramanujanPhi R)) ^ 2 * eulerProdPow R 3 ^ 3 := by rw [hf]; ring
    _ = _ := by rw [hphi]; ring

/-- Product identity for Step 4a:
`φ(-q³) * ψ(q) = (q²; q²)_∞ * f(q, q²)`. -/
lemma phiNeg3_mul_psi_eq_euler2_mul_fTheta12 (R : Type*) [CommRing R] :
    (negSubst R (ramanujanPhi R)).expand 3 (by decide) * ramanujanPsi R =
      eulerProdPow R 2 * fTheta (X : R⟦X⟧) (X ^ 2) := by
  have hphi3 : qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) *
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) = eulerProdPow R 3 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (qPochhammerInf_neg_X_mul_phiNeg R)
    rw [map_mul, expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      map_neg, PowerSeries.expand_X, ← eulerProdPow_eq_expand R (by decide)] at h; exact h
  have hpsi : ramanujanPsi R = eulerProdPow R 2 * qPochhammerInf (-X : R⟦X⟧) X := by
    apply (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one PowerSeries.constantCoeff_X)).mul_left_cancel
    rw [ramanujanPsi_mul_qPochhammerInf R]
    linear_combination -eulerProdPow R 2 * euler_odd_distinct R
  apply (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp : (-(X : R⟦X⟧) ^ 3).constantCoeff = 0))).mul_left_cancel
  rw [hpsi]
  linear_combination (eulerProdPow R 2 * qPochhammerInf (-X : R⟦X⟧) X) * hphi3 -
    eulerProdPow R 2 * qPochhammerInf_neg_X_cube_mul_fTheta12 R

/-- Product identity for Step 4b:
`f(-q, -q⁵) * f(q, q²) = φ(-q³) * ψ(q³)`. -/
lemma fTheta_neg15_mul_fTheta12_eq_phiNeg3_mul_psi3 (R : Type*) [CommRing R] :
    fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5) * fTheta (X : R⟦X⟧) (X ^ 2) =
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) * (ramanujanPsi R).expand 3 (by decide) := by
  have h15 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 6 := by
    have hm := qPochhammerInf_mod3 (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp)
    rw [show ((X : R⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring, show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring,
      show (X : R⟦X⟧) * (X ^ 2) ^ 2 = X ^ 5 by ring] at hm
    unfold fTheta eulerProdPow
    rw [neg_neg, neg_neg, show (-X : R⟦X⟧) * -(X ^ 5) = X ^ 6 by ring, hm]; ring
  have hphipsi : negSubst R (ramanujanPhi R) * ramanujanPsi R = eulerProd R * eulerProdPow R 2 := by
    rw [negSubst_ramanujanPhi_eq_prod R, mul_assoc, ramanujanPsi_mul_qPochhammerInf R]
  have hphipsi3 : (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
      (ramanujanPsi R).expand 3 (by decide) = eulerProdPow R 3 * eulerProdPow R 6 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hphipsi
    rw [map_mul, map_mul, ← eulerProdPow_eq_expand R (by decide),
      eulerProdPow_eq_expand R (by decide : 2 ≠ 0), ← PowerSeries.expand_mul,
      ← eulerProdPow_eq_expand R (by decide : 6 ≠ 0)] at h; exact h
  have heul3 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) = 1 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (euler_odd_distinct R)
    rw [map_mul, map_one, expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      map_neg, map_pow, PowerSeries.expand_X, ← pow_mul] at h; exact h
  rw [hphipsi3]
  linear_combination (fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5) * fTheta (X : R⟦X⟧) (X ^ 2)) * heul3.symm +
    (qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) * fTheta (X : R⟦X⟧) (X ^ 2)) * h15 +
    (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 6) * qPochhammerInf_neg_X_cube_mul_fTheta12 R +
    (eulerProdPow R 3 * eulerProdPow R 6) * euler_odd_distinct R

private lemma two_ne_zero_LSQ : (2 : LSQ) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LSQ ↦ x.coeff 0) h
  rw [show (2 : LSQ) = 1 + 1 by ring, HahnSeries.coeff_add, HahnSeries.coeff_one,
    ite_eq_left rfl, HahnSeries.coeff_zero] at hc
  norm_num at hc

/-- The `0 (mod 3)` slice of `ψ(q)` is `f(q, q²)`:
`dissect 3 0 (ramanujanPsi R) = fTheta X (X²)`. -/
lemma dissect_three_zero_ramanujanPsi_eq_fTheta12 (R : Type*) [CommRing R] :
    dissect 3 0 (ramanujanPsi R) = fTheta (X : R⟦X⟧) (X ^ 2) := by
  have hZ : dissect 3 0 (ramanujanPsi ℤ) = fTheta (X : ℤ⟦X⟧) (X ^ 2) := by
    have hpsi1 : jTheta (-1) 0 1 (by omega) = 2 * toLSQ (ramanujanPsi ℤ) := by
      simpa only [Nat.cast_one, PowerSeries.expand_one, AlgHom.id_apply] using jTheta_psi (k := 1) (by decide)
    have h1 : jTheta (-1) 3 9 (by omega) = toLSQ ((fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide)) := by
      have h := lsExpand_jTheta 3 (by decide) (-1) 1 3 (by omega)
      rw [← toLSQ_fTheta12_eq_jTheta, lsExpand_toLSQ] at h
      simpa only [Nat.cast_ofNat, show (3 : ℤ) * 1 = 3 by norm_num, show (3 : ℤ) * 3 = 9 by norm_num] using h.symm
    have h2 : jTheta (-1) 6 9 (by omega) = jTheta (-1) 3 9 (by omega) := by
      simpa only [show (9 : ℤ) - 3 = 6 by norm_num] using jTheta_sub (s := -1) (by norm_num) 3 (Q := 9) (by omega)
    have hsh9 : jTheta (-1) 9 9 (by omega) = jTheta (-1) 0 9 (by omega) := by
      simpa only [zero_add, zC_neg, zC_one, neg_neg, neg_zero, qPow_zero, one_mul] using
        jTheta_shift (s := -1) (by norm_num) 0 (Q := 9) (by omega)
    have hps_eq : ramanujanPsi ℤ = (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide) +
        X * (ramanujanPsi ℤ).expand 9 (by decide) := by
      apply toLSQ_injective; apply mul_left_cancel₀ two_ne_zero_LSQ
      have hdis3 := jTheta_dissect3 (s := -1) (by norm_num) 0 (Q := 1) (by omega)
      simp only [zC_neg, zC_one, mul_zero, add_zero, mul_one] at hdis3
      have hpsi9 : jTheta (-1) 0 9 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 9 (by decide)) :=
        jTheta_psi (k := 9) (by decide)
      rw [← hpsi1, hdis3, hsh9, h2, h1, hpsi9, map_add, map_mul, toLSQ_X, qPow_zero]
      ring
    have hexp_eq : (dissect 3 0 (ramanujanPsi ℤ)).expand 3 (by decide) =
        (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide) := by
      linear_combination hps_eq - ramanujanPsi_dissect_three ℤ
    ext n; simpa only [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (3 * n)) hexp_eq
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  have hL : PowerSeries.map (Int.castRingHom R) (dissect 3 0 (ramanujanPsi ℤ)) = dissect 3 0 (ramanujanPsi R) := by
    ext n; rw [PowerSeries.coeff_map, coeff_dissect, coeff_dissect, ← PowerSeries.coeff_map, map_ramanujanPsi]
  have hR : PowerSeries.map (Int.castRingHom R) (fTheta (X : ℤ⟦X⟧) (X ^ 2)) = fTheta (X : R⟦X⟧) (X ^ 2) := by
    unfold fTheta; simp only [map_mul, map_qPochhammerInf, map_neg, map_pow, PowerSeries.map_X]
  rw [hL, hR] at hmap; exact hmap

/-- 3-dissection of `φ(-q)` over `ℤ`:
`φ(-q) = φ(-q⁹) - 2 q f(-q³, -q¹⁵)`. -/
lemma phiNeg_dissect_three (R : Type*) [CommRing R] :
    negSubst R (ramanujanPhi R) =
      (negSubst R (ramanujanPhi R)).expand 9 (by decide) -
      2 * X * (fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5)).expand 3 (by decide) := by
  have hZ : negSubst ℤ (ramanujanPhi ℤ) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide) -
      2 * X * (fTheta (-X : ℤ⟦X⟧) (-(X : ℤ⟦X⟧) ^ 5)).expand 3 (by decide) := by
    apply toLSQ_injective
    have h1 : jTheta 1 1 2 (by omega) = toLSQ (negSubst ℤ (ramanujanPhi ℤ)) := by
      simpa only [Nat.cast_one, mul_one, PowerSeries.expand_one, AlgHom.id_apply] using jTheta_phi_neg (k := 1) (by decide)
    have h15 : jTheta 1 3 18 (by omega) = toLSQ ((fTheta (-X : ℤ⟦X⟧) (-(X : ℤ⟦X⟧) ^ 5)).expand 3 (by decide)) := by
      have ha : jTheta 1 1 6 (by omega) = toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X : ℤ⟦X⟧) ^ 5)) := by
        change jTheta 1 1 6 (by omega) = toLSQ (FifthOrderConjectures.fTheta (-X : ℤ⟦X⟧) (-(X : ℤ⟦X⟧) ^ 5))
        simpa only [Nat.cast_one, Nat.cast_ofNat, pow_one, show 6 - 1 = 5 by decide] using
          jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 6) (by decide) (by decide)
      have hb := lsExpand_jTheta 3 (by decide) 1 1 6 (by omega)
      rw [ha, lsExpand_toLSQ] at hb
      simpa only [Nat.cast_ofNat, show (3 : ℤ) * 1 = 3 by norm_num, show (3 : ℤ) * 6 = 18 by norm_num] using hb.symm
    have h15' : jTheta 1 15 18 (by omega) = jTheta 1 3 18 (by omega) := by
      simpa only [show (18 : ℤ) - 3 = 15 by norm_num] using jTheta_sub (s := 1) (by norm_num) 3 (Q := 18) (by omega)
    have hsh21 : jTheta 1 21 18 (by omega) = -qPow (-3) * jTheta 1 3 18 (by omega) := by
      simpa only [show (3 : ℤ) + 18 = 21 by norm_num, zC_one, neg_mul, one_mul] using
        jTheta_shift (s := 1) (by norm_num) 3 (Q := 18) (by omega)
    have hdis := jTheta_dissect3 (s := 1) (by norm_num) 1 (Q := 2) (by omega)
    simp only [zC_one, one_mul, show (3 : ℤ) * 2 + 3 * 1 = 9 by norm_num,
      show (6 : ℤ) * 2 + 3 * 1 = 15 by norm_num, show (9 : ℤ) * 2 = 18 by norm_num,
      show (18 : ℤ) + 3 * 1 = 21 by norm_num, show (2 : ℤ) + 2 * 1 = 4 by norm_num] at hdis
    have hphi9 : jTheta 1 9 18 (by omega) = toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide)) := by
      simpa only [Nat.cast_ofNat, show (2 : ℤ) * 9 = 18 by norm_num] using jTheta_phi_neg (k := 9) (by decide)
    rw [← h1, hdis, map_sub, map_mul, map_mul, map_ofNat, toLSQ_X, ← hphi9, ← h15, h15', hsh21]
    have hq43 : qPow 4 * qPow (-3) = qPow 1 := by rw [qPow_mul_qPow, show (4 : ℤ) + -3 = 1 by norm_num]
    linear_combination -jTheta 1 3 18 (by omega) * hq43
  have hmap_phiNeg : PowerSeries.map (Int.castRingHom R) (negSubst ℤ (ramanujanPhi ℤ)) = negSubst R (ramanujanPhi R) := by
    ext n; rw [PowerSeries.coeff_map, coeff_negSubst, coeff_negSubst, map_mul, map_pow, map_neg, map_one,
      ← PowerSeries.coeff_map, map_ramanujanPhi]
  have hmap_f15 : PowerSeries.map (Int.castRingHom R) (fTheta (-X : ℤ⟦X⟧) (-(X : ℤ⟦X⟧) ^ 5)) =
      fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5) := by
    unfold fTheta; simp only [map_mul, map_qPochhammerInf, map_neg, map_pow, PowerSeries.map_X]
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  rw [map_sub, map_mul, map_mul, map_ofNat, PowerSeries.map_X, hmap_phiNeg, map_expand, hmap_phiNeg,
    map_expand, hmap_f15] at hmap; exact hmap

/-- **Step 4** (pure algebraic cubic norm identity):
`ψ(q) ψ(q⁹) (φ(-q)² + 3 φ(-q⁹)²) = 4 ψ(q³)² (q⁶; q⁶)²_∞`. -/
theorem cubic_norm_phiNeg_identity (R : Type*) [CommRing R] :
    ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) *
      (negSubst R (ramanujanPhi R) ^ 2 +
        3 * ((negSubst R (ramanujanPhi R)).expand 9 (by decide)) ^ 2) =
    4 * ((ramanujanPsi R).expand 3 (by decide)) ^ 2 * (eulerProdPow R 6) ^ 2 := by
  set A : R⟦X⟧ := (dissect 3 0 (ramanujanPsi R)).expand 3 (by decide)
  set P9 : R⟦X⟧ := (ramanujanPsi R).expand 9 (by decide)
  set B : R⟦X⟧ := X * P9
  set P3 : R⟦X⟧ := (ramanujanPsi R).expand 3 (by decide)
  set J6 : R⟦X⟧ := eulerProdPow R 6
  set Φ1 : R⟦X⟧ := negSubst R (ramanujanPhi R)
  set Φ9 : R⟦X⟧ := Φ1.expand 9 (by decide)
  have hA_eq : A = (fTheta (X : R⟦X⟧) (X ^ 2)).expand 3 (by decide) := by
    simp only [A, dissect_three_zero_ramanujanPsi_eq_fTheta12]
  have hΦ9_P3 : Φ9 * P3 = J6 * A := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (phiNeg3_mul_psi_eq_euler2_mul_fTheta12 R)
    rw [map_mul, map_mul, ← PowerSeries.expand_mul, ← hA_eq,
      show (eulerProdPow R 2).expand 3 (by decide) = J6 by
        simp only [J6, eulerProdPow_eq_expand R (by decide : 2 ≠ 0),
          eulerProdPow_eq_expand R (by decide : 6 ≠ 0), ← PowerSeries.expand_mul]] at h; exact h
  have hΦ1_A : Φ1 * A = Φ9 * (A - 2 * B) := by
    have hf15 : (fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5)).expand 3 (by decide) * A = Φ9 * P9 := by
      have h := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg15_mul_fTheta12_eq_phiNeg3_mul_psi3 R)
      rw [map_mul, map_mul, ← hA_eq, ← PowerSeries.expand_mul, ← PowerSeries.expand_mul] at h; exact h
    linear_combination A * phiNeg_dissect_three R - 2 * X * hf15
  have hA_cc : A.constantCoeff = 1 := by
    rw [hA_eq, PowerSeries.constantCoeff_expand]
    exact Core.BilateralTheta.constantCoeff_fTheta_eq_one PowerSeries.constantCoeff_X (by simp)
  have hΦ1_P3 : Φ1 * P3 = J6 * (A - 2 * B) :=
    (isUnit_of_constantCoeff_eq_one hA_cc).mul_left_cancel <| by
      linear_combination P3 * hΦ1_A + (A - 2 * B) * hΦ9_P3
  apply (isUnit_of_constantCoeff_eq_one (by simp [P3, PowerSeries.constantCoeff_expand] : (P3 ^ 2).constantCoeff = 1)).mul_left_cancel
  rw [ramanujanPsi_dissect_three R]
  linear_combination (A + B) * P9 * ((Φ1 * P3 + J6 * (A - 2 * B)) * hΦ1_P3 + 3 * (Φ9 * P3 + J6 * A) * hΦ9_P3) +
    4 * J6 ^ 2 * ramanujanPsi_cubic_norm R

end ProductIdentities

/-! ### Section 3: Appell–Lerch Steps 1–3 (`LN_p013_mt6_05` and `LN_p013_mt6_06`) -/

section CubicAppellProof

lemma h1sq : (1 : ℤ) ^ 2 = 1 := by norm_num
lemma hm1sq : (-1 : ℤ) ^ 2 = 1 := by norm_num

private lemma toLSQ_unit_ne_zero (f : ℤ⟦X⟧) (hf : f.constantCoeff = 1) : toLSQ f ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun x : LSQ ↦ x.coeff 0) h0
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, coeff_toLSQ_ofNat, PowerSeries.coeff_zero_eq_constantCoeff,
    hf, Int.cast_one, HahnSeries.coeff_zero] at hc
  norm_num at hc

private lemma jT_m1_2_3 : jTheta (-1) 2 3 (by omega) = toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) := by
  simpa only [show (3 : ℤ) - 1 = 2 by norm_num, toLSQ_fTheta12_eq_jTheta.symm] using
    jTheta_sub hm1sq 1 (Q := 3) (by omega)

private lemma jT_m1_3_3 : jTheta (-1) 3 3 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) := by
  have h := jTheta_shift hm1sq 0 (Q := 3) (by omega)
  simp only [zero_add, zC_neg, zC_one, neg_neg, neg_zero, qPow_zero, one_mul] at h
  exact h.trans (jTheta_psi (k := 3) (by decide))

private lemma jT_1_1_3 : jTheta 1 1 3 (by omega) = toLSQ (eulerProd ℤ) := by
  simpa only [Nat.cast_one, mul_one, eulerProdPow_one] using jTheta_euler (k := 1) (by decide)

private lemma f12_sq_psi3_ne_zero :
    toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) ^ 2 * toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (toLSQ_unit_ne_zero _
    (Core.BilateralTheta.constantCoeff_fTheta_eq_one PowerSeries.constantCoeff_X (by simp))))
    (toLSQ_unit_ne_zero _ (by simp [PowerSeries.constantCoeff_expand]))

private lemma toLSQ_fTheta12_sq_mul_psi3_mul_phiNeg_sq :
    toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) ^ 2 * toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) *
      toLSQ (negSubst ℤ (ramanujanPhi ℤ)) ^ 2 =
      toLSQ (eulerProd ℤ) ^ 2 * toLSQ (eulerProdPow ℤ 3) ^ 3 := by
  simpa only [map_mul, map_pow] using congrArg toLSQ (fTheta12_sq_mul_psi3_mul_phiNeg_sq ℤ)

/-- **Step 1**: `2 * appellM(1, 0, 3, -1, 0) = 4 * ψ(q³) ψ₆(q) + φ(-q)²`.
Follows in one shot from `appellM_change_z_ax0` at `Q = 3`, `z₁ = -q, z₂ = -1`. -/
theorem appellM_1_0_3_m1_0_eq :
    2 * appellM h1sq 0 3 hm1sq 0 (by omega) =
      4 * toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) * toLSQ (psi6 ℤ) +
        toLSQ (negSubst ℤ (ramanujanPhi ℤ)) ^ 2 := by
  have hcz := appellM_change_z_ax0 hm1sq hm1sq 1 0 (Q := 3) (by omega)
    (by intro h; norm_num at h) (by intro h; norm_num at h)
  have hpsi3 : jTheta (-1) 0 3 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) :=
    jTheta_psi (k := 3) (by decide)
  rw [show (-1 : ℤ) * -1 = 1 by norm_num, show (1 : ℤ) - 0 = 1 by norm_num,
    show (1 : ℤ) + 0 = 1 by norm_num, show (3 : ℤ).toNat = 3 by decide,
    toLSQ_fTheta12_eq_jTheta.symm, hpsi3,
    toLSQ_fTheta12_mul_psi6_eq_appellM.symm, jT_1_1_3, zC_neg, zC_one, qPow_zero] at hcz
  exact mul_left_cancel₀ f12_sq_psi3_ne_zero <| by
    linear_combination -hcz - toLSQ_fTheta12_sq_mul_psi3_mul_phiNeg_sq

/-- Helper 2a (`appellM_change_z` at `sx = 1, ax = 1, Q = 3, z₁ = -q, z₂ = -q²`):
`2 * appellM(1, 1, 3, -1, 1) = f(q, q²) φ₆(q) - φ(-q)²`. -/
lemma appellM_1_1_3_m1_1_eq :
    2 * appellM h1sq 1 3 hm1sq 1 (by omega) =
      toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) * toLSQ (phi6 ℤ) -
        toLSQ (negSubst ℤ (ramanujanPhi ℤ)) ^ 2 := by
  have hcz := appellM_change_z h1sq 1 hm1sq hm1sq 1 2 (Q := 3) (by omega)
    (by decide) (by intro h; norm_num at h) (by intro h; norm_num at h)
  have heul_neg1 : jTheta 1 (-1) 3 (by omega) = -qPow (-1) * toLSQ (eulerProd ℤ) := by
    rw [jTheta_neg h1sq 1 (by omega), zC_one, jT_1_1_3]; ring
  have heul4 : jTheta 1 4 3 (by omega) = -qPow (-1) * toLSQ (eulerProd ℤ) := by
    have h := jTheta_shift h1sq 1 (Q := 3) (by omega)
    simp only [show (1 : ℤ) + 3 = 4 by norm_num, zC_one, jT_1_1_3, neg_mul, one_mul] at h; rw [h]; ring
  rw [show (1 : ℤ) * -1 = -1 by norm_num, show (-1 : ℤ) * -1 = 1 by norm_num,
    show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num,
    show (1 : ℤ) - 2 = -1 by norm_num, show (2 : ℤ) + 2 = 4 by norm_num,
    show (3 : ℤ).toNat = 3 by decide, toLSQ_fTheta12_eq_jTheta.symm, jT_m1_2_3, jT_m1_3_3,
    heul_neg1, heul4, zC_neg, zC_one] at hcz
  have hq2 : qPow 2 * qPow (-1) * qPow (-1) = 1 := by
    rw [qPow_mul_qPow, qPow_mul_qPow, show (2 : ℤ) + -1 + -1 = 0 by norm_num, qPow_zero]
  exact mul_left_cancel₀ f12_sq_psi3_ne_zero <| by
    linear_combination hcz + toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) ^ 2 *
        toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) * toLSQ_fTheta12_mul_phi6_eq_appellM.symm -
      (toLSQ (eulerProd ℤ) ^ 2 * toLSQ (eulerProdPow ℤ 3) ^ 3) * hq2 +
      toLSQ_fTheta12_sq_mul_psi3_mul_phiNeg_sq

/-- Helper 2b (`appellM_change_z` at `sx = 1, ax = 1, Q = 3, z₁ = -1, z₂ = -q²`):
`appellM(1, 1, 3, -1, 0) = ψ(q³) φ₆(q)`. -/
lemma appellM_1_1_3_m1_0_eq :
    appellM h1sq 1 3 hm1sq 0 (by omega) =
      toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) * toLSQ (phi6 ℤ) := by
  have hcz := appellM_change_z h1sq 1 hm1sq hm1sq 0 2 (Q := 3) (by omega)
    (by decide) (by intro h; norm_num at h) (by intro h; norm_num at h)
  have hj30 : jTheta 1 3 3 (by omega) = 0 := by
    have h := jTheta_shift h1sq 0 (Q := 3) (by omega); rw [zero_add, jTheta_zero_one, mul_zero] at h; exact h
  have hpsi3 : jTheta (-1) 0 3 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) :=
    jTheta_psi (k := 3) (by decide)
  rw [show (1 : ℤ) * -1 = -1 by norm_num, show (-1 : ℤ) * -1 = 1 by norm_num,
    show (1 : ℤ) + 0 = 1 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num,
    toLSQ_fTheta12_eq_jTheta.symm, jT_m1_2_3, hpsi3, jT_m1_3_3, hj30, mul_zero] at hcz
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero_LSQ f12_sq_psi3_ne_zero) <| by
    linear_combination hcz + 2 * toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) *
      toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) ^ 2 * toLSQ_fTheta12_mul_phi6_eq_appellM.symm

/-- **Step 2** (`appellM_raw_dissect` at `n = 3` on `appellM(1, 0, 1, -1, 0)`):
`2 * q * appellM(1, 0, 1, -1, 0) = 4 * ψ(q) (q φ₆(q³) - ψ₆(q³)) - 3 * q * φ(-q³)²`. -/
theorem appellM_1_0_1_m1_0_dissect3 :
    2 * qPow 1 * appellM h1sq 0 1 hm1sq 0 (by omega) =
      4 * toLSQ (ramanujanPsi ℤ) *
        (qPow 1 * toLSQ ((phi6 ℤ).expand 3 (by decide)) - toLSQ ((psi6 ℤ).expand 3 (by decide))) -
      3 * qPow 1 * toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)) ^ 2 := by
  have hraw := appellM_raw_dissect (n := 3) (by decide) h1sq 0 (Q := 1) (by omega) hm1sq 0
    (by rintro ⟨m, hm⟩; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hraw
  have h_shift9 : ∀ (ax az : ℤ),
      appellM h1sq ax 9 hm1sq (az + 9) (by omega) = qPow (-az) * appellM h1sq ax 9 hm1sq az (by omega) := fun ax az ↦ by
    simpa only [zC_neg, zC_one, neg_neg, one_mul] using appellM_shift_z h1sq ax hm1sq az (Q := 9) (by omega)
  have h_inv9 : ∀ (ax az : ℤ),
      appellM h1sq (-ax) 9 hm1sq (-az) (by omega) = qPow (ax - az) * appellM h1sq ax 9 hm1sq az (by omega) := fun ax az ↦ by
    simpa only [one_mul, zC_neg, zC_one, neg_neg] using appellM_inv h1sq ax hm1sq az (Q := 9) (by omega)
  have hm_3_3 : 2 * appellM h1sq 3 9 hm1sq 3 (by omega) =
      toLSQ ((fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide)) * toLSQ ((phi6 ℤ).expand 3 (by decide)) -
      toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)) ^ 2 := by
    have h := congrArg (lsExpand 3 (by decide)) appellM_1_1_3_m1_1_eq
    rw [map_mul, map_sub, map_mul, map_pow, map_ofNat, lsExpand_appellM, lsExpand_toLSQ, lsExpand_toLSQ, lsExpand_toLSQ] at h
    simpa only [Nat.cast_ofNat, show (3 : ℤ) * 1 = 3 by norm_num, show (3 : ℤ) * 3 = 9 by norm_num] using h
  have hm_3_6 : 2 * appellM h1sq 3 9 hm1sq 6 (by omega) =
      toLSQ ((fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide)) * toLSQ ((phi6 ℤ).expand 3 (by decide)) := by
    have h := congrArg (lsExpand 3 (by decide)) toLSQ_fTheta12_mul_phi6_eq_appellM
    rw [map_mul, map_mul, map_ofNat, lsExpand_appellM, lsExpand_toLSQ, lsExpand_toLSQ] at h
    simpa only [Nat.cast_ofNat, show (3 : ℤ) * 1 = 3 by norm_num, show (3 : ℤ) * 3 = 9 by norm_num,
      show (3 : ℤ) * 2 = 6 by norm_num] using h.symm
  have hm_3_9 : appellM h1sq 3 9 hm1sq 9 (by omega) =
      toLSQ ((ramanujanPsi ℤ).expand 9 (by decide)) * toLSQ ((phi6 ℤ).expand 3 (by decide)) := by
    have hsh := h_shift9 3 0; simp only [zero_add, neg_zero, qPow_zero, one_mul] at hsh; rw [hsh]
    have h := congrArg (lsExpand 3 (by decide)) appellM_1_1_3_m1_0_eq
    rw [map_mul, lsExpand_appellM, lsExpand_toLSQ, lsExpand_toLSQ, ← PowerSeries.expand_mul] at h
    simpa only [Nat.cast_ofNat, show (3 : ℤ) * 1 = 3 by norm_num, show (3 : ℤ) * 3 = 9 by norm_num, mul_zero] using h
  have hm_0_3 : appellM h1sq 0 9 hm1sq 3 (by omega) =
      toLSQ ((fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide)) * toLSQ ((psi6 ℤ).expand 3 (by decide)) := by
    have h := congrArg (lsExpand 3 (by decide)) toLSQ_fTheta12_mul_psi6_eq_appellM
    rw [map_mul, lsExpand_appellM, lsExpand_toLSQ, lsExpand_toLSQ] at h
    simpa only [Nat.cast_ofNat, show (3 : ℤ) * 1 = 3 by norm_num, show (3 : ℤ) * 3 = 9 by norm_num, mul_zero] using h.symm
  have hm_0_6 : appellM h1sq 0 9 hm1sq 6 (by omega) = appellM h1sq 0 9 hm1sq 3 (by omega) := by
    have h1 := h_shift9 0 (-3); have h2 := h_inv9 0 3
    simp only [show (-3 : ℤ) + 9 = 6 by norm_num, neg_neg, neg_zero, zero_sub] at h1 h2
    rw [h1, h2, ← mul_assoc, qPow_mul_qPow, add_neg_cancel, qPow_zero, one_mul]
  have hm_0_12 : appellM h1sq 0 9 hm1sq 12 (by omega) = qPow (-3) * appellM h1sq 0 9 hm1sq 3 (by omega) := by
    simpa only [show (3 : ℤ) + 9 = 12 by norm_num] using h_shift9 0 3
  have hm_0_9 : 2 * appellM h1sq 0 9 hm1sq 9 (by omega) =
      4 * toLSQ ((ramanujanPsi ℤ).expand 9 (by decide)) * toLSQ ((psi6 ℤ).expand 3 (by decide)) +
      toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)) ^ 2 := by
    have hsh := h_shift9 0 0; simp only [zero_add, neg_zero, qPow_zero, one_mul] at hsh; rw [hsh]
    have h := congrArg (lsExpand 3 (by decide)) appellM_1_0_3_m1_0_eq
    rw [map_mul, map_add, map_mul, map_mul, map_pow, map_ofNat, map_ofNat,
      lsExpand_appellM, lsExpand_toLSQ, lsExpand_toLSQ, lsExpand_toLSQ, ← PowerSeries.expand_mul] at h
    simpa only [Nat.cast_ofNat, mul_zero, show (3 : ℤ) * 3 = 9 by norm_num, show (3 : ℕ) * 3 = 9 by decide] using h
  have hm_m3_9 : qPow (-2) * appellM h1sq (-3) 9 hm1sq 9 (by omega) = qPow 1 * appellM h1sq 3 9 hm1sq 9 (by omega) := by
    have h1 := h_shift9 (-3) 0; have h2 := h_inv9 3 0; have h3 := h_shift9 3 0
    simp only [zero_add, neg_zero, qPow_zero, one_mul, sub_zero] at h1 h2 h3
    rw [h1, h2, ← h3, ← mul_assoc, qPow_mul_qPow, show (-2 : ℤ) + 3 = 1 by norm_num]
  have hm_m3_12 : appellM h1sq (-3) 9 hm1sq 12 (by omega) = appellM h1sq 3 9 hm1sq 6 (by omega) := by
    have h1 := h_shift9 (-3) 3; have h2 := h_shift9 (-3) (-6); have h3 := h_inv9 3 6
    simp only [show (3 : ℤ) + 9 = 12 by norm_num, show (-6 : ℤ) + 9 = 3 by norm_num,
      neg_neg, show (3 : ℤ) - 6 = -3 by norm_num] at h1 h2 h3
    rw [h1, h2, h3, ← mul_assoc, ← mul_assoc, qPow_mul_qPow, qPow_mul_qPow,
      show (-3 : ℤ) + 6 + -3 = 0 by norm_num, qPow_zero, one_mul]
  have hm_m3_15 : qPow 3 * appellM h1sq (-3) 9 hm1sq 15 (by omega) = appellM h1sq 3 9 hm1sq 3 (by omega) := by
    have h1 := h_shift9 (-3) 6; have h2 := h_shift9 (-3) (-3); have h3 := h_inv9 3 3
    simp only [show (6 : ℤ) + 9 = 15 by norm_num, show (-3 : ℤ) + 9 = 6 by norm_num,
      neg_neg, sub_self, qPow_zero, one_mul] at h1 h2 h3
    rw [h1, h2, h3, ← mul_assoc, ← mul_assoc, qPow_mul_qPow, qPow_mul_qPow,
      show (3 : ℤ) + -6 + 3 = 0 by norm_num, qPow_zero, one_mul]
  have hdis_psi : toLSQ (ramanujanPsi ℤ) =
      toLSQ ((fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 3 (by decide)) +
      qPow 1 * toLSQ ((ramanujanPsi ℤ).expand 9 (by decide)) := by
    have h := ramanujanPsi_dissect_three ℤ; rw [dissect_three_zero_ramanujanPsi_eq_fTheta12] at h
    simpa only [map_add, map_mul, toLSQ_X] using congrArg toLSQ h
  have hraw' : appellM h1sq 0 1 hm1sq 0 (by omega) =
      2 * (appellM h1sq 3 9 hm1sq 3 (by omega) + appellM h1sq 3 9 hm1sq 6 (by omega) +
        qPow 1 * appellM h1sq 3 9 hm1sq 9 (by omega)) -
      (2 * qPow (-1) * appellM h1sq 0 9 hm1sq 3 (by omega) + appellM h1sq 0 9 hm1sq 9 (by omega)) := by
    have hz1 : ∀ n : ℤ, zSignPow (-(-1 : ℤ)) n = 1 := fun n ↦ by rw [neg_neg, zSignPow_one_base]
    have hzm2 : zSignPow (-1 : ℤ) 2 = 1 := by rw [show (2 : ℤ) = 2 * 1 by norm_num, zSignPow_two_mul]
    simp only [hz1, one_mul, mul_one, zero_mul, add_zero] at hraw
    have hraw2 : appellM h1sq 0 1 hm1sq 0 (by omega) =
        appellM h1sq 3 9 hm1sq 3 (by omega) + -(qPow (-1) * appellM h1sq 0 9 hm1sq 6 (by omega)) +
        qPow (-2) * appellM h1sq (-3) 9 hm1sq 9 (by omega) +
        (appellM h1sq 3 9 hm1sq 6 (by omega) + -appellM h1sq 0 9 hm1sq 9 (by omega) +
         appellM h1sq (-3) 9 hm1sq 12 (by omega)) +
        (qPow 1 * appellM h1sq 3 9 hm1sq 9 (by omega) + -(qPow 2 * appellM h1sq 0 9 hm1sq 12 (by omega)) +
         qPow 3 * appellM h1sq (-3) 9 hm1sq 15 (by omega)) := by
      convert hraw using 1; norm_num [qPow_zero, hzm2, zSignPow_zero, zSignPow_one, zC_neg, zC_one]
    rw [hraw2, hm_0_6, hm_0_12, hm_m3_9, hm_m3_12, hm_m3_15,
      show qPow 2 * (qPow (-3) * appellM h1sq 0 9 hm1sq 3 (by omega)) =
        qPow (-1) * appellM h1sq 0 9 hm1sq 3 (by omega) by
        rw [← mul_assoc, qPow_mul_qPow, show (2 : ℤ) + -3 = -1 by norm_num]]; ring
  have hq1m1 : qPow 1 * qPow (-1) = 1 := by rw [qPow_mul_qPow, add_neg_cancel, qPow_zero]
  linear_combination 2 * qPow 1 * hraw' + 2 * qPow 1 * hm_3_3 + 2 * qPow 1 * hm_3_6 +
    4 * qPow 1 ^ 2 * hm_3_9 - qPow 1 * hm_0_9 - 4 * hm_0_3 -
    4 * appellM h1sq 0 9 hm1sq 3 (by omega) * hq1m1 -
    4 * (qPow 1 * toLSQ ((phi6 ℤ).expand 3 (by decide)) - toLSQ ((psi6 ℤ).expand 3 (by decide))) * hdis_psi

/-- **Step 3** (`lsExpand 3` of Step 2 combined with Step 1, transferred to `ℤ⟦X⟧`):
`4 * ψ(q³) * (q³ φ₆(q⁹) - q³ ψ₆(q) - ψ₆(q⁹)) = q³ * (φ(-q)² + 3 φ(-q⁹)²)`. -/
theorem cubic_dissect_cleared_Z :
    4 * (ramanujanPsi ℤ).expand 3 (by decide) *
      ((X : ℤ⟦X⟧) ^ 3 * (phi6 ℤ).expand 9 (by decide) - (X : ℤ⟦X⟧) ^ 3 * psi6 ℤ -
        (psi6 ℤ).expand 9 (by decide)) =
    (X : ℤ⟦X⟧) ^ 3 * (negSubst ℤ (ramanujanPhi ℤ) ^ 2 +
      3 * ((negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide)) ^ 2) := by
  apply toLSQ_injective
  have h2 := congrArg (lsExpand 3 (by decide)) appellM_1_0_1_m1_0_dissect3
  rw [map_mul, map_mul, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, map_mul, map_pow,
    map_ofNat, map_ofNat, map_ofNat, lsExpand_qPow, lsExpand_appellM, lsExpand_toLSQ,
    lsExpand_toLSQ, lsExpand_toLSQ, lsExpand_toLSQ,
    ← PowerSeries.expand_mul, ← PowerSeries.expand_mul, ← PowerSeries.expand_mul] at h2
  simp only [Nat.cast_ofNat, mul_one, mul_zero] at h2
  rw [map_mul, map_mul, map_sub, map_sub, map_mul, map_mul, map_ofNat, toLSQ_X_pow,
    map_mul, toLSQ_X_pow, map_add, map_pow, map_mul, map_pow, map_ofNat]
  simp only [Nat.cast_ofNat]
  linear_combination -h2 + qPow 3 * appellM_1_0_3_m1_0_eq

/-- **Catalog ID: LN_p013_mt6_05**
Sixth-order cubic dissection identity (Lost Notebook p. 13), over any commutative ring `R`:
`φ₆(q⁹) - ψ₆(q) - q⁻³ψ₆(q⁹) = ψ(q³) f(-q⁶)² / (ψ(q) ψ(q⁹))` (cleared by `q³`). -/
theorem LN_p013_mt6_05 (R : Type*) [CommRing R] : LN_p013_mt6_05_statement R := by
  have hZ : LN_p013_mt6_05_statement ℤ := by
    unfold LN_p013_mt6_05_statement
    set P1 : ℤ⟦X⟧ := ramanujanPsi ℤ
    set P3 : ℤ⟦X⟧ := (ramanujanPsi ℤ).expand 3 (by decide)
    set P9 : ℤ⟦X⟧ := (ramanujanPsi ℤ).expand 9 (by decide)
    have h4 := cubic_norm_phiNeg_identity ℤ
    rw [eulerProdPow_eq_expand ℤ (by decide : 6 ≠ 0)] at h4
    have hinv := mul_invOfUnit_of_eq_one (by simp [P1, P9, PowerSeries.constantCoeff_expand] : (P1 * P9).constantCoeff = 1)
    have h4P_ne : (4 * P3 * (P1 * P9)) ≠ 0 := fun h0 ↦ by
      have hc := congrArg PowerSeries.constantCoeff h0
      simp only [P1, P3, P9, map_mul, map_ofNat, PowerSeries.constantCoeff_expand,
        constantCoeff_ramanujanPsi, mul_one, map_zero] at hc
      norm_num at hc
    exact mul_left_cancel₀ h4P_ne <| by
      linear_combination (P1 * P9) * cubic_dissect_cleared_Z + (X : ℤ⟦X⟧) ^ 3 * h4 -
        ((X : ℤ⟦X⟧) ^ 3 * (4 * P3 ^ 2 * ((eulerProd ℤ).expand 6 (by decide)) ^ 2)) * hinv
  have hmap_phi6 : PowerSeries.map (Int.castRingHom R) (phi6 ℤ) = phi6 R := by
    unfold phi6; rw [map_psSum (Int.castRingHom R)]; refine psSum_congr fun n ↦ ?_
    rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.map_X,
      map_qPochhammer, PowerSeries.map_X, map_pow, PowerSeries.map_X,
      map_invOfUnit_one _ (constantCoeff_qPochhammer_eq_one (by simp) _), map_qPochhammer, map_neg, PowerSeries.map_X]
  have hmap_psi6 : PowerSeries.map (Int.castRingHom R) (psi6 ℤ) = psi6 R := by
    unfold psi6; rw [map_psSum (Int.castRingHom R)]; refine psSum_congr fun n ↦ ?_
    rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.map_X,
      map_qPochhammer, PowerSeries.map_X, map_pow, PowerSeries.map_X,
      map_invOfUnit_one _ (constantCoeff_qPochhammer_eq_one (by simp) _), map_qPochhammer, map_neg, PowerSeries.map_X]
  unfold LN_p013_mt6_05_statement at hZ ⊢
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  have hcc : (ramanujanPsi ℤ * (ramanujanPsi ℤ).expand 9 (by decide)).constantCoeff = 1 := by
    simp [PowerSeries.constantCoeff_expand]
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
    PowerSeries.map_X, map_expand, map_expand, map_expand, map_expand, hmap_phi6, hmap_psi6,
    map_ramanujanPsi, map_eulerProd, map_invOfUnit_one _ hcc, map_mul, map_expand, map_ramanujanPsi] at hmap
  exact hmap

/-- **Catalog ID: LN_p013_mt6_06**
Sixth-order cubic dissection identity (Lost Notebook p. 13), over any commutative ring `R`:
`(ψ₆(ωq) - ψ₆(ω²q)) / ((ω - ω²) q) = ψ(q) ψ(q⁹) (q³; q⁶)²_∞ / ψ(q³)` (cleared by `q`). -/
theorem LN_p013_mt6_06 (R : Type*) [CommRing R] : LN_p013_mt6_06_statement R :=
  LN_p013_mt6_05_implies_06 R (LN_p013_mt6_05 R)

end CubicAppellProof

end LostNotebook.MockTheta.SixthOrder
