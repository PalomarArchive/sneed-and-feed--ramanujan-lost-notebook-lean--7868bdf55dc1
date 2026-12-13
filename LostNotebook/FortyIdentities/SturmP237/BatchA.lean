/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP237.RRMonomials

/-!
# Book p. 237 Forty Identities — Batch A (`LN_p237_id07, 09, 10, 11, 12`)

Shared `etaFormalProd`/`TruncCheck` bridge lemmas at `B ≤ 48` together with complete
modular-Sturm proofs of the first five remaining Book p. 237 Rogers–Ramanujan identities:
* `LN_p237_id07` (level 36, `k = 2`, `B = 12`):
  `G(-x) G(x⁹) - x² H(-x) H(x⁹) = χ(-x) χ(x⁹) / χ(-x⁶)`
* `LN_p237_id09` (level 44, `k = 4`, `B = 24`):
  `U² + x V² = χ(x)³ χ(x¹¹)³`
* `LN_p237_id10` (level 44, `k = 2`, `B = 12`):
  `U V + x = χ(x)² χ(x¹¹)²`
* `LN_p237_id11` (level 34, `k = 4`, `B = 18`):
  `U / V = χ(-x) / χ(-x¹⁷)`
* `LN_p237_id12` (level 34, `k = 4`, `B = 18`):
  `(U V)⁴ - x (U V)² = (χ(-x¹⁷)/χ(-x))³ (1 + x² (χ(-x)/χ(-x¹⁷))³)²`
-/

@[expose] public section

open Finset PowerSeries LostNotebook LostNotebook.Core.ModularSturm

namespace LostNotebook.FortyIdentities.SturmP237

/-! ### Section 1: Shared `etaFormalProd`, `χ`, and `Matches` Helpers -/

section SharedHelpers

lemma negSubst_ramanujanChi_expand_mul_int {d : ℕ} (hd : d ≠ 0) :
    (negSubst ℤ (ramanujanChi ℤ)).expand d hd * eulerProdPow ℤ (2 * d) = eulerProdPow ℤ d := by
  have h := congrArg (PowerSeries.expand d hd) (negSubst_ramanujanChi_mul_eulerProdPow_two ℤ)
  rw [map_mul, ← eulerProdPow_eq_expand ℤ hd] at h
  have h2 : (eulerProdPow ℤ 2).expand d hd = eulerProdPow ℤ (2 * d) := by
    rw [eulerProdPow_eq_expand ℤ (by decide : (2 : ℕ) ≠ 0),
      eulerProdPow_eq_expand ℤ (by omega : 2 * d ≠ 0)]
    ext n
    by_cases hdiv : 2 * d ∣ n
    · obtain ⟨m, rfl⟩ := hdiv
      have heq : 2 * d * m = d * (2 * m) := by ring
      rw [heq, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, ← heq,
        PowerSeries.coeff_expand_mul]
    · by_cases hd' : d ∣ n
      · obtain ⟨m, rfl⟩ := hd'
        have h2' : ¬ 2 ∣ m := fun ⟨t, ht⟩ ↦ hdiv ⟨t, by rw [ht]; ring⟩
        rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2',
          PowerSeries.coeff_expand_of_not_dvd (2 * d) (by omega) _ hdiv]
      · rw [PowerSeries.coeff_expand_of_not_dvd d hd _ hd',
          PowerSeries.coeff_expand_of_not_dvd (2 * d) (by omega) _ hdiv]
  rwa [h2] at h

lemma ramanujanChi_expand_mul_int {d : ℕ} (hd : d ≠ 0) :
    (ramanujanChi ℤ).expand d hd * eulerProdPow ℤ d * eulerProdPow ℤ (4 * d) =
      eulerProdPow ℤ (2 * d) ^ 2 := by
  have h := congrArg (PowerSeries.expand d hd)
    (ramanujanChi_mul_eulerProd_mul_eulerProdPow_four ℤ)
  rw [map_mul, map_mul, map_pow, ← eulerProdPow_eq_expand ℤ hd] at h
  have hexp : ∀ k : ℕ, (hk : k ≠ 0) → (eulerProdPow ℤ k).expand d hd = eulerProdPow ℤ (k * d) := by
    intro k hk
    rw [eulerProdPow_eq_expand ℤ hk, eulerProdPow_eq_expand ℤ (mul_ne_zero hk hd)]
    ext n
    by_cases hdiv : k * d ∣ n
    · obtain ⟨m, rfl⟩ := hdiv
      have heq : k * d * m = d * (k * m) := by ring
      rw [heq, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, ← heq,
        PowerSeries.coeff_expand_mul]
    · by_cases hd' : d ∣ n
      · obtain ⟨m, rfl⟩ := hd'
        have hk' : ¬ k ∣ m := fun ⟨t, ht⟩ ↦ hdiv ⟨t, by rw [ht]; ring⟩
        rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_of_not_dvd k hk _ hk',
          PowerSeries.coeff_expand_of_not_dvd (k * d) (mul_ne_zero hk hd) _ hdiv]
      · rw [PowerSeries.coeff_expand_of_not_dvd d hd _ hd',
          PowerSeries.coeff_expand_of_not_dvd (k * d) (mul_ne_zero hk hd) _ hdiv]
  rwa [hexp 4 (by decide), hexp 2 (by decide)] at h

lemma etaFormalProd_add (N : ℕ) (r s : ℕ → ℤ) :
    etaFormalProd ℤ N (fun δ ↦ r δ + s δ) = etaFormalProd ℤ N r * etaFormalProd ℤ N s := by
  simp only [etaFormalProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun δ _ ↦ ?_
  split_ifs with h
  · simp
  · rw [← Units.val_mul, _root_.zpow_add]

lemma etaFormalProd_pow (N : ℕ) (r : ℕ → ℤ) (n : ℕ) :
    etaFormalProd ℤ N r ^ n = etaFormalProd ℤ N (fun δ ↦ (n : ℤ) * r δ) := by
  rw [etaFormalProd, etaFormalProd, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun δ _ ↦ ?_
  split_ifs with h
  · simp
  · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]

lemma etaFormalProd_single {N d : ℕ} (hd : d ∈ N.divisors) (hd0 : d ≠ 0) (e : ℤ) :
    etaFormalProd ℤ N (fun δ ↦ if δ = d then e else 0) =
      ((eulerProdUnit ℤ hd0 ^ e : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
  rw [etaFormalProd, Finset.prod_eq_single d]
  · simp [hd0]
  · intro δ _ hne; split_ifs <;> simp
  · intro h; exact absurd hd h

lemma chiNeg_expand_eq_etaFormalProd {N d : ℕ} (hd : d ∈ N.divisors) (h2d : 2 * d ∈ N.divisors)
    (hd0 : d ≠ 0) :
    (negSubst ℤ (ramanujanChi ℤ)).expand d hd0 =
      etaFormalProd ℤ N (fun δ ↦ (if δ = d then 1 else 0) + (if δ = 2 * d then -1 else 0)) := by
  have h2d0 : 2 * d ≠ 0 := by omega
  rw [etaFormalProd_add, etaFormalProd_single hd hd0 1, etaFormalProd_single h2d h2d0 (-1)]
  apply (isUnit_eulerProdPow ℤ h2d0).mul_right_cancel
  rw [negSubst_ramanujanChi_expand_mul_int hd0, mul_assoc]
  have hinv : ((eulerProdUnit ℤ h2d0 ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * eulerProdPow ℤ (2 * d) = 1 := by
    rw [← coe_eulerProdUnit ℤ h2d0, ← Units.val_mul, zpow_neg_one, inv_mul_cancel, Units.val_one]
  rw [hinv, mul_one, zpow_one, coe_eulerProdUnit]

lemma chiPos_expand_eq_etaFormalProd {N d : ℕ} (hd : d ∈ N.divisors) (h2d : 2 * d ∈ N.divisors)
    (h4d : 4 * d ∈ N.divisors) (hd0 : d ≠ 0) :
    (ramanujanChi ℤ).expand d hd0 =
      etaFormalProd ℤ N (fun δ ↦ (if δ = 2 * d then 2 else 0) +
        (if δ = d then -1 else 0) + (if δ = 4 * d then -1 else 0)) := by
  have h2d0 : 2 * d ≠ 0 := by omega
  have h4d0 : 4 * d ≠ 0 := by omega
  rw [etaFormalProd_add, etaFormalProd_add, etaFormalProd_single h2d h2d0 2,
    etaFormalProd_single hd hd0 (-1), etaFormalProd_single h4d h4d0 (-1)]
  apply ((isUnit_eulerProdPow ℤ hd0).mul (isUnit_eulerProdPow ℤ h4d0)).mul_right_cancel
  have hlhs : (ramanujanChi ℤ).expand d hd0 * (eulerProdPow ℤ d * eulerProdPow ℤ (4 * d)) =
      eulerProdPow ℤ (2 * d) ^ 2 := by
    rw [← mul_assoc]; exact ramanujanChi_expand_mul_int hd0
  have hinv1 : ((eulerProdUnit ℤ hd0 ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * eulerProdPow ℤ d = 1 := by
    rw [← coe_eulerProdUnit ℤ hd0, ← Units.val_mul, zpow_neg_one, inv_mul_cancel, Units.val_one]
  have hinv4 : ((eulerProdUnit ℤ h4d0 ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * eulerProdPow ℤ (4 * d) = 1 := by
    rw [← coe_eulerProdUnit ℤ h4d0, ← Units.val_mul, zpow_neg_one, inv_mul_cancel, Units.val_one]
  have hsq : ((eulerProdUnit ℤ h2d0 ^ (2 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) = eulerProdPow ℤ (2 * d) ^ 2 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val,
      coe_eulerProdUnit]
  rw [hlhs, hsq]
  calc eulerProdPow ℤ (2 * d) ^ 2
      = eulerProdPow ℤ (2 * d) ^ 2 * 1 * 1 := by ring
    _ = eulerProdPow ℤ (2 * d) ^ 2 *
          (((eulerProdUnit ℤ hd0 ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * eulerProdPow ℤ d) *
          (((eulerProdUnit ℤ h4d0 ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * eulerProdPow ℤ (4 * d)) := by
          rw [hinv1, hinv4]
    _ = _ := by ring

lemma Matches.mono {B₁ B₂ : ℕ} {f : ℤ⟦X⟧} {a : List ℤ} (h : B₁ ≤ B₂) (hf : Matches B₂ f a) :
    Matches B₁ f a := fun i hi ↦ hf i (hi.trans h)

lemma coeff_mul_eq_zero_of_left_le {B : ℕ} {f g : ℤ⟦X⟧}
    (hf : ∀ i ≤ B, f.coeff i = 0) : ∀ i ≤ B, (f * g).coeff i = 0 := fun i hi ↦ by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * g.coeff b)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hf j (hji.trans hi), zero_mul]

lemma coeff_X_pow_mul_eq_zero_le {B v : ℕ} {f : ℤ⟦X⟧}
    (hf : ∀ i ≤ B - v, f.coeff i = 0) : ∀ i ≤ B, ((X : ℤ⟦X⟧) ^ v * f).coeff i = 0 := fun i hi ↦ by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · exact hf (i - v) (by omega)
  · rfl

lemma coeff_zero_rogersG_expand (d : ℕ) (hd : d ≠ 0) :
    ((rogersG ℤ).expand d hd).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand,
    constantCoeff_rogersG]

lemma coeff_zero_rogersH_expand (d : ℕ) (hd : d ≠ 0) :
    ((rogersH ℤ).expand d hd).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand,
    constantCoeff_rogersH]

lemma coeff_zero_chi_expand (d : ℕ) (hd : d ≠ 0) :
    ((ramanujanChi ℤ).expand d hd).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand,
    constantCoeff_ramanujanChi]

lemma coeff_zero_nchi_expand (d : ℕ) (hd : d ≠ 0) :
    ((negSubst ℤ (ramanujanChi ℤ)).expand d hd).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand,
    constantCoeff_negSubst, constantCoeff_ramanujanChi]

lemma coeff_zero_RRFactor {N : ℕ} (F : RRFactor N)
    (hpos : if F.isB then 0 < (F.r - F.s) / 5 else 0 < (F.r + F.s) / 5) :
    F.formalSeries.coeff 0 = 1 := by
  rcases F with ⟨isB, r, s, hr, hs, hr0, hs0, hn5, hcond⟩
  cases isB <;> simp only [RRFactor.formalSeries, Bool.false_eq_true, ↓reduceIte,
    PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_sub, map_mul, map_pow,
    PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_expand,
    constantCoeff_rogersG, constantCoeff_rogersH] at hpos ⊢ <;>
    simp [zero_pow hpos.ne']

/-- Precomputed coefficient lists up to degree `48` for `eulerProd`, `rogersG`, `rogersH`,
`χ(-q)`, and `χ(q)`. -/
def lE48 : List ℤ :=
  [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
   0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]

def lG48 : List ℤ :=
  [1, 1, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 9, 10, 12, 14, 17, 19, 23, 26, 31, 35, 41, 46, 54, 61, 70,
   79, 91, 102, 117, 131, 149, 167, 189, 211, 239, 266, 299, 333, 374, 415, 465, 515, 575, 637,
   709, 783, 871]

def lH48 : List ℤ :=
  [1, 0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 6, 6, 8, 9, 11, 12, 15, 16, 20, 22, 26, 29, 35, 38, 45, 50,
   58, 64, 75, 82, 95, 105, 120, 133, 152, 167, 190, 210, 237, 261, 295, 324, 364, 401, 448, 493,
   551]

def lNChi48 : List ℤ :=
  [1, -1, 0, -1, 1, -1, 1, -1, 2, -2, 2, -2, 3, -3, 3, -4, 5, -5, 5, -6, 7, -8, 8, -9, 11, -12,
   12, -14, 16, -17, 18, -20, 23, -25, 26, -29, 33, -35, 37, -41, 46, -49, 52, -57, 63, -68, 72,
   -78, 87]

def lChi48 : List ℤ :=
  [1, 1, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 5, 5, 5, 6, 7, 8, 8, 9, 11, 12, 12, 14, 16, 17,
   18, 20, 23, 25, 26, 29, 33, 35, 37, 41, 46, 49, 52, 57, 63, 68, 72, 78, 87]

theorem matches_E48 : Matches 48 (eulerProd ℤ) lE48 :=
  (matches_eulerProd 48 6 (by decide)).of_lEq rfl

theorem matches_G48 : Matches 48 (rogersG ℤ) lG48 := by
  refine Matches.of_unit_mul (f := eulerProd ℤ) (a := lE48)
    (c := lTheta1D 48 5 qA sAlt)
    (by rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProd])
    matches_E48 (matches_rogersG_mul_eulerProd 48 5 (by decide)) (mul_comm _ _) rfl

theorem matches_H48 : Matches 48 (rogersH ℤ) lH48 := by
  refine Matches.of_unit_mul (f := eulerProd ℤ) (a := lE48)
    (c := lTheta1D 48 5 qB sAlt)
    (by rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProd])
    matches_E48 (matches_rogersH_mul_eulerProd 48 5 (by decide)) (mul_comm _ _) rfl

theorem matches_NChi48 : Matches 48 (negSubst ℤ (ramanujanChi ℤ)) lNChi48 := by
  have hE2 : Matches 48 (eulerProdPow ℤ 2) (lExpand 48 2 lE48) := by
    rw [eulerProdPow_eq_expand ℤ (by decide)]
    exact matches_E48.expand (by decide)
  refine Matches.of_unit_mul (f := eulerProdPow ℤ 2)
    (by rw [PowerSeries.coeff_zero_eq_constantCoeff, eulerProdPow_eq_expand ℤ (by decide),
      PowerSeries.constantCoeff_expand, constantCoeff_eulerProd])
    hE2 matches_E48 (by rw [mul_comm]; exact negSubst_ramanujanChi_mul_eulerProdPow_two ℤ) rfl

theorem matches_Chi48 : Matches 48 (ramanujanChi ℤ) lChi48 := by
  have h := matches_NChi48.negSubst
  have hneg : negSubst ℤ (negSubst ℤ (ramanujanChi ℤ)) = ramanujanChi ℤ := by
    ext n; simp
  rw [hneg] at h
  exact h.of_lEq rfl

lemma Matches.rrFactor {N B : ℕ} (hB : B ≤ 48) (F : RRFactor N) :
    Matches B F.formalSeries
      (if F.isB then
        lSub B (lMul B (lExpand B F.r lG48) (lExpand B F.s lH48))
          (lShift B ((F.r - F.s) / 5) (lMul B (lExpand B F.r lH48) (lExpand B F.s lG48)))
      else
        lAdd B (lMul B (lExpand B F.r lG48) (lExpand B F.s lG48))
          (lShift B ((F.r + F.s) / 5) (lMul B (lExpand B F.r lH48) (lExpand B F.s lH48)))) := by
  rcases F with ⟨isB, r, s, hr, hs, hr0, hs0, hn5, hcond⟩
  have hG := matches_G48.mono hB
  have hH := matches_H48.mono hB
  cases isB
  · simpa [RRFactor.formalSeries] using
      ((hG.expand hr0).mul (hG.expand hs0)).add
        (((hH.expand hr0).mul (hH.expand hs0)).X_pow_mul ((r + s) / 5))
  · simpa [RRFactor.formalSeries] using
      ((hG.expand hr0).mul (hH.expand hs0)).sub
        (((hH.expand hr0).mul (hG.expand hs0)).X_pow_mul ((r - s) / 5))

end SharedHelpers

/-! ### Section 2: `LN_p237_id07` (Level 36, Weight 2, Sturm Bound `B = 12`) -/

section ID07

private def m07_0 : ℕ → ℤ
  | 1 => -1 | 2 => 3 | 4 => -1 | 6 => -1 | 9 => 1 | 12 => 1 | _ => 0

private def m07_1 : ℕ → ℤ
  | 2 => 2 | 4 => -1 | 6 => -2 | 12 => 2 | 18 => 2 | 36 => -1 | _ => 0

private def rBase07 : ℕ → ℤ
  | 1 => -2 | 2 => 6 | 4 => -2 | 6 => -4 | 9 => 2 | 12 => 4 | _ => 0

private noncomputable def piece07 : RRModPiece 36 2 :=
  (rrA07SqPiece 2 1 m07_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).sub
    (rrMonomialPiece 36 2 1 [] m07_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private lemma id07_cleared_int :
    formalA07 * (negSubst ℤ (ramanujanChi ℤ)).expand 6 (by decide) =
      negSubst ℤ (ramanujanChi ℤ) * (ramanujanChi ℤ).expand 9 (by decide) := by
  set c1 : ℤ⟦X⟧ := negSubst ℤ (ramanujanChi ℤ)
  set c6 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 6 (by decide)
  set p9 : ℤ⟦X⟧ := (ramanujanChi ℤ).expand 9 (by decide)
  have hc1_eq : c1 = etaFormalProd ℤ 36 (fun δ ↦ (if δ = 1 then 1 else 0) + (if δ = 2 then -1 else 0)) := by
    simpa [c1, PowerSeries.expand_one] using
      chiNeg_expand_eq_etaFormalProd (N := 36) (d := 1) (by decide) (by decide) (by decide)
  have hc6_eq : c6 = etaFormalProd ℤ 36 (fun δ ↦ (if δ = 6 then 1 else 0) + (if δ = 12 then -1 else 0)) :=
    chiNeg_expand_eq_etaFormalProd (N := 36) (d := 6) (by decide) (by decide) (by decide)
  have hp9_eq : p9 = etaFormalProd ℤ 36 (fun δ ↦ (if δ = 18 then 2 else 0) +
      (if δ = 9 then -1 else 0) + (if δ = 36 then -1 else 0)) :=
    chiPos_expand_eq_etaFormalProd (N := 36) (d := 9) (by decide) (by decide) (by decide) (by decide)
  have he0 : etaFormalProd ℤ 36 (fun δ ↦ 2 * m07_0 δ) = c6 ^ 2 * etaFormalProd ℤ 36 rBase07 := by
    rw [hc6_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h4 : δ = 4 <;>
      by_cases h6 : δ = 6 <;> by_cases h9 : δ = 9 <;> by_cases h12 : δ = 12 <;>
      simp [m07_0, rBase07, h1, h2, h4, h6, h9, h12]
  have he1 : etaFormalProd ℤ 36 (fun δ ↦ 2 * m07_1 δ) =
      c1 ^ 2 * p9 ^ 2 * etaFormalProd ℤ 36 rBase07 := by
    rw [hc1_eq, hp9_eq, etaFormalProd_pow, etaFormalProd_pow, ← etaFormalProd_add, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h4 : δ = 4 <;>
      by_cases h6 : δ = 6 <;> by_cases h9 : δ = 9 <;> by_cases h12 : δ = 12 <;>
      by_cases h18 : δ = 18 <;> by_cases h36 : δ = 36 <;>
      simp [m07_1, rBase07, h1, h2, h4, h6, h9, h12, h18, h36]
  have hser : piece07.series =
      X ^ 1 * ((formalA07 * c6 - c1 * p9) * (formalA07 * c6 + c1 * p9)) *
        etaFormalProd ℤ 36 rBase07 := by
    simp only [piece07, RRModPiece.sub, rrA07SqPiece, rrMonomialPiece, List.map_nil, List.prod_nil,
      mul_one]
    rw [he0, he1]; ring
  have hA07_m : Matches 11 formalA07
      (lSub 11 (lMul 11 (lNegSubst 11 lG48) (lExpand 11 9 lG48))
        (lShift 11 2 (lMul 11 (lNegSubst 11 lH48) (lExpand 11 9 lH48)))) := by
    have hG := matches_G48.mono (by decide : 11 ≤ 48)
    have hH := matches_H48.mono (by decide : 11 ≤ 48)
    exact (hG.negSubst.mul (hG.expand (by decide))).sub
      ((hH.negSubst.mul (hH.expand (by decide))).X_pow_mul 2)
  have hdiff_m : Matches 11 (formalA07 * c6 - c1 * p9)
      (lSub 11
        (lMul 11 (lSub 11 (lMul 11 (lNegSubst 11 lG48) (lExpand 11 9 lG48))
          (lShift 11 2 (lMul 11 (lNegSubst 11 lH48) (lExpand 11 9 lH48))))
          (lExpand 11 6 lNChi48))
        (lMul 11 lNChi48 (lExpand 11 9 lChi48))) :=
    (hA07_m.mul ((matches_NChi48.mono (by decide)).expand (by decide))).sub
      ((matches_NChi48.mono (by decide)).mul ((matches_Chi48.mono (by decide)).expand (by decide)))
  have hdiff_zero : ∀ i ≤ 11, (formalA07 * c6 - c1 * p9).coeff i = 0 :=
    hdiff_m.coeff_eq_zero_of_lEq_zero rfl
  have hP0 : piece07.series = 0 := by
    refine piece07.eq_zero_of_sturm fun i hi ↦ ?_
    rw [dedekindPsi_thirtySix] at hi
    rw [hser, mul_assoc]
    exact coeff_X_pow_mul_eq_zero_le (B := 12) (v := 1)
      (coeff_mul_eq_zero_of_left_le (coeff_mul_eq_zero_of_left_le hdiff_zero)) i hi
  rw [hser] at hP0
  have h1 : X ^ 1 * ((formalA07 * c6 - c1 * p9) * (formalA07 * c6 + c1 * p9)) = 0 :=
    (isUnit_etaFormalProd ℤ 36 rBase07).mul_right_cancel (by simpa using hP0)
  have h2 : (formalA07 * c6 - c1 * p9) * (formalA07 * c6 + c1 * p9) = 0 :=
    eq_zero_of_X_pow_mul_eq_zero h1
  have hsq : (formalA07 * c6) ^ 2 = (c1 * p9) ^ 2 := by linear_combination h2
  have hA07_0 : PowerSeries.constantCoeff formalA07 = 1 := by
    simp [formalA07, constantCoeff_negSubst, constantCoeff_rogersG, PowerSeries.constantCoeff_expand]
  refine eq_of_sq_eq_of_coeff_zero hsq ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hA07_0, c1, c6, p9,
      PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanChi]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hA07_0, c6,
      PowerSeries.constantCoeff_expand, constantCoeff_negSubst, constantCoeff_ramanujanChi,
      mul_one, ne_eq, one_ne_zero, not_false_eq_true]

/-- Catalog ID: LN_p237_id07
Book p. 237, line 6 (Berndt et al. Entry 3.25), cleared-denominator form over any commutative
ring `R`:
`(G(-x) G(x⁹) - x² H(-x) H(x⁹)) χ(-x⁶) = χ(-x) χ(x⁹)`. -/
theorem LN_p237_id07_cleared (R : Type*) [CommRing R] :
    (negSubst R (rogersG R) * (rogersG R).expand 9 (by decide) -
      X ^ 2 * (negSubst R (rogersH R) * (rogersH R).expand 9 (by decide))) *
        (negSubst R (ramanujanChi R)).expand 6 (by decide) =
      negSubst R (ramanujanChi R) * (ramanujanChi R).expand 9 (by decide) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id07_cleared_int
  simpa [formalA07, map_sub, map_mul, map_pow, PowerSeries.map_X, map_negSubst, map_expand,
    map_rogersG, map_rogersH, map_ramanujanChi] using h

/-- Catalog ID: LN_p237_id07
Book p. 237, line 6 (Berndt et al. Entry 3.25) over any field `K`:
`G(-x) G(x⁹) - x² H(-x) H(x⁹) = χ(-x) χ(x⁹) / χ(-x⁶)`. -/
theorem LN_p237_id07 {K : Type*} [Field K] :
    negSubst K (rogersG K) * (rogersG K).expand 9 (by decide) -
      X ^ 2 * (negSubst K (rogersH K) * (rogersH K).expand 9 (by decide)) =
      negSubst K (ramanujanChi K) * (ramanujanChi K).expand 9 (by decide) *
        ((negSubst K (ramanujanChi K)).expand 6 (by decide))⁻¹ := by
  set c6 : K⟦X⟧ := (negSubst K (ramanujanChi K)).expand 6 (by decide)
  have hc6 : IsUnit c6 :=
    (isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))
  apply hc6.mul_right_cancel
  have h1 : c6⁻¹ * c6 = 1 := by rw [mul_comm]; exact (eq_mul_inv_of_mul_eq hc6 (one_mul c6)).symm
  rw [LN_p237_id07_cleared K, mul_assoc, h1, mul_one]

end ID07

/-! ### Section 3: `LN_p237_id09` & `LN_p237_id10` (Level 44, `U, V` System) -/

section ID09_10

private def facU44 : RRFactor 44 :=
  RRFactor.mkA 1 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def facV44 : RRFactor 44 :=
  RRFactor.mkA 4 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! #### `LN_p237_id09` (Weight 4, Sturm Bound `B = 24`) -/

private def m09_base : ℕ → ℤ
  | 1 => 1 | 2 => 1 | 11 => 1 | 22 => 1 | _ => 0

private def m09_rhs : ℕ → ℤ
  | 1 => -2 | 2 => 7 | 4 => -3 | 11 => -2 | 22 => 7 | 44 => -3 | _ => 0

private noncomputable def piece09 : RRModPiece 44 4 :=
  let p0 := rrMonomialPiece 44 4 0 [facU44, facU44, facU44, facU44] m09_base
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p1 := rrMonomialPiece 44 4 1 [facU44, facU44, facV44, facV44] m09_base
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p2 := rrMonomialPiece 44 4 2 [facV44, facV44, facV44, facV44] m09_base
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p3 := rrMonomialPiece 44 4 0 [] m09_rhs
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  ((p0.add (p1.smulInt 2)).add p2).sub p3

private lemma id09_int :
    facU44.formalSeries ^ 2 + X * facV44.formalSeries ^ 2 =
      ramanujanChi ℤ ^ 3 * (ramanujanChi ℤ).expand 11 (by decide) ^ 3 := by
  set U := facU44.formalSeries
  set V := facV44.formalSeries
  set p1 : ℤ⟦X⟧ := ramanujanChi ℤ
  set p11 : ℤ⟦X⟧ := (ramanujanChi ℤ).expand 11 (by decide)
  have hp1_eq : p1 = etaFormalProd ℤ 44 (fun δ ↦ (if δ = 2 then 2 else 0) +
      (if δ = 1 then -1 else 0) + (if δ = 4 then -1 else 0)) := by
    simpa [p1, PowerSeries.expand_one] using
      chiPos_expand_eq_etaFormalProd (N := 44) (d := 1) (by decide) (by decide) (by decide) (by decide)
  have hp11_eq : p11 = etaFormalProd ℤ 44 (fun δ ↦ (if δ = 22 then 2 else 0) +
      (if δ = 11 then -1 else 0) + (if δ = 44 then -1 else 0)) :=
    chiPos_expand_eq_etaFormalProd (N := 44) (d := 11) (by decide) (by decide) (by decide) (by decide)
  have he_rhs : etaFormalProd ℤ 44 (fun δ ↦ 2 * m09_rhs δ) =
      p1 ^ 6 * p11 ^ 6 * etaFormalProd ℤ 44 (fun δ ↦ 2 * m09_base δ) := by
    rw [hp1_eq, hp11_eq, etaFormalProd_pow, etaFormalProd_pow, ← etaFormalProd_add, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h4 : δ = 4 <;>
      by_cases h11 : δ = 11 <;> by_cases h22 : δ = 22 <;> by_cases h44 : δ = 44 <;>
      simp [m09_rhs, m09_base, h1, h2, h4, h11, h22, h44]
  have hser : piece09.series =
      ((U ^ 2 + X * V ^ 2 - p1 ^ 3 * p11 ^ 3) * (U ^ 2 + X * V ^ 2 + p1 ^ 3 * p11 ^ 3)) *
        etaFormalProd ℤ 44 (fun δ ↦ 2 * m09_base δ) := by
    simp only [piece09, RRModPiece.add, RRModPiece.sub, RRModPiece.smulInt, rrMonomialPiece,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_zero, pow_one, one_mul,
      mul_one, map_ofNat]
    rw [he_rhs]; ring
  let lU44 : List ℤ :=
    [1, 1, 1, 1, 2, 2, 3, 3, 4, 6, 6, 8, 10, 11, 13, 16, 19, 22, 26, 30, 35, 41, 47, 54, 63]
  let lV44 : List ℤ :=
    [1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 1, 2, 3]
  have hU_m : Matches 24 U lU44 := (Matches.rrFactor (B := 24) (by decide) facU44).of_lEq rfl
  have hV_m : Matches 24 V lV44 := (Matches.rrFactor (B := 24) (by decide) facV44).of_lEq rfl
  have hp1_m := matches_Chi48.mono (by decide : 24 ≤ 48)
  have hp11_m := (matches_Chi48.mono (by decide : 24 ≤ 48)).expand (k := 11) (by decide)
  have hdiff_m := ((hU_m.pow 2).add ((hV_m.pow 2).X_pow_mul 1)).sub ((hp1_m.pow 3).mul (hp11_m.pow 3))
  have hdiff_zero : ∀ i ≤ 24, (U ^ 2 + X * V ^ 2 - p1 ^ 3 * p11 ^ 3).coeff i = 0 := by
    simpa [pow_one] using hdiff_m.coeff_eq_zero_of_lEq_zero rfl
  have hP0 : piece09.series = 0 := by
    refine piece09.eq_zero_of_sturm fun i hi ↦ ?_
    rw [dedekindPsi_fortyFour] at hi
    rw [hser]
    exact coeff_mul_eq_zero_of_left_le (coeff_mul_eq_zero_of_left_le hdiff_zero) i hi
  rw [hser] at hP0
  have h1 : (U ^ 2 + X * V ^ 2 - p1 ^ 3 * p11 ^ 3) * (U ^ 2 + X * V ^ 2 + p1 ^ 3 * p11 ^ 3) = 0 :=
    (isUnit_etaFormalProd ℤ 44 _).mul_right_cancel (by simpa using hP0)
  have hsq : (U ^ 2 + X * V ^ 2) ^ 2 = (p1 ^ 3 * p11 ^ 3) ^ 2 := by linear_combination h1
  have hU0 : PowerSeries.constantCoeff U = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_RRFactor facU44 (by decide)
  refine eq_of_sq_eq_of_coeff_zero hsq ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, map_pow, hU0,
      PowerSeries.constantCoeff_X, zero_mul, add_zero, one_pow, p1, p11,
      constantCoeff_ramanujanChi, PowerSeries.constantCoeff_expand, mul_one]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, map_pow, hU0,
      PowerSeries.constantCoeff_X, zero_mul, add_zero, one_pow, ne_eq, one_ne_zero,
      not_false_eq_true]

/-- Catalog ID: LN_p237_id09
Book p. 237, lines 8–10 (first relation of level-44 `U, V` system; Berndt et al. Entry 3.27)
over any commutative ring `R`:
`U² + x V² = χ(x)³ χ(x¹¹)³`, where `U = G(x) G(x⁴⁴) + x⁹ H(x) H(x⁴⁴)` and
`V = G(x⁴) G(x¹¹) + x³ H(x⁴) H(x¹¹)`. -/
theorem LN_p237_id09 (R : Type*) [CommRing R] :
    (rogersG R * (rogersG R).expand 44 (by decide) +
      X ^ 9 * (rogersH R * (rogersH R).expand 44 (by decide))) ^ 2 +
    X * ((rogersG R).expand 4 (by decide) * (rogersG R).expand 11 (by decide) +
      X ^ 3 * ((rogersH R).expand 4 (by decide) * (rogersH R).expand 11 (by decide))) ^ 2 =
    ramanujanChi R ^ 3 * (ramanujanChi R).expand 11 (by decide) ^ 3 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id09_int
  simpa [facU44, facV44, RRFactor.mkA, RRFactor.formalSeries, PowerSeries.expand_one,
    map_add, map_mul, map_pow, PowerSeries.map_X, map_expand, map_rogersG, map_rogersH,
    map_ramanujanChi] using h

/-! #### `LN_p237_id10` (Weight 2, Sturm Bound `B = 12`) -/

private def m10_base : ℕ → ℤ
  | 1 => 1 | 11 => 1 | _ => 0

private def m10_rhs : ℕ → ℤ
  | 2 => 2 | 4 => -1 | 22 => 2 | 44 => -1 | _ => 0

private noncomputable def piece10 : RRModPiece 44 2 :=
  let p0 := rrMonomialPiece 44 2 0 [facU44, facV44] m10_base
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p1 := rrMonomialPiece 44 2 1 [] m10_base
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p2 := rrMonomialPiece 44 2 0 [] m10_rhs
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (p0.add p1).sub p2

private lemma id10_int :
    facU44.formalSeries * facV44.formalSeries + X =
      ramanujanChi ℤ ^ 2 * (ramanujanChi ℤ).expand 11 (by decide) ^ 2 := by
  set U := facU44.formalSeries
  set V := facV44.formalSeries
  set p1 : ℤ⟦X⟧ := ramanujanChi ℤ
  set p11 : ℤ⟦X⟧ := (ramanujanChi ℤ).expand 11 (by decide)
  have hp1_eq : p1 = etaFormalProd ℤ 44 (fun δ ↦ (if δ = 2 then 2 else 0) +
      (if δ = 1 then -1 else 0) + (if δ = 4 then -1 else 0)) := by
    simpa [p1, PowerSeries.expand_one] using
      chiPos_expand_eq_etaFormalProd (N := 44) (d := 1) (by decide) (by decide) (by decide) (by decide)
  have hp11_eq : p11 = etaFormalProd ℤ 44 (fun δ ↦ (if δ = 22 then 2 else 0) +
      (if δ = 11 then -1 else 0) + (if δ = 44 then -1 else 0)) :=
    chiPos_expand_eq_etaFormalProd (N := 44) (d := 11) (by decide) (by decide) (by decide) (by decide)
  have he_rhs : etaFormalProd ℤ 44 (fun δ ↦ 2 * m10_rhs δ) =
      p1 ^ 2 * p11 ^ 2 * etaFormalProd ℤ 44 (fun δ ↦ 2 * m10_base δ) := by
    rw [hp1_eq, hp11_eq, etaFormalProd_pow, etaFormalProd_pow, ← etaFormalProd_add, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h4 : δ = 4 <;>
      by_cases h11 : δ = 11 <;> by_cases h22 : δ = 22 <;> by_cases h44 : δ = 44 <;>
      simp [m10_rhs, m10_base, h1, h2, h4, h11, h22, h44]
  have hser : piece10.series =
      (U * V + X - p1 ^ 2 * p11 ^ 2) * etaFormalProd ℤ 44 (fun δ ↦ 2 * m10_base δ) := by
    simp only [piece10, RRModPiece.add, RRModPiece.sub, rrMonomialPiece,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_zero, pow_one, one_mul,
      mul_one]
    rw [he_rhs]; ring
  have hU_m := Matches.rrFactor (B := 12) (by decide) facU44
  have hV_m := Matches.rrFactor (B := 12) (by decide) facV44
  have hp1_m := matches_Chi48.mono (by decide : 12 ≤ 48)
  have hp11_m := (matches_Chi48.mono (by decide : 12 ≤ 48)).expand (k := 11) (by decide)
  have hX_m : Matches 12 (X : ℤ⟦X⟧) (lShift 12 1 (lOne 12)) := by
    simpa using (matches_one 12).X_pow_mul 1
  have hdiff_m := ((hU_m.mul hV_m).add hX_m).sub ((hp1_m.pow 2).mul (hp11_m.pow 2))
  have hdiff_zero : ∀ i ≤ 12, (U * V + X - p1 ^ 2 * p11 ^ 2).coeff i = 0 :=
    hdiff_m.coeff_eq_zero_of_lEq_zero rfl
  have hP0 : piece10.series = 0 := by
    refine piece10.eq_zero_of_sturm fun i hi ↦ ?_
    rw [dedekindPsi_fortyFour] at hi
    rw [hser]
    exact coeff_mul_eq_zero_of_left_le hdiff_zero i hi
  rw [hser] at hP0
  exact sub_eq_zero.mp ((isUnit_etaFormalProd ℤ 44 _).mul_right_cancel (by simpa using hP0))

/-- Catalog ID: LN_p237_id10
Book p. 237, lines 8–10 (second relation of level-44 `U, V` system; Berndt et al. Entry 3.27)
over any commutative ring `R`:
`U V + x = χ(x)² χ(x¹¹)²`, where `U = G(x) G(x⁴⁴) + x⁹ H(x) H(x⁴⁴)` and
`V = G(x⁴) G(x¹¹) + x³ H(x⁴) H(x¹¹)`. -/
theorem LN_p237_id10 (R : Type*) [CommRing R] :
    (rogersG R * (rogersG R).expand 44 (by decide) +
      X ^ 9 * (rogersH R * (rogersH R).expand 44 (by decide))) *
    ((rogersG R).expand 4 (by decide) * (rogersG R).expand 11 (by decide) +
      X ^ 3 * ((rogersH R).expand 4 (by decide) * (rogersH R).expand 11 (by decide))) + X =
    ramanujanChi R ^ 2 * (ramanujanChi R).expand 11 (by decide) ^ 2 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id10_int
  simpa [facU44, facV44, RRFactor.mkA, RRFactor.formalSeries, PowerSeries.expand_one,
    map_add, map_mul, map_pow, PowerSeries.map_X, map_expand, map_rogersG, map_rogersH,
    map_ramanujanChi] using h

end ID09_10

/-! ### Section 4: `LN_p237_id11` & `LN_p237_id12` (Level 34, `U, V` System) -/

section ID11_12

private def facU34 : RRFactor 34 :=
  RRFactor.mkB 17 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def facV34 : RRFactor 34 :=
  RRFactor.mkA 1 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! #### `LN_p237_id11` (Weight 4, Sturm Bound `B = 18`) -/

private def m11_0 : ℕ → ℤ
  | 1 => 1 | 2 => 2 | 17 => 1 | _ => 0

private def m11_1 : ℕ → ℤ
  | 1 => 2 | 2 => 1 | 34 => 1 | _ => 0

private def rBase11 : ℕ → ℤ
  | 1 => 2 | 2 => 4 | 34 => 2 | _ => 0

private noncomputable def piece11 : RRModPiece 34 4 :=
  (rrMonomialPiece 34 4 2 [facU34, facU34] m11_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).sub
  (rrMonomialPiece 34 4 2 [facV34, facV34] m11_1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private lemma id11_cleared_int :
    facU34.formalSeries * (negSubst ℤ (ramanujanChi ℤ)).expand 17 (by decide) =
      facV34.formalSeries * negSubst ℤ (ramanujanChi ℤ) := by
  set U := facU34.formalSeries
  set V := facV34.formalSeries
  set c1 : ℤ⟦X⟧ := negSubst ℤ (ramanujanChi ℤ)
  set c17 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 17 (by decide)
  have hc1_eq : c1 = etaFormalProd ℤ 34 (fun δ ↦ (if δ = 1 then 1 else 0) + (if δ = 2 then -1 else 0)) := by
    simpa [c1, PowerSeries.expand_one] using
      chiNeg_expand_eq_etaFormalProd (N := 34) (d := 1) (by decide) (by decide) (by decide)
  have hc17_eq : c17 = etaFormalProd ℤ 34 (fun δ ↦ (if δ = 17 then 1 else 0) + (if δ = 34 then -1 else 0)) :=
    chiNeg_expand_eq_etaFormalProd (N := 34) (d := 17) (by decide) (by decide) (by decide)
  have he0 : etaFormalProd ℤ 34 (fun δ ↦ 2 * m11_0 δ) = c17 ^ 2 * etaFormalProd ℤ 34 rBase11 := by
    rw [hc17_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h17 : δ = 17 <;> by_cases h34 : δ = 34 <;>
      simp [m11_0, rBase11, h1, h2, h17, h34]
  have he1 : etaFormalProd ℤ 34 (fun δ ↦ 2 * m11_1 δ) = c1 ^ 2 * etaFormalProd ℤ 34 rBase11 := by
    rw [hc1_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h17 : δ = 17 <;> by_cases h34 : δ = 34 <;>
      simp [m11_1, rBase11, h1, h2, h17, h34]
  have hser : piece11.series =
      X ^ 2 * ((U * c17 - V * c1) * (U * c17 + V * c1)) * etaFormalProd ℤ 34 rBase11 := by
    simp only [piece11, RRModPiece.sub, rrMonomialPiece, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [he0, he1]; ring
  let lU34 : List ℤ := [1, 0, 0, -1, 1, -1, 1, -1, 1, -1, 1, -2, 2, -2, 2, -3, 3]
  let lV34 : List ℤ := [1, 1, 1, 1, 2, 2, 3, 4, 4, 6, 7, 8, 10, 12, 14, 17, 20]
  have hU_m : Matches 16 U lU34 := (Matches.rrFactor (B := 16) (by decide) facU34).of_lEq rfl
  have hV_m : Matches 16 V lV34 := (Matches.rrFactor (B := 16) (by decide) facV34).of_lEq rfl
  have hc1_m := matches_NChi48.mono (by decide : 16 ≤ 48)
  have hc17_m := (matches_NChi48.mono (by decide : 16 ≤ 48)).expand (k := 17) (by decide)
  have hdiff_zero : ∀ i ≤ 16, (U * c17 - V * c1).coeff i = 0 :=
    ((hU_m.mul hc17_m).sub (hV_m.mul hc1_m)).coeff_eq_zero_of_lEq_zero rfl
  have hP0 : piece11.series = 0 := by
    refine piece11.eq_zero_of_sturm fun i hi ↦ ?_
    rw [dedekindPsi_thirtyFour] at hi
    rw [hser, mul_assoc]
    exact coeff_X_pow_mul_eq_zero_le (B := 18) (v := 2)
      (coeff_mul_eq_zero_of_left_le (coeff_mul_eq_zero_of_left_le hdiff_zero)) i hi
  rw [hser] at hP0
  have h1 : X ^ 2 * ((U * c17 - V * c1) * (U * c17 + V * c1)) = 0 :=
    (isUnit_etaFormalProd ℤ 34 rBase11).mul_right_cancel (by simpa using hP0)
  have h2 : (U * c17 - V * c1) * (U * c17 + V * c1) = 0 := eq_zero_of_X_pow_mul_eq_zero h1
  have hsq : (U * c17) ^ 2 = (V * c1) ^ 2 := by linear_combination h2
  have hU0 : PowerSeries.constantCoeff U = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_RRFactor facU34 (by decide)
  have hV0 : PowerSeries.constantCoeff V = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_RRFactor facV34 (by decide)
  refine eq_of_sq_eq_of_coeff_zero hsq ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hU0, hV0, c1, c17,
      constantCoeff_negSubst, constantCoeff_ramanujanChi, PowerSeries.constantCoeff_expand]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hU0, c17,
      constantCoeff_negSubst, constantCoeff_ramanujanChi, PowerSeries.constantCoeff_expand,
      mul_one, ne_eq, one_ne_zero, not_false_eq_true]

/-- Catalog ID: LN_p237_id11
Book p. 237, lines 11–13 (first relation of level-34 `U, V` system; Berndt et al. Entry 3.28),
cleared-denominator form over any commutative ring `R`:
`U χ(-x¹⁷) = V χ(-x)`, where `U = G(x¹⁷) H(x²) - x³ G(x²) H(x¹⁷)` and
`V = G(x) G(x³⁴) + x⁷ H(x) H(x³⁴)`. -/
theorem LN_p237_id11_cleared (R : Type*) [CommRing R] :
    ((rogersG R).expand 17 (by decide) * (rogersH R).expand 2 (by decide) -
      X ^ 3 * ((rogersG R).expand 2 (by decide) * (rogersH R).expand 17 (by decide))) *
        (negSubst R (ramanujanChi R)).expand 17 (by decide) =
      (rogersG R * (rogersG R).expand 34 (by decide) +
        X ^ 7 * (rogersH R * (rogersH R).expand 34 (by decide))) *
          negSubst R (ramanujanChi R) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id11_cleared_int
  simp only [facU34, facV34, RRFactor.mkA, RRFactor.mkB, RRFactor.formalSeries, Bool.false_eq_true,
    ↓reduceIte, map_add, map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_negSubst,
    map_rogersG, map_rogersH, map_ramanujanChi, PowerSeries.expand_one, AlgHom.id_apply,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv] at h
  linear_combination h

/-- Catalog ID: LN_p237_id11
Book p. 237, lines 11–13 (first relation of level-34 `U, V` system; Berndt et al. Entry 3.28)
over any field `K`:
`U / V = χ(-x) / χ(-x¹⁷)`. -/
theorem LN_p237_id11 {K : Type*} [Field K] :
    ((rogersG K).expand 17 (by decide) * (rogersH K).expand 2 (by decide) -
      X ^ 3 * ((rogersG K).expand 2 (by decide) * (rogersH K).expand 17 (by decide))) *
    (rogersG K * (rogersG K).expand 34 (by decide) +
      X ^ 7 * (rogersH K * (rogersH K).expand 34 (by decide)))⁻¹ =
    negSubst K (ramanujanChi K) * ((negSubst K (ramanujanChi K)).expand 17 (by decide))⁻¹ := by
  set U : K⟦X⟧ := (rogersG K).expand 17 (by decide) * (rogersH K).expand 2 (by decide) -
    X ^ 3 * ((rogersG K).expand 2 (by decide) * (rogersH K).expand 17 (by decide))
  set V : K⟦X⟧ := rogersG K * (rogersG K).expand 34 (by decide) +
    X ^ 7 * (rogersH K * (rogersH K).expand 34 (by decide))
  set c1 : K⟦X⟧ := negSubst K (ramanujanChi K)
  set c17 : K⟦X⟧ := (negSubst K (ramanujanChi K)).expand 17 (by decide)
  have hV : IsUnit V := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [V, constantCoeff_rogersG, PowerSeries.constantCoeff_expand]
  have hc17 : IsUnit c17 :=
    (isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))
  apply (hV.mul hc17).mul_right_cancel
  have hV1 : V⁻¹ * V = 1 := by rw [mul_comm]; exact (eq_mul_inv_of_mul_eq hV (one_mul V)).symm
  have hc17_1 : c17⁻¹ * c17 = 1 := by
    rw [mul_comm]; exact (eq_mul_inv_of_mul_eq hc17 (one_mul c17)).symm
  calc U * V⁻¹ * (V * c17) = U * (V⁻¹ * V) * c17 := by ring
    _ = U * c17 := by rw [hV1, mul_one]
    _ = V * c1 := LN_p237_id11_cleared K
    _ = V * c1 * (c17⁻¹ * c17) := by rw [hc17_1, mul_one]
    _ = c1 * c17⁻¹ * (V * c17) := by ring

/-! #### `LN_p237_id12` (Weight 4, Sturm Bound `B = 18`) -/

private def m12_base : ℕ → ℤ
  | 1 => 1 | 2 => 1 | 17 => 1 | 34 => 1 | _ => 0

private def m12_c17 : ℕ → ℤ
  | 2 => 2 | 17 => 2 | _ => 0

private def m12_c1 : ℕ → ℤ
  | 1 => 2 | 34 => 2 | _ => 0

private def rBase12 : ℕ → ℤ
  | 2 => 4 | 34 => 4 | _ => 0

private noncomputable def piece12 : RRModPiece 34 4 :=
  let p0 := rrMonomialPiece 34 4 2
    [facU34, facU34, facU34, facU34, facU34, facV34, facV34, facV34, facV34, facV34] m12_base
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p1 := rrMonomialPiece 34 4 3
    [facU34, facU34, facU34, facV34, facV34, facV34] m12_base
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p2 := rrMonomialPiece 34 4 2 [facV34, facV34] m12_c17
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p3 := rrMonomialPiece 34 4 4 [facU34, facV34] m12_base
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p4 := rrMonomialPiece 34 4 6 [facU34, facU34] m12_c1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (((p0.sub p1).sub p2).sub (p3.smulInt 2)).sub p4

private lemma id12_cleared_int :
    (negSubst ℤ (ramanujanChi ℤ)) ^ 3 * ((negSubst ℤ (ramanujanChi ℤ)).expand 17 (by decide)) ^ 3 *
      ((facU34.formalSeries * facV34.formalSeries) ^ 4 -
        X * (facU34.formalSeries * facV34.formalSeries) ^ 2) =
    (((negSubst ℤ (ramanujanChi ℤ)).expand 17 (by decide)) ^ 3 +
      X ^ 2 * (negSubst ℤ (ramanujanChi ℤ)) ^ 3) ^ 2 := by
  set U := facU34.formalSeries
  set V := facV34.formalSeries
  set c1 : ℤ⟦X⟧ := negSubst ℤ (ramanujanChi ℤ)
  set c17 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 17 (by decide)
  have hc1_eq : c1 = etaFormalProd ℤ 34 (fun δ ↦ (if δ = 1 then 1 else 0) + (if δ = 2 then -1 else 0)) := by
    simpa [c1, PowerSeries.expand_one] using
      chiNeg_expand_eq_etaFormalProd (N := 34) (d := 1) (by decide) (by decide) (by decide)
  have hc17_eq : c17 = etaFormalProd ℤ 34 (fun δ ↦ (if δ = 17 then 1 else 0) + (if δ = 34 then -1 else 0)) :=
    chiNeg_expand_eq_etaFormalProd (N := 34) (d := 17) (by decide) (by decide) (by decide)
  have he_base : etaFormalProd ℤ 34 (fun δ ↦ 2 * m12_base δ) =
      c1 ^ 2 * c17 ^ 2 * etaFormalProd ℤ 34 rBase12 := by
    rw [hc1_eq, hc17_eq, etaFormalProd_pow, etaFormalProd_pow, ← etaFormalProd_add, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h17 : δ = 17 <;> by_cases h34 : δ = 34 <;>
      simp [m12_base, rBase12, h1, h2, h17, h34]
  have he_c17 : etaFormalProd ℤ 34 (fun δ ↦ 2 * m12_c17 δ) =
      c17 ^ 4 * etaFormalProd ℤ 34 rBase12 := by
    rw [hc17_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h17 : δ = 17 <;> by_cases h34 : δ = 34 <;>
      simp [m12_c17, rBase12, h1, h2, h17, h34]
  have he_c1 : etaFormalProd ℤ 34 (fun δ ↦ 2 * m12_c1 δ) =
      c1 ^ 4 * etaFormalProd ℤ 34 rBase12 := by
    rw [hc1_eq, etaFormalProd_pow, ← etaFormalProd_add]
    congr 1; ext δ
    by_cases h1 : δ = 1 <;> by_cases h2 : δ = 2 <;> by_cases h17 : δ = 17 <;> by_cases h34 : δ = 34 <;>
      simp [m12_c1, rBase12, h1, h2, h17, h34]
  set S : ℤ⟦X⟧ := c1 ^ 2 * c17 ^ 2 * ((U * V) ^ 5 - X * (U * V) ^ 3 - 2 * X ^ 2 * (U * V)) -
    V ^ 2 * c17 ^ 4 - X ^ 4 * U ^ 2 * c1 ^ 4
  have hser : piece12.series = X ^ 2 * S * etaFormalProd ℤ 34 rBase12 := by
    simp only [piece12, RRModPiece.sub, RRModPiece.smulInt, rrMonomialPiece,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_ofNat]
    rw [he_base, he_c17, he_c1]
    simp only [S]
    ring
  let lU34 : List ℤ := [1, 0, 0, -1, 1, -1, 1, -1, 1, -1, 1, -2, 2, -2, 2, -3, 3]
  let lV34 : List ℤ := [1, 1, 1, 1, 2, 2, 3, 4, 4, 6, 7, 8, 10, 12, 14, 17, 20]
  let lUV34 : List ℤ := [1, 1, 1, 0, 2, 1, 3, 2, 4, 3, 6, 4, 7, 7, 10, 8, 14]
  have hU_m : Matches 16 U lU34 := (Matches.rrFactor (B := 16) (by decide) facU34).of_lEq rfl
  have hV_m : Matches 16 V lV34 := (Matches.rrFactor (B := 16) (by decide) facV34).of_lEq rfl
  have hc1_m := matches_NChi48.mono (by decide : 16 ≤ 48)
  have hc17_m := (matches_NChi48.mono (by decide : 16 ≤ 48)).expand (k := 17) (by decide)
  have hUV_m : Matches 16 (U * V) lUV34 := (hU_m.mul hV_m).of_lEq rfl
  have hS_zero : ∀ i ≤ 16, S.coeff i = 0 := by
    have h1 := ((hc1_m.pow 2).mul (hc17_m.pow 2)).mul
      (((hUV_m.pow 5).sub ((hUV_m.pow 3).X_pow_mul 1)).sub ((hUV_m.X_pow_mul 2).C_mul 2))
    have h2 := (hV_m.pow 2).mul (hc17_m.pow 4)
    have h3 := ((hU_m.pow 2).X_pow_mul 4).mul (hc1_m.pow 4)
    have hS_m := (h1.sub h2).sub h3
    simpa [S, map_ofNat, pow_one, mul_assoc] using hS_m.coeff_eq_zero_of_lEq_zero rfl
  have hP0 : piece12.series = 0 := by
    refine piece12.eq_zero_of_sturm fun i hi ↦ ?_
    rw [dedekindPsi_thirtyFour] at hi
    rw [hser, mul_assoc]
    exact coeff_X_pow_mul_eq_zero_le (B := 18) (v := 2)
      (coeff_mul_eq_zero_of_left_le hS_zero) i hi
  rw [hser] at hP0
  have h1 : X ^ 2 * S = 0 :=
    (isUnit_etaFormalProd ℤ 34 rBase12).mul_right_cancel (by simpa using hP0)
  have hS0 : S = 0 := eq_zero_of_X_pow_mul_eq_zero h1
  -- Combine `S = 0` with `id11_cleared_int` (`U * c17 = V * c1`) and cancel unit `U * V`
  have h11 : U * c17 = V * c1 := id11_cleared_int
  have hUV_unit : IsUnit (U * V) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_RRFactor facU34 (by decide), coeff_zero_RRFactor facV34 (by decide), mul_one]
    exact isUnit_one
  apply hUV_unit.mul_left_cancel
  calc U * V * (c1 ^ 3 * c17 ^ 3 * ((U * V) ^ 4 - X * (U * V) ^ 2))
      = c1 * c17 * (c1 ^ 2 * c17 ^ 2 * ((U * V) ^ 5 - X * (U * V) ^ 3 - 2 * X ^ 2 * (U * V))) +
          2 * X ^ 2 * (U * V) * c1 ^ 3 * c17 ^ 3 := by ring
    _ = c1 * c17 * (V ^ 2 * c17 ^ 4 + X ^ 4 * U ^ 2 * c1 ^ 4) +
          2 * X ^ 2 * (U * V) * c1 ^ 3 * c17 ^ 3 := by
          have hS' : c1 ^ 2 * c17 ^ 2 * ((U * V) ^ 5 - X * (U * V) ^ 3 - 2 * X ^ 2 * (U * V)) =
              V ^ 2 * c17 ^ 4 + X ^ 4 * U ^ 2 * c1 ^ 4 := by
            simp only [S] at hS0; linear_combination hS0
          rw [hS']
    _ = V * (V * c1) * c17 ^ 5 + X ^ 4 * U * (U * c17) * c1 ^ 5 +
          2 * X ^ 2 * (U * V) * c1 ^ 3 * c17 ^ 3 := by ring
    _ = V * (U * c17) * c17 ^ 5 + X ^ 4 * U * (V * c1) * c1 ^ 5 +
          2 * X ^ 2 * (U * V) * c1 ^ 3 * c17 ^ 3 := by rw [← h11, h11]
    _ = U * V * (c17 ^ 3 + X ^ 2 * c1 ^ 3) ^ 2 := by ring

/-- Catalog ID: LN_p237_id12
Book p. 237, lines 11–13 (second relation of level-34 `U, V` system; Berndt et al. Entry 3.28),
cleared-denominator form over any commutative ring `R`:
`χ(-x)³ χ(-x¹⁷)³ ((U V)⁴ - x (U V)²) = (χ(-x¹⁷)³ + x² χ(-x)³)²`. -/
theorem LN_p237_id12_cleared (R : Type*) [CommRing R] :
    (negSubst R (ramanujanChi R)) ^ 3 * ((negSubst R (ramanujanChi R)).expand 17 (by decide)) ^ 3 *
      ((((rogersG R).expand 17 (by decide) * (rogersH R).expand 2 (by decide) -
          X ^ 3 * ((rogersG R).expand 2 (by decide) * (rogersH R).expand 17 (by decide))) *
        (rogersG R * (rogersG R).expand 34 (by decide) +
          X ^ 7 * (rogersH R * (rogersH R).expand 34 (by decide)))) ^ 4 -
        X * (((rogersG R).expand 17 (by decide) * (rogersH R).expand 2 (by decide) -
          X ^ 3 * ((rogersG R).expand 2 (by decide) * (rogersH R).expand 17 (by decide))) *
        (rogersG R * (rogersG R).expand 34 (by decide) +
          X ^ 7 * (rogersH R * (rogersH R).expand 34 (by decide)))) ^ 2) =
    (((negSubst R (ramanujanChi R)).expand 17 (by decide)) ^ 3 +
      X ^ 2 * (negSubst R (ramanujanChi R)) ^ 3) ^ 2 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id12_cleared_int
  simp only [facU34, facV34, RRFactor.mkA, RRFactor.mkB, RRFactor.formalSeries, Bool.false_eq_true,
    ↓reduceIte, map_add, map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_negSubst,
    map_rogersG, map_rogersH, map_ramanujanChi, PowerSeries.expand_one, AlgHom.id_apply,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv] at h
  linear_combination h

/-- Catalog ID: LN_p237_id12
Book p. 237, lines 11–13 (second relation of level-34 `U, V` system; Berndt et al. Entry 3.28)
over any field `K`:
`(U V)⁴ - x (U V)² = (χ(-x¹⁷)/χ(-x))³ (1 + x² (χ(-x)/χ(-x¹⁷))³)²`. -/
theorem LN_p237_id12 {K : Type*} [Field K] :
    let U : K⟦X⟧ := (rogersG K).expand 17 (by decide) * (rogersH K).expand 2 (by decide) -
      X ^ 3 * ((rogersG K).expand 2 (by decide) * (rogersH K).expand 17 (by decide))
    let V : K⟦X⟧ := rogersG K * (rogersG K).expand 34 (by decide) +
      X ^ 7 * (rogersH K * (rogersH K).expand 34 (by decide))
    (U * V) ^ 4 - X * (U * V) ^ 2 =
      ((negSubst K (ramanujanChi K)).expand 17 (by decide) * (negSubst K (ramanujanChi K))⁻¹) ^ 3 *
        (1 + X ^ 2 * (negSubst K (ramanujanChi K) *
          ((negSubst K (ramanujanChi K)).expand 17 (by decide))⁻¹) ^ 3) ^ 2 := by
  intro U V
  set c1 : K⟦X⟧ := negSubst K (ramanujanChi K)
  set c17 : K⟦X⟧ := (negSubst K (ramanujanChi K)).expand 17 (by decide)
  have hc1 : IsUnit c1 := (isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)
  have hc17 : IsUnit c17 := (isUnit_expand_iff K (by decide)).mpr hc1
  apply ((hc1.pow 3).mul (hc17.pow 3)).mul_left_cancel
  have h1 : c1 * c1⁻¹ = 1 := (eq_mul_inv_of_mul_eq hc1 (one_mul c1)).symm
  have h17 : c17 * c17⁻¹ = 1 := (eq_mul_inv_of_mul_eq hc17 (one_mul c17)).symm
  have h1_3 : c1 ^ 3 * (c1⁻¹) ^ 3 = 1 := by rw [← mul_pow, h1, one_pow]
  have h17_3 : c17 ^ 3 * (c17⁻¹) ^ 3 = 1 := by rw [← mul_pow, h17, one_pow]
  rw [LN_p237_id12_cleared K]
  calc (c17 ^ 3 + X ^ 2 * c1 ^ 3) ^ 2
      = (c1 ^ 3 * (c1⁻¹) ^ 3) * (c17 ^ 3 + X ^ 2 * c1 ^ 3 * (c17 ^ 3 * (c17⁻¹) ^ 3)) ^ 2 := by
          rw [h1_3, h17_3, one_mul, mul_one]
    _ = c1 ^ 3 * c17 ^ 3 * ((c17 * c1⁻¹) ^ 3 * (1 + X ^ 2 * (c1 * c17⁻¹) ^ 3) ^ 2) := by ring

end ID11_12

end LostNotebook.FortyIdentities.SturmP237
