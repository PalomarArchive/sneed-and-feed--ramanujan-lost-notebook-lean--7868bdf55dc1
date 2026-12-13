/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm
public import LostNotebook.Core.PartitionTau
public import LostNotebook.PartitionTau.EisensteinIdentities
public import LostNotebook.PartitionTau.Mod5
public import LostNotebook.PartitionTau.Mod11
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Ramanujan's Mod-13 and Mod-121 Partition Congruences (`(14.1)` and `(18.8)`)

This module proves two Section 3 Partition & Tau entries from Ramanujan's manuscript
"Properties of `p(n)` and `τ(n)`":

* `LN_p155_eq14_1` (MS p. 21, eq. `(14.1)`):
  `∑_{n ≥ 0} p(13n + 6) x^n ≡ 11 (x; x)_∞^{11} (mod 13)`, proved purely algebraically in
  `(ZMod 13)⟦X⟧` via an explicit antiderivative of `Δ^7 - 11 Δ^{13}`.
* `LN_p166_eq18_8` (MS p. 32, eq. `(18.8)`):
  `p(121n + 116) ≡ 0 (mod 121)`, proved via a self-contained level-1 prime Hecke operator `T_p`
  on `ModularForm 𝒮ℒ k`, the exact weight-60 `SL(2, ℤ)` Sturm-bound identity for `T_11(Δ^5)`
  (Sturm bound `⌊60 / 12⌋ = 5`), the mod-11 antiderivative
  `Δ Q^{12} - 2 Δ^2 Q^9 + Δ^3 Q^6 = 8 qDeriv (Q^2)`, and prime-square Frobenius reduction mod `121`.
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm PowerSeries
open UpperHalfPlane hiding I
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.PartitionTau
open scoped CongruenceSubgroup MatrixGroups Manifold Real Topology

namespace LostNotebook.PartitionTau.SturmClosure

/-! ### Section 1: Ramanujan's Mod-13 Partition Identity `LN_p155_eq14_1` -/

section Mod13Closure

private lemma zmod13_cast_eq_zero (n : ℕ) (h : 13 ∣ n) : ((n : ℕ) : (ZMod 13)⟦X⟧) = 0 := by
  rw [← map_natCast (PowerSeries.C (R := ZMod 13)), (ZMod.natCast_eq_zero_iff n 13).mpr h, map_zero]

/-- Explicit antiderivative in `(ZMod 13)⟦X⟧`:
`Δ^7 - 11 Δ^{13} = qDeriv (Q * R * (2 + 8 Δ + 12 Δ^2 + 11 Δ^3 + 7 Δ^5 + 12 Δ^6 + 3 Δ^7 + 8 Δ^8 + 3 Δ^9 + 7 Δ^{11}))`. -/
theorem tauGenFun_pow_seven_sub_mod13 :
    let Q := eisensteinQ (ZMod 13)
    let R := eisensteinR (ZMod 13)
    let D := tauGenFun (ZMod 13)
    D ^ 7 - 11 * D ^ 13 =
      qDeriv (Q * R * (2 + 8 * D + 12 * D ^ 2 + 11 * D ^ 3 + 7 * D ^ 5 + 12 * D ^ 6 +
        3 * D ^ 7 + 8 * D ^ 8 + 3 * D ^ 9 + 7 * D ^ 11)) := by
  intro Q R D
  set P := eisensteinP (ZMod 13)
  have h13 : (13 : (ZMod 13)⟦X⟧) = 0 := by simpa using zmod13_cast_eq_zero 13 (dvd_refl 13)
  have hP : P = Q ^ 2 * R := by
    have hs13 : sigmaGen (ZMod 13) 13 = sigmaGen (ZMod 13) 1 := by
      ext n; by_cases hn : n = 0
      · subst hn; simp [sigmaGen, -PowerSeries.coeff_zero_eq_constantCoeff]
      · simp only [sigmaGen, PowerSeries.coeff_mk, ite_eq_right hn,
          ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
        have : Fact (Nat.Prime 13) := ⟨by decide⟩
        exact Finset.sum_congr rfl fun d _ ↦ by simp [ZMod.pow_card]
    rw [show Q ^ 2 * R = eisensteinQ (ZMod 13) ^ 2 * eisensteinR (ZMod 13) from rfl,
      eisensteinQ_sq_mul_eisensteinR_eq (ZMod 13), hs13, show P = eisensteinP (ZMod 13) from rfl,
      eisensteinP, smul_eq_ofNat_mul]
  have hrel : 3 * R ^ 2 - Q ^ 3 = 2 := by
    have h := eisensteinQ_cube_eisensteinR_sq_eq_sigma11 (ZMod 13)
    have h65520 : (65520 : (ZMod 13)⟦X⟧) = 0 := by simpa using zmod13_cast_eq_zero 65520 (by decide)
    rw [h65520, zero_mul, add_zero] at h
    linear_combination h - (34 * Q ^ 3 + 19 * R ^ 2 - 53) * h13
  have hD : D = R ^ 2 - Q ^ 3 := by
    linear_combination eisensteinQ_cube_sub_eisensteinR_sq (ZMod 13) + 133 * D * h13
  have hR2 : R ^ 2 = 1 + 6 * D := by linear_combination 7 * hrel + 7 * hD - (R ^ 2 + D - 1) * h13
  have hQ3 : Q ^ 3 = 1 + 5 * D := by linear_combination hR2 + hD
  have hDQ : qDeriv Q = 6 * R * D := by
    have h : 3 * qDeriv Q = P * Q - R := three_mul_qDeriv_eisensteinQ (ZMod 13)
    rw [hP, show Q ^ 2 * R * Q - R = R * (Q ^ 3 - 1) by ring, hQ3] at h
    linear_combination 9 * h - (2 * qDeriv Q - 3 * R * D) * h13
  have hDR : qDeriv R = 3 * Q ^ 2 * D := by
    have h : 2 * qDeriv R = P * R - Q ^ 2 := two_mul_qDeriv_eisensteinR (ZMod 13)
    rw [hP, show Q ^ 2 * R * R - Q ^ 2 = Q ^ 2 * (R ^ 2 - 1) by ring, hR2] at h
    linear_combination 7 * h - (qDeriv R - 3 * Q ^ 2 * D) * h13
  have hDD : qDeriv D = Q ^ 2 * R * D := by
    conv_lhs => rw [hD]
    rw [qDeriv_sub, qDeriv_pow, qDeriv_pow]
    simp only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, pow_one, hDQ, hDR]
    linear_combination -Q ^ 2 * R * D * h13
  have hterm : ∀ k : ℕ, qDeriv (Q * R * D ^ k) =
      (9 + 12 * D) * D ^ (k + 1) + (k : (ZMod 13)⟦X⟧) * (1 + 11 * D + 4 * D ^ 2) * D ^ k := fun k ↦ by
    rw [qDeriv_mul, qDeriv_mul, hDQ, hDR]
    have hDk : qDeriv (D ^ k) = (k : (ZMod 13)⟦X⟧) * (Q ^ 2 * R) * D ^ k := by
      cases k with
      | zero => simp
      | succ m =>
        rw [qDeriv_pow, nsmul_eq_mul, hDD]
        simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
    rw [hDk, show Q * R * ((k : (ZMod 13)⟦X⟧) * (Q ^ 2 * R) * D ^ k) =
        (k : (ZMod 13)⟦X⟧) * (Q ^ 3 * R ^ 2) * D ^ k by ring,
      show (6 * R * D * R + Q * (3 * Q ^ 2 * D)) * D ^ k = (6 * R ^ 2 + 3 * Q ^ 3) * D ^ (k + 1) by
        rw [pow_succ]; ring, hQ3, hR2]
    linear_combination (D ^ 2 * (2 * (k : (ZMod 13)⟦X⟧) + 3) * D ^ k) * h13
  rw [show Q * R * (2 + 8 * D + 12 * D ^ 2 + 11 * D ^ 3 + 7 * D ^ 5 + 12 * D ^ 6 +
        3 * D ^ 7 + 8 * D ^ 8 + 3 * D ^ 9 + 7 * D ^ 11) =
      2 * (Q * R * D ^ 0) + 8 * (Q * R * D ^ 1) + 12 * (Q * R * D ^ 2) +
        11 * (Q * R * D ^ 3) + 7 * (Q * R * D ^ 5) + 12 * (Q * R * D ^ 6) +
        3 * (Q * R * D ^ 7) + 8 * (Q * R * D ^ 8) + 3 * (Q * R * D ^ 9) +
        7 * (Q * R * D ^ 11) by ring]
  simp only [qDeriv_add]
  rw [qDeriv_ofNat_mul 2, qDeriv_ofNat_mul 8, qDeriv_ofNat_mul 12, qDeriv_ofNat_mul 11,
    qDeriv_ofNat_mul 7, qDeriv_ofNat_mul 12, qDeriv_ofNat_mul 3, qDeriv_ofNat_mul 8,
    qDeriv_ofNat_mul 3, qDeriv_ofNat_mul 7]
  simp only [hterm, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  linear_combination
    (-31 * D ^ 13 - 70 * D ^ 12 - 17 * D ^ 11 - 52 * D ^ 10 - 71 * D ^ 9 - 58 * D ^ 8 -
      88 * D ^ 7 - 40 * D ^ 6 - 23 * D ^ 5 - 54 * D ^ 4 - 41 * D ^ 3 - 16 * D ^ 2 - 2 * D) * h13

/-- Vanishing relation `U_13(Δ^7) = 11 Δ` in `(ZMod 13)⟦X⟧`. -/
theorem uOp_tauGenFun_pow_seven_mod13 :
    uOp 13 ((tauGenFun (ZMod 13)) ^ 7) = 11 * tauGenFun (ZMod 13) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hdiff : uOp 13 ((tauGenFun (ZMod 13)) ^ 7 - 11 * (tauGenFun (ZMod 13)) ^ 13) = 0 := by
    rw [tauGenFun_pow_seven_sub_mod13]
    ext n; rw [coeff_uOp, coeff_qDeriv, map_zero, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
  have h13_exp : (tauGenFun (ZMod 13)) ^ 13 = (tauGenFun (ZMod 13)).expand 13 (by decide) := by
    rw [tauGenFun, mul_pow, ← pow_mul, show 24 * 13 = 13 * 24 by decide, pow_mul,
      eulerProd_pow_prime_zmod, eulerProdPow_eq_expand _ (by decide), ← map_pow, map_mul, PowerSeries.expand_X]
  have hu13 : uOp 13 (11 * (tauGenFun (ZMod 13)) ^ 13) = 11 * tauGenFun (ZMod 13) := by
    rw [h13_exp, ← smul_eq_ofNat_mul 11, uOp, dissect_smul,
      show dissect 13 0 _ = uOp 13 ((tauGenFun (ZMod 13)).expand 13 (by decide) * 1) by rw [mul_one],
      uOp_mul_expand (by decide),
      (show uOp 13 (1 : (ZMod 13)⟦X⟧) = 1 by
        ext n; rw [coeff_uOp, PowerSeries.coeff_one, PowerSeries.coeff_one]; cases n <;> simp),
      mul_one, smul_eq_ofNat_mul]
  rw [uOp, dissect_sub] at hdiff
  exact sub_eq_zero.mp (by rwa [← hu13])

/-- **Ramanujan's Mod-13 Partition Identity** (MS p. 21, eq. `(14.1)`):
`∑_{n ≥ 0} p(13n + 6) x^n ≡ 11 (x; x)_∞^{11} (mod 13)`.

Catalog ID: LN_p155_eq14_1 -/
theorem dissect13_6_partitionGenFun_mod13 :
    dissect 13 6 (partitionGenFun (ZMod 13)) = 11 * (eulerProd (ZMod 13)) ^ 11 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  set f1 : (ZMod 13)⟦X⟧ := eulerProd (ZMod 13)
  set p : (ZMod 13)⟦X⟧ := partitionGenFun (ZMod 13)
  have hf169 : f1 ^ 169 = (f1 ^ 13).expand 13 (by decide) := by
    calc f1 ^ 169 = (f1 ^ 13) ^ 13 := by ring
      _ = (f1.expand 13 (by decide)) ^ 13 := by rw [eulerProd_pow_prime_zmod, eulerProdPow_eq_expand _ (by decide)]
      _ = (f1 ^ 13).expand 13 (by decide) := (map_pow _ _ _).symm
  have hD7 : (tauGenFun (ZMod 13)) ^ 7 = (f1 ^ 13).expand 13 (by decide) * (X ^ 7 * p) := by
    rw [← hf169, tauGenFun, mul_pow, ← pow_mul]
    linear_combination -X ^ 7 * f1 ^ 168 * eulerProd_mul_partitionGenFun (ZMod 13)
  have h0 := uOp_tauGenFun_pow_seven_mod13
  rw [hD7, uOp_mul_expand (by decide), show uOp 13 (X ^ 7 * p) = X * dissect 13 6 p by
    ext n; cases n with
    | zero => simp [PowerSeries.coeff_X_pow_mul']
    | succ m =>
      rw [coeff_uOp, PowerSeries.coeff_succ_X_mul, coeff_dissect, PowerSeries.coeff_X_pow_mul',
        ite_eq_left (by omega : 7 ≤ 13 * (m + 1)), show 13 * (m + 1) - 7 = 13 * m + 6 by omega],
    tauGenFun] at h0
  have hX : X * dissect 13 6 p = X * (11 * f1 ^ 11) :=
    ((isUnit_eulerProd (ZMod 13)).pow 13).mul_left_cancel (by linear_combination h0)
  ext n; simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hX

/-- Coefficient form of `LN_p155_eq14_1`:
`p(13n + 6) ≡ 11 * ((x; x)_∞^{11}).coeff n (mod 13)`.

Catalog ID: LN_p155_eq14_1 -/
theorem partitionCount_13n_add_6_mod13 (n : ℕ) :
    (partitionCount (13 * n + 6) : ZMod 13) = 11 * ((eulerProd (ZMod 13)) ^ 11).coeff n := by
  have h := congrArg (PowerSeries.coeff n) dissect13_6_partitionGenFun_mod13
  rwa [coeff_dissect, coeff_partitionGenFun, ← smul_eq_ofNat_mul 11, PowerSeries.coeff_smul, smul_eq_mul] at h

end Mod13Closure

/-! ### Section 2: Level-1 Prime Hecke Operator `T_p` on `ModularForm 𝒮ℒ k` -/

section LevelOneHecke

private noncomputable def heckeMat (p : ℕ) [NeZero p] (j : ℕ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), (j : ℝ); 0, (p : ℝ)] (by
    rw [Matrix.det_fin_two]; simp [NeZero.ne p])

private noncomputable def heckePoint (p : ℕ) [NeZero p] (j : ℕ) (τ : ℍ) : ℍ :=
  ⟨((τ : ℂ) + (j : ℂ)) / (p : ℂ), by
    have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
    rw [show ((τ : ℂ) + (j : ℂ)) / (p : ℂ) = ((p : ℝ)⁻¹ : ℝ) * ((τ : ℂ) + (j : ℂ)) by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_eq_div]]
    simp [hp, τ.im_pos]⟩

private lemma heckeMat_slash_apply (p : ℕ) [NeZero p] (j : ℕ) (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] heckeMat p j) τ = (p : ℂ)⁻¹ * f (heckePoint p j τ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hdet : ((heckeMat p j).det : ℝ) = (p : ℝ) := by simp [heckeMat, Matrix.det_fin_two]
  have hsig : ∀ z : ℂ, UpperHalfPlane.σ (heckeMat p j) z = z := fun z ↦ by
    rw [UpperHalfPlane.σ, hdet, ite_eq_left hp_pos]; rfl
  have hsmul : heckeMat p j • τ = heckePoint p j τ := by
    ext; rw [UpperHalfPlane.coe_smul, hsig, UpperHalfPlane.num, UpperHalfPlane.denom]; simp [heckeMat, heckePoint]
  rw [ModularForm.slash_def]; dsimp only
  rw [hsig, hsmul, show UpperHalfPlane.denom (heckeMat p j) τ = (p : ℂ) by simp [UpperHalfPlane.denom, heckeMat],
    hdet, abs_of_pos hp_pos, Complex.ofReal_natCast, mul_assoc, ← _root_.zpow_add₀ hp_ne,
    show (k - 1) + (-k) = (-1 : ℤ) by ring, _root_.zpow_neg_one, mul_comm]

private lemma scaleMatGL_slash_apply (p : ℕ) [NeZero p] (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] scaleMatGL p) τ =
      (p : ℂ) ^ (k - 1) * f ⟨(p : ℂ) * (τ : ℂ), by
        have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
        simp [hp, τ.im_pos]⟩ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [ModularForm.slash_def]; dsimp only
  rw [scaleMatGL_sigma, scaleMatGL_smul, scaleMatGL_denom, scaleMatGL_det,
    _root_.one_zpow, mul_one, abs_of_pos hp_pos, Complex.ofReal_natCast, mul_comm]

private lemma slash_finset_sum_SL {ι : Type*} (s : Finset ι) (k : ℤ)
    (F : ι → ℍ → ℂ) (γ : SL(2, ℤ)) : (∑ i ∈ s, F i) ∣[k] γ = ∑ i ∈ s, (F i ∣[k] γ) := by
  classical induction s using Finset.induction_on with
  | empty => simp [SlashAction.zero_slash]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SlashAction.add_slash, ih]

private lemma mdiff_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, MDiff (F i)) : MDiff (∑ i ∈ s, F i) := by
  classical induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact mdifferentiable_const (c := (0 : ℂ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma isBoundedAtImInfty_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, IsBoundedAtImInfty (F i)) : IsBoundedAtImInfty (∑ i ∈ s, F i) := by
  classical induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Filter.const_boundedAtFilter atImInfty (0 : ℂ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private noncomputable def heckeFun (p : ℕ) [NeZero p] {k : ℤ} (f : ℍ → ℂ) : ℍ → ℂ :=
  (f ∣[k] scaleMatGL p) + ∑ j ∈ Finset.range p, (f ∣[k] heckeMat p j)

private lemma slash_conj_SL {k : ℤ} (f : ModularForm 𝒮ℒ k) {A B : GL (Fin 2) ℝ} {γ σ : SL(2, ℤ)}
    (h : ∀ i j : Fin 2, (((A : Matrix (Fin 2) (Fin 2) ℝ) * (γ.1.map (Int.castRingHom ℝ))) i j) =
      (((σ.1.map (Int.castRingHom ℝ)) * (B : Matrix (Fin 2) (Fin 2) ℝ)) i j)) :
    ((f : ℍ → ℂ) ∣[k] A) ∣[k] γ = (f : ℍ → ℂ) ∣[k] B := by
  have hmul : A * mapGL ℝ γ = mapGL ℝ σ * B := by
    rw [Units.ext_iff, Units.val_mul, Units.val_mul]; ext i j; exact h i j
  rw [SL_slash, ← SlashAction.slash_mul]
  change (f : ℍ → ℂ) ∣[k] (A * mapGL ℝ γ) = _
  have hσ : (f : ℍ → ℂ) ∣[k] mapGL ℝ σ = (f : ℍ → ℂ) := f.slash_action_eq' _ ⟨σ, rfl⟩
  rw [hmul, SlashAction.slash_mul, hσ]

private lemma heckeFun_slash_T (p : ℕ) [NeZero p] {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    heckeFun p (k := k) (f : ℍ → ℂ) ∣[k] ModularGroup.T = heckeFun p (k := k) (f : ℍ → ℂ) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [heckeFun, SlashAction.add_slash, slash_finset_sum_SL]
  congr 1
  · let Tp : SL(2, ℤ) := ⟨!![1, (p : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
    exact slash_conj_SL f (σ := Tp) fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [scaleMatGL, ModularGroup.T, Tp, Matrix.mul_apply, Fin.sum_univ_two]
  · have hlast : ((f : ℍ → ℂ) ∣[k] heckeMat p (p - 1)) ∣[k] ModularGroup.T = (f : ℍ → ℂ) ∣[k] heckeMat p 0 :=
      slash_conj_SL f (σ := ModularGroup.T) fun i j ↦ by
        have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast Nat.sub_add_cancel hp_pos
        fin_cases i <;> fin_cases j <;>
          simp [heckeMat, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]; linarith
    have hstep : ∀ j ∈ Finset.range (p - 1),
        ((f : ℍ → ℂ) ∣[k] heckeMat p j) ∣[k] ModularGroup.T = (f : ℍ → ℂ) ∣[k] heckeMat p (j + 1) := fun j _ ↦
      slash_conj_SL f (σ := 1) fun r s ↦ by
        fin_cases r <;> fin_cases s <;>
          simp [heckeMat, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hsplitL : ∀ G : ℕ → ℍ → ℂ, ∑ j ∈ Finset.range p, G j = G (p - 1) + ∑ j ∈ Finset.range (p - 1), G j := fun G ↦ by
      conv_lhs => rw [← Nat.sub_add_cancel hp_pos]
      rw [Finset.sum_range_succ, add_comm]
    have hsplitR : ∀ G : ℕ → ℍ → ℂ, ∑ j ∈ Finset.range p, G j = G 0 + ∑ j ∈ Finset.range (p - 1), G (j + 1) := fun G ↦ by
      conv_lhs => rw [← Nat.sub_add_cancel hp_pos]
      rw [Finset.sum_range_succ', add_comm]
    rw [hsplitL, hsplitR, hlast, Finset.sum_congr rfl hstep]

private lemma heckeFun_slash_S {p : ℕ} [NeZero p] (hp : p.Prime) {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    heckeFun p (k := k) (f : ℍ → ℂ) ∣[k] ModularGroup.S = heckeFun p (k := k) (f : ℍ → ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hS_inf : ((f : ℍ → ℂ) ∣[k] scaleMatGL p) ∣[k] ModularGroup.S = (f : ℍ → ℂ) ∣[k] heckeMat p 0 :=
    slash_conj_SL f (σ := ModularGroup.S) fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [scaleMatGL, heckeMat, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  have hS_0 : ((f : ℍ → ℂ) ∣[k] heckeMat p 0) ∣[k] ModularGroup.S = (f : ℍ → ℂ) ∣[k] scaleMatGL p :=
    slash_conj_SL f (σ := ModularGroup.S) fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [scaleMatGL, heckeMat, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  let invMap : ℕ → ℕ := fun j ↦ (-(j : ZMod p)⁻¹).val
  have hjne : ∀ j ∈ Finset.Ico 1 p, (j : ZMod p) ≠ 0 := fun j hj h0 ↦ by
    rw [Finset.mem_Ico] at hj
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff j p).mp h0); omega
  have hinv_mem : ∀ j ∈ Finset.Ico 1 p, invMap j ∈ Finset.Ico 1 p := fun j hj ↦ by
    refine Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun hv ↦ neg_ne_zero.mpr (inv_ne_zero (hjne j hj)) ?_, ZMod.val_lt _⟩
    dsimp only [invMap] at hv
    rw [← ZMod.natCast_zmod_val (-(j : ZMod p)⁻¹), hv, Nat.cast_zero]
  have hinv_invol : ∀ j ∈ Finset.Ico 1 p, invMap (invMap j) = j := fun j hj ↦ by
    dsimp only [invMap]; rw [ZMod.natCast_zmod_val, inv_neg, neg_neg, inv_inv]
    exact ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hj).2
  have hS_pos : ∀ j ∈ Finset.Ico 1 p,
      ((f : ℍ → ℂ) ∣[k] heckeMat p j) ∣[k] ModularGroup.S = (f : ℍ → ℂ) ∣[k] heckeMat p (invMap j) := fun j hj ↦ by
    have hmod : (((j : ℤ) * (invMap j : ℤ) + 1 : ℤ) : ZMod p) = 0 := by
      push_cast; dsimp only [invMap]; rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ (hjne j hj), neg_add_cancel]
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
    let σ : SL(2, ℤ) := ⟨!![(j : ℤ), -r; (p : ℤ), -(invMap j : ℤ)], by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hr⟩
    exact slash_conj_SL f (σ := σ) fun a b ↦ by
      have hrR : (j : ℝ) * (invMap j : ℝ) + 1 = (p : ℝ) * (r : ℝ) := by exact_mod_cast hr
      fin_cases a <;> fin_cases b <;>
        simp [heckeMat, ModularGroup.S, σ, Matrix.mul_apply, Fin.sum_univ_two]
      · linarith
      · ring
  have hsplit : ∀ G : ℕ → ℍ → ℂ, ∑ j ∈ Finset.range p, G j = G 0 + ∑ j ∈ Finset.Ico 1 p, G j := fun G ↦ by
    rw [show Finset.range p = insert 0 (Finset.Ico 1 p) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; have := hp.pos; omega,
      Finset.sum_insert (by simp)]
  have hsum_eq : ∑ j ∈ Finset.Ico 1 p, ((f : ℍ → ℂ) ∣[k] heckeMat p j) ∣[k] ModularGroup.S =
      ∑ j ∈ Finset.Ico 1 p, (f : ℍ → ℂ) ∣[k] heckeMat p j := by
    rw [Finset.sum_congr rfl hS_pos]
    exact Finset.sum_nbij invMap hinv_mem
      (fun a ha b hb h ↦ by have := congrArg invMap h; rwa [hinv_invol a ha, hinv_invol b hb] at this)
      (fun b hb ↦ ⟨invMap b, hinv_mem b hb, hinv_invol b hb⟩) (fun _ _ ↦ rfl)
  rw [heckeFun, SlashAction.add_slash, slash_finset_sum_SL, hS_inf, hsplit, hS_0, hsum_eq, hsplit]
  abel

private lemma heckeFun_slash_SL2Z {p : ℕ} [NeZero p] (hp : p.Prime) {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (γ : SL(2, ℤ)) : heckeFun p (k := k) (f : ℍ → ℂ) ∣[k] γ = heckeFun p (k := k) (f : ℍ → ℂ) := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := { g : SL(2, ℤ) | heckeFun p (k := k) (f : ℍ → ℂ) ∣[k] g = heckeFun p (k := k) (f : ℍ → ℂ) }
      one_mem' := by simp [SlashAction.slash_one]
      mul_mem' := fun {a b} ha hb ↦ by show _ ∣[k] (a * b) = _; rw [SlashAction.slash_mul, ha, hb]
      inv_mem' := fun {a} ha ↦ by
        show _ ∣[k] a⁻¹ = _
        calc heckeFun p (k := k) (f : ℍ → ℂ) ∣[k] a⁻¹
            = (heckeFun p (k := k) (f : ℍ → ℂ) ∣[k] a) ∣[k] a⁻¹ := by rw [ha]
          _ = _ := by rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have hle : Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) ≤ H := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact heckeFun_slash_S hp f
    · exact heckeFun_slash_T p f
  rw [SpecialLinearGroup.SL2Z_generators] at hle; exact hle trivial

/-- Level-1 prime Hecke operator `T_p : ModularForm 𝒮ℒ k → ModularForm 𝒮ℒ k`. -/
private noncomputable def heckeOp {p : ℕ} [NeZero p] (hp : p.Prime) {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    ModularForm 𝒮ℒ k :=
  { toFun := heckeFun p (k := k) (f : ℍ → ℂ)
    slash_action_eq' := by rintro _ ⟨γ, rfl⟩; exact heckeFun_slash_SL2Z hp f γ
    holo' := (f.holo'.slash k (scaleMatGL p)).add
      (mdiff_finset_sum (Finset.range p) _ fun j _ ↦ f.holo'.slash k (heckeMat p j))
    bdd_at_cusps' := fun {c} hc ↦ by
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
      intro γ _; rw [heckeFun_slash_SL2Z hp f γ, heckeFun]
      exact ((ModularFormClass.bdd_at_infty f).slash k (by simp [scaleMatGL])).add
        (isBoundedAtImInfty_finset_sum (Finset.range p) _ fun j _ ↦
          (ModularFormClass.bdd_at_infty f).slash k (by simp [heckeMat])) }

private lemma sum_exp_root_of_unity {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.range p, Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ)) =
      if p ∣ n then (p : ℂ) else 0 := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  let ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) / (p : ℂ))
  have hterm : ∀ j : ℕ, Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ)) = ζ ^ j :=
    fun j ↦ by simp only [ζ, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  by_cases hdiv : p ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      rw [Nat.cast_mul, show 2 * ↑Real.pi * Complex.I * ((p : ℂ) * (m : ℂ)) / (p : ℂ) =
          (m : ℕ) * (2 * ↑Real.pi * Complex.I) by field_simp [hpC],
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hζ1]
  · rw [ite_eq_right hdiv]
    have hζne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heq : (n : ℂ) = (m : ℂ) * (p : ℂ) := mul_left_cancel₀ h2pi <| by
        have hmul := congrArg (· * (p : ℂ)) hm
        have hdiv' : 2 * ↑Real.pi * Complex.I * (n : ℂ) / (p : ℂ) * (p : ℂ) =
            2 * ↑Real.pi * Complex.I * (n : ℂ) := by field_simp [hpC]
        rw [hdiv'] at hmul; linear_combination hmul
      have heqZ : (n : ℤ) = m * (p : ℤ) := by exact_mod_cast heq
      exact hdiv (Int.natCast_dvd_natCast.mp ⟨m, by linarith⟩)
    have hζp : ζ ^ p = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul, show (p : ℕ) * (2 * ↑Real.pi * Complex.I * (n : ℂ) / (p : ℂ)) =
          (n : ℕ) * (2 * ↑Real.pi * Complex.I) by field_simp [hpC],
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hgeom := mul_geom_sum ζ p
    rw [hζp, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζne)

private lemma qExpansion_heckeOp_coeff {p : ℕ} [NeZero p] (hp : p.Prime) {k : ℤ} (f : ModularForm 𝒮ℒ k) (m : ℕ) :
    (qExpansion 1 (heckeOp hp f : ℍ → ℂ)).coeff m =
      (qExpansion 1 f).coeff (p * m) +
        if p ∣ m then (p : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (m / p) else 0 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let target : ℂ⟦X⟧ := uOp p (qExpansion 1 f) + ((p : ℂ) ^ (k - 1)) • (qExpansion 1 f).expand p hp.ne_zero
  suffices hq : qExpansion 1 (heckeOp hp f : ℍ → ℂ) = target by
    rw [hq, map_add, coeff_uOp, PowerSeries.coeff_smul, smul_eq_mul]
    congr 1
    by_cases hdiv : p ∣ m
    · obtain ⟨r, rfl⟩ := hdiv
      rw [ite_eq_left (dvd_mul_right p r), PowerSeries.coeff_expand_mul, Nat.mul_div_cancel_left r hp.pos]
    · rw [ite_eq_right hdiv, PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ hdiv, mul_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (heckeOp hp f : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (heckeOp hp f) one_pos one_mem_strictPeriods_SL
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ target.coeff m • Function.Periodic.qParam 1 τ ^ m) (heckeOp hp f τ) := by
    intro τ
    have hq_exp : ∀ τ' : ℍ, HasSum (fun n : ℕ ↦ (qExpansion 1 f).coeff n • Function.Periodic.qParam 1 τ' ^ n) (f τ') :=
      fun τ' ↦ UpperHalfPlane.hasSum_qExpansion one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
        f.holo' (ModularFormClass.bdd_at_infty f) τ'
    let τp : ℍ := ⟨(p : ℂ) * (τ : ℂ), by simp [hp_pos, τ.im_pos]⟩
    have hqp : Function.Periodic.qParam 1 τp = Function.Periodic.qParam 1 τ ^ p := by
      simp only [Function.Periodic.qParam, τp, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]; congr 1; ring
    have h1 : HasSum (fun m : ℕ ↦
        (((p : ℂ) ^ (k - 1)) • (qExpansion 1 f).expand p hp.ne_zero).coeff m • Function.Periodic.qParam 1 τ ^ m)
        (((f : ℍ → ℂ) ∣[k] scaleMatGL p) τ) := by
      rw [scaleMatGL_slash_apply]
      refine (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ p * n)
        (fun a b h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h) fun n hn ↦ by
          rw [PowerSeries.coeff_smul, PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ fun ⟨r, hr⟩ ↦ hn ⟨r, hr.symm⟩,
            smul_zero, zero_smul]).mp ?_
      convert (hq_exp τp).mul_left ((p : ℂ) ^ (k - 1)) using 1
      ext n; rw [Function.comp_apply, PowerSeries.coeff_smul, PowerSeries.coeff_expand_mul, hqp, ← pow_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]
    have h2_sum : HasSum (fun n : ℕ ↦
        if p ∣ n then (qExpansion 1 f).coeff n * Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / (p : ℂ)) ^ n else 0)
        (∑ j ∈ Finset.range p, ((f : ℍ → ℂ) ∣[k] heckeMat p j) τ) := by
      convert hasSum_sum (s := Finset.range p) (fun j _ ↦ show HasSum (fun n : ℕ ↦
        (p : ℂ)⁻¹ * (qExpansion 1 f).coeff n *
          Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / (p : ℂ)) ^ n) (((f : ℍ → ℂ) ∣[k] heckeMat p j) τ) by
        rw [heckeMat_slash_apply]
        convert (hq_exp (heckePoint p j τ)).mul_left (p : ℂ)⁻¹ using 1
        ext n
        have hqj : Function.Periodic.qParam 1 (heckePoint p j τ) ^ n =
            Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / (p : ℂ)) ^ n := by
          simp only [Function.Periodic.qParam, heckePoint, Complex.ofReal_one, div_one,
            ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
        rw [smul_eq_mul, hqj]; ring) using 1
      ext n; rw [← Finset.sum_mul, ← Finset.mul_sum, sum_exp_root_of_unity hp.ne_zero n]
      split_ifs <;> [field_simp [hp_ne]; simp]
    have h2 : HasSum (fun m : ℕ ↦ (uOp p (qExpansion 1 f)).coeff m • Function.Periodic.qParam 1 τ ^ m)
        (∑ j ∈ Finset.range p, ((f : ℍ → ℂ) ∣[k] heckeMat p j) τ) := by
      have hsub := (Function.Injective.hasSum_iff (g := fun m : ℕ ↦ p * m)
        (fun a b h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h) (f := fun n : ℕ ↦
          if p ∣ n then (qExpansion 1 f).coeff n *
            Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / (p : ℂ)) ^ n else 0)
        fun n hn ↦ ite_eq_right fun ⟨r, hr⟩ ↦ hn ⟨r, hr.symm⟩).mpr h2_sum
      convert hsub using 1
      ext m; rw [Function.comp_apply, coeff_uOp, ite_eq_left (dvd_mul_right p m), smul_eq_mul]
      congr 1; simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      congr 1; push_cast; field_simp [hp_ne]
    convert h2.add h1 using 1
    · ext m; simp [target]; ring
    · change (heckeFun p (k := k) (f : ℍ → ℂ)) τ = _
      simp only [heckeFun, Pi.add_apply, Finset.sum_apply]; ring
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (heckeOp hp f : ℍ → ℂ))
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 (heckeOp hp f : ℍ → ℂ)).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m; simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) (h2.eq_formalMultilinearSeries h1)

end LevelOneHecke

/-! ### Section 3: Computable Truncated Convolution & Exact `T_11(Δ^5)` Identity -/

section TruncatedArithmetic

private def convSum (a b : List ℤ) : ℕ → ℕ → ℤ
  | 0, k => a.getD 0 0 * b.getD k 0
  | j + 1, k => convSum a b j k + a.getD (j + 1) 0 * b.getD (k - (j + 1)) 0

private lemma convSum_eq_sum (a b : List ℤ) (j k : ℕ) :
    convSum a b j k = ∑ i ∈ Finset.range (j + 1), a.getD i 0 * b.getD (k - i) 0 := by
  induction j with
  | zero => simp [convSum]
  | succ j ih => rw [convSum, ih, ← Finset.sum_range_succ]

private def truncMul (N : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun k ↦ convSum a b k k

private lemma coeff_mul_eq_truncMul {N : ℕ} {f g : ℤ⟦X⟧} {a b c : List ℤ}
    (hf : ∀ k ≤ N, f.coeff k = a.getD k 0) (hg : ∀ k ≤ N, g.coeff k = b.getD k 0)
    (hc : truncMul N a b = c) : ∀ k ≤ N, (f * g).coeff k = c.getD k 0 := fun k hk ↦ by
  rw [← hc, truncMul, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
    Option.map_some, Option.getD_some, convSum_eq_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f.coeff i * g.coeff j)]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_range] at hi; rw [hf i (by omega), hg (k - i) (by omega)]

private def epList50 : List ℤ :=
  [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
   0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def ep2_50 : List ℤ :=
  [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2, 0, 0, -2, -2, 0, 0, -2, -1, 0, 2, 2,
   -2, 2, 1, 2, 0, 2, -2, -2, 2, 0, -2, 0, -4, 0, 0, 0, 1, -2, 0, 0, 2, 0, 2]

private def ep4_50 : List ℤ :=
  [1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8, 14, 20, 2, 0, -11, 20, -32, -16, 0,
   -4, 14, 8, -9, 20, 26, 0, 2, -28, 0, -16, 16, -28, -22, 0, 14, 16, 0, 40, 0, -28, 26, 32, -17, 0, -32]

private def ep8_50 : List ℤ :=
  [1, -8, 20, 0, -70, 64, 56, 0, -125, -160, 308, 0, 110, 0, -520, 0, 57, 560, 0, 0, 182, -512,
   -880, 0, 1190, -448, 884, 0, 0, 0, -1400, 0, -1330, 1000, 1820, 0, -646, 1280, 0, 0, -1331,
   -2464, 380, 0, 1120, 0, 2576, 0, 0, -880, 1748]

private def ep16_50 : List ℤ :=
  [1, -16, 104, -320, 260, 1248, -3712, 1664, 6890, -7280, -5568, -4160, 33176, 4640, -74240,
   29824, 14035, 54288, 27040, -142720, 1508, -110240, 289536, 222720, -380770, -83200, -123904,
   142912, 7640, 408000, 386048, -530816, -755943, -294320, 716560, -194688, 1843200, -250432,
   -1688960, 324480, -988858, 1025440, -2283008, 1963520, 3857360, -1118240, -965120, -2204800,
   -2004730, -976720, 3450304]

private def ep24_50 : List ℤ :=
  [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738,
   401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272,
   21288960, -25499225, 13865712, -73279080, 24647168, 128406630, -29211840, -52843168,
   -196706304, 134722224, 165742416, -80873520, 167282496, -182213314, -255874080, -145589976,
   408038400, 308120442, 101267712, -17125708, -786948864, -548895690, -447438528, 2687348496,
   248758272, -1696965207, 611981400, -1740295368]

private def ep48_50 : List ℤ :=
  [1, -48, 1080, -15040, 143820, -985824, 4857920, -16295040, 28412910, 38671600, -424520544,
   1268350272, -1211937160, -4306546080, 18293091840, -23522231424, -26299018683, 137218594320,
   -150999182320, -134713340160, 449283648132, -106334043808, -362433219840, -1098958060800,
   2872963807910, 2592937954080, -13217772238272, 6804021206080, 18863134609320, -14814525283200,
   -22894623780864, -13999129854336, 114312068829810, -25795530098240, -225249109142760,
   173410338010176, 76228341422780, 110263151439840, -194450128848000, -559210547795200,
   794270615175072, -240142500532368, 952384217947360, -332135857702080, -4129776923160600,
   3634099566813376, 2722111335278592, 1339916601945600, -6483574667232425, -10089339104250720,
   18424634547137616]

private def ep96_50 : List ℤ :=
  [1, -96, 4464, -133760, 2897880, -48264768, 641207744, -6954435840, 62452035180, -467536231520,
   2916146241888, -14993052561792, 61695767581248, -187599812159040, 302907998183040,
   676931170946304, -7255673126427378, 28908305661771648, -61348773982345520, -4835096198025600,
   561903121129250592, -2144521474142940800, 3546261034268171712, 3095826871020721920,
   -33842643361650715080, 85281536978719677216, -52201576900169625312, -318452432450458680320,
   1095210684137613903360, -1210003232966945461440, -1922114653699658256768,
   8983108211804463066624, -11321201939484706804827, -7815085672565450715360,
   45547916356176622835760, -49865759760840602124672, -23837714170219475221040,
   77085176974219845866880, 39206951881051061802240, -19158049228810121561600,
   -837044562957338738117148, 1700340020030454096286368, 921525246084555304800800,
   -7348044979450156323667200, 6957097842402385332744960, 8913531814441227017578240,
   -17686248296829629448748800, -10203146536834745270233344, 20447165091767363401916550,
   80840841360823036845384480, -149197233282421165870532256]

private lemma ep2_50_eq : truncMul 50 epList50 epList50 = ep2_50 := by decide
private lemma ep4_50_eq : truncMul 50 ep2_50 ep2_50 = ep4_50 := by decide
private lemma ep8_50_eq : truncMul 50 ep4_50 ep4_50 = ep8_50 := by decide
private lemma ep16_50_eq : truncMul 50 ep8_50 ep8_50 = ep16_50 := by decide
private lemma ep24_50_eq : truncMul 50 ep16_50 ep8_50 = ep24_50 := by decide
private lemma ep48_50_eq : truncMul 50 ep24_50 ep24_50 = ep48_50 := by decide
private lemma ep96_50_eq : truncMul 50 ep48_50 ep48_50 = ep96_50 := by decide

private lemma coeff_eulerProd_pow24_le_50 {n : ℕ} (hn : n ≤ 50) :
    ((eulerProd ℤ) ^ 24).coeff n = ep24_50.getD n 0 := by
  have hpv : pentagonal 0 = 0 ∧ pentagonal 1 = 1 ∧ pentagonal (-1) = 2 ∧
      pentagonal 2 = 5 ∧ pentagonal (-2) = 7 ∧ pentagonal 3 = 12 ∧
      pentagonal (-3) = 15 ∧ pentagonal 4 = 22 ∧ pentagonal (-4) = 26 ∧
      pentagonal 5 = 35 ∧ pentagonal (-5) = 40 := by simp only [pentagonal_def]; decide
  have h1 : ∀ k ≤ 50, (eulerProd ℤ).coeff k = epList50.getD k 0 := fun k hk ↦ by
    rw [eulerProd_eq_pentagonalSeries]
    rcases hpv with ⟨p0, p1, pm1, p2, pm2, p3, pm3, p4, pm4, p5, pm5⟩
    by_cases hmem : k ∈ Set.range pentagonal
    · obtain ⟨j, hj⟩ := hmem
      have h2 := two_mul_natCast_pentagonal j
      have hle : (pentagonal j : ℤ) ≤ 50 := by exact_mod_cast (by omega : pentagonal j ≤ 50)
      have hlo : -5 ≤ j := by nlinarith
      have hhi : j ≤ 5 := by nlinarith
      interval_cases j
      all_goals
        subst hj
        rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
        simp only [p0, p1, pm1, p2, pm2, p3, pm3, p4, pm4, p5, pm5]
        decide
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hmem]
      have hnot : ∀ j : ℤ, pentagonal j ≠ k := fun j h ↦ hmem ⟨j, h⟩
      interval_cases k
      all_goals first | decide | (exfalso; first
        | exact hnot 0 p0 | exact hnot 1 p1 | exact hnot (-1) pm1 | exact hnot 2 p2
        | exact hnot (-2) pm2 | exact hnot 3 p3 | exact hnot (-3) pm3 | exact hnot 4 p4
        | exact hnot (-4) pm4 | exact hnot 5 p5 | exact hnot (-5) pm5)
  have h2 : ∀ k ≤ 50, ((eulerProd ℤ) ^ 2).coeff k = ep2_50.getD k 0 := by
    rw [sq]; exact coeff_mul_eq_truncMul h1 h1 ep2_50_eq
  have h4 : ∀ k ≤ 50, ((eulerProd ℤ) ^ 4).coeff k = ep4_50.getD k 0 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]; exact coeff_mul_eq_truncMul h2 h2 ep4_50_eq
  have h8 : ∀ k ≤ 50, ((eulerProd ℤ) ^ 8).coeff k = ep8_50.getD k 0 := by
    rw [show (8 : ℕ) = 4 + 4 by decide, pow_add]; exact coeff_mul_eq_truncMul h4 h4 ep8_50_eq
  have h16 : ∀ k ≤ 50, ((eulerProd ℤ) ^ 16).coeff k = ep16_50.getD k 0 := by
    rw [show (16 : ℕ) = 8 + 8 by decide, pow_add]; exact coeff_mul_eq_truncMul h8 h8 ep16_50_eq
  rw [show (24 : ℕ) = 16 + 8 by decide, pow_add]
  exact coeff_mul_eq_truncMul h16 h8 ep24_50_eq n hn

private def dList5 : List ℤ := [0, 1, -24, 252, -1472, 4830]
private def qList5 : List ℤ := [1, 240, 2160, 6720, 17520, 30240]
private def d2_5 : List ℤ := truncMul 5 dList5 dList5
private def d3_5 : List ℤ := truncMul 5 d2_5 dList5
private def d4_5 : List ℤ := truncMul 5 d2_5 d2_5
private def d5_5 : List ℤ := truncMul 5 d4_5 dList5
private def q2_5 : List ℤ := truncMul 5 qList5 qList5
private def q3_5 : List ℤ := truncMul 5 q2_5 qList5
private def q6_5 : List ℤ := truncMul 5 q3_5 q3_5
private def q9_5 : List ℤ := truncMul 5 q6_5 q3_5
private def q12_5 : List ℤ := truncMul 5 q6_5 q6_5
private def dq1_5 : List ℤ := truncMul 5 dList5 q12_5
private def dq2_5 : List ℤ := truncMul 5 d2_5 q9_5
private def dq3_5 : List ℤ := truncMul 5 d3_5 q6_5
private def dq4_5 : List ℤ := truncMul 5 d4_5 q3_5

private def c1_11 : ℤ := 2748847640
private def c2_11 : ℤ := -812134802502177000
private def c3_11 : ℤ := -653569555589217389520750
private def c4_11 : ℤ := -2047805831207594105438230000
private def c5_11 : ℤ := -362495325542297163596549059308

private lemma hecke11_delta5_coeff_match :
    ∀ i ≤ 5,
      (if i = 0 then (0 : ℤ) else convSum ep96_50 ep24_50 (11 * i - 5) (11 * i - 5)) =
        c1_11 * dq1_5.getD i 0 + c2_11 * dq2_5.getD i 0 + c3_11 * dq3_5.getD i 0 +
          c4_11 * dq4_5.getD i 0 + c5_11 * d5_5.getD i 0 := fun i hi ↦ by
  interval_cases i <;> decide

private noncomputable def mfCast {Γ : Subgroup (GL (Fin 2) ℝ)} {w₁ w₂ : ℤ} (h : w₁ = w₂)
    (f : ModularForm Γ w₁) : ModularForm Γ w₂ := h ▸ f

private lemma coe_mfCast {Γ : Subgroup (GL (Fin 2) ℝ)} {w₁ w₂ : ℤ} (h : w₁ = w₂)
    (f : ModularForm Γ w₁) : (mfCast h f : ℍ → ℂ) = (f : ℍ → ℂ) := by subst h; rfl

/-- **Exact Level-1 Weight-60 Hecke Identity** for `T_11(Δ^5)` in `ℤ⟦X⟧` (Sturm bound `⌊60/12⌋ = 5`):
`uOp 11 (Δ^5) + 11^{59} • (Δ^5).expand 11 = c₁ Δ Q^{12} + c₂ Δ^2 Q^9 + c₃ Δ^3 Q^6 + c₄ Δ^4 Q^3 + c₅ Δ^5`. -/
private theorem hecke11_tauGenFun_pow_five_int :
    let Q := eisensteinQ ℤ
    let D := tauGenFun ℤ
    uOp 11 (D ^ 5) + ((11 : ℤ) ^ 59) • (D ^ 5).expand 11 (by decide) =
      c1_11 • (D * Q ^ 12) + c2_11 • (D ^ 2 * Q ^ 9) + c3_11 • (D ^ 3 * Q ^ 6) +
        c4_11 • (D ^ 4 * Q ^ 3) + c5_11 • (D ^ 5) := by
  intro Q D
  have hp11 : Nat.Prime 11 := by decide
  let Δ_SL : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  let Δ5_SL : ModularForm 𝒮ℒ 60 := mfCast (by decide) (Δ_SL.mul (Δ_SL.mul (Δ_SL.mul (Δ_SL.mul Δ_SL))))
  let LHS_mf : ModularForm (CongruenceSubgroup.Gamma0 1) 60 := restrictFromSL2 1 (heckeOp hp11 Δ5_SL)
  let Q1 : ModularForm (CongruenceSubgroup.Gamma0 1) 4 := eisenstein4Level 1 1 (dvd_refl 1)
  let Q2 : ModularForm (CongruenceSubgroup.Gamma0 1) 8 := mfCast (by decide) (Q1.mul Q1)
  let Q3 : ModularForm (CongruenceSubgroup.Gamma0 1) 12 := mfCast (by decide) (Q2.mul Q1)
  let Q6 : ModularForm (CongruenceSubgroup.Gamma0 1) 24 := mfCast (by decide) (Q3.mul Q3)
  let Q9 : ModularForm (CongruenceSubgroup.Gamma0 1) 36 := mfCast (by decide) (Q6.mul Q3)
  let Q12 : ModularForm (CongruenceSubgroup.Gamma0 1) 48 := mfCast (by decide) (Q6.mul Q6)
  let D1 : ModularForm (CongruenceSubgroup.Gamma0 1) 12 := discriminantLevel 1 1 (dvd_refl 1)
  let D2 : ModularForm (CongruenceSubgroup.Gamma0 1) 24 := mfCast (by decide) (D1.mul D1)
  let D3 : ModularForm (CongruenceSubgroup.Gamma0 1) 36 := mfCast (by decide) (D2.mul D1)
  let D4 : ModularForm (CongruenceSubgroup.Gamma0 1) 48 := mfCast (by decide) (D2.mul D2)
  let D5 : ModularForm (CongruenceSubgroup.Gamma0 1) 60 := mfCast (by decide) (D4.mul D1)
  let RHS_mf : ModularForm (CongruenceSubgroup.Gamma0 1) 60 :=
    (c1_11 : ℂ) • mfCast (by decide) (D1.mul Q12) + (c2_11 : ℂ) • mfCast (by decide) (D2.mul Q9) +
      (c3_11 : ℂ) • mfCast (by decide) (D3.mul Q6) + (c4_11 : ℂ) • mfCast (by decide) (D4.mul Q3) +
      (c5_11 : ℂ) • D5
  have han_SL : ∀ {w : ℤ} (g : ModularForm 𝒮ℒ w), AnalyticAt ℂ (cuspFunction 1 (g : ℍ → ℂ)) 0 :=
    fun g ↦ ModularFormClass.analyticAt_cuspFunction_zero g one_pos one_mem_strictPeriods_SL
  have han_G1 : ∀ {w : ℤ} (g : ModularForm (CongruenceSubgroup.Gamma0 1) w), AnalyticAt ℂ (cuspFunction 1 (g : ℍ → ℂ)) 0 :=
    fun g ↦ ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_strictPeriods_gamma0 1)
  have hq_Δ5_SL : qExpansion 1 (Δ5_SL : ℍ → ℂ) = (tauGenFun ℂ) ^ 5 := by
    have hmul : ∀ {w₁ w₂ : ℤ} (a : ModularForm 𝒮ℒ w₁) (b : ModularForm 𝒮ℒ w₂),
        qExpansion 1 (a.mul b : ℍ → ℂ) = qExpansion 1 (a : ℍ → ℂ) * qExpansion 1 (b : ℍ → ℂ) :=
      fun a b ↦ UpperHalfPlane.qExpansion_mul (han_SL a) (han_SL b)
    simp only [Δ5_SL, coe_mfCast, hmul, show qExpansion 1 (Δ_SL : ℍ → ℂ) = tauGenFun ℂ by
      simpa [Δ_SL] using qExpansion_discriminant_eq_tauGenFun]; ring
  have hq_LHS : qExpansion 1 (LHS_mf : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) (uOp 11 (D ^ 5) + ((11 : ℤ) ^ 59) • (D ^ 5).expand 11 (by decide)) := by
    ext m
    rw [coe_restrictFromSL2, qExpansion_heckeOp_coeff hp11 Δ5_SL m, hq_Δ5_SL,
      PowerSeries.coeff_map, map_add, coeff_uOp, map_zsmul, zsmul_eq_mul, map_add, map_mul]
    have htau : ∀ n : ℕ, ((tauGenFun ℂ) ^ 5).coeff n = (((D ^ 5).coeff n : ℤ) : ℂ) := fun n ↦ by
      rw [← show PowerSeries.map (Int.castRingHom ℂ) (D ^ 5) = (tauGenFun ℂ) ^ 5 by simp [D, tauGenFun, map_eulerProd],
        PowerSeries.coeff_map]; rfl
    rw [htau (11 * m)]
    congr 1
    by_cases hdiv : 11 ∣ m
    · obtain ⟨r, rfl⟩ := hdiv
      rw [ite_eq_left (dvd_mul_right 11 r), PowerSeries.coeff_expand_mul,
        Nat.mul_div_cancel_left r (by decide), htau r]
      simp [Int.castRingHom]; norm_num
    · rw [ite_eq_right hdiv, PowerSeries.coeff_expand_of_not_dvd 11 (by decide) _ hdiv, map_zero, mul_zero]
  have hq_RHS : qExpansion 1 (RHS_mf : ℍ → ℂ) = PowerSeries.map (Int.castRingHom ℂ)
      (c1_11 • (D * Q ^ 12) + c2_11 • (D ^ 2 * Q ^ 9) + c3_11 • (D ^ 3 * Q ^ 6) +
        c4_11 • (D ^ 4 * Q ^ 3) + c5_11 • (D ^ 5)) := by
    have hmul : ∀ {w₁ w₂ : ℤ} (a : ModularForm (CongruenceSubgroup.Gamma0 1) w₁) (b : ModularForm _ w₂),
        qExpansion 1 (a.mul b : ℍ → ℂ) = qExpansion 1 (a : ℍ → ℂ) * qExpansion 1 (b : ℍ → ℂ) :=
      fun a b ↦ UpperHalfPlane.qExpansion_mul (han_G1 a) (han_G1 b)
    have hadd : ∀ {w : ℤ} (a b : ModularForm (CongruenceSubgroup.Gamma0 1) w),
        qExpansion 1 ((a + b : ModularForm _ w) : ℍ → ℂ) = qExpansion 1 (a : ℍ → ℂ) + qExpansion 1 (b : ℍ → ℂ) :=
      fun a b ↦ UpperHalfPlane.qExpansion_add (han_G1 a) (han_G1 b)
    have hsmul : ∀ {w : ℤ} (c : ℂ) (a : ModularForm (CongruenceSubgroup.Gamma0 1) w),
        qExpansion 1 ((c • a : ModularForm _ w) : ℍ → ℂ) = c • qExpansion 1 (a : ℍ → ℂ) :=
      fun c a ↦ UpperHalfPlane.qExpansion_smul (han_G1 a) c
    have hmapQ : PowerSeries.map (Int.castRingHom ℂ) Q = eisensteinQ ℂ := map_eisensteinQ _
    simp only [RHS_mf, hadd, hsmul, coe_mfCast, hmul, D5, D4, D3, D2, Q12, Q9, Q6, Q3, Q2,
      show qExpansion 1 (D1 : ℍ → ℂ) = tauGenFun ℂ by simpa [D1] using qExpansion_discriminantLevel 1 1 (dvd_refl 1),
      show qExpansion 1 (Q1 : ℍ → ℂ) = eisensteinQ ℂ by simpa [Q1] using qExpansion_eisenstein4Level 1 1 (dvd_refl 1),
      map_add, map_zsmul, map_mul, map_pow,
      show PowerSeries.map (Int.castRingHom ℂ) D = tauGenFun ℂ by simp [D, tauGenFun, map_eulerProd], hmapQ]
    simp only [zsmul_eq_mul, PowerSeries.smul_eq_C_mul, ← map_intCast (PowerSeries.C (R := ℂ))]
    ring
  have hq_sub : qExpansion 1 ((LHS_mf - RHS_mf : ModularForm (CongruenceSubgroup.Gamma0 1) 60) : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((uOp 11 (D ^ 5) + ((11 : ℤ) ^ 59) • (D ^ 5).expand 11 (by decide)) -
          (c1_11 • (D * Q ^ 12) + c2_11 • (D ^ 2 * Q ^ 9) + c3_11 • (D ^ 3 * Q ^ 6) +
            c4_11 • (D ^ 4 * Q ^ 3) + c5_11 • (D ^ 5))) := by
    change qExpansion 1 ((LHS_mf : ℍ → ℂ) - (RHS_mf : ℍ → ℂ)) = _
    rw [UpperHalfPlane.qExpansion_sub (han_G1 LHS_mf) (han_G1 RHS_mf), hq_LHS, hq_RHS, map_sub]
  refine powerSeries_eq_of_gamma0_sturm (N := 1) (k := 60) (f := LHS_mf - RHS_mf) hq_sub fun i hi ↦ ?_
  rw [dedekindPsi_one] at hi
  have hi5 : i ≤ 5 := by omega
  have hexp0 : ((D ^ 5).expand 11 (by decide)).coeff i = 0 := by
    by_cases h0 : i = 0
    · subst h0; simp [D, tauGenFun, zero_pow (by decide : 5 ≠ 0)]
    · exact PowerSeries.coeff_expand_of_not_dvd 11 (by decide) _ (by omega)
  have hD1 : ∀ k ≤ 5, D.coeff k = dList5.getD k 0 := fun k hk ↦ by
    cases k with
    | zero => simp [D, tauGenFun, dList5]
    | succ m =>
      have hm : m ≤ 4 := by omega
      rw [show D = tauGenFun ℤ from rfl, tauGenFun, PowerSeries.coeff_succ_X_mul,
        coeff_eulerProd_pow24_le_50 (by omega)]
      interval_cases m <;> decide
  have hQ1 : ∀ k ≤ 5, Q.coeff k = qList5.getD k 0 := fun k hk ↦ by
    interval_cases k
    · simp [Q, eisensteinQ, sigmaGen, qList5, -PowerSeries.coeff_zero_eq_constantCoeff]
    all_goals simp only [Q, eisensteinQ, sigmaGen, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_smul, smul_eq_mul, ArithmeticFunction.sigma_apply, qList5]; decide
  have hD2 : ∀ k ≤ 5, (D ^ 2).coeff k = d2_5.getD k 0 := by rw [sq]; exact coeff_mul_eq_truncMul hD1 hD1 rfl
  have hD3 : ∀ k ≤ 5, (D ^ 3).coeff k = d3_5.getD k 0 := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]; exact coeff_mul_eq_truncMul hD2 hD1 rfl
  have hD4 : ∀ k ≤ 5, (D ^ 4).coeff k = d4_5.getD k 0 := by rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]; exact coeff_mul_eq_truncMul hD2 hD2 rfl
  have hD5 : ∀ k ≤ 5, (D ^ 5).coeff k = d5_5.getD k 0 := by rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, pow_one]; exact coeff_mul_eq_truncMul hD4 hD1 rfl
  have hQ2 : ∀ k ≤ 5, (Q ^ 2).coeff k = q2_5.getD k 0 := by rw [sq]; exact coeff_mul_eq_truncMul hQ1 hQ1 rfl
  have hQ3 : ∀ k ≤ 5, (Q ^ 3).coeff k = q3_5.getD k 0 := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]; exact coeff_mul_eq_truncMul hQ2 hQ1 rfl
  have hQ6 : ∀ k ≤ 5, (Q ^ 6).coeff k = q6_5.getD k 0 := by rw [show (6 : ℕ) = 3 + 3 by decide, pow_add]; exact coeff_mul_eq_truncMul hQ3 hQ3 rfl
  have hQ9 : ∀ k ≤ 5, (Q ^ 9).coeff k = q9_5.getD k 0 := by rw [show (9 : ℕ) = 6 + 3 by decide, pow_add]; exact coeff_mul_eq_truncMul hQ6 hQ3 rfl
  have hQ12 : ∀ k ≤ 5, (Q ^ 12).coeff k = q12_5.getD k 0 := by rw [show (12 : ℕ) = 6 + 6 by decide, pow_add]; exact coeff_mul_eq_truncMul hQ6 hQ6 rfl
  have hpow5 : ((tauGenFun ℤ) ^ 5).coeff (11 * i) =
      if i = 0 then 0 else convSum ep96_50 ep24_50 (11 * i - 5) (11 * i - 5) := by
    rw [tauGenFun, mul_pow, ← pow_mul, show 24 * 5 = 120 by decide, PowerSeries.coeff_X_pow_mul']
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [ite_eq_right h0, ite_eq_left (by omega : 5 ≤ 11 * i)]
      have h24 : ∀ k ≤ 50, ((eulerProd ℤ) ^ 24).coeff k = ep24_50.getD k 0 := fun _ hk ↦ coeff_eulerProd_pow24_le_50 hk
      have h48 : ∀ k ≤ 50, ((eulerProd ℤ) ^ 48).coeff k = ep48_50.getD k 0 := by
        rw [show (48 : ℕ) = 24 + 24 by decide, pow_add]; exact coeff_mul_eq_truncMul h24 h24 ep48_50_eq
      have h96 : ∀ k ≤ 50, ((eulerProd ℤ) ^ 96).coeff k = ep96_50.getD k 0 := by
        rw [show (96 : ℕ) = 48 + 48 by decide, pow_add]; exact coeff_mul_eq_truncMul h48 h48 ep96_50_eq
      rw [show (120 : ℕ) = 96 + 24 by decide, pow_add, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ ((eulerProd ℤ) ^ 96).coeff a * ((eulerProd ℤ) ^ 24).coeff b),
        convSum_eq_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; rw [h96 j (by omega), h24 (11 * i - 5 - j) (by omega)]
  simp only [map_add, map_zsmul, coeff_uOp]
  simp only [zsmul_eq_mul, Int.cast_id, hexp0, mul_zero, add_zero,
    coeff_mul_eq_truncMul hD1 hQ12 rfl i hi5, coeff_mul_eq_truncMul hD2 hQ9 rfl i hi5,
    coeff_mul_eq_truncMul hD3 hQ6 rfl i hi5, coeff_mul_eq_truncMul hD4 hQ3 rfl i hi5, hD5 i hi5]
  rw [show (D ^ 5).coeff (11 * i) = ((tauGenFun ℤ) ^ 5).coeff (11 * i) from rfl, hpow5]
  exact hecke11_delta5_coeff_match i hi5

end TruncatedArithmetic

/-! ### Section 4: Ramanujan's Mod-121 Partition Congruence `LN_p166_eq18_8` -/

section Mod121Closure

private lemma zmod11_cast_eq_zero' (n : ℕ) (h : 11 ∣ n) : ((n : ℕ) : (ZMod 11)⟦X⟧) = 0 := by
  rw [← map_natCast (PowerSeries.C (R := ZMod 11)), (ZMod.natCast_eq_zero_iff n 11).mpr h, map_zero]

private lemma zmod121_intCast_mul_eq_zero {a : ℤ} (h : (121 : ℤ) ∣ a) :
    ((a : ℤ) : (ZMod 121)⟦X⟧) = 0 := by
  rw [← map_intCast (PowerSeries.C (R := ZMod 121)),
    (ZMod.intCast_zmod_eq_zero_iff_dvd a 121).mpr h, map_zero]

/-- Prime-square lift lemma: if `(p^2 : R) = 0` and `a = b + p * c`, then `a ^ p = b ^ p`. -/
private lemma pow_prime_eq_of_sub_eq_mul {R : Type*} [CommRing R] {p : ℕ}
    (hp2 : (p : R) ^ 2 = 0) {a b c : R} (hab : a = b + (p : R) * c) : a ^ p = b ^ p := by
  rw [hab, add_comm, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [Finset.sum_eq_zero fun k _ ↦ ?_, zero_add]
  cases k with
  | zero => rw [Nat.choose_one_right]; linear_combination c * b ^ (p - 1) * hp2
  | succ m => linear_combination (p : R) ^ m * c ^ (m + 2) * b ^ (p - (m + 2)) * (p.choose (m + 2) : R) * hp2

private lemma exists_mul_eleven_of_map_zmod11_zero (f : (ZMod 121)⟦X⟧)
    (h : PowerSeries.map (ZMod.castHom (by decide : 11 ∣ 121) (ZMod 11)) f = 0) :
    ∃ c : (ZMod 121)⟦X⟧, f = 11 * c := by
  have hcoeff : ∀ n : ℕ, ∃ z : ZMod 121, f.coeff n = 11 * z := fun n ↦ by
    have hn := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_map, map_zero, ZMod.castHom_apply, ZMod.cast_eq_val] at hn
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ 11).mp hn
    exact ⟨(q : ZMod 121), by rw [← ZMod.natCast_zmod_val (f.coeff n), hq, Nat.cast_mul, Nat.cast_ofNat]⟩
  choose g hg using hcoeff
  exact ⟨PowerSeries.mk g, by ext n; rw [← smul_eq_ofNat_mul 11, PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul, hg n]⟩

private lemma hecke11_residue_eq_qDeriv_mod11 :
    let Q := eisensteinQ (ZMod 11)
    let D := tauGenFun (ZMod 11)
    D * Q ^ 12 - 2 * D ^ 2 * Q ^ 9 + D ^ 3 * Q ^ 6 = 8 * qDeriv (Q ^ 2) := by
  intro Q D
  set P := eisensteinP (ZMod 11)
  set R := eisensteinR (ZMod 11)
  have h11 : (11 : (ZMod 11)⟦X⟧) = 0 := by simpa using zmod11_cast_eq_zero' 11 (dvd_refl 11)
  have hQR : Q * R = 1 := by
    have h264 : (264 : (ZMod 11)⟦X⟧) = 0 := by simpa using zmod11_cast_eq_zero' 264 (by decide)
    simpa [Q, R, h264] using eisensteinQ_mul_eisensteinR_eq (ZMod 11)
  have hDelta : D = Q ^ 3 - R ^ 2 := by
    linear_combination -(eisensteinQ_cube_sub_eisensteinR_sq (ZMod 11)) - 157 * D * h11
  have hDQ : qDeriv Q = 4 * (P * Q - R) := by
    linear_combination 4 * three_mul_qDeriv_eisensteinQ (ZMod 11) - qDeriv Q * h11
  have hDR : qDeriv R = 6 * (P * R - Q ^ 2) := by
    linear_combination 6 * two_mul_qDeriv_eisensteinR (ZMod 11) - qDeriv R * h11
  have hP : P = 5 * Q ^ 3 - 4 * R ^ 2 := by
    have h := congrArg qDeriv hQR
    rw [qDeriv_mul, qDeriv_one, hDQ, hDR] at h
    linear_combination -h + 10 * P * hQR + (P - Q ^ 3) * h11
  have hDQ' : qDeriv Q = 9 * (Q ^ 4 - R) := by
    rw [hDQ, hP]; linear_combination -16 * R * hQR + (Q ^ 4 - R) * h11
  have hLHS : D * Q ^ 12 - 2 * D ^ 2 * Q ^ 9 + D ^ 3 * Q ^ 6 = Q ^ 5 - 1 := by
    rw [show D * Q ^ 12 - 2 * D ^ 2 * Q ^ 9 + D ^ 3 * Q ^ 6 = D * Q ^ 6 * (Q ^ 3 - D) ^ 2 by ring,
      hDelta, show Q ^ 3 - (Q ^ 3 - R ^ 2) = R ^ 2 by ring,
      show (Q ^ 3 - R ^ 2) * Q ^ 6 * (R ^ 2) ^ 2 = Q ^ 5 * (Q * R) ^ 4 - (Q * R) ^ 6 by ring, hQR]
    ring
  rw [hLHS, qDeriv_pow]; simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, hDQ']
  linear_combination 144 * hQR - (13 * Q ^ 5 - 13) * h11

/-- Vanishing of `U_11(U_11(Δ^5))` in `(ZMod 121)⟦X⟧`. -/
theorem uOp_uOp_tauGenFun_pow_five_mod121 :
    uOp 11 (uOp 11 ((tauGenFun (ZMod 121)) ^ 5)) = 0 := by
  let ψ : ℤ →+* ZMod 121 := Int.castRingHom (ZMod 121)
  have hmap := congrArg (PowerSeries.map ψ) hecke11_tauGenFun_pow_five_int
  have h59 : (((11 : ℤ) ^ 59 : ℤ) : (ZMod 121)⟦X⟧) = 0 :=
    zmod121_intCast_mul_eq_zero (by rw [show (121 : ℤ) = 11 ^ 2 by decide]; exact pow_dvd_pow 11 (by decide : 2 ≤ 59))
  have hc1 : ((c1_11 : ℤ) : (ZMod 121)⟦X⟧) = 11 := sub_eq_zero.mp <| by
    simpa [Int.cast_sub] using zmod121_intCast_mul_eq_zero (a := c1_11 - 11) (by decide)
  have hc2 : ((c2_11 : ℤ) : (ZMod 121)⟦X⟧) = -22 := eq_neg_of_add_eq_zero_left <| by
    simpa [Int.cast_add] using zmod121_intCast_mul_eq_zero (a := c2_11 + 22) (by decide)
  have hc3 : ((c3_11 : ℤ) : (ZMod 121)⟦X⟧) = 11 := sub_eq_zero.mp <| by
    simpa [Int.cast_sub] using zmod121_intCast_mul_eq_zero (a := c3_11 - 11) (by decide)
  have hc4 : ((c4_11 : ℤ) : (ZMod 121)⟦X⟧) = 0 := zmod121_intCast_mul_eq_zero (by decide)
  have hc5 : ((c5_11 : ℤ) : (ZMod 121)⟦X⟧) = 0 := zmod121_intCast_mul_eq_zero (by decide)
  have hu1 : uOp 11 ((tauGenFun (ZMod 121)) ^ 5) =
      11 * (tauGenFun (ZMod 121) * (eisensteinQ (ZMod 121)) ^ 12 -
        2 * (tauGenFun (ZMod 121)) ^ 2 * (eisensteinQ (ZMod 121)) ^ 9 +
        (tauGenFun (ZMod 121)) ^ 3 * (eisensteinQ (ZMod 121)) ^ 6) := by
    simp only [map_add, map_dissect, map_pow, map_mul, map_zsmul] at hmap
    simp only [zsmul_eq_mul,
      show PowerSeries.map ψ (tauGenFun ℤ) = tauGenFun (ZMod 121) by simp [tauGenFun, map_eulerProd],
      map_eisensteinQ, h59, hc1, hc2, hc3, hc4, hc5, zero_mul, add_zero] at hmap
    rw [uOp, hmap]; ring
  rw [hu1, ← smul_eq_ofNat_mul 11, uOp, dissect_smul, smul_eq_ofNat_mul]
  let φ : ZMod 121 →+* ZMod 11 := ZMod.castHom (by decide : 11 ∣ 121) (ZMod 11)
  have hmod11 : PowerSeries.map φ
      (uOp 11 (tauGenFun (ZMod 121) * (eisensteinQ (ZMod 121)) ^ 12 -
        2 * (tauGenFun (ZMod 121)) ^ 2 * (eisensteinQ (ZMod 121)) ^ 9 +
        (tauGenFun (ZMod 121)) ^ 3 * (eisensteinQ (ZMod 121)) ^ 6)) = 0 := by
    rw [map_dissect, map_add, map_sub, map_mul, map_mul, map_mul, map_mul,
      map_pow, map_pow, map_pow, map_pow, map_pow, map_ofNat,
      show PowerSeries.map φ (tauGenFun (ZMod 121)) = tauGenFun (ZMod 11) by simp [tauGenFun, map_eulerProd],
      map_eisensteinQ, hecke11_residue_eq_qDeriv_mod11]
    ext n; rw [coeff_uOp, ← smul_eq_ofNat_mul 8, PowerSeries.coeff_smul, coeff_qDeriv, map_zero,
      Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul, smul_zero]
  obtain ⟨c, hc⟩ := exists_mul_eleven_of_map_zmod11_zero _ hmod11
  change 11 * uOp 11 _ = 0
  rw [hc]; linear_combination c * zmod121_intCast_mul_eq_zero (a := 121) (dvd_refl 121)

/-- **Ramanujan's Mod-121 Partition Congruence** (generating-function form, MS p. 32, eq. `(18.8)`):
`dissect 121 116 (partitionGenFun (ZMod 121)) = 0`.

Catalog ID: LN_p166_eq18_8 -/
theorem dissect_partitionGenFun_mod121 :
    dissect 121 116 (partitionGenFun (ZMod 121)) = 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  set f1 : (ZMod 121)⟦X⟧ := eulerProd (ZMod 121)
  set p : (ZMod 121)⟦X⟧ := partitionGenFun (ZMod 121)
  let φ : ZMod 121 →+* ZMod 11 := ZMod.castHom (by decide : 11 ∣ 121) (ZMod 11)
  have h121 : (11 : (ZMod 121)⟦X⟧) ^ 2 = 0 := by
    linear_combination zmod121_intCast_mul_eq_zero (a := 121) (dvd_refl 121)
  obtain ⟨c, hc⟩ : ∃ c : (ZMod 121)⟦X⟧, f1 ^ 11 = f1.expand 11 (by decide) + 11 * c := by
    obtain ⟨c, hc⟩ := exists_mul_eleven_of_map_zmod11_zero (f1 ^ 11 - f1.expand 11 (by decide)) <| by
      rw [map_sub, map_pow, map_eulerProd, ← eulerProdPow_eq_expand _ (by decide), map_eulerProdPow,
        eulerProd_pow_prime_zmod, sub_self]
    exact ⟨c, by linear_combination hc⟩
  have hf121 : f1 ^ 121 = (f1 ^ 11).expand 11 (by decide) := by
    calc f1 ^ 121 = (f1 ^ 11) ^ 11 := by ring
      _ = (f1.expand 11 (by decide)) ^ 11 := pow_prime_eq_of_sub_eq_mul (p := 11) h121 hc
      _ = (f1 ^ 11).expand 11 (by decide) := (map_pow _ _ _).symm
  have hD5 : (tauGenFun (ZMod 121)) ^ 5 = (f1 ^ 11).expand 11 (by decide) * (X ^ 5 * p) := by
    rw [← hf121, tauGenFun, mul_pow, ← pow_mul]
    linear_combination -X ^ 5 * f1 ^ 120 * eulerProd_mul_partitionGenFun (ZMod 121)
  have hu1 : uOp 11 ((tauGenFun (ZMod 121)) ^ 5) = f1 ^ 11 * (X * dissect 11 6 p) := by
    rw [hD5, uOp_mul_expand (by decide)]
    exact congrArg (f1 ^ 11 * ·) (by
      ext n; cases n with
      | zero => simp [PowerSeries.coeff_X_pow_mul']
      | succ m =>
        rw [coeff_uOp, PowerSeries.coeff_succ_X_mul, coeff_dissect, PowerSeries.coeff_X_pow_mul',
          ite_eq_left (by omega : 5 ≤ 11 * (m + 1)), show 11 * (m + 1) - 5 = 11 * m + 6 by omega])
  obtain ⟨h, hh⟩ := exists_mul_eleven_of_map_zmod11_zero (dissect 11 6 p) <| by
    rw [map_dissect, show PowerSeries.map φ p = partitionGenFun (ZMod 11) by ext n; simp [p, coeff_partitionGenFun]]
    exact dissect_partitionGenFun_mod11
  have hu1' : uOp 11 ((tauGenFun (ZMod 121)) ^ 5) = f1.expand 11 (by decide) * (X * dissect 11 6 p) := by
    rw [hu1, hc, hh]; linear_combination c * X * h * h121
  have h0 := uOp_uOp_tauGenFun_pow_five_mod121
  rw [hu1', uOp_mul_expand (by decide), show uOp 11 (X * dissect 11 6 p) = X * dissect 121 116 p by
    ext n; cases n with
    | zero => simp
    | succ m =>
      rw [coeff_uOp, show 11 * (m + 1) = (11 * m + 10) + 1 by omega, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, coeff_dissect, coeff_dissect,
        show 11 * (11 * m + 10) + 6 = 121 * m + 116 by omega]] at h0
  have hX : X * dissect 121 116 p = 0 :=
    (isUnit_eulerProd (ZMod 121)).mul_left_cancel (by rwa [mul_zero] : f1 * (X * dissect 121 116 p) = f1 * 0)
  ext n; simpa only [PowerSeries.coeff_succ_X_mul, map_zero] using congrArg (PowerSeries.coeff (n + 1)) hX

/-- **Ramanujan's Mod-121 Partition Congruence** (divisibility form, MS p. 32, eq. `(18.8)`):
`121 ∣ p(121n + 116)` for every `n : ℕ`.

Catalog ID: LN_p166_eq18_8 -/
theorem partitionCount_121n_add_116_dvd (n : ℕ) :
    121 ∣ partitionCount (121 * n + 116) := by
  have h := congrArg (PowerSeries.coeff n) dissect_partitionGenFun_mod121
  rw [coeff_dissect, coeff_partitionGenFun, map_zero] at h
  exact (ZMod.natCast_eq_zero_iff _ 121).mp h

/-- **Ramanujan's Mod-121 Partition Congruence** (`Nat.ModEq` form, MS p. 32, eq. `(18.8)`):
`p(121n + 116) ≡ 0 [MOD 121]` for every `n : ℕ`.

Catalog ID: LN_p166_eq18_8 -/
theorem partitionCount_121n_add_116_mod121 (n : ℕ) :
    partitionCount (121 * n + 116) ≡ 0 [MOD 121] :=
  Nat.modEq_zero_iff_dvd.mpr (partitionCount_121n_add_116_dvd n)

end Mod121Closure

end LostNotebook.PartitionTau.SturmClosure
