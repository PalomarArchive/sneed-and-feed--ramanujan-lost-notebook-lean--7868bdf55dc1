/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm
public import LostNotebook.Wave3.SturmModular.ZTrunc

/-!
# Wave 3: Level-5, Level-7, and Level-3 Eisenstein & Cubic `η`-Quotient Identities

Formal proofs of 6 catalogued modular-form identities from Book pp. 51, 53, and 54 of
Ramanujan's Lost Notebook (`catalog/pages/lost_notebook_modular_eqs.json`) via the
`ModularSturm` `Γ₀(N)` Sturm-bound and Dedekind `η`-quotient engine:

* **Book p. 51 (level 5)**: `LN_p051_mod_Qcomb`, `LN_p051_mod_R1`, `LN_p051_mod_R5`.
* **Book p. 53 (level 7)**: `LN_p053_mod_Q1`, `LN_p053_mod_Q7`.
* **Book p. 54 (level 3 / level 6)**: `LN_p054_mod_lvl3`.
-/

@[expose] public section

open Complex Finset Function ModularForm PowerSeries UpperHalfPlane
open LostNotebook
open LostNotebook.Core.ModularSturm
open scoped CongruenceSubgroup

namespace LostNotebook.Wave3.SturmModular

/-! ### Section 1: Fast Computable Truncated Integer Power Series & Cleared Sturm Engine -/

section TruncEngine

def ztExpand (B k : ℕ) (p : ZTrunc) : ZTrunc :=
  ztOfFn B fun i ↦ if k ∣ i then ztCoeff p (i / k) else 0

/-- Truncated `eulerProd ℤ` up to degree `B` (alias for `ztEulerProdPow B 1`). -/
abbrev ztEulerProd (B : ℕ) : ZTrunc := ztEulerProdPow B 1

/-- Computable divisor power sum `σ_k(n)`. -/
def ztDivSum (k n : ℕ) : ℕ :=
  ((List.range n).filter (fun d ↦ (d + 1) ∣ n)).foldl (fun acc d ↦ acc + (d + 1) ^ k) 0

/-- Truncated `eisensteinQ ℤ` up to degree `B`. -/
def ztEisensteinQ (B : ℕ) : ZTrunc :=
  ztOfFn B fun n ↦ if n = 0 then 1 else 240 * (ztDivSum 3 n : ℤ)

/-- Truncated `eisensteinR ℤ` up to degree `B`. -/
def ztEisensteinR (B : ℕ) : ZTrunc :=
  ztOfFn B fun n ↦ if n = 0 then 1 else -504 * (ztDivSum 5 n : ℤ)

private lemma foldl_nat_add_eq_sum {α : Type*} (l : List α) (g : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x ↦ acc + g x) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl, ih, add_assoc]

lemma matchesUpTo_X_mul {B : ℕ} {f : ℤ⟦X⟧} {p : ZTrunc} (hf : MatchesUpTo B f p) :
    MatchesUpTo B (X * f) (ztShift B 1 p) := by
  simpa using matchesUpTo_X_pow_mul (k := 1) hf

lemma matchesUpTo_ofNat_mul {B : ℕ} (c : ℕ) [c.AtLeastTwo] {f : ℤ⟦X⟧} {p : ZTrunc}
    (hf : MatchesUpTo B f p) :
    MatchesUpTo B (OfNat.ofNat c * f) (ztSmul B (OfNat.ofNat c) p) := by
  simpa using matchesUpTo_intCast_mul (OfNat.ofNat c) hf

lemma matchesUpTo_ofNat_mul_mul {B : ℕ} (c : ℕ) [c.AtLeastTwo] {f g : ℤ⟦X⟧} {p q : ZTrunc}
    (hf : MatchesUpTo B f p) (hg : MatchesUpTo B g q) :
    MatchesUpTo B (OfNat.ofNat c * f * g) (ztSmul B (OfNat.ofNat c) (ztMul B p q)) := by
  rw [mul_assoc]; exact matchesUpTo_ofNat_mul c (matchesUpTo_mul hf hg)

lemma matchesUpTo_ofNat_X_mul {B : ℕ} (c : ℕ) [c.AtLeastTwo] {f : ℤ⟦X⟧} {p : ZTrunc}
    (hf : MatchesUpTo B f p) :
    MatchesUpTo B (OfNat.ofNat c * X * f) (ztSmul B (OfNat.ofNat c) (ztShift B 1 p)) := by
  rw [mul_assoc]; exact matchesUpTo_ofNat_mul c (matchesUpTo_X_mul hf)

lemma matchesUpTo_ofNat_X_pow_mul {B m : ℕ} (c : ℕ) [c.AtLeastTwo] {f : ℤ⟦X⟧} {p : ZTrunc}
    (hf : MatchesUpTo B f p) :
    MatchesUpTo B (OfNat.ofNat c * X ^ m * f) (ztSmul B (OfNat.ofNat c) (ztShift B m p)) := by
  rw [mul_assoc]; exact matchesUpTo_ofNat_mul c (matchesUpTo_X_pow_mul (k := m) hf)

lemma matchesUpTo_ofNat_X_mul_mul {B : ℕ} (c : ℕ) [c.AtLeastTwo] {f g : ℤ⟦X⟧} {p q : ZTrunc}
    (hf : MatchesUpTo B f p) (hg : MatchesUpTo B g q) :
    MatchesUpTo B (OfNat.ofNat c * X * f * g)
      (ztSmul B (OfNat.ofNat c) (ztShift B 1 (ztMul B p q))) := by
  rw [mul_assoc, mul_assoc]
  exact matchesUpTo_ofNat_mul c (matchesUpTo_X_mul (matchesUpTo_mul hf hg))

lemma matchesUpTo_ofNat_X_pow_mul_mul {B m : ℕ} (c : ℕ) [c.AtLeastTwo] {f g : ℤ⟦X⟧} {p q : ZTrunc}
    (hf : MatchesUpTo B f p) (hg : MatchesUpTo B g q) :
    MatchesUpTo B (OfNat.ofNat c * X ^ m * f * g)
      (ztSmul B (OfNat.ofNat c) (ztShift B m (ztMul B p q))) := by
  rw [mul_assoc, mul_assoc]
  exact matchesUpTo_ofNat_mul c (matchesUpTo_X_pow_mul (k := m) (matchesUpTo_mul hf hg))

lemma matchesUpTo_ztExpand {B k : ℕ} (hk : k ≠ 0) {f : ℤ⟦X⟧} {p : ZTrunc}
    (hf : MatchesUpTo (B / k) f p) :
    MatchesUpTo B (f.expand k hk) (ztExpand B k p) := fun i hi ↦ by
  rw [ztExpand, ztCoeff_ztOfFn B _ hi]
  split_ifs with hdiv
  · obtain ⟨m, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]
    exact hf m ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).mpr (by rw [mul_comm]; exact hi))
  · exact PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv

lemma ztDivSum_eq_sigma (k n : ℕ) : ztDivSum k n = ArithmeticFunction.sigma k n := by
  rw [ztDivSum, foldl_nat_add_eq_sum, zero_add, ArithmeticFunction.sigma_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hmap_nodup : (((List.range n).filter (fun d ↦ (d + 1) ∣ n)).map (· + 1)).Nodup :=
      ((List.nodup_range).filter _).map fun _ _ h ↦ Nat.succ.inj h
    have htoFinset : (((List.range n).filter (fun d ↦ (d + 1) ∣ n)).map (· + 1)).toFinset =
        n.divisors := by
      ext m
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq, Nat.mem_divisors]
      refine ⟨fun ⟨_, ⟨_, hd⟩, h⟩ ↦ ⟨h ▸ hd, hn⟩, fun ⟨hm, _⟩ ↦ ?_⟩
      have hmpos := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero hn)
      have hmle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm
      exact ⟨m - 1, ⟨by omega, by rwa [Nat.sub_add_cancel hmpos]⟩, by omega⟩
    rw [← htoFinset, List.sum_toFinset _ hmap_nodup, List.map_map]; rfl

lemma matchesUpTo_eisensteinQ (B : ℕ) : MatchesUpTo B (eisensteinQ ℤ) (ztEisensteinQ B) := fun i hi ↦ by
  rw [ztEisensteinQ, ztCoeff_ztOfFn B _ hi, eisensteinQ, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_smul, coeff_sigmaGen, ztDivSum_eq_sigma]
  split_ifs <;> simp

lemma matchesUpTo_eisensteinR (B : ℕ) : MatchesUpTo B (eisensteinR ℤ) (ztEisensteinR B) := fun i hi ↦ by
  rw [ztEisensteinR, ztCoeff_ztOfFn B _ hi, eisensteinR, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_smul, coeff_sigmaGen, ztDivSum_eq_sigma]
  split_ifs <;> simp

lemma map_eisensteinQ {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (eisensteinQ R) = eisensteinQ S := by
  ext n; simp [eisensteinQ, coeff_sigmaGen]; split_ifs <;> simp [map_ofNat]

lemma map_eisensteinR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (eisensteinR R) = eisensteinR S := by
  ext n; simp [eisensteinR, coeff_sigmaGen]; split_ifs <;> simp [map_ofNat]

/-- Multiplying `etaFormalProd R N r` by a clearing product eliminates all negative exponents. -/
lemma etaFormalProd_mul_clearing (R : Type*) [CommRing R] (N : ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ)
    (ha : ∀ δ ∈ N.divisors, 0 ≤ r δ + (a δ : ℤ)) :
    etaFormalProd R N r * (∏ δ ∈ N.divisors, eulerProdPow R δ ^ a δ) =
      ∏ δ ∈ N.divisors, eulerProdPow R δ ^ (r δ + (a δ : ℤ)).toNat := by
  rw [etaFormalProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  have hδne : δ ≠ 0 := (Nat.pos_of_mem_divisors hδ).ne'
  have hnat : r δ + (a δ : ℤ) = ((r δ + (a δ : ℤ)).toNat : ℤ) := by have := ha δ hδ; omega
  rw [dite_eq_right hδne, ← coe_eulerProdUnit R hδne, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    ← Units.val_mul, ← _root_.zpow_add]
  conv_lhs => rw [hnat]
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]

/-- Unit-factor cancellation up to degree `B`: if `u(0) = 1` and `(u * g).coeff i = 0` for all
`i ≤ B`, then `g.coeff i = 0` for all `i ≤ B`. -/
lemma coeff_eq_zero_of_unit_mul_coeff_eq_zero {R : Type*} [CommRing R] {u g : R⟦X⟧}
    (hu : u.constantCoeff = 1) {B : ℕ} (h : ∀ i ≤ B, (u * g).coeff i = 0) :
    ∀ i ≤ B, g.coeff i = 0 :=
  coeff_eq_zero_of_unit_mul_le hu h

/-- **Cleared-Denominator `Γ₀(N)` Sturm Transfer**:
if `U(0) = 1`, `map(U) * qExpansion 1 f = map(P - Q)` for `f : ModularForm (Γ₀(N)) k`, and
the truncated integer series `p` matching `P - Q` vanishes through `B ≥ ⌊k ψ(N) / 12⌋`, then
`P = Q` in `ℤ⟦X⟧`. -/
lemma powerSeries_eq_of_gamma0_sturm_cleared {N : ℕ} [NeZero N] {k B : ℕ}
    (hB : (k * dedekindPsi N) / 12 ≤ B)
    {P Q U : ℤ⟦X⟧} (hU0 : U.constantCoeff = 1)
    {f : ModularForm (CongruenceSubgroup.Gamma0 N) (k : ℤ)}
    (hq : PowerSeries.map (Int.castRingHom ℂ) U * qExpansion 1 f =
      PowerSeries.map (Int.castRingHom ℂ) (P - Q))
    {p : ZTrunc} (hp : MatchesUpTo B (P - Q) p)
    (hzero : ∀ i : Fin (B + 1), ztCoeff p i.1 = 0) :
    P = Q := by
  have hf_zero_le : ∀ i ≤ B, (qExpansion 1 f).coeff i = 0 :=
    coeff_eq_zero_of_unit_mul_le (u := PowerSeries.map (Int.castRingHom ℂ) U)
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, hU0, map_one])
      fun i hi ↦ by rw [hq, PowerSeries.coeff_map, hp i hi, hzero ⟨i, by omega⟩, map_zero]
  have hf0 : f = 0 := eq_zero_of_gamma0_sturm fun i hi ↦ hf_zero_le i (hi.trans hB)
  rw [hf0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, mul_zero] at hq
  exact sub_eq_zero.mp (powerSeries_eq_of_map_intCast_complex (by simpa using hq.symm))

/-- Square-root cancellation in `ℤ⟦X⟧` when both constant terms equal `1`. -/
lemma eq_of_sq_eq_of_constantCoeff_eq_one {A B : ℤ⟦X⟧}
    (hA : A.constantCoeff = 1) (hB : B.constantCoeff = 1) (hsq : A ^ 2 = B ^ 2) :
    A = B := by
  rcases mul_eq_zero.mp (show (A - B) * (A + B) = 0 by linear_combination hsq) with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · have hc := congrArg PowerSeries.constantCoeff hadd
    rw [map_add, hA, hB, map_zero] at hc; omega

private lemma qExp_add {N : ℕ} {k : ℤ} (f g : ModularForm (CongruenceSubgroup.Gamma0 N) k) :
    qExpansion 1 ((f + g : ModularForm (CongruenceSubgroup.Gamma0 N) k) : ℍ → ℂ) =
      qExpansion 1 (f : ℍ → ℂ) + qExpansion 1 (g : ℍ → ℂ) := by
  simpa [FunLike.coe_add] using
    ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma0 N) f g

private lemma qExp_sub {N : ℕ} {k : ℤ} (f g : ModularForm (CongruenceSubgroup.Gamma0 N) k) :
    qExpansion 1 ((f - g : ModularForm (CongruenceSubgroup.Gamma0 N) k) : ℍ → ℂ) =
      qExpansion 1 (f : ℍ → ℂ) - qExpansion 1 (g : ℍ → ℂ) := by
  simpa [FunLike.coe_sub] using
    ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_gamma0 N) f g

private lemma qExp_smul {N : ℕ} {k : ℤ} (a : ℂ) (f : ModularForm (CongruenceSubgroup.Gamma0 N) k) :
    qExpansion 1 ((a • f : ModularForm (CongruenceSubgroup.Gamma0 N) k) : ℍ → ℂ) =
      a • qExpansion 1 (f : ℍ → ℂ) := by
  simpa [FunLike.coe_smul] using
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 N) a f

private lemma qExp_mul {N : ℕ} {a b : ℤ} (f : ModularForm (CongruenceSubgroup.Gamma0 N) a)
    (g : ModularForm (CongruenceSubgroup.Gamma0 N) b) :
    qExpansion 1 ((f.mul g : ModularForm (CongruenceSubgroup.Gamma0 N) (a + b)) : ℍ → ℂ) =
      qExpansion 1 (f : ℍ → ℂ) * qExpansion 1 (g : ℍ → ℂ) :=
  ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_gamma0 N) f g

private lemma qExp_sum {N : ℕ} {k : ℤ} {ι : Type*} (s : Finset ι)
    (f : ι → ModularForm (CongruenceSubgroup.Gamma0 N) k) :
    qExpansion 1 ((∑ i ∈ s, f i : ModularForm (CongruenceSubgroup.Gamma0 N) k) : ℍ → ℂ) =
      ∑ i ∈ s, qExpansion 1 (f i : ℍ → ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simp [UpperHalfPlane.qExpansion_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, qExp_add, ih]

private lemma qExpansion_etaPair_cleared {N : ℕ} [NeZero N] (hN : N.divisors = {1, N}) (hN1 : (1 : ℕ) ≠ N)
    (m : ℕ → ℤ) (v c e1 eN : ℕ)
    (hv : ∑ δ ∈ N.divisors, (δ : ℤ) * (2 * m δ) = 24 * (v : ℤ))
    (hc : ∀ δ ∈ N.divisors, 0 ≤ 2 * m δ + (c : ℤ))
    (he1 : (2 * m 1 + (c : ℤ)).toNat = e1) (heN : (2 * m N + (c : ℤ)).toNat = eN) :
    (eulerProd ℂ ^ c * eulerProdPow ℂ N ^ c) * qExpansion 1 (etaQuotient N (fun δ ↦ 2 * m δ)) =
      X ^ v * eulerProd ℂ ^ e1 * eulerProdPow ℂ N ^ eN := by
  rw [qExpansion_etaQuotient_eq_eulerProd (N := N) (r := fun δ ↦ 2 * m δ) (v := v) hv]
  have hclear := etaFormalProd_mul_clearing ℂ N (fun δ ↦ 2 * m δ) (fun _ ↦ c) hc
  simp only [hN, Finset.prod_pair hN1, eulerProdPow_one, he1, heN] at hclear
  calc _ = (X : ℂ⟦X⟧) ^ v * (etaFormalProd ℂ N (fun δ ↦ 2 * m δ) *
          (eulerProd ℂ ^ c * eulerProdPow ℂ N ^ c)) := by ring
    _ = _ := by rw [hclear]; ring

end TruncEngine

/-! ### Section 2: Book p. 51 Level-5 Eisenstein Identities (`Qcomb`, `R1`, `R5`) -/

section Level5Eisenstein

private lemma divisors_five : (5 : ℕ).divisors = {1, 5} := by decide

private def qcombM (j δ : ℕ) : ℤ :=
  if δ = 1 then 10 - 3 * (j : ℤ) else if δ = 5 then 3 * (j : ℤ) - 2 else 0

private noncomputable def qcombMF (j : Fin 5) :
    ModularForm (CongruenceSubgroup.Gamma0 5) 8 :=
  etaQuotientMF (N := 5) (qcombM j.1) (by fin_cases j <;> decide) ⟨4, rfl⟩
    (by fin_cases j <;> decide) (by fin_cases j <;> decide) (by fin_cases j <;> decide)

private lemma qExpansion_qcombMF_cleared (j : Fin 5) :
    (eulerProd ℂ ^ 4 * eulerProdPow ℂ 5 ^ 4) * qExpansion 1 (qcombMF j : ℍ → ℂ) =
      X ^ j.1 * eulerProd ℂ ^ (24 - 6 * j.1) * eulerProdPow ℂ 5 ^ (6 * j.1) :=
  qExpansion_etaPair_cleared divisors_five (by decide) (qcombM j.1) j.1 4 (24 - 6 * j.1) (6 * j.1)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)

private def ztQcombDiff : ZTrunc :=
  let B := 4; let Q1 := ztEisensteinQ B; let Q5 := ztExpand B 5 (ztEisensteinQ (B / 5))
  let f1 := ztEulerProd B; let f5 := ztEulerProdPow B 5
  let lhs := ztMul B
    (ztAdd B (ztAdd B (ztPow B Q1 2) (ztSmul B 94 (ztMul B Q1 Q5))) (ztSmul B 625 (ztPow B Q5 2)))
    (ztMul B (ztPow B f1 4) (ztPow B f5 4))
  let inner := ztAdd B
    (ztAdd B (ztPow B f1 12) (ztSmul B 26 (ztShift B 1 (ztMul B (ztPow B f1 6) (ztPow B f5 6)))))
    (ztSmul B 125 (ztShift B 2 (ztPow B f5 12)))
  ztSub B lhs (ztSmul B 720 (ztPow B inner 2))

private lemma ztQcombDiff_zero : ∀ i : Fin 5, ztCoeff ztQcombDiff i.1 = 0 := by decide

/-- Catalog ID: LN_p051_mod_Qcomb
**Book p. 51 Level-5 Quadratic Form in `Q(q)` and `Q(q⁵)`** (cleared form over any commutative
ring `R`):
`(Q(q)² + 94 Q(q) Q(q⁵) + 625 Q(q⁵)²) f₁⁴ f₅⁴ = 720 (f₁¹² + 26 q f₁⁶ f₅⁶ + 125 q² f₅¹²)²`. -/
theorem LN_p051_mod_Qcomb (R : Type*) [CommRing R] :
    let Q1 : R⟦X⟧ := eisensteinQ R
    let Q5 : R⟦X⟧ := (eisensteinQ R).expand 5 (by decide)
    let f1 : R⟦X⟧ := eulerProd R
    let f5 : R⟦X⟧ := eulerProdPow R 5
    (Q1 ^ 2 + 94 * Q1 * Q5 + 625 * Q5 ^ 2) * (f1 ^ 4 * f5 ^ 4) =
      720 * (f1 ^ 12 + 26 * X * f1 ^ 6 * f5 ^ 6 + 125 * X ^ 2 * f5 ^ 12) ^ 2 := by
  suffices hZ :
      let Q1 : ℤ⟦X⟧ := eisensteinQ ℤ
      let Q5 : ℤ⟦X⟧ := (eisensteinQ ℤ).expand 5 (by decide)
      let f1 : ℤ⟦X⟧ := eulerProd ℤ
      let f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5
      (Q1 ^ 2 + 94 * Q1 * Q5 + 625 * Q5 ^ 2) * (f1 ^ 4 * f5 ^ 4) =
        720 * (f1 ^ 12 + 26 * X * f1 ^ 6 * f5 ^ 6 + 125 * X ^ 2 * f5 ^ 12) ^ 2 by
    simpa only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, PowerSeries.map_expand,
      map_eisensteinQ, map_eulerProd, map_eulerProdPow] using
      congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  let E4_1 : ModularForm (CongruenceSubgroup.Gamma0 5) 4 := eisenstein4Level 5 1 (by decide)
  let E4_5 : ModularForm (CongruenceSubgroup.Gamma0 5) 4 := eisenstein4Level 5 5 (by decide)
  let c : Fin 5 → ℂ := ![1, 52, 926, 6500, 15625]
  let F : ModularForm (CongruenceSubgroup.Gamma0 5) 8 :=
    ModularForm.mcast (by decide)
        (E4_1.mul E4_1 + (94 : ℂ) • (E4_1.mul E4_5) + (625 : ℂ) • (E4_5.mul E4_5)) -
      (720 : ℂ) • ∑ j : Fin 5, c j • qcombMF j
  have hqE1 : qExpansion 1 (E4_1 : ℍ → ℂ) = eisensteinQ ℂ := by
    simpa [E4_1] using qExpansion_eisenstein4Level 5 1 (by decide)
  have hqE5 : qExpansion 1 (E4_5 : ℍ → ℂ) = (eisensteinQ ℂ).expand 5 (by decide) :=
    qExpansion_eisenstein4Level 5 5 (by decide)
  have hqF : PowerSeries.map (Int.castRingHom ℂ) (eulerProd ℤ ^ 4 * eulerProdPow ℤ 5 ^ 4) *
      qExpansion 1 (F : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        (((eisensteinQ ℤ ^ 2 + 94 * eisensteinQ ℤ * (eisensteinQ ℤ).expand 5 (by decide) +
            625 * ((eisensteinQ ℤ).expand 5 (by decide)) ^ 2) *
            (eulerProd ℤ ^ 4 * eulerProdPow ℤ 5 ^ 4)) -
          720 * (eulerProd ℤ ^ 12 + 26 * X * eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6 +
            125 * X ^ 2 * eulerProdPow ℤ 5 ^ 12) ^ 2) := by
    simp only [F, qExp_sub, qExp_add, qExp_smul, qExp_mul, qExp_sum, ModularForm.qExpansion_mcast,
      hqE1, hqE5, map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      PowerSeries.map_expand, map_eisensteinQ, map_eulerProd, map_eulerProdPow]
    rw [mul_sub, mul_smul_comm, Finset.mul_sum]
    simp_rw [mul_smul_comm, qExpansion_qcombMF_cleared]
    simp only [Fin.sum_univ_five, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Algebra.smul_def, map_one, map_ofNat]
    norm_num; ring
  have hmatch : MatchesUpTo 4
      (((eisensteinQ ℤ ^ 2 + 94 * eisensteinQ ℤ * (eisensteinQ ℤ).expand 5 (by decide) +
          625 * ((eisensteinQ ℤ).expand 5 (by decide)) ^ 2) *
          (eulerProd ℤ ^ 4 * eulerProdPow ℤ 5 ^ 4)) -
        720 * (eulerProd ℤ ^ 12 + 26 * X * eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6 +
          125 * X ^ 2 * eulerProdPow ℤ 5 ^ 12) ^ 2) ztQcombDiff := by
    unfold ztQcombDiff
    have hQ1 := matchesUpTo_eisensteinQ 4
    have hQ5 := matchesUpTo_ztExpand (B := 4) (k := 5) (by decide) (matchesUpTo_eisensteinQ (4 / 5))
    have hf1 := matchesUpTo_eulerProd 4
    have hf5 := matchesUpTo_eulerProdPow 4 (k := 5) (by decide)
    exact matchesUpTo_sub
      (matchesUpTo_mul
        (matchesUpTo_add (matchesUpTo_add (matchesUpTo_pow hQ1 2) (matchesUpTo_ofNat_mul_mul 94 hQ1 hQ5))
          (matchesUpTo_ofNat_mul 625 (matchesUpTo_pow hQ5 2)))
        (matchesUpTo_mul (matchesUpTo_pow hf1 4) (matchesUpTo_pow hf5 4)))
      (matchesUpTo_ofNat_mul 720
        (matchesUpTo_pow (matchesUpTo_add
          (matchesUpTo_add (matchesUpTo_pow hf1 12)
            (matchesUpTo_ofNat_X_mul_mul 26 (matchesUpTo_pow hf1 6) (matchesUpTo_pow hf5 6)))
          (matchesUpTo_ofNat_X_pow_mul (m := 2) 125 (matchesUpTo_pow hf5 12))) 2))
  exact powerSeries_eq_of_gamma0_sturm_cleared (N := 5) (k := 8) (B := 4)
    (by rw [dedekindPsi_five]) (by simp) hqF hmatch ztQcombDiff_zero

/-! #### Book p. 51 Level-5 Eisenstein `R(q)` and `R(q⁵)` -/

private def r5M (j δ : ℕ) : ℤ :=
  if δ = 1 then 15 - 3 * (j : ℤ) else if δ = 5 then 3 * (j : ℤ) - 3 else 0

private noncomputable def r5MF (j : Fin 7) :
    ModularForm (CongruenceSubgroup.Gamma0 5) 12 :=
  etaQuotientMF (N := 5) (r5M j.1) (by fin_cases j <;> decide) ⟨6, rfl⟩
    (by fin_cases j <;> decide) (by fin_cases j <;> decide) (by fin_cases j <;> decide)

private lemma qExpansion_r5MF_cleared (j : Fin 7) :
    (eulerProd ℂ ^ 6 * eulerProdPow ℂ 5 ^ 6) * qExpansion 1 (r5MF j : ℍ → ℂ) =
      X ^ j.1 * eulerProd ℂ ^ (36 - 6 * j.1) * eulerProdPow ℂ 5 ^ (6 * j.1) :=
  qExpansion_etaPair_cleared divisors_five (by decide) (r5M j.1) j.1 6 (36 - 6 * j.1) (6 * j.1)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)

private def ztLevel5RDiff (ztR : ZTrunc) (a b : ℤ) : ZTrunc :=
  let B := 6; let f1 := ztEulerProd B; let f5 := ztEulerProdPow B 5
  let f15 := ztMul B (ztPow B f1 6) (ztPow B f5 6)
  let f1_12 := ztPow B f1 12; let f5_12 := ztPow B f5 12
  let fac1 := ztAdd B (ztAdd B f1_12 (ztSmul B a (ztShift B 1 f15))) (ztSmul B b (ztShift B 2 f5_12))
  let fac2 := ztAdd B (ztAdd B f1_12 (ztSmul B 22 (ztShift B 1 f15))) (ztSmul B 125 (ztShift B 2 f5_12))
  ztSub B (ztMul B (ztPow B ztR 2) f15) (ztMul B (ztPow B fac1 2) fac2)

private lemma matchesUpTo_intCast_X_mul {B : ℕ} (c : ℤ) {f : ℤ⟦X⟧} {p : ZTrunc}
    (hf : MatchesUpTo B f p) :
    MatchesUpTo B ((c : ℤ⟦X⟧) * X * f) (ztSmul B c (ztShift B 1 p)) := by
  rw [mul_assoc]; exact matchesUpTo_intCast_mul c (matchesUpTo_X_mul hf)

private lemma matchesUpTo_intCast_X_pow_mul {B m : ℕ} (c : ℤ) {f : ℤ⟦X⟧} {p : ZTrunc}
    (hf : MatchesUpTo B f p) :
    MatchesUpTo B ((c : ℤ⟦X⟧) * X ^ m * f) (ztSmul B c (ztShift B m p)) := by
  rw [mul_assoc]; exact matchesUpTo_intCast_mul c (matchesUpTo_X_pow_mul (k := m) hf)

private lemma level5_R_sturm {R_d : ℤ⟦X⟧} {Ed : ModularForm (CongruenceSubgroup.Gamma0 5) 6}
    (hqE : qExpansion 1 (Ed : ℍ → ℂ) = PowerSeries.map (Int.castRingHom ℂ) R_d)
    {ztR : ZTrunc} (hRm : MatchesUpTo 6 R_d ztR) (a b : ℤ) (c : Fin 7 → ℂ)
    (hpoly : ∀ (q x y : ℂ⟦X⟧),
      ∑ j : Fin 7, c j • (q ^ j.1 * x ^ (36 - 6 * j.1) * y ^ (6 * j.1)) =
        (x ^ 12 + (a : ℂ⟦X⟧) * q * (x ^ 6 * y ^ 6) + (b : ℂ⟦X⟧) * q ^ 2 * y ^ 12) ^ 2 *
          (x ^ 12 + 22 * q * (x ^ 6 * y ^ 6) + 125 * q ^ 2 * y ^ 12))
    (hzero : ∀ i : Fin 7, ztCoeff (ztLevel5RDiff ztR a b) i.1 = 0) :
    let f1 : ℤ⟦X⟧ := eulerProd ℤ; let f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5
    R_d ^ 2 * (f1 ^ 6 * f5 ^ 6) =
      (f1 ^ 12 + (a : ℤ⟦X⟧) * X * (f1 ^ 6 * f5 ^ 6) + (b : ℤ⟦X⟧) * X ^ 2 * f5 ^ 12) ^ 2 *
        (f1 ^ 12 + 22 * X * (f1 ^ 6 * f5 ^ 6) + 125 * X ^ 2 * f5 ^ 12) := by
  let F : ModularForm (CongruenceSubgroup.Gamma0 5) 12 :=
    ModularForm.mcast (by decide) (Ed.mul Ed) - ∑ j : Fin 7, c j • r5MF j
  let diff : ℤ⟦X⟧ := R_d ^ 2 * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) -
    (eulerProd ℤ ^ 12 + (a : ℤ⟦X⟧) * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) +
        (b : ℤ⟦X⟧) * X ^ 2 * eulerProdPow ℤ 5 ^ 12) ^ 2 *
      (eulerProd ℤ ^ 12 + 22 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) +
        125 * X ^ 2 * eulerProdPow ℤ 5 ^ 12)
  have hqF : PowerSeries.map (Int.castRingHom ℂ) (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) *
      qExpansion 1 (F : ℍ → ℂ) = PowerSeries.map (Int.castRingHom ℂ) diff := by
    simp only [F, diff, qExp_sub, qExp_sum, qExp_smul, qExp_mul, ModularForm.qExpansion_mcast, hqE,
      map_sub, map_add, map_mul, map_pow, map_intCast, map_ofNat, PowerSeries.map_X,
      map_eulerProd, map_eulerProdPow]
    rw [mul_sub, Finset.mul_sum]
    simp_rw [mul_smul_comm, qExpansion_r5MF_cleared]
    rw [hpoly X (eulerProd ℂ) (eulerProdPow ℂ 5)]
    ring
  have hmatch : MatchesUpTo 6 diff (ztLevel5RDiff ztR a b) := by
    unfold ztLevel5RDiff
    have hf1 := matchesUpTo_eulerProd 6
    have hf5 := matchesUpTo_eulerProdPow 6 (k := 5) (by decide)
    have hf15 := matchesUpTo_mul (matchesUpTo_pow hf1 6) (matchesUpTo_pow hf5 6)
    have hf1_12 := matchesUpTo_pow hf1 12; have hf5_12 := matchesUpTo_pow hf5 12
    have hfac1 := matchesUpTo_add
      (matchesUpTo_add hf1_12 (matchesUpTo_intCast_X_mul a hf15))
      (matchesUpTo_intCast_X_pow_mul (m := 2) b hf5_12)
    have hfac2 := matchesUpTo_add
      (matchesUpTo_add hf1_12 (matchesUpTo_ofNat_X_mul 22 hf15))
      (matchesUpTo_ofNat_X_pow_mul (m := 2) 125 hf5_12)
    exact matchesUpTo_sub (matchesUpTo_mul (matchesUpTo_pow hRm 2) hf15)
      (matchesUpTo_mul (matchesUpTo_pow hfac1 2) hfac2)
  exact powerSeries_eq_of_gamma0_sturm_cleared (N := 5) (k := 12) (B := 6)
    (by rw [dedekindPsi_five]) (by simp) hqF hmatch hzero

/-- Catalog ID: LN_p051_mod_R1
**Book p. 51 Level-5 Eta-Quotient Formula for `R(q)`** (squared cleared form over any commutative
ring `R`):
`R(q)² f₁⁶ f₅⁶ = (f₁¹² - 500 q f₁⁶ f₅⁶ - 15625 q² f₅¹²)² (f₁¹² + 22 q f₁⁶ f₅⁶ + 125 q² f₅¹²)`. -/
theorem LN_p051_mod_R1 (R : Type*) [CommRing R] :
    let R1 : R⟦X⟧ := eisensteinR R
    let f1 : R⟦X⟧ := eulerProd R
    let f5 : R⟦X⟧ := eulerProdPow R 5
    R1 ^ 2 * (f1 ^ 6 * f5 ^ 6) =
      (f1 ^ 12 - 500 * X * (f1 ^ 6 * f5 ^ 6) - 15625 * X ^ 2 * f5 ^ 12) ^ 2 *
        (f1 ^ 12 + 22 * X * (f1 ^ 6 * f5 ^ 6) + 125 * X ^ 2 * f5 ^ 12) := by
  have hZ := level5_R_sturm (R_d := eisensteinR ℤ) (Ed := eisenstein6Level 5 1 (by decide))
    (by simpa [map_eisensteinR] using qExpansion_eisenstein6Level 5 1 (by decide))
    (matchesUpTo_eisensteinR 6) (-500) (-15625)
    ![1, -978, 196875, 20312500, 615234375, 7324218750, 30517578125]
    (fun q x y ↦ by simp [Fin.sum_univ_seven, Algebra.smul_def, map_ofNat]; ring) (by decide)
  have hZ' : eisensteinR ℤ ^ 2 * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) =
      (eulerProd ℤ ^ 12 - 500 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) -
        15625 * X ^ 2 * eulerProdPow ℤ 5 ^ 12) ^ 2 *
      (eulerProd ℤ ^ 12 + 22 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) +
        125 * X ^ 2 * eulerProdPow ℤ 5 ^ 12) := by
    convert hZ using 1; push_cast; ring
  simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
    map_eisensteinR, map_eulerProd, map_eulerProdPow] using
    congrArg (PowerSeries.map (Int.castRingHom R)) hZ'

/-- Catalog ID: LN_p051_mod_R5
**Book p. 51 Level-5 Eta-Quotient Formula for `R(q⁵)`** (squared cleared form over any commutative
ring `R`):
`R(q⁵)² f₁⁶ f₅⁶ = (f₁¹² + 4 q f₁⁶ f₅⁶ - q² f₅¹²)² (f₁¹² + 22 q f₁⁶ f₅⁶ + 125 q² f₅¹²)`. -/
theorem LN_p051_mod_R5 (R : Type*) [CommRing R] :
    let R5 : R⟦X⟧ := (eisensteinR R).expand 5 (by decide)
    let f1 : R⟦X⟧ := eulerProd R
    let f5 : R⟦X⟧ := eulerProdPow R 5
    R5 ^ 2 * (f1 ^ 6 * f5 ^ 6) =
      (f1 ^ 12 + 4 * X * (f1 ^ 6 * f5 ^ 6) - X ^ 2 * f5 ^ 12) ^ 2 *
        (f1 ^ 12 + 22 * X * (f1 ^ 6 * f5 ^ 6) + 125 * X ^ 2 * f5 ^ 12) := by
  have hZ := level5_R_sturm (R_d := (eisensteinR ℤ).expand 5 (by decide))
    (Ed := eisenstein6Level 5 5 (by decide))
    (by simpa [PowerSeries.map_expand, map_eisensteinR] using qExpansion_eisenstein6Level 5 5 (by decide))
    (matchesUpTo_ztExpand (B := 6) (k := 5) (by decide) (matchesUpTo_eisensteinR (6 / 5))) 4 (-1)
    ![1, 30, 315, 1300, 1575, -978, 125]
    (fun q x y ↦ by simp [Fin.sum_univ_seven, Algebra.smul_def, map_ofNat]; ring) (by decide)
  have hZ' : ((eisensteinR ℤ).expand 5 (by decide)) ^ 2 * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) =
      (eulerProd ℤ ^ 12 + 4 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) -
        X ^ 2 * eulerProdPow ℤ 5 ^ 12) ^ 2 *
      (eulerProd ℤ ^ 12 + 22 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) +
        125 * X ^ 2 * eulerProdPow ℤ 5 ^ 12) := by
    convert hZ using 1; push_cast; ring
  simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
    PowerSeries.map_expand, map_eisensteinR, map_eulerProd, map_eulerProdPow] using
    congrArg (PowerSeries.map (Int.castRingHom R)) hZ'

end Level5Eisenstein

/-! ### Section 3: Book p. 53 Level-7 Eisenstein Identities (`Q1`, `Q7`) -/

section Level7Eisenstein

private lemma divisors_seven : (7 : ℕ).divisors = {1, 7} := by decide

private def q7M (j δ : ℕ) : ℤ :=
  if δ = 1 then 14 - 2 * (j : ℤ) else if δ = 7 then 2 * (j : ℤ) - 2 else 0

private noncomputable def q7MF (j : Fin 9) :
    ModularForm (CongruenceSubgroup.Gamma0 7) 12 :=
  etaQuotientMF (N := 7) (q7M j.1) (by fin_cases j <;> decide) ⟨6, rfl⟩
    (by fin_cases j <;> decide) (by fin_cases j <;> decide) (by fin_cases j <;> decide)

private lemma qExpansion_q7MF_cleared (j : Fin 9) :
    (eulerProd ℂ ^ 4 * eulerProdPow ℂ 7 ^ 4) * qExpansion 1 (q7MF j : ℍ → ℂ) =
      X ^ j.1 * eulerProd ℂ ^ (32 - 4 * j.1) * eulerProdPow ℂ 7 ^ (4 * j.1) :=
  qExpansion_etaPair_cleared divisors_seven (by decide) (q7M j.1) j.1 4 (32 - 4 * j.1) (4 * j.1)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)

private def ztLevel7QDiff (ztQ : ZTrunc) (a b : ℤ) : ZTrunc :=
  let B := 8; let f1 := ztEulerProd B; let f7 := ztEulerProdPow B 7
  let f17 := ztMul B (ztPow B f1 4) (ztPow B f7 4)
  let f1_8 := ztPow B f1 8; let f7_8 := ztPow B f7 8
  let g1 := ztAdd B (ztAdd B f1_8 (ztSmul B a (ztShift B 1 f17))) (ztSmul B b (ztShift B 2 f7_8))
  let g2 := ztAdd B (ztAdd B f1_8 (ztSmul B 13 (ztShift B 1 f17))) (ztSmul B 49 (ztShift B 2 f7_8))
  ztSub B (ztMul B (ztPow B ztQ 3) f17) (ztMul B (ztPow B g1 3) g2)

private lemma level7_Q_sturm {Q_d : ℤ⟦X⟧} {Ed : ModularForm (CongruenceSubgroup.Gamma0 7) 4}
    (hqE : qExpansion 1 (Ed : ℍ → ℂ) = PowerSeries.map (Int.castRingHom ℂ) Q_d)
    {ztQ : ZTrunc} (hQm : MatchesUpTo 8 Q_d ztQ) (a b : ℤ) (c : Fin 9 → ℂ)
    (hpoly : ∀ (q x y : ℂ⟦X⟧),
      ∑ j : Fin 9, c j • (q ^ j.1 * x ^ (32 - 4 * j.1) * y ^ (4 * j.1)) =
        (x ^ 8 + (a : ℂ⟦X⟧) * q * (x ^ 4 * y ^ 4) + (b : ℂ⟦X⟧) * q ^ 2 * y ^ 8) ^ 3 *
          (x ^ 8 + 13 * q * (x ^ 4 * y ^ 4) + 49 * q ^ 2 * y ^ 8))
    (hzero : ∀ i : Fin 9, ztCoeff (ztLevel7QDiff ztQ a b) i.1 = 0) :
    let f1 : ℤ⟦X⟧ := eulerProd ℤ; let f7 : ℤ⟦X⟧ := eulerProdPow ℤ 7
    Q_d ^ 3 * (f1 ^ 4 * f7 ^ 4) =
      (f1 ^ 8 + (a : ℤ⟦X⟧) * X * (f1 ^ 4 * f7 ^ 4) + (b : ℤ⟦X⟧) * X ^ 2 * f7 ^ 8) ^ 3 *
        (f1 ^ 8 + 13 * X * (f1 ^ 4 * f7 ^ 4) + 49 * X ^ 2 * f7 ^ 8) := by
  let F : ModularForm (CongruenceSubgroup.Gamma0 7) 12 :=
    ModularForm.mcast (by decide) (Ed.mul (Ed.mul Ed)) - ∑ j : Fin 9, c j • q7MF j
  let diff : ℤ⟦X⟧ := Q_d ^ 3 * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) -
    (eulerProd ℤ ^ 8 + (a : ℤ⟦X⟧) * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
        (b : ℤ⟦X⟧) * X ^ 2 * eulerProdPow ℤ 7 ^ 8) ^ 3 *
      (eulerProd ℤ ^ 8 + 13 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
        49 * X ^ 2 * eulerProdPow ℤ 7 ^ 8)
  have hqF : PowerSeries.map (Int.castRingHom ℂ) (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) *
      qExpansion 1 (F : ℍ → ℂ) = PowerSeries.map (Int.castRingHom ℂ) diff := by
    simp only [F, diff, qExp_sub, qExp_sum, qExp_smul, qExp_mul, ModularForm.qExpansion_mcast, hqE,
      map_sub, map_add, map_mul, map_pow, map_intCast, map_ofNat, PowerSeries.map_X,
      map_eulerProd, map_eulerProdPow]
    rw [mul_sub, Finset.mul_sum]
    simp_rw [mul_smul_comm, qExpansion_q7MF_cleared]
    rw [hpoly X (eulerProd ℂ) (eulerProdPow ℂ 7)]
    ring
  have hmatch : MatchesUpTo 8 diff (ztLevel7QDiff ztQ a b) := by
    unfold ztLevel7QDiff
    have hf1 := matchesUpTo_eulerProd 8
    have hf7 := matchesUpTo_eulerProdPow 8 (k := 7) (by decide)
    have hf17 := matchesUpTo_mul (matchesUpTo_pow hf1 4) (matchesUpTo_pow hf7 4)
    have hf1_8 := matchesUpTo_pow hf1 8; have hf7_8 := matchesUpTo_pow hf7 8
    have hg1 := matchesUpTo_add
      (matchesUpTo_add hf1_8 (matchesUpTo_intCast_X_mul a hf17))
      (matchesUpTo_intCast_X_pow_mul (m := 2) b hf7_8)
    have hg2 := matchesUpTo_add
      (matchesUpTo_add hf1_8 (matchesUpTo_ofNat_X_mul 13 hf17))
      (matchesUpTo_ofNat_X_pow_mul (m := 2) 49 hf7_8)
    exact matchesUpTo_sub (matchesUpTo_mul (matchesUpTo_pow hQm 3) hf17)
      (matchesUpTo_mul (matchesUpTo_pow hg1 3) hg2)
  exact powerSeries_eq_of_gamma0_sturm_cleared (N := 7) (k := 12) (B := 8)
    (by rw [dedekindPsi_seven]) (by simp) hqF hmatch hzero

/-- Catalog ID: LN_p053_mod_Q1
**Book p. 53 Level-7 Eta-Quotient Formula for `Q(q)`** (cubed cleared form over any commutative
ring `R`):
`Q(q)³ f₁⁴ f₇⁴ = (f₁⁸ + 245 q f₁⁴ f₇⁴ + 2401 q² f₇⁸)³ (f₁⁸ + 13 q f₁⁴ f₇⁴ + 49 q² f₇⁸)`. -/
theorem LN_p053_mod_Q1 (R : Type*) [CommRing R] :
    let Q1 : R⟦X⟧ := eisensteinQ R
    let f1 : R⟦X⟧ := eulerProd R
    let f7 : R⟦X⟧ := eulerProdPow R 7
    Q1 ^ 3 * (f1 ^ 4 * f7 ^ 4) =
      (f1 ^ 8 + 245 * X * (f1 ^ 4 * f7 ^ 4) + 2401 * X ^ 2 * f7 ^ 8) ^ 3 *
        (f1 ^ 8 + 13 * X * (f1 ^ 4 * f7 ^ 4) + 49 * X ^ 2 * f7 ^ 8) := by
  have hZ := level7_Q_sturm (Q_d := eisensteinQ ℤ) (Ed := eisenstein4Level 7 1 (by decide))
    (by simpa [map_eisensteinQ] using qExpansion_eisenstein4Level 7 1 (by decide))
    (matchesUpTo_eisensteinQ 8) 245 2401
    ![1, 748, 196882, 20706224, 695893835, 10976181104, 90957030178, 387556041628, 678223072849]
    (fun q x y ↦ by simp [Fin.sum_univ_succ, Algebra.smul_def, map_ofNat]; ring) (by decide)
  have hZ' : eisensteinQ ℤ ^ 3 * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) =
      (eulerProd ℤ ^ 8 + 245 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
        2401 * X ^ 2 * eulerProdPow ℤ 7 ^ 8) ^ 3 *
      (eulerProd ℤ ^ 8 + 13 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
        49 * X ^ 2 * eulerProdPow ℤ 7 ^ 8) := by
    convert hZ using 1; push_cast; ring
  simpa only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
    map_eisensteinQ, map_eulerProd, map_eulerProdPow] using
    congrArg (PowerSeries.map (Int.castRingHom R)) hZ'

/-- Catalog ID: LN_p053_mod_Q7
**Book p. 53 Level-7 Eta-Quotient Formula for `Q(q⁷)`** (cubed cleared form over any commutative
ring `R`):
`Q(q⁷)³ f₁⁴ f₇⁴ = (f₁⁸ + 5 q f₁⁴ f₇⁴ + q² f₇⁸)³ (f₁⁸ + 13 q f₁⁴ f₇⁴ + 49 q² f₇⁸)`. -/
theorem LN_p053_mod_Q7 (R : Type*) [CommRing R] :
    let Q7 : R⟦X⟧ := (eisensteinQ R).expand 7 (by decide)
    let f1 : R⟦X⟧ := eulerProd R
    let f7 : R⟦X⟧ := eulerProdPow R 7
    Q7 ^ 3 * (f1 ^ 4 * f7 ^ 4) =
      (f1 ^ 8 + 5 * X * (f1 ^ 4 * f7 ^ 4) + X ^ 2 * f7 ^ 8) ^ 3 *
        (f1 ^ 8 + 13 * X * (f1 ^ 4 * f7 ^ 4) + 49 * X ^ 2 * f7 ^ 8) := by
  have hZ := level7_Q_sturm (Q_d := (eisensteinQ ℤ).expand 7 (by decide))
    (Ed := eisenstein4Level 7 7 (by decide))
    (by simpa [PowerSeries.map_expand, map_eisensteinQ] using qExpansion_eisenstein4Level 7 7 (by decide))
    (matchesUpTo_ztExpand (B := 8) (k := 7) (by decide) (matchesUpTo_eisensteinQ (8 / 7))) 5 1
    ![1, 28, 322, 1904, 5915, 8624, 4018, 748, 49]
    (fun q x y ↦ by simp [Fin.sum_univ_succ, Algebra.smul_def, map_ofNat]; ring) (by decide)
  have hZ' : ((eisensteinQ ℤ).expand 7 (by decide)) ^ 3 * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) =
      (eulerProd ℤ ^ 8 + 5 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
        X ^ 2 * eulerProdPow ℤ 7 ^ 8) ^ 3 *
      (eulerProd ℤ ^ 8 + 13 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
        49 * X ^ 2 * eulerProdPow ℤ 7 ^ 8) := by
    convert hZ using 1; push_cast; ring
  simpa only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, PowerSeries.map_expand,
    map_eisensteinQ, map_eulerProd, map_eulerProdPow] using
    congrArg (PowerSeries.map (Int.castRingHom R)) hZ'

end Level7Eisenstein

/-! ### Section 4: Book p. 54 Level-3 Cubic Eta-to-Psi Identity (`LN_p054_mod_lvl3`) -/

section Level3Cubic

private lemma divisors_three : (3 : ℕ).divisors = {1, 3} := by decide
private lemma divisors_six : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide

private def lvl3LM (j δ : ℕ) : ℤ :=
  if δ = 1 then 9 - 6 * (j : ℤ) else if δ = 3 then 6 * (j : ℤ) - 3 else 0

private noncomputable def lvl3LMF (j : Fin 3) :
    ModularForm (CongruenceSubgroup.Gamma0 6) 6 :=
  restrictGamma0 (by decide : 3 ∣ 6)
    (etaQuotientMF (N := 3) (lvl3LM j.1) (by fin_cases j <;> decide) ⟨3, rfl⟩
      (by fin_cases j <;> decide) (by fin_cases j <;> decide) (by fin_cases j <;> decide))

private def lvl3RM (j δ : ℕ) : ℤ :=
  if δ = 1 then -9 + 2 * (j : ℤ) else if δ = 2 then 18 - 4 * (j : ℤ)
  else if δ = 3 then 3 - 2 * (j : ℤ) else if δ = 6 then -6 + 4 * (j : ℤ) else 0

private noncomputable def lvl3RMF (j : Fin 7) :
    ModularForm (CongruenceSubgroup.Gamma0 6) 6 :=
  etaQuotientMF (N := 6) (lvl3RM j.1) (by fin_cases j <;> decide) ⟨3, rfl⟩
    (by fin_cases j <;> decide) (by fin_cases j <;> decide) (by fin_cases j <;> decide)

private lemma qExpansion_lvl3LMF_cleared (j : Fin 3) :
    (eulerProd ℂ ^ 18 * eulerProdPow ℂ 2 ^ 12 * eulerProdPow ℂ 3 ^ 18 * eulerProdPow ℂ 6 ^ 12) *
        qExpansion 1 (lvl3LMF j : ℍ → ℂ) =
      X ^ j.1 * eulerProd ℂ ^ (36 - 12 * j.1) * eulerProdPow ℂ 2 ^ 12 *
        eulerProdPow ℂ 3 ^ (12 + 12 * j.1) * eulerProdPow ℂ 6 ^ 12 := by
  have h := qExpansion_etaPair_cleared divisors_three (by decide) (lvl3LM j.1) j.1 18
    (36 - 12 * j.1) (12 + 12 * j.1) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)
  change _ * qExpansion 1 (lvl3LMF j : ℍ → ℂ) = _ at h
  linear_combination (eulerProdPow ℂ 2 ^ 12 * eulerProdPow ℂ 6 ^ 12) * h

private lemma qExpansion_lvl3RMF_cleared (j : Fin 7) :
    (eulerProd ℂ ^ 18 * eulerProdPow ℂ 2 ^ 12 * eulerProdPow ℂ 3 ^ 18 * eulerProdPow ℂ 6 ^ 12) *
        qExpansion 1 (lvl3RMF j : ℍ → ℂ) =
      X ^ j.1 * eulerProd ℂ ^ (4 * j.1) * eulerProdPow ℂ 2 ^ (48 - 8 * j.1) *
        eulerProdPow ℂ 3 ^ (24 - 4 * j.1) * eulerProdPow ℂ 6 ^ (8 * j.1) := by
  rw [show (lvl3RMF j : ℍ → ℂ) = etaQuotient 6 (fun δ ↦ 2 * lvl3RM j.1 δ) from rfl,
    qExpansion_etaQuotient_eq_eulerProd (N := 6) (r := fun δ ↦ 2 * lvl3RM j.1 δ) (v := j.1)
      (by fin_cases j <;> decide)]
  let a : ℕ → ℕ := fun δ ↦ if δ = 1 ∨ δ = 3 then 18 else 12
  have hclear := etaFormalProd_mul_clearing ℂ 6 (fun δ ↦ 2 * lvl3RM j.1 δ) a (by fin_cases j <;> decide)
  have he1 : (2 * lvl3RM j.1 1 + (18 : ℤ)).toNat = 4 * j.1 := by fin_cases j <;> decide
  have he2 : (2 * lvl3RM j.1 2 + (12 : ℤ)).toNat = 48 - 8 * j.1 := by fin_cases j <;> decide
  have he3 : (2 * lvl3RM j.1 3 + (18 : ℤ)).toNat = 24 - 4 * j.1 := by fin_cases j <;> decide
  have he6 : (2 * lvl3RM j.1 6 + (12 : ℤ)).toNat = 8 * j.1 := by fin_cases j <;> decide
  rw [divisors_six] at hclear
  simp [a, eulerProdPow_one] at hclear
  rw [he1, he2, he3, he6] at hclear
  linear_combination (X : ℂ⟦X⟧) ^ j.1 * hclear

private def ztLvl3SqDiff : ZTrunc :=
  let B := 6; let f1 := ztEulerProd B; let f2 := ztEulerProdPow B 2
  let f3 := ztEulerProdPow B 3; let f6 := ztEulerProdPow B 6
  let A := ztMul B
    (ztAdd B (ztPow B f1 12) (ztSmul B 27 (ztShift B 1 (ztPow B f3 12))))
    (ztPow B (ztMul B (ztMul B (ztMul B f1 f2) f3) f6) 6)
  let Bterm := ztPow B
    (ztAdd B (ztMul B (ztPow B f2 8) (ztPow B f3 4))
      (ztSmul B 3 (ztShift B 1 (ztMul B (ztPow B f1 4) (ztPow B f6 8))))) 3
  ztSub B (ztPow B A 2) (ztPow B Bterm 2)

private lemma ztLvl3SqDiff_zero : ∀ i : Fin 7, ztCoeff ztLvl3SqDiff i.1 = 0 := by decide

private lemma lvl3_eta_identity_int :
    let f1 : ℤ⟦X⟧ := eulerProd ℤ; let f2 : ℤ⟦X⟧ := eulerProdPow ℤ 2
    let f3 : ℤ⟦X⟧ := eulerProdPow ℤ 3; let f6 : ℤ⟦X⟧ := eulerProdPow ℤ 6
    (f1 ^ 12 + 27 * X * f3 ^ 12) * (f1 * f2 * f3 * f6) ^ 6 =
      (f2 ^ 8 * f3 ^ 4 + 3 * X * (f1 ^ 4 * f6 ^ 8)) ^ 3 := by
  intro f1 f2 f3 f6
  set A : ℤ⟦X⟧ := (f1 ^ 12 + 27 * X * f3 ^ 12) * (f1 * f2 * f3 * f6) ^ 6
  set Bterm : ℤ⟦X⟧ := (f2 ^ 8 * f3 ^ 4 + 3 * X * (f1 ^ 4 * f6 ^ 8)) ^ 3
  refine eq_of_sq_eq_of_constantCoeff_eq_one
    (by simp [A, f1, f2, f3, f6]) (by simp [Bterm, f1, f2, f3, f6]) ?_
  let cl : Fin 3 → ℂ := ![1, 54, 729]
  let cr : Fin 7 → ℂ := ![1, 18, 135, 540, 1215, 1458, 729]
  let F : ModularForm (CongruenceSubgroup.Gamma0 6) 6 :=
    (∑ j : Fin 3, cl j • lvl3LMF j) - ∑ j : Fin 7, cr j • lvl3RMF j
  have hqF : PowerSeries.map (Int.castRingHom ℂ)
        (f1 ^ 18 * f2 ^ 12 * f3 ^ 18 * f6 ^ 12) * qExpansion 1 (F : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) (A ^ 2 - Bterm ^ 2) := by
    simp only [F, A, Bterm, f1, f2, f3, f6, qExp_sub, qExp_sum, qExp_smul,
      map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eulerProd, map_eulerProdPow]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    simp_rw [mul_smul_comm, qExpansion_lvl3LMF_cleared, qExpansion_lvl3RMF_cleared]
    simp only [Fin.sum_univ_three, Fin.sum_univ_seven, cl, cr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def, map_one, map_ofNat]
    norm_num; ring
  have hmatch : MatchesUpTo 6 (A ^ 2 - Bterm ^ 2) ztLvl3SqDiff := by
    unfold ztLvl3SqDiff
    have hf1 := matchesUpTo_eulerProd 6
    have hf2 := matchesUpTo_eulerProdPow 6 (k := 2) (by decide)
    have hf3 := matchesUpTo_eulerProdPow 6 (k := 3) (by decide)
    have hf6 := matchesUpTo_eulerProdPow 6 (k := 6) (by decide)
    exact matchesUpTo_sub
      (matchesUpTo_pow (matchesUpTo_mul
        (matchesUpTo_add (matchesUpTo_pow hf1 12) (matchesUpTo_ofNat_X_mul 27 (matchesUpTo_pow hf3 12)))
        (matchesUpTo_pow (matchesUpTo_mul (matchesUpTo_mul (matchesUpTo_mul hf1 hf2) hf3) hf6) 6)) 2)
      (matchesUpTo_pow (matchesUpTo_pow
        (matchesUpTo_add (matchesUpTo_mul (matchesUpTo_pow hf2 8) (matchesUpTo_pow hf3 4))
          (matchesUpTo_ofNat_X_mul 3 (matchesUpTo_mul (matchesUpTo_pow hf1 4) (matchesUpTo_pow hf6 8)))) 3) 2)
  exact powerSeries_eq_of_gamma0_sturm_cleared (N := 6) (k := 6) (B := 6)
    (by rw [dedekindPsi_six]) (by simp [f1, f2, f3, f6]) hqF hmatch ztLvl3SqDiff_zero

/-- Catalog ID: LN_p054_mod_lvl3
**Book p. 54 Level-3 Cubic Eta-to-Psi Identity** (cubed cleared form over any commutative ring `R`):
clearing denominators in `(f(-q)⁹/f(-q³)³ + 27 q f(-q³)⁹/f(-q)³) = (ψ(q)³/ψ(q³) + 3 q ψ(q³)³/ψ(q))³`
yields
`(f₁¹² + 27 q f₃¹²) (ψ(q) ψ(q³))³ = (f₁ f₃)³ (ψ(q)⁴ + 3 q ψ(q³)⁴)³`. -/
theorem LN_p054_mod_lvl3 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f3 : R⟦X⟧ := eulerProdPow R 3
    let psi1 : R⟦X⟧ := ramanujanPsi R
    let psi3 : R⟦X⟧ := (ramanujanPsi R).expand 3 (by decide)
    (f1 ^ 12 + 27 * X * f3 ^ 12) * (psi1 * psi3) ^ 3 =
      (f1 * f3) ^ 3 * (psi1 ^ 4 + 3 * X * psi3 ^ 4) ^ 3 := by
  suffices hZ :
      let f1 : ℤ⟦X⟧ := eulerProd ℤ; let f3 : ℤ⟦X⟧ := eulerProdPow ℤ 3
      let psi1 : ℤ⟦X⟧ := ramanujanPsi ℤ; let psi3 : ℤ⟦X⟧ := (ramanujanPsi ℤ).expand 3 (by decide)
      (f1 ^ 12 + 27 * X * f3 ^ 12) * (psi1 * psi3) ^ 3 =
        (f1 * f3) ^ 3 * (psi1 ^ 4 + 3 * X * psi3 ^ 4) ^ 3 by
    simpa only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, PowerSeries.map_expand,
      map_eulerProd, map_eulerProdPow, map_ramanujanPsi] using
      congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  set f1 : ℤ⟦X⟧ := eulerProd ℤ; set f2 : ℤ⟦X⟧ := eulerProdPow ℤ 2
  set f3 : ℤ⟦X⟧ := eulerProdPow ℤ 3; set f6 : ℤ⟦X⟧ := eulerProdPow ℤ 6
  set psi1 : ℤ⟦X⟧ := ramanujanPsi ℤ; set psi3 : ℤ⟦X⟧ := (ramanujanPsi ℤ).expand 3 (by decide)
  have hpsi1 : f1 * psi1 = f2 ^ 2 := by simpa [f1, f2, psi1, mul_comm] using ramanujanPsi_mul_eulerProd ℤ
  have hpsi3 : f3 * psi3 = f6 ^ 2 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    have h23 : (eulerProdPow ℤ 2).expand 3 (by decide) = f6 := by
      rw [eulerProdPow_eq_expand ℤ (k := 2) (by decide),
        show f6 = (eulerProd ℤ).expand 6 (by decide) from eulerProdPow_eq_expand ℤ (k := 6) (by decide)]
      ext n; by_cases hdiv : 6 ∣ n
      · obtain ⟨m, rfl⟩ := hdiv
        rw [show 6 * m = 3 * (2 * m) by ring, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
          show 3 * (2 * m) = 6 * m by ring, PowerSeries.coeff_expand_mul]
      · rw [PowerSeries.coeff_expand_of_not_dvd 6 (by decide) _ hdiv]
        by_cases h3 : 3 ∣ n
        · obtain ⟨k, rfl⟩ := h3
          rw [PowerSeries.coeff_expand_mul]
          exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ fun ⟨m, hm⟩ ↦ hdiv ⟨m, by omega⟩
        · exact PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3
    simp only [map_mul, map_pow, h23, ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] at h
    simpa [f3, f6, psi3, mul_comm] using h
  refine (((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (k := 3) (by decide))).pow 9).mul_left_cancel ?_
  calc (f1 * f3) ^ 9 * ((f1 ^ 12 + 27 * X * f3 ^ 12) * (psi1 * psi3) ^ 3)
      = (f1 ^ 12 + 27 * X * f3 ^ 12) * (f1 * f3) ^ 6 * ((f1 * psi1) * (f3 * psi3)) ^ 3 := by ring
    _ = (f1 ^ 12 + 27 * X * f3 ^ 12) * (f1 * f2 * f3 * f6) ^ 6 := by rw [hpsi1, hpsi3]; ring
    _ = (f2 ^ 8 * f3 ^ 4 + 3 * X * (f1 ^ 4 * f6 ^ 8)) ^ 3 := lvl3_eta_identity_int
    _ = ((f1 * psi1) ^ 4 * f3 ^ 4 + 3 * X * (f1 ^ 4 * (f3 * psi3) ^ 4)) ^ 3 := by rw [hpsi1, hpsi3]; ring
    _ = (f1 * f3) ^ 9 * ((f1 * f3) ^ 3 * (psi1 ^ 4 + 3 * X * psi3 ^ 4) ^ 3) := by ring

end Level3Cubic

end LostNotebook.Wave3.SturmModular
