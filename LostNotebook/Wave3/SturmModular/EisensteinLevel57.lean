/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm

/-!
# Wave 3: Level-5, Level-7, and Level-3 Eisenstein & Cubic `η`-Quotient Identities

Formal proofs of 6 catalogued modular-form identities from Book pp. 51, 53, and 54 of
Ramanujan's Lost Notebook (`catalog/pages/lost_notebook_modular_eqs.json`) via the
`ModularSturm` `Γ₀(N)` Sturm-bound and Dedekind `η`-quotient engine:

* **Book p. 51 (level 5)**:
  - `LN_p051_mod_Qcomb`:
    `(Q(q)² + 94 Q(q) Q(q⁵) + 625 Q(q⁵)²) f₁⁴ f₅⁴ = 720 (f₁¹² + 26 q f₁⁶ f₅⁶ + 125 q² f₅¹²)²`
    (weight 8 on `Γ₀(5)`, Sturm bound `B = ⌊8·6/12⌋ = 4`).
  - `LN_p051_mod_R1`:
    `R(q)² f₁⁶ f₅⁶ = (f₁¹² - 500 q f₁⁶ f₅⁶ - 15625 q² f₅¹²)² (f₁¹² + 22 q f₁⁶ f₅⁶ + 125 q² f₅¹²)`
    (weight 12 on `Γ₀(5)`, Sturm bound `B = ⌊12·6/12⌋ = 6`).
  - `LN_p051_mod_R5`:
    `R(q⁵)² f₁⁶ f₅⁶ = (f₁¹² + 4 q f₁⁶ f₅⁶ - q² f₅¹²)² (f₁¹² + 22 q f₁⁶ f₅⁶ + 125 q² f₅¹²)`
    (weight 12 on `Γ₀(5)`, Sturm bound `B = ⌊12·6/12⌋ = 6`).
* **Book p. 53 (level 7)**:
  - `LN_p053_mod_Q1`:
    `Q(q)³ f₁⁴ f₇⁴ = (f₁⁸ + 245 q f₁⁴ f₇⁴ + 2401 q² f₇⁸)³ (f₁⁸ + 13 q f₁⁴ f₇⁴ + 49 q² f₇⁸)`
    (weight 12 on `Γ₀(7)`, Sturm bound `B = ⌊12·8/12⌋ = 8`).
  - `LN_p053_mod_Q7`:
    `Q(q⁷)³ f₁⁴ f₇⁴ = (f₁⁸ + 5 q f₁⁴ f₇⁴ + q² f₇⁸)³ (f₁⁸ + 13 q f₁⁴ f₇⁴ + 49 q² f₇⁸)`
    (weight 12 on `Γ₀(7)`, Sturm bound `B = ⌊12·8/12⌋ = 8`).
* **Book p. 54 (level 3 / level 6)**:
  - `LN_p054_mod_lvl3`:
    `(f₁¹² + 27 q f₃¹²) (ψ(q) ψ(q³))³ = (f₁ f₃)³ (ψ(q)⁴ + 3 q ψ(q³)⁴)³`
    (squared form of weight 6 on `Γ₀(6)`, Sturm bound `B = ⌊6·12/12⌋ = 6`, followed by
    integral-domain square-root cancellation in `ℤ⟦X⟧`).
-/

@[expose] public section

open Complex Finset Function ModularForm PowerSeries UpperHalfPlane
open LostNotebook
open LostNotebook.Core.ModularSturm
open scoped CongruenceSubgroup

namespace LostNotebook.Wave3.SturmModular

/-! ### Section 1: Fast Computable Truncated Integer Power Series & Cleared Sturm Engine -/

section TruncEngine

/-- Truncated integer power series represented as a coefficient list `[c₀, c₁, ..., c_B]`. -/
abbrev ZTrunc := List ℤ

/-- Read coefficient `i` of a `ZTrunc`, defaulting to `0` past the end. -/
def ztCoeff (p : ZTrunc) (i : ℕ) : ℤ := p.getD i 0

/-- Agreement of a formal power series `f : ℤ⟦X⟧` with a `ZTrunc` through degree `B`. -/
def MatchesUpTo (B : ℕ) (f : ℤ⟦X⟧) (p : ZTrunc) : Prop :=
  ∀ i ≤ B, f.coeff i = ztCoeff p i

/-- Construct a `ZTrunc` of length `B + 1` from a coefficient function. -/
def ztOfFn (B : ℕ) (f : ℕ → ℤ) : ZTrunc := List.ofFn fun i : Fin (B + 1) ↦ f i.1

lemma ztCoeff_ztOfFn (B : ℕ) (f : ℕ → ℤ) {i : ℕ} (hi : i ≤ B) :
    ztCoeff (ztOfFn B f) i = f i := by
  unfold ztCoeff ztOfFn
  have hlt : i < (List.ofFn fun j : Fin (B + 1) ↦ f j.1).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn]

def ztConst (B : ℕ) (c : ℤ) : ZTrunc := ztOfFn B fun i ↦ if i = 0 then c else 0
def ztAdd (B : ℕ) (p q : ZTrunc) : ZTrunc := ztOfFn B fun i ↦ ztCoeff p i + ztCoeff q i
def ztSub (B : ℕ) (p q : ZTrunc) : ZTrunc := ztOfFn B fun i ↦ ztCoeff p i - ztCoeff q i
def ztSmul (B : ℕ) (c : ℤ) (p : ZTrunc) : ZTrunc := ztOfFn B fun i ↦ c * ztCoeff p i
def ztShift (B k : ℕ) (p : ZTrunc) : ZTrunc :=
  ztOfFn B fun i ↦ if k ≤ i then ztCoeff p (i - k) else 0
def ztExpand (B k : ℕ) (p : ZTrunc) : ZTrunc :=
  ztOfFn B fun i ↦ if k ∣ i then ztCoeff p (i / k) else 0

/-- Convolution product up to degree `B`. -/
def ztMul (B : ℕ) (p q : ZTrunc) : ZTrunc :=
  ztOfFn B fun n ↦ (List.range (n + 1)).foldl (fun acc j ↦ acc + ztCoeff p j * ztCoeff q (n - j)) 0

/-- Power `p ^ e` up to degree `B`. -/
def ztPow (B : ℕ) (p : ZTrunc) : ℕ → ZTrunc
  | 0 => ztConst B 1
  | e + 1 => ztMul B (ztPow B p e) p

/-- Multiply `p` by `(1 - X^m)` up to degree `B`. -/
def ztMulOneSubPow (B m : ℕ) (p : ZTrunc) : ZTrunc :=
  ztOfFn B fun i ↦ ztCoeff p i - if m ≤ i then ztCoeff p (i - m) else 0

/-- Truncated `eulerProd ℤ` up to degree `B` via the partial product `(X; X)_{B+1}`. -/
def ztEulerProd (B : ℕ) : ZTrunc :=
  (List.range (B + 1)).foldl (fun acc n ↦ ztMulOneSubPow B (n + 1) acc) (ztConst B 1)

/-- Truncated `eulerProdPow ℤ k` up to degree `B` via `expand`. -/
def ztEulerProdPow (B k : ℕ) : ZTrunc :=
  if k = 0 then ztConst B 1 else ztExpand B k (ztEulerProd (B / k))

/-- Computable divisor power sum `σ_k(n)`. -/
def ztDivSum (k n : ℕ) : ℕ :=
  ((List.range n).filter (fun d ↦ (d + 1) ∣ n)).foldl (fun acc d ↦ acc + (d + 1) ^ k) 0

/-- Truncated `eisensteinQ ℤ` up to degree `B`. -/
def ztEisensteinQ (B : ℕ) : ZTrunc :=
  ztOfFn B fun n ↦ if n = 0 then 1 else 240 * (ztDivSum 3 n : ℤ)

/-- Truncated `eisensteinR ℤ` up to degree `B`. -/
def ztEisensteinR (B : ℕ) : ZTrunc :=
  ztOfFn B fun n ↦ if n = 0 then 1 else -504 * (ztDivSum 5 n : ℤ)

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (g : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x ↦ acc + g x) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl, ih, add_assoc]

private lemma foldl_nat_add_eq_sum {α : Type*} (l : List α) (g : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x ↦ acc + g x) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl, ih, add_assoc]

lemma matchesUpTo_const {B : ℕ} (c : ℤ) : MatchesUpTo B (PowerSeries.C c) (ztConst B c) := by
  intro i hi; rw [ztConst, ztCoeff_ztOfFn B _ hi, PowerSeries.coeff_C]

lemma matchesUpTo_add {B : ℕ} {f g : ℤ⟦X⟧} {p q : ZTrunc}
    (hf : MatchesUpTo B f p) (hg : MatchesUpTo B g q) :
    MatchesUpTo B (f + g) (ztAdd B p q) := by
  intro i hi; rw [map_add, hf i hi, hg i hi, ztAdd, ztCoeff_ztOfFn B _ hi]

lemma matchesUpTo_sub {B : ℕ} {f g : ℤ⟦X⟧} {p q : ZTrunc}
    (hf : MatchesUpTo B f p) (hg : MatchesUpTo B g q) :
    MatchesUpTo B (f - g) (ztSub B p q) := by
  intro i hi; rw [map_sub, hf i hi, hg i hi, ztSub, ztCoeff_ztOfFn B _ hi]

lemma matchesUpTo_smul {B : ℕ} (c : ℤ) {f : ℤ⟦X⟧} {p : ZTrunc} (hf : MatchesUpTo B f p) :
    MatchesUpTo B (PowerSeries.C c * f) (ztSmul B c p) := by
  intro i hi; rw [PowerSeries.coeff_C_mul, hf i hi, ztSmul, ztCoeff_ztOfFn B _ hi]

private lemma sum_map_range (n : ℕ) (g : ℕ → ℤ) :
    ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

lemma matchesUpTo_X_pow_mul {B k : ℕ} {f : ℤ⟦X⟧} {p : ZTrunc} (hf : MatchesUpTo B f p) :
    MatchesUpTo B (X ^ k * f) (ztShift B k p) := by
  intro i hi; rw [PowerSeries.coeff_X_pow_mul', ztShift, ztCoeff_ztOfFn B _ hi]
  split_ifs with h
  · exact hf (i - k) (by omega)
  · rfl

lemma matchesUpTo_X_mul {B : ℕ} {f : ℤ⟦X⟧} {p : ZTrunc} (hf : MatchesUpTo B f p) :
    MatchesUpTo B (X * f) (ztShift B 1 p) := by
  simpa using matchesUpTo_X_pow_mul (k := 1) hf

lemma matchesUpTo_mul {B : ℕ} {f g : ℤ⟦X⟧} {p q : ZTrunc}
    (hf : MatchesUpTo B f p) (hg : MatchesUpTo B g q) :
    MatchesUpTo B (f * g) (ztMul B p q) := by
  intro n hn
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f.coeff i * g.coeff j),
    ztMul, ztCoeff_ztOfFn B _ hn, foldl_add_eq_sum, zero_add]
  rw [sum_map_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [hf j (by omega), hg (n - j) (by omega)]

lemma matchesUpTo_pow {B : ℕ} {f : ℤ⟦X⟧} {p : ZTrunc} (hf : MatchesUpTo B f p) (e : ℕ) :
    MatchesUpTo B (f ^ e) (ztPow B p e) := by
  induction e with
  | zero => simpa [ztPow] using matchesUpTo_const (B := B) 1
  | succ e ih => rw [pow_succ, ztPow]; exact matchesUpTo_mul ih hf

lemma matchesUpTo_ofNat_mul {B : ℕ} (c : ℕ) [c.AtLeastTwo] {f : ℤ⟦X⟧} {p : ZTrunc}
    (hf : MatchesUpTo B f p) :
    MatchesUpTo B (OfNat.ofNat c * f) (ztSmul B (OfNat.ofNat c) p) := by
  rw [← map_ofNat (PowerSeries.C : ℤ →+* ℤ⟦X⟧) c]
  exact matchesUpTo_smul (OfNat.ofNat c) hf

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

lemma matchesUpTo_expand {B k : ℕ} (hk : k ≠ 0) {f : ℤ⟦X⟧} {p : ZTrunc}
    (hf : MatchesUpTo (B / k) f p) :
    MatchesUpTo B (f.expand k hk) (ztExpand B k p) := by
  intro i hi
  rw [ztExpand, ztCoeff_ztOfFn B _ hi]
  split_ifs with hdiv
  · obtain ⟨m, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]
    refine hf m ?_
    exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).mpr (by rw [mul_comm]; exact hi)
  · exact PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv

lemma matchesUpTo_mul_one_sub_pow {B m : ℕ} {f : ℤ⟦X⟧} {p : ZTrunc} (hf : MatchesUpTo B f p) :
    MatchesUpTo B (f * (1 - X ^ m)) (ztMulOneSubPow B m p) := by
  intro i hi
  rw [mul_sub, mul_one, map_sub, mul_comm f (X ^ m), PowerSeries.coeff_X_pow_mul',
    ztMulOneSubPow, ztCoeff_ztOfFn B _ hi, hf i hi]
  split_ifs with h
  · rw [hf (i - m) (by omega)]
  · rfl

lemma matchesUpTo_eulerProd (B : ℕ) : MatchesUpTo B (eulerProd ℤ) (ztEulerProd B) := by
  have hpart : ∀ N : ℕ, MatchesUpTo B (qPochhammer (X : ℤ⟦X⟧) X N)
      ((List.range N).foldl (fun acc n ↦ ztMulOneSubPow B (n + 1) acc) (ztConst B 1)) := by
    intro N; induction N with
    | zero => simpa using matchesUpTo_const (B := B) 1
    | succ N ih =>
      rw [qPochhammer_succ, show (X : ℤ⟦X⟧) * X ^ N = X ^ (N + 1) by rw [pow_succ'],
        List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact matchesUpTo_mul_one_sub_pow ih
  intro i hi
  rw [eulerProd, ← coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X
    (N := B + 1) (by omega)]
  exact hpart (B + 1) i hi

lemma matchesUpTo_eulerProdPow (B : ℕ) {k : ℕ} (hk : k ≠ 0) :
    MatchesUpTo B (eulerProdPow ℤ k) (ztEulerProdPow B k) := by
  rw [eulerProdPow_eq_expand ℤ hk, ztEulerProdPow, ite_eq_right hk]
  exact matchesUpTo_expand hk (matchesUpTo_eulerProd (B / k))

lemma ztDivSum_eq_sigma (k n : ℕ) : ztDivSum k n = ArithmeticFunction.sigma k n := by
  rw [ztDivSum, foldl_nat_add_eq_sum, zero_add, ArithmeticFunction.sigma_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnodup : ((List.range n).filter (fun d ↦ (d + 1) ∣ n)).Nodup :=
      (List.nodup_range).filter _
    have hmap_nodup : (((List.range n).filter (fun d ↦ (d + 1) ∣ n)).map (· + 1)).Nodup :=
      hnodup.map (fun _ _ h ↦ Nat.succ.inj h)
    have htoFinset : (((List.range n).filter (fun d ↦ (d + 1) ∣ n)).map (· + 1)).toFinset =
        n.divisors := by
      ext m
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq, Nat.mem_divisors]
      constructor
      · rintro ⟨d, ⟨_, hd⟩, rfl⟩
        exact ⟨hd, hn⟩
      · rintro ⟨hm, _⟩
        have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero hn)
        have hmle : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm
        refine ⟨m - 1, ⟨by omega, ?_⟩, by omega⟩
        rwa [Nat.sub_add_cancel hmpos]
    rw [← htoFinset, List.sum_toFinset _ hmap_nodup, List.map_map]
    rfl

lemma matchesUpTo_eisensteinQ (B : ℕ) : MatchesUpTo B (eisensteinQ ℤ) (ztEisensteinQ B) := by
  intro i hi
  rw [ztEisensteinQ, ztCoeff_ztOfFn B _ hi, eisensteinQ, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_smul, coeff_sigmaGen, ztDivSum_eq_sigma]
  split_ifs <;> simp

lemma matchesUpTo_eisensteinR (B : ℕ) : MatchesUpTo B (eisensteinR ℤ) (ztEisensteinR B) := by
  intro i hi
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
  rw [dite_eq_right hδne]
  have hnat : r δ + (a δ : ℤ) = ((r δ + (a δ : ℤ)).toNat : ℤ) := by have := ha δ hδ; omega
  calc ((eulerProdUnit R hδne ^ r δ : (R⟦X⟧)ˣ) : R⟦X⟧) * eulerProdPow R δ ^ a δ
      = ((eulerProdUnit R hδne ^ r δ * eulerProdUnit R hδne ^ (a δ : ℤ) : (R⟦X⟧)ˣ) : R⟦X⟧) := by
        rw [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]
    _ = ((eulerProdUnit R hδne ^ ((r δ + (a δ : ℤ)).toNat : ℤ) : (R⟦X⟧)ˣ) : R⟦X⟧) := by
        conv_lhs => rw [← _root_.zpow_add, hnat]
    _ = eulerProdPow R δ ^ (r δ + (a δ : ℤ)).toNat := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]

/-- Unit-factor cancellation up to degree `B`: if `u(0) = 1` and `(u * g).coeff i = 0` for all
`i ≤ B`, then `g.coeff i = 0` for all `i ≤ B`. -/
lemma coeff_eq_zero_of_unit_mul_coeff_eq_zero {R : Type*} [CommRing R] {u g : R⟦X⟧}
    (hu : u.constantCoeff = 1) {B : ℕ} (h : ∀ i ≤ B, (u * g).coeff i = 0) :
    ∀ i ≤ B, g.coeff i = 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    have h0 := h n hn
    rw [mul_comm, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ g.coeff a * u.coeff b),
      Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hu, mul_one] at h0
    have hrest : ∑ x ∈ Finset.range n, g.coeff x * u.coeff (n - x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [ih x hx (by omega), zero_mul]
    rw [hrest, zero_add] at h0
    exact h0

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
  have hf_zero_le : ∀ i ≤ B, (qExpansion 1 f).coeff i = 0 := by
    refine coeff_eq_zero_of_unit_mul_coeff_eq_zero (u := PowerSeries.map (Int.castRingHom ℂ) U)
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, hU0, map_one]) ?_
    intro i hi
    rw [hq, PowerSeries.coeff_map, hp i hi, hzero ⟨i, by omega⟩, map_zero]
  have hf0 : f = 0 := eq_zero_of_gamma0_sturm fun i hi ↦ hf_zero_le i (hi.trans hB)
  have hq0 : qExpansion 1 (f : ℍ → ℂ) = 0 := by
    rw [hf0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
  rw [hq0, mul_zero] at hq
  exact sub_eq_zero.mp (powerSeries_eq_of_map_intCast_complex (by simpa using hq.symm))

/-- Square-root cancellation in `ℤ⟦X⟧` when both constant terms equal `1`. -/
lemma eq_of_sq_eq_of_constantCoeff_eq_one {A B : ℤ⟦X⟧}
    (hA : A.constantCoeff = 1) (hB : B.constantCoeff = 1) (hsq : A ^ 2 = B ^ 2) :
    A = B := by
  have hprod : (A - B) * (A + B) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hprod with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hc := congrArg PowerSeries.constantCoeff hadd
    rw [map_add, hA, hB, map_zero] at hc
    omega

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

end TruncEngine

/-! ### Section 2: Book p. 51 Level-5 Eisenstein Identities (`Qcomb`, `R1`, `R5`) -/

section Level5Eisenstein

private lemma divisors_five : (5 : ℕ).divisors = {1, 5} := by decide

private def qcombM (j δ : ℕ) : ℤ :=
  if δ = 1 then 10 - 3 * (j : ℤ) else if δ = 5 then 3 * (j : ℤ) - 2 else 0

private noncomputable def qcombMF (j : Fin 5) :
    ModularForm (CongruenceSubgroup.Gamma0 5) 8 :=
  etaQuotientMF (N := 5) (qcombM j.1)
    (by fin_cases j <;> decide)
    ⟨4, rfl⟩
    (by fin_cases j <;> decide)
    (by fin_cases j <;> decide)
    (by fin_cases j <;> decide)

private lemma qExpansion_qcombMF_cleared (j : Fin 5) :
    (eulerProd ℂ ^ 4 * eulerProdPow ℂ 5 ^ 4) * qExpansion 1 (qcombMF j : ℍ → ℂ) =
      X ^ j.1 * eulerProd ℂ ^ (24 - 6 * j.1) * eulerProdPow ℂ 5 ^ (6 * j.1) := by
  have hq : qExpansion 1 (qcombMF j : ℍ → ℂ) =
      (X : ℂ⟦X⟧) ^ j.1 * etaFormalProd ℂ 5 (fun δ ↦ 2 * qcombM j.1 δ) := by
    rw [show (qcombMF j : ℍ → ℂ) = etaQuotient 5 (fun δ ↦ 2 * qcombM j.1 δ) from rfl]
    exact qExpansion_etaQuotient_eq_eulerProd (N := 5)
      (r := fun δ ↦ 2 * qcombM j.1 δ) (v := j.1) (by fin_cases j <;> decide)
  rw [hq]
  have hclear := etaFormalProd_mul_clearing ℂ 5 (fun δ ↦ 2 * qcombM j.1 δ) (fun _ ↦ 4)
    (by fin_cases j <;> decide)
  simp only [divisors_five, Finset.prod_pair (by decide : (1 : ℕ) ≠ 5), eulerProdPow_one] at hclear
  have he1 : (2 * qcombM j.1 1 + ((4 : ℕ) : ℤ)).toNat = 24 - 6 * j.1 := by fin_cases j <;> decide
  have he5 : (2 * qcombM j.1 5 + ((4 : ℕ) : ℤ)).toNat = 6 * j.1 := by fin_cases j <;> decide
  rw [he1, he5] at hclear
  calc (eulerProd ℂ ^ 4 * eulerProdPow ℂ 5 ^ 4) *
          ((X : ℂ⟦X⟧) ^ j.1 * etaFormalProd ℂ 5 (fun δ ↦ 2 * qcombM j.1 δ))
      = (X : ℂ⟦X⟧) ^ j.1 *
          (etaFormalProd ℂ 5 (fun δ ↦ 2 * qcombM j.1 δ) *
            (eulerProd ℂ ^ 4 * eulerProdPow ℂ 5 ^ 4)) := by ring
    _ = X ^ j.1 * eulerProd ℂ ^ (24 - 6 * j.1) * eulerProdPow ℂ 5 ^ (6 * j.1) := by
          rw [hclear]; ring

private def ztQcombDiff : ZTrunc :=
  let B := 4
  let Q1 := ztEisensteinQ B
  let Q5 := ztExpand B 5 (ztEisensteinQ (B / 5))
  let f1 := ztEulerProd B
  let f5 := ztEulerProdPow B 5
  let lhs := ztMul B
    (ztAdd B (ztAdd B (ztPow B Q1 2) (ztSmul B 94 (ztMul B Q1 Q5))) (ztSmul B 625 (ztPow B Q5 2)))
    (ztMul B (ztPow B f1 4) (ztPow B f5 4))
  let inner := ztAdd B
    (ztAdd B (ztPow B f1 12) (ztSmul B 26 (ztShift B 1 (ztMul B (ztPow B f1 6) (ztPow B f5 6)))))
    (ztSmul B 125 (ztShift B 2 (ztPow B f5 12)))
  let rhs := ztSmul B 720 (ztPow B inner 2)
  ztSub B lhs rhs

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
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, PowerSeries.map_expand,
      map_eisensteinQ, map_eulerProd, map_eulerProdPow] using h
  let E4_1 : ModularForm (CongruenceSubgroup.Gamma0 5) 4 := eisenstein4Level 5 1 (by decide)
  let E4_5 : ModularForm (CongruenceSubgroup.Gamma0 5) 4 := eisenstein4Level 5 5 (by decide)
  let F : ModularForm (CongruenceSubgroup.Gamma0 5) 8 :=
    ModularForm.mcast (by decide)
        (E4_1.mul E4_1 + (94 : ℂ) • (E4_1.mul E4_5) + (625 : ℂ) • (E4_5.mul E4_5)) -
      (720 : ℂ) • (qcombMF 0 + (52 : ℂ) • qcombMF 1 + (926 : ℂ) • qcombMF 2 +
        (6500 : ℂ) • qcombMF 3 + (15625 : ℂ) • qcombMF 4)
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
    have hq_exp : qExpansion 1 (F : ℍ → ℂ) =
        (eisensteinQ ℂ * eisensteinQ ℂ +
            (94 : ℂ) • (eisensteinQ ℂ * (eisensteinQ ℂ).expand 5 (by decide)) +
            (625 : ℂ) • ((eisensteinQ ℂ).expand 5 (by decide) * (eisensteinQ ℂ).expand 5 (by decide))) -
          (720 : ℂ) • (qExpansion 1 (qcombMF 0 : ℍ → ℂ) +
            (52 : ℂ) • qExpansion 1 (qcombMF 1 : ℍ → ℂ) +
            (926 : ℂ) • qExpansion 1 (qcombMF 2 : ℍ → ℂ) +
            (6500 : ℂ) • qExpansion 1 (qcombMF 3 : ℍ → ℂ) +
            (15625 : ℂ) • qExpansion 1 (qcombMF 4 : ℍ → ℂ)) := by
      dsimp only [F]
      simp only [qExp_sub, qExp_add, qExp_smul, qExp_mul, ModularForm.qExpansion_mcast, hqE1, hqE5]
    rw [hq_exp]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      PowerSeries.map_expand, map_eisensteinQ, map_eulerProd, map_eulerProdPow,
      Algebra.smul_def]
    have hc0 := qExpansion_qcombMF_cleared 0
    have hc1 := qExpansion_qcombMF_cleared 1
    have hc2 := qExpansion_qcombMF_cleared 2
    have hc3 := qExpansion_qcombMF_cleared 3
    have hc4 := qExpansion_qcombMF_cleared 4
    norm_num at hc0 hc1 hc2 hc3 hc4
    linear_combination -720 * hc0 - 720 * 52 * hc1 - 720 * 926 * hc2 -
      720 * 6500 * hc3 - 720 * 15625 * hc4
  have hmatch : MatchesUpTo 4
      (((eisensteinQ ℤ ^ 2 + 94 * eisensteinQ ℤ * (eisensteinQ ℤ).expand 5 (by decide) +
          625 * ((eisensteinQ ℤ).expand 5 (by decide)) ^ 2) *
          (eulerProd ℤ ^ 4 * eulerProdPow ℤ 5 ^ 4)) -
        720 * (eulerProd ℤ ^ 12 + 26 * X * eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6 +
          125 * X ^ 2 * eulerProdPow ℤ 5 ^ 12) ^ 2) ztQcombDiff := by
    unfold ztQcombDiff
    have hQ1 := matchesUpTo_eisensteinQ 4
    have hQ5 := matchesUpTo_expand (B := 4) (k := 5) (by decide) (matchesUpTo_eisensteinQ (4 / 5))
    have hf1 := matchesUpTo_eulerProd 4
    have hf5 := matchesUpTo_eulerProdPow 4 (k := 5) (by decide)
    have h1 := matchesUpTo_mul
      (matchesUpTo_add
        (matchesUpTo_add (matchesUpTo_pow hQ1 2) (matchesUpTo_ofNat_mul_mul 94 hQ1 hQ5))
        (matchesUpTo_ofNat_mul 625 (matchesUpTo_pow hQ5 2)))
      (matchesUpTo_mul (matchesUpTo_pow hf1 4) (matchesUpTo_pow hf5 4))
    have h2 := matchesUpTo_ofNat_mul 720
      (matchesUpTo_pow (matchesUpTo_add
        (matchesUpTo_add (matchesUpTo_pow hf1 12)
          (matchesUpTo_ofNat_X_mul_mul 26 (matchesUpTo_pow hf1 6) (matchesUpTo_pow hf5 6)))
        (matchesUpTo_ofNat_X_pow_mul (m := 2) 125 (matchesUpTo_pow hf5 12))) 2)
    exact matchesUpTo_sub h1 h2
  exact powerSeries_eq_of_gamma0_sturm_cleared (N := 5) (k := 8) (B := 4)
    (by rw [dedekindPsi_five]) (by simp) hqF hmatch ztQcombDiff_zero

/-! #### Book p. 51 Level-5 Eisenstein `R(q)` and `R(q⁵)` -/

private def r5M (j δ : ℕ) : ℤ :=
  if δ = 1 then 15 - 3 * (j : ℤ) else if δ = 5 then 3 * (j : ℤ) - 3 else 0

private noncomputable def r5MF (j : Fin 7) :
    ModularForm (CongruenceSubgroup.Gamma0 5) 12 :=
  etaQuotientMF (N := 5) (r5M j.1)
    (by fin_cases j <;> decide)
    ⟨6, rfl⟩
    (by fin_cases j <;> decide)
    (by fin_cases j <;> decide)
    (by fin_cases j <;> decide)

private lemma qExpansion_r5MF_cleared (j : Fin 7) :
    (eulerProd ℂ ^ 6 * eulerProdPow ℂ 5 ^ 6) * qExpansion 1 (r5MF j : ℍ → ℂ) =
      X ^ j.1 * eulerProd ℂ ^ (36 - 6 * j.1) * eulerProdPow ℂ 5 ^ (6 * j.1) := by
  have hq : qExpansion 1 (r5MF j : ℍ → ℂ) =
      (X : ℂ⟦X⟧) ^ j.1 * etaFormalProd ℂ 5 (fun δ ↦ 2 * r5M j.1 δ) := by
    rw [show (r5MF j : ℍ → ℂ) = etaQuotient 5 (fun δ ↦ 2 * r5M j.1 δ) from rfl]
    exact qExpansion_etaQuotient_eq_eulerProd (N := 5)
      (r := fun δ ↦ 2 * r5M j.1 δ) (v := j.1) (by fin_cases j <;> decide)
  rw [hq]
  have hclear := etaFormalProd_mul_clearing ℂ 5 (fun δ ↦ 2 * r5M j.1 δ) (fun _ ↦ 6)
    (by fin_cases j <;> decide)
  simp only [divisors_five, Finset.prod_pair (by decide : (1 : ℕ) ≠ 5), eulerProdPow_one] at hclear
  have he1 : (2 * r5M j.1 1 + ((6 : ℕ) : ℤ)).toNat = 36 - 6 * j.1 := by fin_cases j <;> decide
  have he5 : (2 * r5M j.1 5 + ((6 : ℕ) : ℤ)).toNat = 6 * j.1 := by fin_cases j <;> decide
  rw [he1, he5] at hclear
  calc (eulerProd ℂ ^ 6 * eulerProdPow ℂ 5 ^ 6) *
          ((X : ℂ⟦X⟧) ^ j.1 * etaFormalProd ℂ 5 (fun δ ↦ 2 * r5M j.1 δ))
      = (X : ℂ⟦X⟧) ^ j.1 *
          (etaFormalProd ℂ 5 (fun δ ↦ 2 * r5M j.1 δ) *
            (eulerProd ℂ ^ 6 * eulerProdPow ℂ 5 ^ 6)) := by ring
    _ = X ^ j.1 * eulerProd ℂ ^ (36 - 6 * j.1) * eulerProdPow ℂ 5 ^ (6 * j.1) := by
          rw [hclear]; ring

private def ztR1Diff : ZTrunc :=
  let B := 6
  let R1 := ztEisensteinR B
  let f1 := ztEulerProd B
  let f5 := ztEulerProdPow B 5
  let f1_6 := ztPow B f1 6
  let f5_6 := ztPow B f5 6
  let f1_12 := ztPow B f1 12
  let f5_12 := ztPow B f5 12
  let f15_6 := ztMul B f1_6 f5_6
  let lhs := ztMul B (ztPow B R1 2) f15_6
  let fac1 := ztSub B (ztSub B f1_12 (ztSmul B 500 (ztShift B 1 f15_6)))
    (ztSmul B 15625 (ztShift B 2 f5_12))
  let fac2 := ztAdd B (ztAdd B f1_12 (ztSmul B 22 (ztShift B 1 f15_6)))
    (ztSmul B 125 (ztShift B 2 f5_12))
  ztSub B lhs (ztMul B (ztPow B fac1 2) fac2)

private lemma ztR1Diff_zero : ∀ i : Fin 7, ztCoeff ztR1Diff i.1 = 0 := by decide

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
  suffices hZ :
      let R1 : ℤ⟦X⟧ := eisensteinR ℤ
      let f1 : ℤ⟦X⟧ := eulerProd ℤ
      let f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5
      R1 ^ 2 * (f1 ^ 6 * f5 ^ 6) =
        (f1 ^ 12 - 500 * X * (f1 ^ 6 * f5 ^ 6) - 15625 * X ^ 2 * f5 ^ 12) ^ 2 *
          (f1 ^ 12 + 22 * X * (f1 ^ 6 * f5 ^ 6) + 125 * X ^ 2 * f5 ^ 12) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eisensteinR, map_eulerProd, map_eulerProdPow] using h
  let E6_1 : ModularForm (CongruenceSubgroup.Gamma0 5) 6 := eisenstein6Level 5 1 (by decide)
  let F : ModularForm (CongruenceSubgroup.Gamma0 5) 12 :=
    ModularForm.mcast (by decide) (E6_1.mul E6_1) -
      (r5MF 0 + (-978 : ℂ) • r5MF 1 + (196875 : ℂ) • r5MF 2 + (20312500 : ℂ) • r5MF 3 +
        (615234375 : ℂ) • r5MF 4 + (7324218750 : ℂ) • r5MF 5 + (30517578125 : ℂ) • r5MF 6)
  have hqE : qExpansion 1 (E6_1 : ℍ → ℂ) = eisensteinR ℂ := by
    simpa [E6_1] using qExpansion_eisenstein6Level 5 1 (by decide)
  have hqF : PowerSeries.map (Int.castRingHom ℂ) (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) *
      qExpansion 1 (F : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        (eisensteinR ℤ ^ 2 * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) -
          (eulerProd ℤ ^ 12 - 500 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) -
              15625 * X ^ 2 * eulerProdPow ℤ 5 ^ 12) ^ 2 *
            (eulerProd ℤ ^ 12 + 22 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) +
              125 * X ^ 2 * eulerProdPow ℤ 5 ^ 12)) := by
    have hq_exp : qExpansion 1 (F : ℍ → ℂ) =
        eisensteinR ℂ * eisensteinR ℂ -
          (qExpansion 1 (r5MF 0 : ℍ → ℂ) + (-978 : ℂ) • qExpansion 1 (r5MF 1 : ℍ → ℂ) +
            (196875 : ℂ) • qExpansion 1 (r5MF 2 : ℍ → ℂ) +
            (20312500 : ℂ) • qExpansion 1 (r5MF 3 : ℍ → ℂ) +
            (615234375 : ℂ) • qExpansion 1 (r5MF 4 : ℍ → ℂ) +
            (7324218750 : ℂ) • qExpansion 1 (r5MF 5 : ℍ → ℂ) +
            (30517578125 : ℂ) • qExpansion 1 (r5MF 6 : ℍ → ℂ)) := by
      dsimp only [F]
      simp only [qExp_sub, qExp_add, qExp_smul, qExp_mul, ModularForm.qExpansion_mcast, hqE]
    rw [hq_exp]
    simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eisensteinR, map_eulerProd, map_eulerProdPow, Algebra.smul_def]
    have hc0 := qExpansion_r5MF_cleared 0
    have hc1 := qExpansion_r5MF_cleared 1
    have hc2 := qExpansion_r5MF_cleared 2
    have hc3 := qExpansion_r5MF_cleared 3
    have hc4 := qExpansion_r5MF_cleared 4
    have hc5 := qExpansion_r5MF_cleared 5
    have hc6 := qExpansion_r5MF_cleared 6
    norm_num at hc0 hc1 hc2 hc3 hc4 hc5 hc6
    linear_combination -hc0 + 978 * hc1 - 196875 * hc2 - 20312500 * hc3 -
      615234375 * hc4 - 7324218750 * hc5 - 30517578125 * hc6
  have hmatch : MatchesUpTo 6
      (eisensteinR ℤ ^ 2 * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) -
        (eulerProd ℤ ^ 12 - 500 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) -
            15625 * X ^ 2 * eulerProdPow ℤ 5 ^ 12) ^ 2 *
          (eulerProd ℤ ^ 12 + 22 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) +
            125 * X ^ 2 * eulerProdPow ℤ 5 ^ 12)) ztR1Diff := by
    unfold ztR1Diff
    have hR1 := matchesUpTo_eisensteinR 6
    have hf1 := matchesUpTo_eulerProd 6
    have hf5 := matchesUpTo_eulerProdPow 6 (k := 5) (by decide)
    have hf15 := matchesUpTo_mul (matchesUpTo_pow hf1 6) (matchesUpTo_pow hf5 6)
    have hf1_12 := matchesUpTo_pow hf1 12
    have hf5_12 := matchesUpTo_pow hf5 12
    have hfac1 := matchesUpTo_sub
      (matchesUpTo_sub hf1_12 (matchesUpTo_ofNat_X_mul 500 hf15))
      (matchesUpTo_ofNat_X_pow_mul (m := 2) 15625 hf5_12)
    have hfac2 := matchesUpTo_add
      (matchesUpTo_add hf1_12 (matchesUpTo_ofNat_X_mul 22 hf15))
      (matchesUpTo_ofNat_X_pow_mul (m := 2) 125 hf5_12)
    exact matchesUpTo_sub (matchesUpTo_mul (matchesUpTo_pow hR1 2) hf15)
      (matchesUpTo_mul (matchesUpTo_pow hfac1 2) hfac2)
  exact powerSeries_eq_of_gamma0_sturm_cleared (N := 5) (k := 12) (B := 6)
    (by rw [dedekindPsi_five]) (by simp) hqF hmatch ztR1Diff_zero

private def ztR5Diff : ZTrunc :=
  let B := 6
  let R5 := ztExpand B 5 (ztEisensteinR (B / 5))
  let f1 := ztEulerProd B
  let f5 := ztEulerProdPow B 5
  let f1_6 := ztPow B f1 6
  let f5_6 := ztPow B f5 6
  let f1_12 := ztPow B f1 12
  let f5_12 := ztPow B f5 12
  let f15_6 := ztMul B f1_6 f5_6
  let lhs := ztMul B (ztPow B R5 2) f15_6
  let fac1 := ztSub B (ztAdd B f1_12 (ztSmul B 4 (ztShift B 1 f15_6)))
    (ztShift B 2 f5_12)
  let fac2 := ztAdd B (ztAdd B f1_12 (ztSmul B 22 (ztShift B 1 f15_6)))
    (ztSmul B 125 (ztShift B 2 f5_12))
  ztSub B lhs (ztMul B (ztPow B fac1 2) fac2)

private lemma ztR5Diff_zero : ∀ i : Fin 7, ztCoeff ztR5Diff i.1 = 0 := by decide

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
  suffices hZ :
      let R5 : ℤ⟦X⟧ := (eisensteinR ℤ).expand 5 (by decide)
      let f1 : ℤ⟦X⟧ := eulerProd ℤ
      let f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5
      R5 ^ 2 * (f1 ^ 6 * f5 ^ 6) =
        (f1 ^ 12 + 4 * X * (f1 ^ 6 * f5 ^ 6) - X ^ 2 * f5 ^ 12) ^ 2 *
          (f1 ^ 12 + 22 * X * (f1 ^ 6 * f5 ^ 6) + 125 * X ^ 2 * f5 ^ 12) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      PowerSeries.map_expand, map_eisensteinR, map_eulerProd, map_eulerProdPow] using h
  let E6_5 : ModularForm (CongruenceSubgroup.Gamma0 5) 6 := eisenstein6Level 5 5 (by decide)
  let F : ModularForm (CongruenceSubgroup.Gamma0 5) 12 :=
    ModularForm.mcast (by decide) (E6_5.mul E6_5) -
      (r5MF 0 + (30 : ℂ) • r5MF 1 + (315 : ℂ) • r5MF 2 + (1300 : ℂ) • r5MF 3 +
        (1575 : ℂ) • r5MF 4 + (-978 : ℂ) • r5MF 5 + (125 : ℂ) • r5MF 6)
  have hqE : qExpansion 1 (E6_5 : ℍ → ℂ) = (eisensteinR ℂ).expand 5 (by decide) :=
    qExpansion_eisenstein6Level 5 5 (by decide)
  have hqF : PowerSeries.map (Int.castRingHom ℂ) (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) *
      qExpansion 1 (F : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        (((eisensteinR ℤ).expand 5 (by decide)) ^ 2 * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) -
          (eulerProd ℤ ^ 12 + 4 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) -
              X ^ 2 * eulerProdPow ℤ 5 ^ 12) ^ 2 *
            (eulerProd ℤ ^ 12 + 22 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) +
              125 * X ^ 2 * eulerProdPow ℤ 5 ^ 12)) := by
    have hq_exp : qExpansion 1 (F : ℍ → ℂ) =
        (eisensteinR ℂ).expand 5 (by decide) * (eisensteinR ℂ).expand 5 (by decide) -
          (qExpansion 1 (r5MF 0 : ℍ → ℂ) + (30 : ℂ) • qExpansion 1 (r5MF 1 : ℍ → ℂ) +
            (315 : ℂ) • qExpansion 1 (r5MF 2 : ℍ → ℂ) +
            (1300 : ℂ) • qExpansion 1 (r5MF 3 : ℍ → ℂ) +
            (1575 : ℂ) • qExpansion 1 (r5MF 4 : ℍ → ℂ) +
            (-978 : ℂ) • qExpansion 1 (r5MF 5 : ℍ → ℂ) +
            (125 : ℂ) • qExpansion 1 (r5MF 6 : ℍ → ℂ)) := by
      dsimp only [F]
      simp only [qExp_sub, qExp_add, qExp_smul, qExp_mul, ModularForm.qExpansion_mcast, hqE]
    rw [hq_exp]
    simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      PowerSeries.map_expand, map_eisensteinR, map_eulerProd, map_eulerProdPow, Algebra.smul_def]
    have hc0 := qExpansion_r5MF_cleared 0
    have hc1 := qExpansion_r5MF_cleared 1
    have hc2 := qExpansion_r5MF_cleared 2
    have hc3 := qExpansion_r5MF_cleared 3
    have hc4 := qExpansion_r5MF_cleared 4
    have hc5 := qExpansion_r5MF_cleared 5
    have hc6 := qExpansion_r5MF_cleared 6
    norm_num at hc0 hc1 hc2 hc3 hc4 hc5 hc6
    linear_combination -hc0 - 30 * hc1 - 315 * hc2 - 1300 * hc3 - 1575 * hc4 + 978 * hc5 - 125 * hc6
  have hmatch : MatchesUpTo 6
      (((eisensteinR ℤ).expand 5 (by decide)) ^ 2 * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) -
        (eulerProd ℤ ^ 12 + 4 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) -
            X ^ 2 * eulerProdPow ℤ 5 ^ 12) ^ 2 *
          (eulerProd ℤ ^ 12 + 22 * X * (eulerProd ℤ ^ 6 * eulerProdPow ℤ 5 ^ 6) +
            125 * X ^ 2 * eulerProdPow ℤ 5 ^ 12)) ztR5Diff := by
    unfold ztR5Diff
    have hR5 := matchesUpTo_expand (B := 6) (k := 5) (by decide) (matchesUpTo_eisensteinR (6 / 5))
    have hf1 := matchesUpTo_eulerProd 6
    have hf5 := matchesUpTo_eulerProdPow 6 (k := 5) (by decide)
    have hf15 := matchesUpTo_mul (matchesUpTo_pow hf1 6) (matchesUpTo_pow hf5 6)
    have hf1_12 := matchesUpTo_pow hf1 12
    have hf5_12 := matchesUpTo_pow hf5 12
    have hfac1 := matchesUpTo_sub
      (matchesUpTo_add hf1_12 (matchesUpTo_ofNat_X_mul 4 hf15))
      (matchesUpTo_X_pow_mul (k := 2) hf5_12)
    have hfac2 := matchesUpTo_add
      (matchesUpTo_add hf1_12 (matchesUpTo_ofNat_X_mul 22 hf15))
      (matchesUpTo_ofNat_X_pow_mul (m := 2) 125 hf5_12)
    exact matchesUpTo_sub (matchesUpTo_mul (matchesUpTo_pow hR5 2) hf15)
      (matchesUpTo_mul (matchesUpTo_pow hfac1 2) hfac2)
  exact powerSeries_eq_of_gamma0_sturm_cleared (N := 5) (k := 12) (B := 6)
    (by rw [dedekindPsi_five]) (by simp) hqF hmatch ztR5Diff_zero

end Level5Eisenstein

/-! ### Section 3: Book p. 53 Level-7 Eisenstein Identities (`Q1`, `Q7`) -/

section Level7Eisenstein

private lemma divisors_seven : (7 : ℕ).divisors = {1, 7} := by decide

private def q7M (j δ : ℕ) : ℤ :=
  if δ = 1 then 14 - 2 * (j : ℤ) else if δ = 7 then 2 * (j : ℤ) - 2 else 0

private noncomputable def q7MF (j : Fin 9) :
    ModularForm (CongruenceSubgroup.Gamma0 7) 12 :=
  etaQuotientMF (N := 7) (q7M j.1)
    (by fin_cases j <;> decide)
    ⟨6, rfl⟩
    (by fin_cases j <;> decide)
    (by fin_cases j <;> decide)
    (by fin_cases j <;> decide)

private lemma qExpansion_q7MF_cleared (j : Fin 9) :
    (eulerProd ℂ ^ 4 * eulerProdPow ℂ 7 ^ 4) * qExpansion 1 (q7MF j : ℍ → ℂ) =
      X ^ j.1 * eulerProd ℂ ^ (32 - 4 * j.1) * eulerProdPow ℂ 7 ^ (4 * j.1) := by
  have hq : qExpansion 1 (q7MF j : ℍ → ℂ) =
      (X : ℂ⟦X⟧) ^ j.1 * etaFormalProd ℂ 7 (fun δ ↦ 2 * q7M j.1 δ) := by
    rw [show (q7MF j : ℍ → ℂ) = etaQuotient 7 (fun δ ↦ 2 * q7M j.1 δ) from rfl]
    exact qExpansion_etaQuotient_eq_eulerProd (N := 7)
      (r := fun δ ↦ 2 * q7M j.1 δ) (v := j.1) (by fin_cases j <;> decide)
  rw [hq]
  have hclear := etaFormalProd_mul_clearing ℂ 7 (fun δ ↦ 2 * q7M j.1 δ) (fun _ ↦ 4)
    (by fin_cases j <;> decide)
  simp only [divisors_seven, Finset.prod_pair (by decide : (1 : ℕ) ≠ 7), eulerProdPow_one] at hclear
  have he1 : (2 * q7M j.1 1 + ((4 : ℕ) : ℤ)).toNat = 32 - 4 * j.1 := by fin_cases j <;> decide
  have he7 : (2 * q7M j.1 7 + ((4 : ℕ) : ℤ)).toNat = 4 * j.1 := by fin_cases j <;> decide
  rw [he1, he7] at hclear
  calc (eulerProd ℂ ^ 4 * eulerProdPow ℂ 7 ^ 4) *
          ((X : ℂ⟦X⟧) ^ j.1 * etaFormalProd ℂ 7 (fun δ ↦ 2 * q7M j.1 δ))
      = (X : ℂ⟦X⟧) ^ j.1 *
          (etaFormalProd ℂ 7 (fun δ ↦ 2 * q7M j.1 δ) *
            (eulerProd ℂ ^ 4 * eulerProdPow ℂ 7 ^ 4)) := by ring
    _ = X ^ j.1 * eulerProd ℂ ^ (32 - 4 * j.1) * eulerProdPow ℂ 7 ^ (4 * j.1) := by
          rw [hclear]; ring

private def ztQ1Diff : ZTrunc :=
  let B := 8
  let Q1 := ztEisensteinQ B
  let f1 := ztEulerProd B
  let f7 := ztEulerProdPow B 7
  let f1_4 := ztPow B f1 4
  let f7_4 := ztPow B f7 4
  let f1_8 := ztPow B f1 8
  let f7_8 := ztPow B f7 8
  let f17_4 := ztMul B f1_4 f7_4
  let lhs := ztMul B (ztPow B Q1 3) f17_4
  let g1 := ztAdd B (ztAdd B f1_8 (ztSmul B 245 (ztShift B 1 f17_4)))
    (ztSmul B 2401 (ztShift B 2 f7_8))
  let g2 := ztAdd B (ztAdd B f1_8 (ztSmul B 13 (ztShift B 1 f17_4)))
    (ztSmul B 49 (ztShift B 2 f7_8))
  ztSub B lhs (ztMul B (ztPow B g1 3) g2)

private lemma ztQ1Diff_zero : ∀ i : Fin 9, ztCoeff ztQ1Diff i.1 = 0 := by decide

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
  suffices hZ :
      let Q1 : ℤ⟦X⟧ := eisensteinQ ℤ
      let f1 : ℤ⟦X⟧ := eulerProd ℤ
      let f7 : ℤ⟦X⟧ := eulerProdPow ℤ 7
      Q1 ^ 3 * (f1 ^ 4 * f7 ^ 4) =
        (f1 ^ 8 + 245 * X * (f1 ^ 4 * f7 ^ 4) + 2401 * X ^ 2 * f7 ^ 8) ^ 3 *
          (f1 ^ 8 + 13 * X * (f1 ^ 4 * f7 ^ 4) + 49 * X ^ 2 * f7 ^ 8) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eisensteinQ, map_eulerProd, map_eulerProdPow] using h
  let E4_1 : ModularForm (CongruenceSubgroup.Gamma0 7) 4 := eisenstein4Level 7 1 (by decide)
  let E4_cube : ModularForm (CongruenceSubgroup.Gamma0 7) 12 :=
    ModularForm.mcast (by decide) (E4_1.mul (E4_1.mul E4_1))
  let F : ModularForm (CongruenceSubgroup.Gamma0 7) 12 :=
    E4_cube -
      (q7MF 0 + (748 : ℂ) • q7MF 1 + (196882 : ℂ) • q7MF 2 + (20706224 : ℂ) • q7MF 3 +
        (695893835 : ℂ) • q7MF 4 + (10976181104 : ℂ) • q7MF 5 + (90957030178 : ℂ) • q7MF 6 +
        (387556041628 : ℂ) • q7MF 7 + (678223072849 : ℂ) • q7MF 8)
  have hqE : qExpansion 1 (E4_1 : ℍ → ℂ) = eisensteinQ ℂ := by
    simpa [E4_1] using qExpansion_eisenstein4Level 7 1 (by decide)
  have hqF : PowerSeries.map (Int.castRingHom ℂ) (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) *
      qExpansion 1 (F : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        (eisensteinQ ℤ ^ 3 * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) -
          (eulerProd ℤ ^ 8 + 245 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
              2401 * X ^ 2 * eulerProdPow ℤ 7 ^ 8) ^ 3 *
            (eulerProd ℤ ^ 8 + 13 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
              49 * X ^ 2 * eulerProdPow ℤ 7 ^ 8)) := by
    have hq_exp : qExpansion 1 (F : ℍ → ℂ) =
        eisensteinQ ℂ * (eisensteinQ ℂ * eisensteinQ ℂ) -
          (qExpansion 1 (q7MF 0 : ℍ → ℂ) + (748 : ℂ) • qExpansion 1 (q7MF 1 : ℍ → ℂ) +
            (196882 : ℂ) • qExpansion 1 (q7MF 2 : ℍ → ℂ) +
            (20706224 : ℂ) • qExpansion 1 (q7MF 3 : ℍ → ℂ) +
            (695893835 : ℂ) • qExpansion 1 (q7MF 4 : ℍ → ℂ) +
            (10976181104 : ℂ) • qExpansion 1 (q7MF 5 : ℍ → ℂ) +
            (90957030178 : ℂ) • qExpansion 1 (q7MF 6 : ℍ → ℂ) +
            (387556041628 : ℂ) • qExpansion 1 (q7MF 7 : ℍ → ℂ) +
            (678223072849 : ℂ) • qExpansion 1 (q7MF 8 : ℍ → ℂ)) := by
      dsimp only [F, E4_cube]
      simp only [qExp_sub, qExp_add, qExp_smul, qExp_mul, ModularForm.qExpansion_mcast, hqE]
    rw [hq_exp]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eisensteinQ, map_eulerProd, map_eulerProdPow, Algebra.smul_def]
    have hc0 := qExpansion_q7MF_cleared 0
    have hc1 := qExpansion_q7MF_cleared 1
    have hc2 := qExpansion_q7MF_cleared 2
    have hc3 := qExpansion_q7MF_cleared 3
    have hc4 := qExpansion_q7MF_cleared 4
    have hc5 := qExpansion_q7MF_cleared 5
    have hc6 := qExpansion_q7MF_cleared 6
    have hc7 := qExpansion_q7MF_cleared 7
    have hc8 := qExpansion_q7MF_cleared 8
    norm_num at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8
    linear_combination -hc0 - 748 * hc1 - 196882 * hc2 - 20706224 * hc3 - 695893835 * hc4 -
      10976181104 * hc5 - 90957030178 * hc6 - 387556041628 * hc7 - 678223072849 * hc8
  have hmatch : MatchesUpTo 8
      (eisensteinQ ℤ ^ 3 * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) -
        (eulerProd ℤ ^ 8 + 245 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
            2401 * X ^ 2 * eulerProdPow ℤ 7 ^ 8) ^ 3 *
          (eulerProd ℤ ^ 8 + 13 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
            49 * X ^ 2 * eulerProdPow ℤ 7 ^ 8)) ztQ1Diff := by
    unfold ztQ1Diff
    have hQ1 := matchesUpTo_eisensteinQ 8
    have hf1 := matchesUpTo_eulerProd 8
    have hf7 := matchesUpTo_eulerProdPow 8 (k := 7) (by decide)
    have hf17 := matchesUpTo_mul (matchesUpTo_pow hf1 4) (matchesUpTo_pow hf7 4)
    have hf1_8 := matchesUpTo_pow hf1 8
    have hf7_8 := matchesUpTo_pow hf7 8
    have hg1 := matchesUpTo_add
      (matchesUpTo_add hf1_8 (matchesUpTo_ofNat_X_mul 245 hf17))
      (matchesUpTo_ofNat_X_pow_mul (m := 2) 2401 hf7_8)
    have hg2 := matchesUpTo_add
      (matchesUpTo_add hf1_8 (matchesUpTo_ofNat_X_mul 13 hf17))
      (matchesUpTo_ofNat_X_pow_mul (m := 2) 49 hf7_8)
    exact matchesUpTo_sub (matchesUpTo_mul (matchesUpTo_pow hQ1 3) hf17)
      (matchesUpTo_mul (matchesUpTo_pow hg1 3) hg2)
  exact powerSeries_eq_of_gamma0_sturm_cleared (N := 7) (k := 12) (B := 8)
    (by rw [dedekindPsi_seven]) (by simp) hqF hmatch ztQ1Diff_zero

private def ztQ7Diff : ZTrunc :=
  let B := 8
  let Q7 := ztExpand B 7 (ztEisensteinQ (B / 7))
  let f1 := ztEulerProd B
  let f7 := ztEulerProdPow B 7
  let f1_4 := ztPow B f1 4
  let f7_4 := ztPow B f7 4
  let f1_8 := ztPow B f1 8
  let f7_8 := ztPow B f7 8
  let f17_4 := ztMul B f1_4 f7_4
  let lhs := ztMul B (ztPow B Q7 3) f17_4
  let g1 := ztAdd B (ztAdd B f1_8 (ztSmul B 5 (ztShift B 1 f17_4)))
    (ztShift B 2 f7_8)
  let g2 := ztAdd B (ztAdd B f1_8 (ztSmul B 13 (ztShift B 1 f17_4)))
    (ztSmul B 49 (ztShift B 2 f7_8))
  ztSub B lhs (ztMul B (ztPow B g1 3) g2)

private lemma ztQ7Diff_zero : ∀ i : Fin 9, ztCoeff ztQ7Diff i.1 = 0 := by decide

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
  suffices hZ :
      let Q7 : ℤ⟦X⟧ := (eisensteinQ ℤ).expand 7 (by decide)
      let f1 : ℤ⟦X⟧ := eulerProd ℤ
      let f7 : ℤ⟦X⟧ := eulerProdPow ℤ 7
      Q7 ^ 3 * (f1 ^ 4 * f7 ^ 4) =
        (f1 ^ 8 + 5 * X * (f1 ^ 4 * f7 ^ 4) + X ^ 2 * f7 ^ 8) ^ 3 *
          (f1 ^ 8 + 13 * X * (f1 ^ 4 * f7 ^ 4) + 49 * X ^ 2 * f7 ^ 8) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, PowerSeries.map_expand,
      map_eisensteinQ, map_eulerProd, map_eulerProdPow] using h
  let E4_7 : ModularForm (CongruenceSubgroup.Gamma0 7) 4 := eisenstein4Level 7 7 (by decide)
  let E4_cube : ModularForm (CongruenceSubgroup.Gamma0 7) 12 :=
    ModularForm.mcast (by decide) (E4_7.mul (E4_7.mul E4_7))
  let F : ModularForm (CongruenceSubgroup.Gamma0 7) 12 :=
    E4_cube -
      (q7MF 0 + (28 : ℂ) • q7MF 1 + (322 : ℂ) • q7MF 2 + (1904 : ℂ) • q7MF 3 +
        (5915 : ℂ) • q7MF 4 + (8624 : ℂ) • q7MF 5 + (4018 : ℂ) • q7MF 6 +
        (748 : ℂ) • q7MF 7 + (49 : ℂ) • q7MF 8)
  have hqE : qExpansion 1 (E4_7 : ℍ → ℂ) = (eisensteinQ ℂ).expand 7 (by decide) :=
    qExpansion_eisenstein4Level 7 7 (by decide)
  have hqF : PowerSeries.map (Int.castRingHom ℂ) (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) *
      qExpansion 1 (F : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        (((eisensteinQ ℤ).expand 7 (by decide)) ^ 3 * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) -
          (eulerProd ℤ ^ 8 + 5 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
              X ^ 2 * eulerProdPow ℤ 7 ^ 8) ^ 3 *
            (eulerProd ℤ ^ 8 + 13 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
              49 * X ^ 2 * eulerProdPow ℤ 7 ^ 8)) := by
    have hq_exp : qExpansion 1 (F : ℍ → ℂ) =
        (eisensteinQ ℂ).expand 7 (by decide) *
            ((eisensteinQ ℂ).expand 7 (by decide) * (eisensteinQ ℂ).expand 7 (by decide)) -
          (qExpansion 1 (q7MF 0 : ℍ → ℂ) + (28 : ℂ) • qExpansion 1 (q7MF 1 : ℍ → ℂ) +
            (322 : ℂ) • qExpansion 1 (q7MF 2 : ℍ → ℂ) +
            (1904 : ℂ) • qExpansion 1 (q7MF 3 : ℍ → ℂ) +
            (5915 : ℂ) • qExpansion 1 (q7MF 4 : ℍ → ℂ) +
            (8624 : ℂ) • qExpansion 1 (q7MF 5 : ℍ → ℂ) +
            (4018 : ℂ) • qExpansion 1 (q7MF 6 : ℍ → ℂ) +
            (748 : ℂ) • qExpansion 1 (q7MF 7 : ℍ → ℂ) +
            (49 : ℂ) • qExpansion 1 (q7MF 8 : ℍ → ℂ)) := by
      dsimp only [F, E4_cube]
      simp only [qExp_sub, qExp_add, qExp_smul, qExp_mul, ModularForm.qExpansion_mcast, hqE]
    rw [hq_exp]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      PowerSeries.map_expand, map_eisensteinQ, map_eulerProd, map_eulerProdPow, Algebra.smul_def]
    have hc0 := qExpansion_q7MF_cleared 0
    have hc1 := qExpansion_q7MF_cleared 1
    have hc2 := qExpansion_q7MF_cleared 2
    have hc3 := qExpansion_q7MF_cleared 3
    have hc4 := qExpansion_q7MF_cleared 4
    have hc5 := qExpansion_q7MF_cleared 5
    have hc6 := qExpansion_q7MF_cleared 6
    have hc7 := qExpansion_q7MF_cleared 7
    have hc8 := qExpansion_q7MF_cleared 8
    norm_num at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8
    linear_combination -hc0 - 28 * hc1 - 322 * hc2 - 1904 * hc3 - 5915 * hc4 -
      8624 * hc5 - 4018 * hc6 - 748 * hc7 - 49 * hc8
  have hmatch : MatchesUpTo 8
      (((eisensteinQ ℤ).expand 7 (by decide)) ^ 3 * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) -
        (eulerProd ℤ ^ 8 + 5 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
            X ^ 2 * eulerProdPow ℤ 7 ^ 8) ^ 3 *
          (eulerProd ℤ ^ 8 + 13 * X * (eulerProd ℤ ^ 4 * eulerProdPow ℤ 7 ^ 4) +
            49 * X ^ 2 * eulerProdPow ℤ 7 ^ 8)) ztQ7Diff := by
    unfold ztQ7Diff
    have hQ7 := matchesUpTo_expand (B := 8) (k := 7) (by decide) (matchesUpTo_eisensteinQ (8 / 7))
    have hf1 := matchesUpTo_eulerProd 8
    have hf7 := matchesUpTo_eulerProdPow 8 (k := 7) (by decide)
    have hf17 := matchesUpTo_mul (matchesUpTo_pow hf1 4) (matchesUpTo_pow hf7 4)
    have hf1_8 := matchesUpTo_pow hf1 8
    have hf7_8 := matchesUpTo_pow hf7 8
    have hg1 := matchesUpTo_add
      (matchesUpTo_add hf1_8 (matchesUpTo_ofNat_X_mul 5 hf17))
      (matchesUpTo_X_pow_mul (k := 2) hf7_8)
    have hg2 := matchesUpTo_add
      (matchesUpTo_add hf1_8 (matchesUpTo_ofNat_X_mul 13 hf17))
      (matchesUpTo_ofNat_X_pow_mul (m := 2) 49 hf7_8)
    exact matchesUpTo_sub (matchesUpTo_mul (matchesUpTo_pow hQ7 3) hf17)
      (matchesUpTo_mul (matchesUpTo_pow hg1 3) hg2)
  exact powerSeries_eq_of_gamma0_sturm_cleared (N := 7) (k := 12) (B := 8)
    (by rw [dedekindPsi_seven]) (by simp) hqF hmatch ztQ7Diff_zero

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
    (etaQuotientMF (N := 3) (lvl3LM j.1)
      (by fin_cases j <;> decide)
      ⟨3, rfl⟩
      (by fin_cases j <;> decide)
      (by fin_cases j <;> decide)
      (by fin_cases j <;> decide))

private def lvl3RM (j δ : ℕ) : ℤ :=
  if δ = 1 then -9 + 2 * (j : ℤ)
  else if δ = 2 then 18 - 4 * (j : ℤ)
  else if δ = 3 then 3 - 2 * (j : ℤ)
  else if δ = 6 then -6 + 4 * (j : ℤ)
  else 0

private noncomputable def lvl3RMF (j : Fin 7) :
    ModularForm (CongruenceSubgroup.Gamma0 6) 6 :=
  etaQuotientMF (N := 6) (lvl3RM j.1)
    (by fin_cases j <;> decide)
    ⟨3, rfl⟩
    (by fin_cases j <;> decide)
    (by fin_cases j <;> decide)
    (by fin_cases j <;> decide)

private lemma qExpansion_lvl3LMF_cleared (j : Fin 3) :
    (eulerProd ℂ ^ 18 * eulerProdPow ℂ 2 ^ 12 * eulerProdPow ℂ 3 ^ 18 * eulerProdPow ℂ 6 ^ 12) *
        qExpansion 1 (lvl3LMF j : ℍ → ℂ) =
      X ^ j.1 * eulerProd ℂ ^ (36 - 12 * j.1) * eulerProdPow ℂ 2 ^ 12 *
        eulerProdPow ℂ 3 ^ (12 + 12 * j.1) * eulerProdPow ℂ 6 ^ 12 := by
  have hq : qExpansion 1 (lvl3LMF j : ℍ → ℂ) =
      (X : ℂ⟦X⟧) ^ j.1 * etaFormalProd ℂ 3 (fun δ ↦ 2 * lvl3LM j.1 δ) := by
    rw [show (lvl3LMF j : ℍ → ℂ) = etaQuotient 3 (fun δ ↦ 2 * lvl3LM j.1 δ) from rfl]
    exact qExpansion_etaQuotient_eq_eulerProd (N := 3)
      (r := fun δ ↦ 2 * lvl3LM j.1 δ) (v := j.1) (by fin_cases j <;> decide)
  rw [hq]
  have hclear := etaFormalProd_mul_clearing ℂ 3 (fun δ ↦ 2 * lvl3LM j.1 δ) (fun _ ↦ 18)
    (by fin_cases j <;> decide)
  simp only [divisors_three, Finset.prod_pair (by decide : (1 : ℕ) ≠ 3), eulerProdPow_one] at hclear
  have he1 : (2 * lvl3LM j.1 1 + ((18 : ℕ) : ℤ)).toNat = 36 - 12 * j.1 := by fin_cases j <;> decide
  have he3 : (2 * lvl3LM j.1 3 + ((18 : ℕ) : ℤ)).toNat = 12 + 12 * j.1 := by fin_cases j <;> decide
  rw [he1, he3] at hclear
  calc (eulerProd ℂ ^ 18 * eulerProdPow ℂ 2 ^ 12 * eulerProdPow ℂ 3 ^ 18 * eulerProdPow ℂ 6 ^ 12) *
          ((X : ℂ⟦X⟧) ^ j.1 * etaFormalProd ℂ 3 (fun δ ↦ 2 * lvl3LM j.1 δ))
      = (X : ℂ⟦X⟧) ^ j.1 * eulerProdPow ℂ 2 ^ 12 * eulerProdPow ℂ 6 ^ 12 *
          (etaFormalProd ℂ 3 (fun δ ↦ 2 * lvl3LM j.1 δ) *
            (eulerProd ℂ ^ 18 * eulerProdPow ℂ 3 ^ 18)) := by ring
    _ = X ^ j.1 * eulerProd ℂ ^ (36 - 12 * j.1) * eulerProdPow ℂ 2 ^ 12 *
          eulerProdPow ℂ 3 ^ (12 + 12 * j.1) * eulerProdPow ℂ 6 ^ 12 := by
          rw [hclear]; ring

private lemma qExpansion_lvl3RMF_cleared (j : Fin 7) :
    (eulerProd ℂ ^ 18 * eulerProdPow ℂ 2 ^ 12 * eulerProdPow ℂ 3 ^ 18 * eulerProdPow ℂ 6 ^ 12) *
        qExpansion 1 (lvl3RMF j : ℍ → ℂ) =
      X ^ j.1 * eulerProd ℂ ^ (4 * j.1) * eulerProdPow ℂ 2 ^ (48 - 8 * j.1) *
        eulerProdPow ℂ 3 ^ (24 - 4 * j.1) * eulerProdPow ℂ 6 ^ (8 * j.1) := by
  have hq : qExpansion 1 (lvl3RMF j : ℍ → ℂ) =
      (X : ℂ⟦X⟧) ^ j.1 * etaFormalProd ℂ 6 (fun δ ↦ 2 * lvl3RM j.1 δ) := by
    rw [show (lvl3RMF j : ℍ → ℂ) = etaQuotient 6 (fun δ ↦ 2 * lvl3RM j.1 δ) from rfl]
    exact qExpansion_etaQuotient_eq_eulerProd (N := 6)
      (r := fun δ ↦ 2 * lvl3RM j.1 δ) (v := j.1) (by fin_cases j <;> decide)
  rw [hq]
  let a : ℕ → ℕ := fun δ ↦ if δ = 1 ∨ δ = 3 then 18 else 12
  have hclear := etaFormalProd_mul_clearing ℂ 6 (fun δ ↦ 2 * lvl3RM j.1 δ) a
    (by fin_cases j <;> decide)
  have hprod_a : (∏ δ ∈ (6 : ℕ).divisors, eulerProdPow ℂ δ ^ a δ) =
      eulerProd ℂ ^ 18 * eulerProdPow ℂ 2 ^ 12 * eulerProdPow ℂ 3 ^ 18 * eulerProdPow ℂ 6 ^ 12 := by
    rw [divisors_six]
    simp [a, eulerProdPow_one, mul_assoc]
  have hprod_res : (∏ δ ∈ (6 : ℕ).divisors, eulerProdPow ℂ δ ^ (2 * lvl3RM j.1 δ + (a δ : ℤ)).toNat) =
      eulerProd ℂ ^ (4 * j.1) * eulerProdPow ℂ 2 ^ (48 - 8 * j.1) *
        eulerProdPow ℂ 3 ^ (24 - 4 * j.1) * eulerProdPow ℂ 6 ^ (8 * j.1) := by
    rw [divisors_six]
    have he1 : (2 * lvl3RM j.1 1 + (a 1 : ℤ)).toNat = 4 * j.1 := by fin_cases j <;> decide
    have he2 : (2 * lvl3RM j.1 2 + (a 2 : ℤ)).toNat = 48 - 8 * j.1 := by fin_cases j <;> decide
    have he3 : (2 * lvl3RM j.1 3 + (a 3 : ℤ)).toNat = 24 - 4 * j.1 := by fin_cases j <;> decide
    have he6 : (2 * lvl3RM j.1 6 + (a 6 : ℤ)).toNat = 8 * j.1 := by fin_cases j <;> decide
    simp [he1, he2, he3, he6, eulerProdPow_one, mul_assoc]
  rw [hprod_a, hprod_res] at hclear
  calc (eulerProd ℂ ^ 18 * eulerProdPow ℂ 2 ^ 12 * eulerProdPow ℂ 3 ^ 18 * eulerProdPow ℂ 6 ^ 12) *
          ((X : ℂ⟦X⟧) ^ j.1 * etaFormalProd ℂ 6 (fun δ ↦ 2 * lvl3RM j.1 δ))
      = (X : ℂ⟦X⟧) ^ j.1 *
          (etaFormalProd ℂ 6 (fun δ ↦ 2 * lvl3RM j.1 δ) *
            (eulerProd ℂ ^ 18 * eulerProdPow ℂ 2 ^ 12 * eulerProdPow ℂ 3 ^ 18 *
              eulerProdPow ℂ 6 ^ 12)) := by ring
    _ = _ := by rw [hclear]; ring

private def ztLvl3SqDiff : ZTrunc :=
  let B := 6
  let f1 := ztEulerProd B
  let f2 := ztEulerProdPow B 2
  let f3 := ztEulerProdPow B 3
  let f6 := ztEulerProdPow B 6
  let A := ztMul B
    (ztAdd B (ztPow B f1 12) (ztSmul B 27 (ztShift B 1 (ztPow B f3 12))))
    (ztPow B (ztMul B (ztMul B (ztMul B f1 f2) f3) f6) 6)
  let Bterm := ztPow B
    (ztAdd B (ztMul B (ztPow B f2 8) (ztPow B f3 4))
      (ztSmul B 3 (ztShift B 1 (ztMul B (ztPow B f1 4) (ztPow B f6 8))))) 3
  ztSub B (ztPow B A 2) (ztPow B Bterm 2)

private lemma ztLvl3SqDiff_zero : ∀ i : Fin 7, ztCoeff ztLvl3SqDiff i.1 = 0 := by decide

private lemma lvl3_eta_identity_int :
    let f1 : ℤ⟦X⟧ := eulerProd ℤ
    let f2 : ℤ⟦X⟧ := eulerProdPow ℤ 2
    let f3 : ℤ⟦X⟧ := eulerProdPow ℤ 3
    let f6 : ℤ⟦X⟧ := eulerProdPow ℤ 6
    (f1 ^ 12 + 27 * X * f3 ^ 12) * (f1 * f2 * f3 * f6) ^ 6 =
      (f2 ^ 8 * f3 ^ 4 + 3 * X * (f1 ^ 4 * f6 ^ 8)) ^ 3 := by
  intro f1 f2 f3 f6
  set A : ℤ⟦X⟧ := (f1 ^ 12 + 27 * X * f3 ^ 12) * (f1 * f2 * f3 * f6) ^ 6
  set Bterm : ℤ⟦X⟧ := (f2 ^ 8 * f3 ^ 4 + 3 * X * (f1 ^ 4 * f6 ^ 8)) ^ 3
  have hsq : A ^ 2 = Bterm ^ 2 := by
    let F : ModularForm (CongruenceSubgroup.Gamma0 6) 6 :=
      (lvl3LMF 0 + (54 : ℂ) • lvl3LMF 1 + (729 : ℂ) • lvl3LMF 2) -
        (lvl3RMF 0 + (18 : ℂ) • lvl3RMF 1 + (135 : ℂ) • lvl3RMF 2 + (540 : ℂ) • lvl3RMF 3 +
          (1215 : ℂ) • lvl3RMF 4 + (1458 : ℂ) • lvl3RMF 5 + (729 : ℂ) • lvl3RMF 6)
    have hqF : PowerSeries.map (Int.castRingHom ℂ)
          (f1 ^ 18 * f2 ^ 12 * f3 ^ 18 * f6 ^ 12) * qExpansion 1 (F : ℍ → ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (A ^ 2 - Bterm ^ 2) := by
      have hq_exp : qExpansion 1 (F : ℍ → ℂ) =
          (qExpansion 1 (lvl3LMF 0 : ℍ → ℂ) + (54 : ℂ) • qExpansion 1 (lvl3LMF 1 : ℍ → ℂ) +
              (729 : ℂ) • qExpansion 1 (lvl3LMF 2 : ℍ → ℂ)) -
            (qExpansion 1 (lvl3RMF 0 : ℍ → ℂ) + (18 : ℂ) • qExpansion 1 (lvl3RMF 1 : ℍ → ℂ) +
              (135 : ℂ) • qExpansion 1 (lvl3RMF 2 : ℍ → ℂ) +
              (540 : ℂ) • qExpansion 1 (lvl3RMF 3 : ℍ → ℂ) +
              (1215 : ℂ) • qExpansion 1 (lvl3RMF 4 : ℍ → ℂ) +
              (1458 : ℂ) • qExpansion 1 (lvl3RMF 5 : ℍ → ℂ) +
              (729 : ℂ) • qExpansion 1 (lvl3RMF 6 : ℍ → ℂ)) := by
        dsimp only [F]
        simp only [qExp_sub, qExp_add, qExp_smul]
      rw [hq_exp]
      dsimp only [A, Bterm, f1, f2, f3, f6]
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
        map_eulerProd, map_eulerProdPow, Algebra.smul_def]
      have hl0 := qExpansion_lvl3LMF_cleared 0
      have hl1 := qExpansion_lvl3LMF_cleared 1
      have hl2 := qExpansion_lvl3LMF_cleared 2
      have hr0 := qExpansion_lvl3RMF_cleared 0
      have hr1 := qExpansion_lvl3RMF_cleared 1
      have hr2 := qExpansion_lvl3RMF_cleared 2
      have hr3 := qExpansion_lvl3RMF_cleared 3
      have hr4 := qExpansion_lvl3RMF_cleared 4
      have hr5 := qExpansion_lvl3RMF_cleared 5
      have hr6 := qExpansion_lvl3RMF_cleared 6
      norm_num at hl0 hl1 hl2 hr0 hr1 hr2 hr3 hr4 hr5 hr6
      linear_combination hl0 + 54 * hl1 + 729 * hl2 - hr0 - 18 * hr1 - 135 * hr2 -
        540 * hr3 - 1215 * hr4 - 1458 * hr5 - 729 * hr6
    have hmatch : MatchesUpTo 6 (A ^ 2 - Bterm ^ 2) ztLvl3SqDiff := by
      unfold ztLvl3SqDiff
      have hf1 := matchesUpTo_eulerProd 6
      have hf2 := matchesUpTo_eulerProdPow 6 (k := 2) (by decide)
      have hf3 := matchesUpTo_eulerProdPow 6 (k := 3) (by decide)
      have hf6 := matchesUpTo_eulerProdPow 6 (k := 6) (by decide)
      have hA := matchesUpTo_mul
        (matchesUpTo_add (matchesUpTo_pow hf1 12)
          (matchesUpTo_ofNat_X_mul 27 (matchesUpTo_pow hf3 12)))
        (matchesUpTo_pow (matchesUpTo_mul (matchesUpTo_mul (matchesUpTo_mul hf1 hf2) hf3) hf6) 6)
      have hB := matchesUpTo_pow
        (matchesUpTo_add (matchesUpTo_mul (matchesUpTo_pow hf2 8) (matchesUpTo_pow hf3 4))
          (matchesUpTo_ofNat_X_mul 3
            (matchesUpTo_mul (matchesUpTo_pow hf1 4) (matchesUpTo_pow hf6 8)))) 3
      exact matchesUpTo_sub (matchesUpTo_pow hA 2) (matchesUpTo_pow hB 2)
    exact powerSeries_eq_of_gamma0_sturm_cleared (N := 6) (k := 6) (B := 6)
      (by rw [dedekindPsi_six]) (by simp [f1, f2, f3, f6]) hqF hmatch ztLvl3SqDiff_zero
  exact eq_of_sq_eq_of_constantCoeff_eq_one
    (by simp [A, f1, f2, f3, f6]) (by simp [Bterm, f1, f2, f3, f6]) hsq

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
      let f1 : ℤ⟦X⟧ := eulerProd ℤ
      let f3 : ℤ⟦X⟧ := eulerProdPow ℤ 3
      let psi1 : ℤ⟦X⟧ := ramanujanPsi ℤ
      let psi3 : ℤ⟦X⟧ := (ramanujanPsi ℤ).expand 3 (by decide)
      (f1 ^ 12 + 27 * X * f3 ^ 12) * (psi1 * psi3) ^ 3 =
        (f1 * f3) ^ 3 * (psi1 ^ 4 + 3 * X * psi3 ^ 4) ^ 3 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, PowerSeries.map_expand,
      map_eulerProd, map_eulerProdPow, map_ramanujanPsi] using h
  set f1 : ℤ⟦X⟧ := eulerProd ℤ
  set f2 : ℤ⟦X⟧ := eulerProdPow ℤ 2
  set f3 : ℤ⟦X⟧ := eulerProdPow ℤ 3
  set f6 : ℤ⟦X⟧ := eulerProdPow ℤ 6
  set psi1 : ℤ⟦X⟧ := ramanujanPsi ℤ
  set psi3 : ℤ⟦X⟧ := (ramanujanPsi ℤ).expand 3 (by decide)
  have hpsi1 : f1 * psi1 = f2 ^ 2 := by
    simpa [f1, f2, psi1, mul_comm] using ramanujanPsi_mul_eulerProd ℤ
  have hpsi3 : f3 * psi3 = f6 ^ 2 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    have h23 : (eulerProdPow ℤ 2).expand 3 (by decide) = f6 := by
      rw [eulerProdPow_eq_expand ℤ (k := 2) (by decide),
        show f6 = (eulerProd ℤ).expand 6 (by decide) from eulerProdPow_eq_expand ℤ (k := 6) (by decide)]
      ext n
      by_cases hdiv : 6 ∣ n
      · obtain ⟨m, rfl⟩ := hdiv
        rw [show 6 * m = 3 * (2 * m) by ring, PowerSeries.coeff_expand_mul,
          PowerSeries.coeff_expand_mul, show 3 * (2 * m) = 6 * m by ring,
          PowerSeries.coeff_expand_mul]
      · rw [PowerSeries.coeff_expand_of_not_dvd 6 (by decide) _ hdiv]
        by_cases h3 : 3 ∣ n
        · obtain ⟨k, rfl⟩ := h3
          rw [PowerSeries.coeff_expand_mul]
          refine PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ fun h2 ↦ hdiv ?_
          obtain ⟨m, rfl⟩ := h2
          exact ⟨m, by ring⟩
        · exact PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3
    simp only [map_mul, map_pow, h23, ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] at h
    simpa [f3, f6, psi3, mul_comm] using h
  have hu : IsUnit ((f1 * f3) ^ 9) :=
    ((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (by decide))).pow 9
  apply hu.mul_left_cancel
  calc (f1 * f3) ^ 9 * ((f1 ^ 12 + 27 * X * f3 ^ 12) * (psi1 * psi3) ^ 3)
      = (f1 ^ 12 + 27 * X * f3 ^ 12) * (f1 * f3) ^ 6 * ((f1 * psi1) * (f3 * psi3)) ^ 3 := by ring
    _ = (f1 ^ 12 + 27 * X * f3 ^ 12) * (f1 * f2 * f3 * f6) ^ 6 := by rw [hpsi1, hpsi3]; ring
    _ = (f2 ^ 8 * f3 ^ 4 + 3 * X * (f1 ^ 4 * f6 ^ 8)) ^ 3 := lvl3_eta_identity_int
    _ = ((f1 * psi1) ^ 4 * f3 ^ 4 + 3 * X * (f1 ^ 4 * (f3 * psi3) ^ 4)) ^ 3 := by
          rw [hpsi1, hpsi3]; ring
    _ = (f1 * f3) ^ 9 * ((f1 * f3) ^ 3 * (psi1 ^ 4 + 3 * X * psi3 ^ 4) ^ 3) := by ring

end Level3Cubic

end LostNotebook.Wave3.SturmModular
