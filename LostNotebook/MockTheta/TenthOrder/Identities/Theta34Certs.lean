/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.EtaPoly30

/-!
# Fast Sparse-Euler `B = 60` Leaf Certificates for `X₁₀` and `χ₁₀` (`Theta34Certs`)

Provides a zero-multiplication sparse-Euler evaluator `pEvalPosPoly8` (`J_1..J_30` with `±1`
coefficients only) and a denominator-clearing certificate lemma `matchesUpTo_of_clear_pos`,
yielding precomputed `P8Leaf` (`MatchesUpTo 60`) certificates for every building block used in
`Theta34Sturm.lean`.
-/

@[expose] public section

open PowerSeries
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: Zero-Multiplication Sparse Euler Engine & Denominator-Clearing Certificate -/

def pAddNeg : List ℤ → List ℤ → List ℤ
  | [], ys => ys.map (-·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: pAddNeg xs ys

def pAddAt : ℕ → Bool → List ℤ → List ℤ → List ℤ
  | 0, false, ys, acc => pAdd acc ys
  | 0, true,  ys, acc => pAddNeg acc ys
  | k + 1, neg, ys, [] => 0 :: pAddAt k neg ys []
  | k + 1, neg, ys, a :: acc => a :: pAddAt k neg ys acc

def pMulSparse (B : ℕ) (sp : List (ℕ × Bool)) (ys : List ℤ) : List ℤ :=
  sp.foldl (fun acc ⟨k, neg⟩ ↦
    if k ≤ B then pAddAt k neg (ys.take (B + 1 - k)) acc else acc) []

def pMulSparsePow (B : ℕ) (sp : List (ℕ × Bool)) : ℕ → List ℤ → List ℤ
  | 0, acc => acc
  | n + 1, acc => pMulSparsePow B sp n (pMulSparse B sp acc)

def pEqAux : ℕ → List ℤ → List ℤ → Bool
  | 0, _, _ => true
  | k + 1, xs, ys =>
      let (x, xt) := match xs with | [] => (0, []) | a :: as => (a, as)
      let (y, yt) := match ys with | [] => (0, []) | b :: bs => (b, bs)
      (x == y) && pEqAux k xt yt

def pEq (B : ℕ) (xs ys : List ℤ) : Bool := pEqAux (B + 1) xs ys

private lemma ztCoeff_pAddNeg (xs ys : List ℤ) (i : ℕ) :
    ztCoeff (pAddNeg xs ys) i = ztCoeff xs i - ztCoeff ys i := by
  induction xs generalizing ys i with
  | nil =>
    simp only [pAddNeg, ztCoeff, List.getD_nil, zero_sub]
    by_cases h : i < ys.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt h)]
  | cons x xs ih =>
    cases ys with
    | nil => simp [pAddNeg, ztCoeff]
    | cons y ys =>
      cases i with
      | zero => simp [pAddNeg, ztCoeff]
      | succ i' => simpa [pAddNeg, ztCoeff] using ih ys i'

private lemma ztCoeff_pAddAt (k : ℕ) (neg : Bool) (ys acc : List ℤ) (i : ℕ) :
    ztCoeff (pAddAt k neg ys acc) i =
      ztCoeff acc i + (if k ≤ i then (if neg then -1 else 1) * ztCoeff ys (i - k) else 0) := by
  induction k generalizing acc i with
  | zero =>
    cases neg
    · simp [pAddAt, ztCoeff_pAdd]
    · simp [pAddAt, ztCoeff_pAddNeg, sub_eq_add_neg]
  | succ k ih =>
    cases acc with
    | nil =>
      cases i with
      | zero => simp [pAddAt, ztCoeff]
      | succ i' =>
        have h := ih [] i'
        simp only [pAddAt, ztCoeff, List.getD_cons_succ, List.getD_nil, Nat.succ_le_succ_iff,
          Nat.succ_sub_succ_eq_sub] at h ⊢
        exact h
    | cons a acc =>
      cases i with
      | zero => simp [pAddAt, ztCoeff]
      | succ i' =>
        have h := ih acc i'
        simp only [pAddAt, ztCoeff, List.getD_cons_succ, Nat.succ_le_succ_iff,
          Nat.succ_sub_succ_eq_sub] at h ⊢
        exact h

private lemma ztCoeff_eq_of_pEqAux {m : ℕ} {xs ys : List ℤ} (h : pEqAux m xs ys = true) :
    ∀ i < m, ztCoeff xs i = ztCoeff ys i := by
  induction m generalizing xs ys with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    unfold pEqAux at h
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y yt =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        cases i with
        | zero => simp [ztCoeff, h.1]
        | succ i' => simpa [ztCoeff] using ih h.2 i' (by omega)
    | cons x xt =>
      cases ys with
      | nil =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        cases i with
        | zero => simp [ztCoeff, h.1]
        | succ i' => simpa [ztCoeff] using ih h.2 i' (by omega)
      | cons y yt =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        cases i with
        | zero => simp [ztCoeff, h.1]
        | succ i' => simpa [ztCoeff] using ih h.2 i' (by omega)

lemma ztCoeff_eq_of_pEq {B : ℕ} {xs ys : List ℤ} (h : pEq B xs ys = true) :
    ∀ i ≤ B, ztCoeff xs i = ztCoeff ys i :=
  fun i hi ↦ ztCoeff_eq_of_pEqAux h i (by omega)

/-- Evaluates a sparse `(degree, isNeg)` list as a formal power series in `ℤ⟦X⟧`. -/
noncomputable def evalSparse (sp : List (ℕ × Bool)) : ℤ⟦X⟧ :=
  (sp.map fun ⟨k, neg⟩ ↦ (if neg then (-1 : ℤ⟦X⟧) else 1) * X ^ k).sum

private lemma matchesUpTo_pMulSparse_aux {B : ℕ} {f : ℤ⟦X⟧} {ys : List ℤ}
    (hf : MatchesUpTo B f ys) (sp : List (ℕ × Bool)) (init : ℤ⟦X⟧) (acc : List ℤ)
    (hinit : MatchesUpTo B init acc) :
    MatchesUpTo B (init + evalSparse sp * f)
      (sp.foldl (fun a ⟨k, neg⟩ ↦
        if k ≤ B then pAddAt k neg (ys.take (B + 1 - k)) a else a) acc) := by
  induction sp generalizing init acc with
  | nil => simp [evalSparse, hinit]
  | cons p ps ih =>
    rcases p with ⟨k, neg⟩
    simp only [List.foldl_cons, evalSparse, List.map_cons, List.sum_cons, add_mul, ← add_assoc]
    refine ih _ _ fun i hi ↦ ?_
    rw [map_add, hinit i hi]
    have hterm : (((if neg then (-1 : ℤ⟦X⟧) else 1) * X ^ k) * f).coeff i =
        if k ≤ i then (if neg then (-1 : ℤ) else 1) * ztCoeff ys (i - k) else 0 := by
      rw [mul_assoc]
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, PowerSeries.coeff_X_pow_mul']
        split_ifs with hki
        · exact hf (i - k) (by omega)
        · rfl
      · simp only [↓reduceIte, neg_mul, one_mul, map_neg, PowerSeries.coeff_X_pow_mul']
        split_ifs with hki
        · rw [hf (i - k) (by omega)]
        · simp
    rw [hterm]
    by_cases hkB : k ≤ B
    · rw [ite_eq_left hkB, ztCoeff_pAddAt]
      congr 1
      by_cases hki : k ≤ i
      · rw [ite_eq_left hki, ite_eq_left hki, ztCoeff_take_of_le ys (by omega)]
      · rw [ite_eq_right hki, ite_eq_right hki]
    · rw [ite_eq_right hkB, ite_eq_right (by omega), add_zero]

lemma matchesUpTo_pMulSparse {B : ℕ} {f : ℤ⟦X⟧} {ys : List ℤ}
    (hf : MatchesUpTo B f ys) (sp : List (ℕ × Bool)) :
    MatchesUpTo B (evalSparse sp * f) (pMulSparse B sp ys) := by
  have h0 : MatchesUpTo B (0 : ℤ⟦X⟧) [] := fun i _ ↦ by simp [ztCoeff]
  simpa [pMulSparse] using matchesUpTo_pMulSparse_aux hf sp 0 [] h0

def sJ1_60  : List (ℕ × Bool) := [(0,false),(1,true),(2,true),(5,false),(7,false),(12,true),(15,true),(22,false),(26,false),(35,true),(40,true),(51,false),(57,false)]
def sJ2_60  : List (ℕ × Bool) := [(0,false),(2,true),(4,true),(10,false),(14,false),(24,true),(30,true),(44,false),(52,false)]
def sJ3_60  : List (ℕ × Bool) := [(0,false),(3,true),(6,true),(15,false),(21,false),(36,true),(45,true)]
def sJ5_60  : List (ℕ × Bool) := [(0,false),(5,true),(10,true),(25,false),(35,false),(60,true)]
def sJ6_60  : List (ℕ × Bool) := [(0,false),(6,true),(12,true),(30,false),(42,false)]
def sJ10_60 : List (ℕ × Bool) := [(0,false),(10,true),(20,true),(50,false)]
def sJ15_60 : List (ℕ × Bool) := [(0,false),(15,true),(30,true)]
def sJ30_60 : List (ℕ × Bool) := [(0,false),(30,true),(60,true)]

private lemma matchesUpTo_mul_of_coeff_eq {B : ℕ} {u v f : ℤ⟦X⟧} {p : List ℤ}
    (huv : ∀ i ≤ B, u.coeff i = v.coeff i) (hv : MatchesUpTo B (v * f) p) :
    MatchesUpTo B (u * f) p := fun i hi ↦ by
  rw [← hv i hi, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have h1 : pq.1 ≤ B := by
    have : pq.1 + pq.2 = i := by simpa using hpq
    omega
  rw [huv pq.1 h1]

private lemma matchesUpTo_sJ_of_cert {d : ℕ} (hd : d ≠ 0) (sp : List (ℕ × Bool))
    (hcert : pEq 60 (pMulSparse 60 sp [1]) (pExpand 60 d pJ1_60) = true)
    {B : ℕ} (hB : B ≤ 60) {f : ℤ⟦X⟧} {ys : List ℤ} (hf : MatchesUpTo B f ys) :
    MatchesUpTo B (eulerProdPow ℤ d * f) (pMulSparse B sp ys) := by
  have h1 : MatchesUpTo 60 (1 : ℤ⟦X⟧) [1] := fun i _ ↦ by
    rw [PowerSeries.coeff_one]; cases i <;> simp [ztCoeff]
  have hsp : MatchesUpTo 60 (evalSparse sp) (pMulSparse 60 sp [1]) := by
    simpa only [mul_one] using matchesUpTo_pMulSparse h1 sp
  have hJ : MatchesUpTo 60 (eulerProdPow ℤ d) (pExpand 60 d pJ1_60) := by
    rw [eulerProdPow_eq_expand ℤ hd, ← eulerProdPow_one]
    exact matchesUpTo_pExpand hd matchesUpTo_pJ1_60
  refine matchesUpTo_mul_of_coeff_eq (fun i hi ↦ ?_) (matchesUpTo_pMulSparse hf sp)
  rw [hJ i (by omega), hsp i (by omega)]
  exact (ztCoeff_eq_of_pEq hcert i (by omega)).symm

private lemma matchesUpTo_pMulSparsePow_J {d : ℕ} (hd : d ≠ 0) (sp : List (ℕ × Bool))
    (hcert : pEq 60 (pMulSparse 60 sp [1]) (pExpand 60 d pJ1_60) = true)
    {B : ℕ} (hB : B ≤ 60) (n : ℕ) {f : ℤ⟦X⟧} {ys : List ℤ} (hf : MatchesUpTo B f ys) :
    MatchesUpTo B (eulerProdPow ℤ d ^ n * f) (pMulSparsePow B sp n ys) := by
  induction n generalizing f ys with
  | zero => simpa [pMulSparsePow] using hf
  | succ n ih =>
    have hstep := matchesUpTo_sJ_of_cert hd sp hcert hB hf
    simpa [pMulSparsePow, pow_succ, mul_assoc] using ih hstep

private lemma cert_sJ1  : pEq 60 (pMulSparse 60 sJ1_60  [1]) (pExpand 60 1  pJ1_60) = true := by decide +kernel
private lemma cert_sJ2  : pEq 60 (pMulSparse 60 sJ2_60  [1]) (pExpand 60 2  pJ1_60) = true := by decide +kernel
private lemma cert_sJ3  : pEq 60 (pMulSparse 60 sJ3_60  [1]) (pExpand 60 3  pJ1_60) = true := by decide +kernel
private lemma cert_sJ5  : pEq 60 (pMulSparse 60 sJ5_60  [1]) (pExpand 60 5  pJ1_60) = true := by decide +kernel
private lemma cert_sJ6  : pEq 60 (pMulSparse 60 sJ6_60  [1]) (pExpand 60 6  pJ1_60) = true := by decide +kernel
private lemma cert_sJ10 : pEq 60 (pMulSparse 60 sJ10_60 [1]) (pExpand 60 10 pJ1_60) = true := by decide +kernel
private lemma cert_sJ15 : pEq 60 (pMulSparse 60 sJ15_60 [1]) (pExpand 60 15 pJ1_60) = true := by decide +kernel
private lemma cert_sJ30 : pEq 60 (pMulSparse 60 sJ30_60 [1]) (pExpand 60 30 pJ1_60) = true := by decide +kernel

def E8.allNonneg (e : E8) : Bool :=
  (0 ≤ e.a1) && (0 ≤ e.a2) && (0 ≤ e.a3) && (0 ≤ e.a5) &&
  (0 ≤ e.a6) && (0 ≤ e.a10) && (0 ≤ e.a15) && (0 ≤ e.a30)

def pMulEuler (B : ℕ) (e : E8) (ys : List ℤ) : List ℤ :=
  let v := pMulSparsePow B sJ30_60 e.a30.toNat ys
  let v := pMulSparsePow B sJ15_60 e.a15.toNat v
  let v := pMulSparsePow B sJ10_60 e.a10.toNat v
  let v := pMulSparsePow B sJ6_60  e.a6.toNat  v
  let v := pMulSparsePow B sJ5_60  e.a5.toNat  v
  let v := pMulSparsePow B sJ3_60  e.a3.toNat  v
  let v := pMulSparsePow B sJ2_60  e.a2.toNat  v
  pMulSparsePow B sJ1_60 e.a1.toNat v

private lemma matchesUpTo_pMulEuler {B : ℕ} (hB : B ≤ 60) (e : E8) (he : e.allNonneg = true)
    {f : ℤ⟦X⟧} {ys : List ℤ} (hf : MatchesUpTo B f ys) :
    MatchesUpTo B (E30 e.a1 e.a2 e.a3 e.a5 e.a6 e.a10 e.a15 e.a30 * f) (pMulEuler B e ys) := by
  unfold E8.allNonneg at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩, h10⟩, h15⟩, h30⟩
  have heq : E30 e.a1 e.a2 e.a3 e.a5 e.a6 e.a10 e.a15 e.a30 * f =
      eulerProdPow ℤ 1 ^ e.a1.toNat * (eulerProdPow ℤ 2 ^ e.a2.toNat *
      (eulerProdPow ℤ 3 ^ e.a3.toNat * (eulerProdPow ℤ 5 ^ e.a5.toNat *
      (eulerProdPow ℤ 6 ^ e.a6.toNat * (eulerProdPow ℤ 10 ^ e.a10.toNat *
      (eulerProdPow ℤ 15 ^ e.a15.toNat * (eulerProdPow ℤ 30 ^ e.a30.toNat * f))))))) := by
    conv_lhs =>
      rw [← Int.toNat_of_nonneg h1, ← Int.toNat_of_nonneg h2, ← Int.toNat_of_nonneg h3,
          ← Int.toNat_of_nonneg h5, ← Int.toNat_of_nonneg h6, ← Int.toNat_of_nonneg h10,
          ← Int.toNat_of_nonneg h15, ← Int.toNat_of_nonneg h30, E30_eq_eulerProdPow_nonneg]
    ring
  rw [heq]
  exact matchesUpTo_pMulSparsePow_J (by decide) sJ1_60 cert_sJ1 hB _
    (matchesUpTo_pMulSparsePow_J (by decide) sJ2_60 cert_sJ2 hB _
      (matchesUpTo_pMulSparsePow_J (by decide) sJ3_60 cert_sJ3 hB _
        (matchesUpTo_pMulSparsePow_J (by decide) sJ5_60 cert_sJ5 hB _
          (matchesUpTo_pMulSparsePow_J (by decide) sJ6_60 cert_sJ6 hB _
            (matchesUpTo_pMulSparsePow_J (by decide) sJ10_60 cert_sJ10 hB _
              (matchesUpTo_pMulSparsePow_J (by decide) sJ15_60 cert_sJ15 hB _
                (matchesUpTo_pMulSparsePow_J (by decide) sJ30_60 cert_sJ30 hB _ hf)))))))

def pEvalPosTerm (B : ℕ) (t : Term8) : List ℤ :=
  pShift t.shift (pMulEuler B t.exp [t.coeff])

private lemma matchesUpTo_pEvalPosTerm {B : ℕ} (hB : B ≤ 60) (t : Term8)
    (ht : t.exp.allNonneg = true) :
    MatchesUpTo B (evalTerm8 t) (pEvalPosTerm B t) := by
  have hc : MatchesUpTo B (t.coeff : ℤ⟦X⟧) [t.coeff] := fun i _ ↦ by
    rw [show (t.coeff : ℤ⟦X⟧) = PowerSeries.C t.coeff from
      (map_intCast (PowerSeries.C (R := ℤ)) t.coeff).symm, PowerSeries.coeff_C]
    cases i <;> simp [ztCoeff]
  have h1 := matchesUpTo_pShift (k := t.shift) (matchesUpTo_pMulEuler hB t.exp ht hc)
  have heq : (X : ℤ⟦X⟧) ^ t.shift * (E30 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a5
      t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30 * (t.coeff : ℤ⟦X⟧)) = evalTerm8 t := by
    unfold evalTerm8; ring
  rwa [heq] at h1

def hornerBy (B : ℕ) (sp : List (ℕ × Bool)) (get : Term8 → ℕ) (dec : Term8 → Term8)
    (eval0 : Poly8 → List ℤ) : ℕ → Poly8 → List ℤ
  | 0, l => eval0 l
  | fuel + 1, l =>
      let (z, nz) := l.partition (fun t ↦ get t == 0)
      if nz.isEmpty then eval0 z
      else
        let rest := hornerBy B sp get dec eval0 fuel (nz.map dec)
        pAdd (eval0 z) (pMulSparse B sp rest)

private lemma evalPoly8_partition (p : Term8 → Bool) (l : Poly8) :
    evalPoly8 l = evalPoly8 (l.partition p).1 + evalPoly8 (l.partition p).2 := by
  rw [List.partition_eq_filter_filter]
  dsimp only
  induction l with
  | nil => simp [evalPoly8]
  | cons t ts ih =>
    simp only [List.filter_cons]
    cases hp : p t
    · simp only [Function.comp_apply, hp, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
        evalPoly8, List.map_cons, List.sum_cons] at ih ⊢
      linear_combination ih
    · simp only [Function.comp_apply, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalPoly8, List.map_cons, List.sum_cons] at ih ⊢
      linear_combination ih

private lemma matchesUpTo_hornerBy {B d : ℕ} (hd : d ≠ 0) (hB : B ≤ 60)
    (sp : List (ℕ × Bool)) (hcert : pEq 60 (pMulSparse 60 sp [1]) (pExpand 60 d pJ1_60) = true)
    (get : Term8 → ℕ) (dec : Term8 → Term8) (eval0 : Poly8 → List ℤ)
    (heval0 : ∀ l, (∀ t ∈ l, t.exp.allNonneg = true) → MatchesUpTo B (evalPoly8 l) (eval0 l))
    (hdec_nn : ∀ t, t.exp.allNonneg = true → get t ≠ 0 → (dec t).exp.allNonneg = true)
    (hdec_eval : ∀ t, t.exp.allNonneg = true → get t ≠ 0 →
      evalTerm8 t = eulerProdPow ℤ d * evalTerm8 (dec t)) :
    ∀ (fuel : ℕ) (l : Poly8), (∀ t ∈ l, t.exp.allNonneg = true) →
      MatchesUpTo B (evalPoly8 l) (hornerBy B sp get dec eval0 fuel l) := by
  intro fuel
  induction fuel with
  | zero => exact fun l hl ↦ heval0 l hl
  | succ fuel ih =>
    intro l hl
    unfold hornerBy
    have hpart := evalPoly8_partition (fun t ↦ get t == 0) l
    rcases hpr : l.partition (fun t ↦ get t == 0) with ⟨z, nz⟩
    rw [hpr] at hpart
    rw [List.partition_eq_filter_filter, Prod.mk.injEq] at hpr
    have hmem1 : ∀ t ∈ z, t ∈ l := fun t ht ↦ by
      rw [← hpr.1] at ht; exact (List.mem_filter.mp ht).1
    have hmem2 : ∀ t ∈ nz, t ∈ l ∧ get t ≠ 0 := fun t ht ↦ by
      rw [← hpr.2] at ht
      have hm := List.mem_filter.mp ht
      exact ⟨hm.1, fun h0 ↦ by simp [h0] at hm⟩
    dsimp only at hpart ⊢
    rw [hpart]
    split_ifs with hempty
    · have hnil : nz = [] := List.isEmpty_iff.mp hempty
      rw [hnil, show evalPoly8 [] = 0 from rfl, add_zero]
      exact heval0 z (fun t ht ↦ hl t (hmem1 t ht))
    · have hnn_dec : ∀ u ∈ nz.map dec, u.exp.allNonneg = true := fun u hu ↦ by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
        exact hdec_nn t (hl t (hmem2 t ht).1) (hmem2 t ht).2
      have hmul_eq : evalPoly8 nz = eulerProdPow ℤ d * evalPoly8 (nz.map dec) := by
        have hgen : ∀ xs : Poly8, (∀ t ∈ xs, t.exp.allNonneg = true ∧ get t ≠ 0) →
            evalPoly8 xs = eulerProdPow ℤ d * evalPoly8 (xs.map dec) := by
          intro xs hxs
          induction xs with
          | nil => simp [evalPoly8]
          | cons t ts iht =>
            have ht := hxs t (List.mem_cons_self ..)
            simp only [evalPoly8, List.map_cons, List.sum_cons, mul_add] at iht ⊢
            rw [hdec_eval t ht.1 ht.2, iht (fun u hu ↦ hxs u (List.mem_cons_of_mem t hu))]
        exact hgen nz fun t ht ↦ ⟨hl t (hmem2 t ht).1, (hmem2 t ht).2⟩
      rw [hmul_eq]
      exact matchesUpTo_pAdd (heval0 z (fun t ht ↦ hl t (hmem1 t ht)))
        (matchesUpTo_sJ_of_cert hd sp hcert hB (ih (nz.map dec) hnn_dec))

def pEvalPosPoly8 (B : ℕ) (l : Poly8) : List ℤ :=
  hornerBy B sJ1_60 (fun t ↦ t.exp.a1.toNat)
    (fun t ↦ ⟨t.coeff, ⟨t.exp.a1 - 1, t.exp.a2, t.exp.a3, t.exp.a5, t.exp.a6, t.exp.a10, t.exp.a15, t.exp.a30⟩, t.shift⟩)
    (hornerBy B sJ2_60 (fun t ↦ t.exp.a2.toNat)
      (fun t ↦ ⟨t.coeff, ⟨t.exp.a1, t.exp.a2 - 1, t.exp.a3, t.exp.a5, t.exp.a6, t.exp.a10, t.exp.a15, t.exp.a30⟩, t.shift⟩)
      (hornerBy B sJ3_60 (fun t ↦ t.exp.a3.toNat)
        (fun t ↦ ⟨t.coeff, ⟨t.exp.a1, t.exp.a2, t.exp.a3 - 1, t.exp.a5, t.exp.a6, t.exp.a10, t.exp.a15, t.exp.a30⟩, t.shift⟩)
        (fun l0 ↦ l0.foldl (fun acc t ↦ pAdd acc (pEvalPosTerm B t)) []) 12) 12) 12 l

private lemma matchesUpTo_pEvalPosPoly8 {B : ℕ} (hB : B ≤ 60) (l : Poly8)
    (hl : ∀ t ∈ l, t.exp.allNonneg = true) :
    MatchesUpTo B (evalPoly8 l) (pEvalPosPoly8 B l) := by
  have hbase : ∀ l0 : Poly8, (∀ t ∈ l0, t.exp.allNonneg = true) →
      MatchesUpTo B (evalPoly8 l0) (l0.foldl (fun acc t ↦ pAdd acc (pEvalPosTerm B t)) []) := by
    intro l0 hl0
    have hgen : ∀ (xs : Poly8) (init : ℤ⟦X⟧) (acc : List ℤ),
        (∀ t ∈ xs, t.exp.allNonneg = true) → MatchesUpTo B init acc →
        MatchesUpTo B (init + evalPoly8 xs) (xs.foldl (fun a t ↦ pAdd a (pEvalPosTerm B t)) acc) := by
      intro xs
      induction xs with
      | nil => intro init acc _ hinit; simpa [evalPoly8] using hinit
      | cons t ts ih =>
        intro init acc hts hinit
        simp only [List.foldl_cons, evalPoly8, List.map_cons, List.sum_cons, ← add_assoc]
        exact ih _ _ (fun u hu ↦ hts u (List.mem_cons_of_mem t hu))
          (matchesUpTo_pAdd hinit (matchesUpTo_pEvalPosTerm hB t (hts t (List.mem_cons_self ..))))
    have h0 : MatchesUpTo B (0 : ℤ⟦X⟧) [] := fun i _ ↦ by simp [ztCoeff]
    simpa using hgen l0 0 [] hl0 h0
  have hJ1 : E30 1 0 0 0 0 0 0 0 = eulerProdPow ℤ 1 := by
    simpa [pow_one, pow_zero] using (E30_eq_eulerProdPow_nonneg (a1 := 1) (a2 := 0) (a3 := 0) (a5 := 0) (a6 := 0) (a10 := 0) (a15 := 0) (a30 := 0))
  have hJ2 : E30 0 1 0 0 0 0 0 0 = eulerProdPow ℤ 2 := by
    simpa [pow_one, pow_zero] using (E30_eq_eulerProdPow_nonneg (a1 := 0) (a2 := 1) (a3 := 0) (a5 := 0) (a6 := 0) (a10 := 0) (a15 := 0) (a30 := 0))
  have hJ3 : E30 0 0 1 0 0 0 0 0 = eulerProdPow ℤ 3 := by
    simpa [pow_one, pow_zero] using (E30_eq_eulerProdPow_nonneg (a1 := 0) (a2 := 0) (a3 := 1) (a5 := 0) (a6 := 0) (a10 := 0) (a15 := 0) (a30 := 0))
  refine matchesUpTo_hornerBy (by decide) hB sJ1_60 cert_sJ1 _ _ _ ?_ ?_ ?_ 12 l hl
  · refine matchesUpTo_hornerBy (by decide) hB sJ2_60 cert_sJ2 _ _ _ ?_ ?_ ?_ 12
    · refine matchesUpTo_hornerBy (by decide) hB sJ3_60 cert_sJ3 _ _ _ hbase ?_ ?_ 12
      · intro t ht hnz; unfold E8.allNonneg at ht ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht ⊢; omega
      · intro t _ _; unfold evalTerm8; rw [← hJ3]
        have hm : E30 0 0 1 0 0 0 0 0 * E30 t.exp.a1 t.exp.a2 (t.exp.a3 - 1) t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30 =
            E30 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30 := by
          rw [E30_mul]; congr 1 <;> ring
        calc (t.coeff : ℤ⟦X⟧) * (X ^ t.shift * E30 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30)
            = (t.coeff : ℤ⟦X⟧) * (X ^ t.shift * (E30 0 0 1 0 0 0 0 0 *
                E30 t.exp.a1 t.exp.a2 (t.exp.a3 - 1) t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30)) := by rw [hm]
          _ = _ := by ring
    · intro t ht hnz; unfold E8.allNonneg at ht ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht ⊢; omega
    · intro t _ _; unfold evalTerm8; rw [← hJ2]
      have hm : E30 0 1 0 0 0 0 0 0 * E30 t.exp.a1 (t.exp.a2 - 1) t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30 =
          E30 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30 := by
        rw [E30_mul]; congr 1 <;> ring
      calc (t.coeff : ℤ⟦X⟧) * (X ^ t.shift * E30 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30)
          = (t.coeff : ℤ⟦X⟧) * (X ^ t.shift * (E30 0 1 0 0 0 0 0 0 *
              E30 t.exp.a1 (t.exp.a2 - 1) t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30)) := by rw [hm]
        _ = _ := by ring
  · intro t ht hnz; unfold E8.allNonneg at ht ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht ⊢; omega
  · intro t _ _; unfold evalTerm8; rw [← hJ1]
    have hm : E30 1 0 0 0 0 0 0 0 * E30 (t.exp.a1 - 1) t.exp.a2 t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30 =
        E30 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30 := by
      rw [E30_mul]; congr 1 <;> ring
    calc (t.coeff : ℤ⟦X⟧) * (X ^ t.shift * E30 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30)
        = (t.coeff : ℤ⟦X⟧) * (X ^ t.shift * (E30 1 0 0 0 0 0 0 0 *
            E30 (t.exp.a1 - 1) t.exp.a2 t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30)) := by rw [hm]
      _ = _ := by ring

def p8ShiftExp (D : E8) (l : Poly8) : Poly8 :=
  l.map fun t ↦ ⟨t.coeff, D.add t.exp, t.shift⟩

private lemma evalPoly8_p8ShiftExp (D : E8) (l : Poly8) :
    evalPoly8 (p8ShiftExp D l) = E30 D.a1 D.a2 D.a3 D.a5 D.a6 D.a10 D.a15 D.a30 * evalPoly8 l := by
  induction l with
  | nil => simp [evalPoly8, p8ShiftExp]
  | cons t ts ih =>
    simp only [evalPoly8, p8ShiftExp, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    rw [ih]
    congr 1
    simp only [evalTerm8, E8.add, ← E30_mul]; ring

private lemma constantCoeff_E30_nonneg (D : E8) (hD : D.allNonneg = true) :
    (E30 D.a1 D.a2 D.a3 D.a5 D.a6 D.a10 D.a15 D.a30).constantCoeff = 1 := by
  unfold E8.allNonneg at hD
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hD
  rcases hD with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩, h10⟩, h15⟩, h30⟩
  rw [← Int.toNat_of_nonneg h1, ← Int.toNat_of_nonneg h2, ← Int.toNat_of_nonneg h3,
      ← Int.toNat_of_nonneg h5, ← Int.toNat_of_nonneg h6, ← Int.toNat_of_nonneg h10,
      ← Int.toNat_of_nonneg h15, ← Int.toNat_of_nonneg h30, E30_eq_eulerProdPow_nonneg]
  simp only [map_mul, map_pow, constantCoeff_eulerProdPow ℤ (by decide : (1 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (2 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (3 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (5 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (6 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (10 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (15 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (30 : ℕ) ≠ 0), one_pow, mul_one]

/-- **Sparse Denominator-Clearing Certificate Lemma**: proves `MatchesUpTo B (evalPoly8 l) q`
using ONLY zero-multiplication sparse `J_d` convolutions! -/
theorem matchesUpTo_of_clear_pos {B : ℕ} (hB : B ≤ 60) (D : E8) (l : Poly8) (q : List ℤ)
    (hD : D.allNonneg = true)
    (hl : (p8ShiftExp D l).all (fun t ↦ t.exp.allNonneg) = true)
    (hchk : pEq B (pMulEuler B D q) (pEvalPosPoly8 B (p8ShiftExp D l)) = true) :
    MatchesUpTo B (evalPoly8 l) q := by
  set u : ℤ⟦X⟧ := E30 D.a1 D.a2 D.a3 D.a5 D.a6 D.a10 D.a15 D.a30
  have hu0 : u.constantCoeff = 1 := constantCoeff_E30_nonneg D hD
  set g : ℤ⟦X⟧ := PowerSeries.mk (ztCoeff q)
  have hg : MatchesUpTo B g q := fun i _ ↦ PowerSeries.coeff_mk i _
  have h1 : MatchesUpTo B (u * g) (pMulEuler B D q) := matchesUpTo_pMulEuler hB D hD hg
  have h2 : MatchesUpTo B (u * evalPoly8 l) (pEvalPosPoly8 B (p8ShiftExp D l)) := by
    rw [← evalPoly8_p8ShiftExp]
    exact matchesUpTo_pEvalPosPoly8 hB _ (List.all_eq_true.mp hl)
  have hdiff : ∀ i ≤ B, (u * (evalPoly8 l - g)).coeff i = 0 := fun i hi ↦ by
    rw [mul_sub, map_sub, h2 i hi, h1 i hi, ztCoeff_eq_of_pEq hchk i hi, sub_self]
  have hzero : ∀ n ≤ B, (evalPoly8 l - g).coeff n = 0 := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have h0 := hdiff n hn
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ u.coeff a * (evalPoly8 l - g).coeff b), Finset.sum_range_succ'] at h0
      have hrest : ∑ j ∈ Finset.range n, u.coeff (j + 1) * (evalPoly8 l - g).coeff (n - (j + 1)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjn : j < n := Finset.mem_range.mp hj
          rw [ih (n - (j + 1)) (by omega) (by omega), mul_zero]
      rw [hrest, zero_add, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hu0, one_mul] at h0
      exact h0
  intro i hi
  have hz := hzero i hi
  rw [map_sub, sub_eq_zero] at hz
  rw [hz, hg i hi]

/-- Precomputed `B = 60` cached `Poly8` leaf for instant `O(1)` lookup in `P8Expr`. -/
structure P8Leaf where
  poly : Poly8
  lit : List ℤ
  ok : MatchesUpTo 60 (evalPoly8 poly) lit

def mkT (c a1 a2 a3 a5 a6 a10 a15 a30 : ℤ) (s : ℕ) : Term8 :=
  ⟨c, ⟨a1, a2, a3, a5, a6, a10, a15, a30⟩, s⟩

/-! ### Section 2: `Poly8` Building Blocks & Cached `P8Leaf` Certificates (`B = 60`) -/

def p8_one : Poly8 := [mkT 1 0 0 0 0 0 0 0 0 0]
def lit_one : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def lf_one : P8Leaf := ⟨p8_one, lit_one,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ p8_one lit_one
    (by decide) (by decide) (by decide +kernel)⟩

def p8_X : Poly8 := [mkT 1 0 0 0 0 0 0 0 0 1]
def lit_X : List ℤ := [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def lf_X : P8Leaf := ⟨p8_X, lit_X,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ p8_X lit_X
    (by decide) (by decide) (by decide +kernel)⟩

def p8_X2 : Poly8 := [mkT 1 0 0 0 0 0 0 0 0 2]
def lit_X2 : List ℤ := [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def lf_X2 : P8Leaf := ⟨p8_X2, lit_X2,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ p8_X2 lit_X2
    (by decide) (by decide) (by decide +kernel)⟩

def p8_X3 : Poly8 := [mkT 1 0 0 0 0 0 0 0 0 3]
def lit_X3 : List ℤ := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def lf_X3 : P8Leaf := ⟨p8_X3, lit_X3,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ p8_X3 lit_X3
    (by decide) (by decide) (by decide +kernel)⟩

def p8_X4 : Poly8 := [mkT 1 0 0 0 0 0 0 0 0 4]
def lit_X4 : List ℤ := [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def lf_X4 : P8Leaf := ⟨p8_X4, lit_X4,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ p8_X4 lit_X4
    (by decide) (by decide) (by decide +kernel)⟩

def p8_xi1_s : Poly8 := [mkT 1 (-1) 0 4 (-1) 0 0 (-2) 0 0, mkT (-1) 4 0 (-1) (-2) 0 0 (-1) 0 0]
def lit_xi1_s : List ℤ := [0, 5, 0, -10, 10, 0, 10, 0, -30, 10, 0, 30, 0, -60, 30, 0, 60, 0, -130, 50, 0, 120, 0, -240, 110, 0, 210, 0, -440, 180, 0, 380, 0, -750, 330, 0, 630, 0, -1260, 520, 0, 1050, 0, -2040, 870, 0, 1660, 0, -3250, 1340, 0, 2630, 0, -5040, 2120, 0, 4020, 0, -7720, 3180, 0]
def lf_xi1_s : P8Leaf := ⟨p8_xi1_s, lit_xi1_s,
  matchesUpTo_of_clear_pos le_rfl ⟨1, 0, 1, 2, 0, 0, 2, 0⟩ p8_xi1_s lit_xi1_s
    (by decide) (by decide) (by decide +kernel)⟩

def p8_xi2_s : Poly8 := [mkT 1 0 (-1) 0 0 4 (-1) 0 (-2) 0, mkT (-1) 0 4 0 0 (-1) (-2) 0 (-1) 0]
def lit_xi2_s : List ℤ := [0, 0, 5, 0, 0, 0, -10, 0, 10, 0, 0, 0, 10, 0, 0, 0, -30, 0, 10, 0, 0, 0, 30, 0, 0, 0, -60, 0, 30, 0, 0, 0, 60, 0, 0, 0, -130, 0, 50, 0, 0, 0, 120, 0, 0, 0, -240, 0, 110, 0, 0, 0, 210, 0, 0, 0, -440, 0, 180, 0, 0]
def lf_xi2_s : P8Leaf := ⟨p8_xi2_s, lit_xi2_s,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 1, 0, 0, 1, 2, 0, 2⟩ p8_xi2_s lit_xi2_s
    (by decide) (by decide) (by decide +kernel)⟩

def p8_E15_s : Poly8 := [mkT 1 (-1) 0 1 5 0 0 (-5) 0 0]
def lit_E15_s : List ℤ := [1, 1, 2, 2, 4, 0, 2, -1, 3, -4, 2, -3, 1, -11, -3, 0, 4, 3, 10, 18, -3, -2, -8, 15, -19, 2, -9, 4, -48, -18, 0, 22, 12, 38, 70, -6, -10, -29, 54, -60, 14, -33, 20, -164, -63, -4, 68, 36, 118, 212, -21, -38, -94, 165, -168, 38, -87, 58, -464, -186, -22]
def lf_E15_s : P8Leaf := ⟨p8_E15_s, lit_E15_s,
  matchesUpTo_of_clear_pos le_rfl ⟨1, 0, 0, 0, 0, 0, 5, 0⟩ p8_E15_s lit_E15_s
    (by decide) (by decide) (by decide +kernel)⟩

def p8_invE15 : Poly8 := [mkT 1 1 0 (-1) (-5) 0 0 5 0 2]
def lit_invE15 : List ℤ := [0, 0, 1, -1, -1, 1, -1, 5, -3, -6, 4, -2, 18, -11, -21, 12, -7, 55, -29, -62, 33, -16, 146, -75, -162, 81, -41, 356, -172, -388, 188, -88, 809, -385, -871, 409, -193, 1746, -806, -1854, 855, -388, 3600, -1643, -3784, 1714, -777, 7159, -3210, -7448, 3334, -1480, 13782, -6128, -14218, 6292, -2784, 25824, -11354, -26420, 11596]
def lf_invE15 : P8Leaf := ⟨p8_invE15, lit_invE15,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 1, 5, 0, 0, 0, 0⟩ p8_invE15 lit_invE15
    (by decide) (by decide) (by decide +kernel)⟩

def p8_E30_s : Poly8 := [mkT 1 0 (-1) 0 0 1 5 0 (-5) 0]
def lit_E30_s : List ℤ := [1, 0, 1, 0, 2, 0, 2, 0, 4, 0, 0, 0, 2, 0, -1, 0, 3, 0, -4, 0, 2, 0, -3, 0, 1, 0, -11, 0, -3, 0, 0, 0, 4, 0, 3, 0, 10, 0, 18, 0, -3, 0, -2, 0, -8, 0, 15, 0, -19, 0, 2, 0, -9, 0, 4, 0, -48, 0, -18, 0, 0]
def lf_E30_s : P8Leaf := ⟨p8_E30_s, lit_E30_s,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 1, 0, 0, 0, 0, 0, 5⟩ p8_E30_s lit_E30_s
    (by decide) (by decide) (by decide +kernel)⟩

def p8_invE30 : Poly8 := [mkT 1 0 1 0 0 (-1) (-5) 0 5 4]
def lit_invE30 : List ℤ := [0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 5, 0, -3, 0, -6, 0, 4, 0, -2, 0, 18, 0, -11, 0, -21, 0, 12, 0, -7, 0, 55, 0, -29, 0, -62, 0, 33, 0, -16, 0, 146, 0, -75, 0, -162, 0, 81, 0, -41, 0, 356, 0, -172, 0, -388, 0, 188]
def lf_invE30 : P8Leaf := ⟨p8_invE30, lit_invE30,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 1, 5, 0, 0⟩ p8_invE30 lit_invE30
    (by decide) (by decide) (by decide +kernel)⟩

def p8_xi1_sq : Poly8 := [mkT 1 0 0 0 0 0 0 0 0 0, mkT (-4) 1 0 (-1) (-5) 0 0 5 0 2]
def lit_xi1_sq : List ℤ := [1, 0, -4, 4, 4, -4, 4, -20, 12, 24, -16, 8, -72, 44, 84, -48, 28, -220, 116, 248, -132, 64, -584, 300, 648, -324, 164, -1424, 688, 1552, -752, 352, -3236, 1540, 3484, -1636, 772, -6984, 3224, 7416, -3420, 1552, -14400, 6572, 15136, -6856, 3108, -28636, 12840, 29792, -13336, 5920, -55128, 24512, 56872, -25168, 11136, -103296, 45416, 105680, -46384]
def lf_xi1_sq : P8Leaf := ⟨p8_xi1_sq, lit_xi1_sq,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 1, 5, 0, 0, 0, 0⟩ p8_xi1_sq lit_xi1_sq
    (by decide) (by decide) (by decide +kernel)⟩

def p8_xi2_sq : Poly8 := [mkT 1 0 0 0 0 0 0 0 0 0, mkT (-4) 0 1 0 0 (-1) (-5) 0 5 4]
def lit_xi2_sq : List ℤ := [1, 0, 0, 0, -4, 0, 4, 0, 4, 0, -4, 0, 4, 0, -20, 0, 12, 0, 24, 0, -16, 0, 8, 0, -72, 0, 44, 0, 84, 0, -48, 0, 28, 0, -220, 0, 116, 0, 248, 0, -132, 0, 64, 0, -584, 0, 300, 0, 648, 0, -324, 0, 164, 0, -1424, 0, 688, 0, 1552, 0, -752]
def lf_xi2_sq : P8Leaf := ⟨p8_xi2_sq, lit_xi2_sq,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 1, 5, 0, 0⟩ p8_xi2_sq lit_xi2_sq
    (by decide) (by decide) (by decide +kernel)⟩

def p8_S15_s : Poly8 := [mkT 1 (-3) 0 3 3 0 0 (-3) 0 0, mkT (-9) (-2) 0 2 (-2) 0 0 2 0 2, mkT (-1) 0 0 0 0 0 0 0 0 1]
def lit_S15_s : List ℤ := [1, 2, 0, 1, -3, 6, 2, -3, -3, -7, 9, 3, -5, 0, -15, 22, 9, -12, -3, -33, 48, 16, -21, -12, -61, 81, 27, -42, -12, -102, 142, 51, -66, -17, -183, 258, 88, -120, -54, -304, 405, 135, -188, -54, -483, 656, 228, -306, -97, -774, 1056, 353, -471, -180, -1198, 1599, 534, -734, -234, -1806, 2427]
def lf_S15_s : P8Leaf := ⟨p8_S15_s, lit_S15_s,
  matchesUpTo_of_clear_pos le_rfl ⟨3, 0, 0, 2, 0, 0, 3, 0⟩ p8_S15_s lit_S15_s
    (by decide) (by decide) (by decide +kernel)⟩

def p8_S30_s : Poly8 := [mkT 1 0 (-3) 0 0 3 3 0 (-3) 0, mkT (-9) 0 (-2) 0 0 2 (-2) 0 2 4, mkT (-1) 0 0 0 0 0 0 0 0 2]
def lit_S30_s : List ℤ := [1, 0, 2, 0, 0, 0, 1, 0, -3, 0, 6, 0, 2, 0, -3, 0, -3, 0, -7, 0, 9, 0, 3, 0, -5, 0, 0, 0, -15, 0, 22, 0, 9, 0, -12, 0, -3, 0, -33, 0, 48, 0, 16, 0, -21, 0, -12, 0, -61, 0, 81, 0, 27, 0, -42, 0, -12, 0, -102, 0, 142]
def lf_S30_s : P8Leaf := ⟨p8_S30_s, lit_S30_s,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 3, 0, 0, 0, 2, 0, 3⟩ p8_S30_s lit_S30_s
    (by decide) (by decide) (by decide +kernel)⟩

def p8_Qs1 : Poly8 := [mkT 1 0 0 0 0 0 0 0 0 0, mkT 2 (-2) 0 2 (-2) 0 0 2 0 1]
def lit_Qs1 : List ℤ := [1, 2, 4, 10, 16, 32, 56, 96, 156, 248, 388, 604, 908, 1364, 1992, 2914, 4192, 5986, 8452, 11840, 16456, 22746, 31160, 42492, 57480, 77462, 103744, 138310, 183432, 242210, 318416, 417024, 543788, 706676, 914672, 1180248, 1517584, 1945354, 2485792, 3167152, 4023660, 5098244, 6442008, 8119868, 10208312, 12804398, 16022544, 20005108, 24922268, 30982816, 38437468, 47591816, 58810072, 72537418, 89301704, 109746844, 134635320, 164889322, 201605008, 246099340, 299938412]
def lf_Qs1 : P8Leaf := ⟨p8_Qs1, lit_Qs1,
  matchesUpTo_of_clear_pos le_rfl ⟨2, 0, 0, 2, 0, 0, 0, 0⟩ p8_Qs1 lit_Qs1
    (by decide) (by decide) (by decide +kernel)⟩

def p8_Qs2 : Poly8 := [mkT 1 0 0 0 0 0 0 0 0 0, mkT 2 0 (-2) 0 0 2 (-2) 0 2 2]
def lit_Qs2 : List ℤ := [1, 0, 2, 0, 4, 0, 10, 0, 16, 0, 32, 0, 56, 0, 96, 0, 156, 0, 248, 0, 388, 0, 604, 0, 908, 0, 1364, 0, 1992, 0, 2914, 0, 4192, 0, 5986, 0, 8452, 0, 11840, 0, 16456, 0, 22746, 0, 31160, 0, 42492, 0, 57480, 0, 77462, 0, 103744, 0, 138310, 0, 183432, 0, 242210, 0, 318416]
def lf_Qs2 : P8Leaf := ⟨p8_Qs2, lit_Qs2,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 2, 0, 0, 0, 2, 0, 0⟩ p8_Qs2 lit_Qs2
    (by decide) (by decide) (by decide +kernel)⟩

def p8_W_s : Poly8 := [mkT 1 (-1) 1 2 1 (-1) (-3) 2 (-1) 0, mkT 2 0 0 (-1) 2 2 (-4) (-1) 2 2]
def lit_W_s : List ℤ := [1, 1, 3, 0, 0, 2, -1, -4, 0, 0, -3, 4, 8, 0, 0, 4, -9, -14, 0, 0, -6, 14, 24, 0, 0, 12, -21, -40, 0, 0, -22, 36, 63, 0, 0, 32, -58, -98, 0, 0, -45, 84, 150, 0, 0, 72, -123, -220, 0, 0, -111, 184, 318, 0, 0, 152, -267, -460, 0, 0, -210]
def lf_W_s : P8Leaf := ⟨p8_W_s, lit_W_s,
  matchesUpTo_of_clear_pos le_rfl ⟨1, 0, 1, 0, 1, 4, 1, 1⟩ p8_W_s lit_W_s
    (by decide) (by decide) (by decide +kernel)⟩

def p8_M2 : Poly8 := [mkT 1 0 0 0 3 0 3 (-1) (-1) 0]
def lit_M2 : List ℤ := [1, 0, 0, 0, 0, -3, 0, 0, 0, 0, -3, 0, 0, 0, 0, 15, 0, 0, 0, 0, -3, 0, 0, 0, 0, -18, 0, 0, 0, 0, 15, 0, 0, 0, 0, -24, 0, 0, 0, 0, -3, 0, 0, 0, 0, 69, 0, 0, 0, 0, -18, 0, 0, 0, 0, -36, 0, 0, 0, 0, 15]
def lf_M2 : P8Leaf := ⟨p8_M2, lit_M2,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 1, 1⟩ p8_M2 lit_M2
    (by decide) (by decide) (by decide +kernel)⟩

def p8_MT1 : Poly8 := [mkT 1 0 (-1) 0 (-1) 1 4 3 (-2) 1]
def lit_MT1 : List ℤ := [0, 1, 0, 1, 0, 2, 1, 2, 1, 4, 2, 3, 2, 5, 4, 5, 1, 9, 3, 8, 1, 8, 5, 9, 0, 10, 5, 10, 2, 9, 6, 14, -2, 15, 5, 16, 3, 11, 8, 17, 3, 18, 10, 17, 7, 17, 9, 21, 1, 21, 9, 21, 7, 15, 10, 21, 4, 20, 13, 21, 6]
def lf_MT1 : P8Leaf := ⟨p8_MT1, lit_MT1,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 1, 0, 1, 0, 0, 0, 2⟩ p8_MT1 lit_MT1
    (by decide) (by decide) (by decide +kernel)⟩

def p8_M4_15 : Poly8 := [mkT 1 1 0 3 7 0 0 (-3) 0 0]
def lit_M4_15 : List ℤ := [1, -1, -1, -3, 3, -3, 7, 8, 18, -16, -22, -19, -22, -21, 12, 124, 30, 11, -76, 72, -149, -40, 67, 201, -144, -328, -7, -150, 14, 19, 1081, 254, 73, -515, 181, -722, -504, 253, 476, -449, -1395, 154, -642, 405, 649, 3618, 699, 425, -1201, 455, -2752, -1229, 871, 761, -1970, -3361, 900, -2036, 977, 863, 9417]
def lf_M4_15 : P8Leaf := ⟨p8_M4_15, lit_M4_15,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 3, 0⟩ p8_M4_15 lit_M4_15
    (by decide) (by decide) (by decide +kernel)⟩

def p8_M4 : Poly8 := [mkT 1 (-2) 1 2 4 1 2 (-1) 1 3]
def lit_M4 : List ℤ := [0, 0, 0, 1, 2, 4, 6, 10, 12, 14, 16, 20, 22, 20, 24, 21, 18, 4, 7, 2, 0, -8, -2, -2, -24, -24, -32, -19, -44, -32, -43, -50, -84, -79, -74, -82, -62, -58, -54, -82, -70, -60, -53, -67, -6, -27, -40, -64, -10, -18, 2, 10, 66, 66, 10, 93, 66, 123, 111, 146, 134]
def lf_M4 : P8Leaf := ⟨p8_M4, lit_M4,
  matchesUpTo_of_clear_pos le_rfl ⟨2, 0, 0, 0, 0, 0, 1, 0⟩ p8_M4 lit_M4
    (by decide) (by decide) (by decide +kernel)⟩

def p8_E4 : Poly8 := [mkT 1 2 (-3) (-1) 0 2 0 0 0 0]
def lit_E4 : List ℤ := [1, -2, 2, -3, 5, -8, 10, -13, 20, -27, 34, -44, 59, -77, 96, -121, 157, -198, 243, -301, 377, -467, 567, -691, 849, -1033, 1242, -1495, 1807, -2171, 2586, -3081, 3680, -4375, 5168, -6104, 7218, -8505, 9975, -11692, 13714, -16038, 18688, -21762, 25342, -29445, 34114, -39492, 45711, -52807, 60863, -70093, 80691, -92744, 106393, -121953, 139725, -159862, 182607, -208427, 237770]
def lf_E4 : P8Leaf := ⟨p8_E4, lit_E4,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 3, 1, 0, 0, 0, 0, 0⟩ p8_E4 lit_E4
    (by decide) (by decide) (by decide +kernel)⟩

def p8_Pb0 : Poly8 := [mkT 1 0 2 0 0 (-1) 0 0 (-1) 0]
def lit_Pb0 : List ℤ := [1, 0, -2, 0, -1, 0, 3, 0, -1, 0, 1, 0, 2, 0, -3, 0, -2, 0, 3, 0, -3, 0, -1, 0, 5, 0, -4, 0, 0, 0, 6, 0, -5, 0, -1, 0, 10, 0, -9, 0, -2, 0, 11, 0, -9, 0, -4, 0, 12, 0, -13, 0, -4, 0, 18, 0, -15, 0, -1, 0, 22]
def lf_Pb0 : P8Leaf := ⟨p8_Pb0, lit_Pb0,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 1, 0, 0, 1⟩ p8_Pb0 lit_Pb0
    (by decide) (by decide) (by decide +kernel)⟩

def p8_Qb2 : Poly8 := [mkT 1 0 0 0 0 (-1) 2 0 (-1) 2]
def lit_Qb2 : List ℤ := [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, 0, 2, 0, 0, 0, -2, 0, 3, 0, -1, 0, -4, 0, 5, 0, -1, 0, -6, 0, 10, 0, -2, 0, -10, 0, 14, 0, -3, 0, -15, 0, 21, 0, -5, 0, -23, 0, 31, 0, -6, 0, -32, 0, 45, 0, -10, 0, -47]
def lf_Qb2 : P8Leaf := ⟨p8_Qb2, lit_Qb2,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 1, 0, 0, 1⟩ p8_Qb2 lit_Qb2
    (by decide) (by decide) (by decide +kernel)⟩

def p8_m0J : Poly8 := [mkT 1 0 0 0 (-1) 0 1 4 (-2) 0]
def lit_m0J : List ℤ := [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, -2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
def lf_m0J : P8Leaf := ⟨p8_m0J, lit_m0J,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 1, 0, 0, 0, 2⟩ p8_m0J lit_m0J
    (by decide) (by decide) (by decide +kernel)⟩

def p8_m1J : Poly8 := [mkT (-2) 0 0 0 1 0 (-1) (-2) 4 2]
def lit_m1J : List ℤ := [0, 0, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0, -2, 0, 0, 0]
def lf_m1J : P8Leaf := ⟨p8_m1J, lit_m1J,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 1, 2, 0⟩ p8_m1J lit_m1J
    (by decide) (by decide) (by decide +kernel)⟩

def p8_m2J : Poly8 := [mkT (-1) 0 0 0 0 0 0 1 1 0]
def lit_m2J : List ℤ := [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def lf_m2J : P8Leaf := ⟨p8_m2J, lit_m2J,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ p8_m2J lit_m2J
    (by decide) (by decide) (by decide +kernel)⟩

def p8_preAM4_0 : Poly8 := [mkT 1 (-2) (-3) 2 4 4 (-5) (-1) 7 0]
def lit_preAM4_0 : List ℤ := [1, 2, 8, 14, 40, 64, 147, 222, 457, 662, 1255, 1772, 3179, 4396, 7531, 10259, 16945, 22774, 36457, 48482, 75596, 99587, 151769, 198361, 296325, 384543, 564361, 727783, 1051367, 1348055, 1919895, 2448927, 3443215, 4370993, 6074051, 7676730, 10554227, 13284057, 18084412, 22674427, 30589289, 38214169, 51121954, 63647015, 84483681, 104841860, 138156847, 170921887, 223710916, 275954583, 358893771, 441468448, 570738148, 700172985, 900129471, 1101428430, 1408506287, 1719238883, 2187606741, 2663873276, 3373607424]
def lf_preAM4_0 : P8Leaf := ⟨p8_preAM4_0, lit_preAM4_0,
  matchesUpTo_of_clear_pos le_rfl ⟨2, 3, 0, 0, 0, 5, 1, 0⟩ p8_preAM4_0 lit_preAM4_0
    (by decide) (by decide) (by decide +kernel)⟩

def p8_Nxi : Poly8 := [mkT 3 0 0 1 1 1 1 0 0 1, mkT 2 0 3 0 0 (-1) 3 0 (-1) 0, mkT 1 3 0 (-1) 3 0 0 (-1) 0 0]
def lit_Nxi : List ℤ := [3, 0, -6, 6, -6, -3, 18, -12, -24, 18, -3, -6, 48, -6, -24, 3, -48, -6, 84, -24, -9, 24, -42, -18, 108, 0, -54, 60, -84, -30, 21, -12, -90, 42, -78, 0, 228, -18, -72, 54, -21, -48, 156, -42, -126, 15, -90, -42, 234, -24, -6, 78, -138, -42, 288, -6, -168, 72, -102, -42, 45]
def lf_Nxi : P8Leaf := ⟨p8_Nxi, lit_Nxi,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 1, 0, 1, 0, 1, 1⟩ p8_Nxi lit_Nxi
    (by decide) (by decide) (by decide +kernel)⟩

def p8_NP1 : Poly8 := [mkT (-1) 0 0 0 3 0 3 (-1) (-1) 0, mkT (-2) 0 3 0 0 (-1) 3 0 (-1) 0]
def lit_NP1 : List ℤ := [-3, 0, 6, 0, 0, 3, -12, 0, 6, 0, 9, 0, -18, 0, 12, -15, 36, 0, -30, 0, 3, 0, 0, 0, -48, 18, 12, 0, 36, 0, -27, 0, 42, 0, 36, 24, -108, 0, 48, 0, 9, 0, -60, 0, 72, -69, 36, 0, -126, 0, 24, 0, 72, 0, -120, 36, 84, 0, 36, 0, -33]
def lf_NP1 : P8Leaf := ⟨p8_NP1, lit_NP1,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 1, 0, 1, 1⟩ p8_NP1 lit_NP1
    (by decide) (by decide) (by decide +kernel)⟩

def p8_ND1 : Poly8 := [mkT 3 0 0 1 1 1 1 0 0 1, mkT (-12) 0 1 0 0 1 1 0 1 2, mkT (-4) 0 3 0 0 (-1) 3 0 (-1) 0, mkT 1 3 0 (-1) 3 0 0 (-1) 0 0]
def lit_ND1 : List ℤ := [-3, 0, 0, 6, 6, -3, -6, -12, 6, 18, 3, -6, -18, -6, 12, 3, 24, -6, -18, -24, 3, 24, 6, -18, -48, 0, 6, 60, 24, -30, -3, -12, 48, 42, 6, 0, -84, -18, 24, 54, 9, -48, -24, -42, 42, 15, 18, -42, -108, -24, 0, 78, 54, -42, -60, -6, 84, 72, 30, -42, -21]
def lf_ND1 : P8Leaf := ⟨p8_ND1, lit_ND1,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 1, 0, 1, 0, 1, 1⟩ p8_ND1 lit_ND1
    (by decide) (by decide) (by decide +kernel)⟩

def p8_NPt : Poly8 := [mkT 3 (-1) 0 5 5 0 0 (-1) 0 1, mkT (-27) 0 0 4 0 0 0 4 0 3, mkT 1 1 0 3 7 0 0 (-3) 0 0, mkT (-3) 2 0 2 2 0 0 2 0 2]
def lit_NPt : List ℤ := [1, 2, -1, -18, 0, -3, 76, -10, -18, -55, -7, 71, -196, 27, -6, 244, -9, 47, 188, 48, -239, -292, -11, -195, -171, -253, 299, 231, 320, 271, 781, -142, 505, -797, 175, -992, -1059, 385, -136, 175, -1440, 568, -444, 561, 307, 3948, 483, 353, 245, 578, -2752, -1853, 427, 545, -3413, -3031, 1170, -3644, 1343, 1457, 9972]
def lf_NPt : P8Leaf := ⟨p8_NPt, lit_NPt,
  matchesUpTo_of_clear_pos le_rfl ⟨1, 0, 0, 0, 0, 0, 3, 0⟩ p8_NPt lit_NPt
    (by decide) (by decide) (by decide +kernel)⟩

def p8_NQt : Poly8 := [mkT (-5) (-1) 0 5 5 0 0 (-1) 0 1, mkT 45 0 0 4 0 0 0 4 0 3, mkT 3 1 0 3 7 0 0 (-3) 0 0, mkT 13 2 0 2 2 0 0 2 0 2, mkT (-2) 5 0 5 (-1) 0 0 (-1) 0 0]
def lit_NQt : List ℤ := [1, 2, -5, -10, -14, 51, 56, -90, -60, -117, 409, 49, -360, -235, -378, 1392, -293, -455, -410, -400, 2873, -1084, -925, -1305, -1665, 5201, -1631, -1495, -1680, -1495, 11303, -3306, -2455, -3715, -3883, 13844, -5731, -3905, -5120, -4743, 23610, -5656, -7620, -6565, -8443, 35524, -8691, -8405, -11025, -9494, 46234, -13099, -13775, -13265, -18271, 54607, -15330, -19860, -17075, -16145, 94816]
def lf_NQt : P8Leaf := ⟨p8_NQt, lit_NQt,
  matchesUpTo_of_clear_pos le_rfl ⟨1, 0, 0, 1, 0, 0, 3, 0⟩ p8_NQt lit_NQt
    (by decide) (by decide) (by decide +kernel)⟩

def p8_NP2 : Poly8 := [mkT 1 0 0 0 3 0 3 (-1) (-1) 0, mkT (-9) 0 0 1 1 1 1 0 0 1, mkT 36 0 1 0 0 1 1 0 1 2, mkT 6 0 3 0 0 (-1) 3 0 (-1) 0, mkT (-1) 3 0 (-1) 3 0 0 (-1) 0 0]
def lit_NP2 : List ℤ := [6, -6, 18, -6, -24, 0, 0, 24, -36, -24, 6, 18, 48, 6, -36, 18, -6, -18, 72, 24, -18, -12, -90, 18, 126, -24, -54, -60, -48, 54, 6, -12, -90, -54, 18, -36, 174, 42, 0, -66, -48, 36, 72, 42, -54, 54, -54, 18, 174, 18, 0, -90, -102, 90, 162, -18, -180, -48, -126, 54, 72]
def lf_NP2 : P8Leaf := ⟨p8_NP2, lit_NP2,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 1, 0, 1, 0, 1, 1⟩ p8_NP2 lit_NP2
    (by decide) (by decide) (by decide +kernel)⟩

def p8_ND2 : Poly8 := [mkT 24 (-2) 0 4 4 0 0 (-2) 0 0, mkT (-18) (-1) (-1) 3 0 3 0 0 0 1, mkT (-126) (-1) 0 3 (-1) 0 0 3 0 2, mkT (-180) 0 (-1) 0 0 3 (-1) 0 3 4, mkT 25 0 0 0 3 0 3 (-1) (-1) 0, mkT (-15) 0 0 1 1 1 1 0 0 1, mkT (-84) 0 1 0 0 1 1 0 1 2, mkT (-26) 0 3 0 0 (-1) 3 0 (-1) 0, mkT (-48) 1 0 1 1 0 0 1 0 1, mkT (-5) 3 0 (-1) 3 0 0 (-1) 0 0]
def lit_ND2 : List ℤ := [18, -18, 18, -18, 0, 72, -180, 0, 0, -72, 558, -18, -504, -54, -36, 342, 54, -126, -684, -72, 1530, -108, -54, -90, -1098, 432, -18, -180, 72, -54, 630, -180, 126, -234, 54, 540, -1998, -90, 0, -270, 3420, -180, -1440, -162, 54, 1098, -18, -234, -2430, -234, 3348, -342, 54, -90, -2286, 882, 108, -288, -90, -198, 1296]
def lf_ND2 : P8Leaf := ⟨p8_ND2, lit_ND2,
  matchesUpTo_of_clear_pos le_rfl ⟨2, 1, 1, 1, 1, 1, 2, 1⟩ p8_ND2 lit_ND2
    (by decide) (by decide) (by decide +kernel)⟩

def p8_NPA : Poly8 := [mkT (-9) (-3) (-1) 7 4 3 0 (-2) 0 1, mkT (-54) (-2) (-2) 6 0 6 0 0 0 2, mkT (-54) (-2) (-1) 6 (-1) 3 0 3 0 3, mkT (-3) (-2) 0 5 5 1 1 (-2) 0 1, mkT 108 (-1) (-2) 3 0 6 (-1) 0 3 5, mkT 144 (-1) (-1) 4 1 4 1 0 0 2, mkT 72 (-1) 0 3 0 4 1 0 1 3, mkT (-108) (-1) 0 4 0 1 1 3 0 3, mkT 540 0 (-1) 1 1 4 0 0 3 5, mkT (-36) 0 (-1) 4 1 3 0 1 0 2, mkT 10 0 0 1 4 1 4 (-1) (-1) 1, mkT 144 0 1 1 1 2 2 0 1 3, mkT 4 0 3 1 1 0 4 0 (-1) 1, mkT (-27) 1 0 2 2 1 1 1 0 2, mkT (-2) 3 0 0 4 1 1 (-1) 0 1]
def lit_NPA : List ℤ := [0, 0, 0, 0, -300, -525, -1500, -2325, -4950, -6150, -10425, -11625, -18375, -18225, -27600, -26700, -40725, -37725, -56925, -51450, -77400, -68475, -100575, -87450, -132450, -115725, -167775, -144000, -215700, -183975, -258300, -221850, -326775, -275325, -379575, -327375, -464775, -387675, -525000, -455325, -637125, -530100, -716550, -611100, -842325, -692775, -936375, -788100, -1096050, -893700, -1202925, -999825, -1379925, -1125225, -1510575, -1258575, -1738350, -1405950, -1865775, -1543725, -2118450]
def lf_NPA : P8Leaf := ⟨p8_NPA, lit_NPA,
  matchesUpTo_of_clear_pos le_rfl ⟨3, 2, 0, 1, 0, 1, 2, 1⟩ p8_NPA lit_NPA
    (by decide) (by decide) (by decide +kernel)⟩

def p8_NQA : Poly8 := [mkT 423 (-3) (-1) 7 4 3 0 (-2) 0 1, mkT (-1350) (-2) (-2) 6 0 6 0 0 0 2, mkT 2700 (-2) (-1) 6 (-1) 3 0 3 0 3, mkT 141 (-2) 0 5 5 1 1 (-2) 0 1, mkT (-13500) (-1) (-2) 3 0 6 (-1) 0 3 5, mkT (-333) (-1) (-1) 4 1 4 1 0 0 2, mkT (-3600) (-1) 0 3 0 4 1 0 1 3, mkT 801 (-1) 0 4 0 1 1 3 0 3, mkT (-8370) 0 (-1) 1 1 4 0 0 3 5, mkT (-900) 0 (-1) 4 1 3 0 1 0 2, mkT (-470) 0 0 1 4 1 4 (-1) (-1) 1, mkT 615 0 0 2 2 2 2 0 0 2, mkT (-1668) 0 1 1 1 2 2 0 1 3, mkT (-188) 0 3 1 1 0 4 0 (-1) 1, mkT 699 1 0 2 2 1 1 1 0 2, mkT 94 3 0 0 4 1 1 (-1) 0 1]
def lit_NQA : List ℤ := [0, 0, 0, 0, 0, -675, -1350, -3375, -5400, -9450, -10125, -14175, -12825, -16875, -13500, -27000, -29025, -49275, -53325, -85050, -72900, -93825, -81675, -112050, -76950, -130275, -130275, -189000, -162000, -263925, -238950, -284850, -236925, -343575, -254475, -353025, -348975, -509625, -432000, -659475, -586575, -696600, -554850, -804600, -566325, -760725, -737775, -1053000, -780300, -1204200, -1141425, -1291275, -982125, -1466775, -1109025, -1325025, -1251450, -1880550, -1474875, -2149875, -2006100]
def lf_NQA : P8Leaf := ⟨p8_NQA, lit_NQA,
  matchesUpTo_of_clear_pos le_rfl ⟨3, 2, 0, 1, 0, 1, 2, 1⟩ p8_NQA lit_NQA
    (by decide) (by decide) (by decide +kernel)⟩

def p8_g0d : Poly8 := [mkT (-8) 0 0 0 0 2 (-4) 1 3 6, mkT 8 0 0 0 1 (-2) 3 (-2) 2 5, mkT (-64) 0 1 0 1 (-3) (-2) (-2) 7 9, mkT 2 0 2 0 (-1) (-2) 3 4 (-4) 1, mkT (-8) 0 2 0 0 0 (-2) 1 1 4, mkT 128 0 2 0 1 (-4) (-7) (-2) 12 13, mkT (-8) 0 3 0 (-1) (-3) (-2) 4 1 5, mkT 2 0 4 0 0 (-2) 0 1 (-1) 2, mkT (-16) 0 4 0 1 0 (-5) (-2) 4 5, mkT (-16) 0 5 0 0 (-3) (-5) 1 4 6, mkT (-2) 0 6 0 0 (-4) 2 1 (-3) 0, mkT (-16) 0 6 0 1 (-2) (-3) (-2) 2 3, mkT 8 0 7 0 0 (-5) (-3) 1 2 4, mkT 4 0 8 0 1 (-4) (-1) (-2) 0 1, mkT (-32) 0 9 0 1 (-5) (-6) (-2) 5 5]
def lit_g0d : List ℤ := [-2, 6, 14, -52, -26, 126, -90, 256, 372, -1566, -240, 1358, -1218, 4642, 3136, -11276, -1388, 3568, -7536, 19172, 16106, -36866, -5684, 28262, -27398, 28936, 52464, -116788, -28218, 114310, -57882, 49690, 146502, -217402, -100110, 215160, -123344, -27742, 301792, -308014, -185046, 466054, -188196, 18494, 526948, -685728, -376362, 539324, -456634, 311694, 1116192, -1116068, -447948, 1264680, -1139228, 298486, 2012292, -2919752, -981186, 2893936, -1965150]
def lf_g0d : P8Leaf := ⟨p8_g0d, lit_g0d,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 1, 5, 7, 2, 4⟩ p8_g0d lit_g0d
    (by decide) (by decide) (by decide +kernel)⟩

def p8_g1c : Poly8 := [mkT 12 0 2 0 (-1) 1 (-3) 4 (-1) 5, mkT 2 0 2 0 0 (-3) 4 1 (-2) 4, mkT 12 0 2 0 1 (-1) (-1) (-2) 3 7, mkT (-16) 0 3 0 0 (-4) (-1) 1 3 8, mkT (-48) 0 3 0 1 (-2) (-6) (-2) 8 11, mkT 12 0 4 0 (-1) (-1) (-1) 4 (-3) 3, mkT 32 0 4 0 0 (-5) (-6) 1 8 12, mkT (-4) 0 6 0 (-1) (-3) 1 4 (-5) 1, mkT (-4) 0 6 0 0 (-1) (-4) 1 0 4, mkT 28 0 7 0 (-1) (-4) (-4) 4 0 5, mkT (-4) 0 8 0 0 (-3) (-2) 1 (-2) 2, mkT (-4) 0 11 0 0 (-6) (-5) 1 1 4]
def lit_g1c : List ℤ := [0, -4, -4, 36, 26, -44, -20, -236, -206, 656, 542, 40, 106, -2104, -2398, 2636, 3446, 116, 1446, -4170, -11026, 8796, 14896, -9002, 40, -6294, -34708, 24970, 56478, -18010, -12334, -2866, -89576, 13630, 141998, -28386, -49056, 22412, -157724, 26400, 305788, -8868, -146986, -82570, -329288, 38850, 605152, 114740, -171304, -161596, -675202, 162732, 1080848, -43310, -349276, -408122, -1404740, 568756, 2418684, 86014, -605946]
def lf_g1c : P8Leaf := ⟨p8_g1c, lit_g1c,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 1, 6, 6, 2, 5⟩ p8_g1c lit_g1c
    (by decide) (by decide) (by decide +kernel)⟩

def p8_g2d : Poly8 := [mkT (-18) 0 2 0 (-1) (-2) 3 4 (-4) 1, mkT 4 0 2 0 0 0 (-2) 1 1 4, mkT 72 0 3 0 (-1) (-3) (-2) 4 1 5, mkT (-2) 0 4 0 0 (-2) 0 1 (-1) 2, mkT 2 0 6 0 0 (-4) 2 1 (-3) 0, mkT 8 0 6 0 1 (-2) (-3) (-2) 2 3, mkT (-16) 0 7 0 0 (-5) (-3) 1 2 4, mkT 4 0 8 0 1 (-4) (-1) (-2) 0 1]
def lit_g2d : List ℤ := [2, -14, -14, 12, 14, 122, 106, -200, -296, -258, -32, 834, 1126, -370, -1504, -964, -476, 1904, 3944, -1296, -5546, -2030, 548, 5366, 11430, -1968, -17592, -7448, 2190, 11658, 26906, -1962, -38782, -17902, 8814, 29184, 54160, -7322, -87848, -42970, 18830, 68122, 121708, -14954, -177688, -89424, 30898, 134852, 237482, -33642, -357920, -170732, 78052, 271716, 470644, -62198, -693660, -345404, 137626, 507292, 857566]
def lf_g2d : P8Leaf := ⟨p8_g2d, lit_g2d,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 1, 5, 3, 2, 4⟩ p8_g2d lit_g2d
    (by decide) (by decide) (by decide +kernel)⟩

def p8_g3c : Poly8 := [mkT 8 0 0 0 0 (-1) 2 1 0 6, mkT (-8) 0 0 0 1 1 (-3) (-2) 5 9, mkT (-32) 0 1 0 0 (-2) (-3) 1 5 10, mkT (-2) 0 2 0 0 (-3) 4 1 (-2) 4, mkT (-12) 0 2 0 1 (-1) (-1) (-2) 3 7, mkT 8 0 3 0 0 (-4) (-1) 1 3 8, mkT (-8) 0 4 0 (-1) (-1) (-1) 4 (-3) 3, mkT 24 0 4 0 1 (-3) 1 (-2) 1 5, mkT (-112) 0 5 0 1 (-4) (-4) (-2) 6 9, mkT (-4) 0 6 0 (-1) (-3) 1 4 (-5) 1]
def lit_g3c : List ℤ := [0, -4, 0, 16, -2, 20, 8, -176, 26, 72, -94, 796, 90, -1188, 282, -1080, -1082, 4268, 882, -3466, 2230, -2868, -5460, 11630, 2644, -14038, 6536, -2774, -14950, 30594, 11202, -32678, 13280, -6138, -39418, 54418, 24780, -64740, 32532, -1600, -75944, 114672, 47374, -135122, 62124, -23126, -161160, 225336, 93408, -243680, 148982, -25256, -318492, 416502, 158580, -489682, 281596, -36092, -596972, 763838, 315630]
def lf_g3c : P8Leaf := ⟨p8_g3c, lit_g3c,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 1, 4, 4, 2, 5⟩ p8_g3c lit_g3c
    (by decide) (by decide) (by decide +kernel)⟩

def p8_C_Nxi : Poly8 := [mkT 1 0 0 0 (-1) 0 (-1) 3 3 2]
def lit_C_Nxi : List ℤ := [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 3, 0, 0, 0, 0, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, 9, 0, 0, 0, 0, 6, 0, 0, 0, 0, 12, 0, 0, 0, 0, 3, 0, 0, 0]
def lf_C_Nxi : P8Leaf := ⟨p8_C_Nxi, lit_C_Nxi,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 1, 0, 1, 0, 0⟩ p8_C_Nxi lit_C_Nxi
    (by decide) (by decide) (by decide +kernel)⟩

def p8_C_T1a : Poly8 := [mkT 1 0 0 1 1 1 1 0 0 1]
def lit_C_T1a : List ℤ := [0, 1, 0, 0, -1, 0, -1, -2, 0, 1, 1, -2, 2, 0, 2, -1, 3, 4, 0, 0, -2, -2, -2, 0, -1, 1, -2, 0, -2, -4, 0, 4, -4, 2, -2, 2, -1, -4, 4, 2, 1, 2, 2, 0, 6, 0, 0, 4, -2, 1, 0, 2, 4, -8, -1, -2, 2, -4, 2, -2, 1]
def lf_C_T1a : P8Leaf := ⟨p8_C_T1a, lit_C_T1a,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ p8_C_T1a lit_C_T1a
    (by decide) (by decide) (by decide +kernel)⟩

def p8_C_T1b : Poly8 := [mkT 1 2 1 0 0 1 5 2 (-3) 0]
def lit_C_T1b : List ℤ := [1, -2, -2, 4, 1, 2, -3, -2, 1, -8, 0, 8, 11, -8, 2, -16, 8, 14, -17, 36, -32, 16, -13, -44, -4, 26, 31, -26, 44, -42, 110, -96, -28, 128, -85, 80, -146, -28, 44, -20, -71, 20, 50, 28, 223, -286, 161, 152, -214, 122, -303, 296, 105, -338, -6, 118, 94, -138, -1, -344, 641]
def lf_C_T1b : P8Leaf := ⟨p8_C_T1b, lit_C_T1b,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 0, 3⟩ p8_C_T1b lit_C_T1b
    (by decide) (by decide) (by decide +kernel)⟩

def p8_C_F2_4 : Poly8 := [mkT 1 0 (-1) 0 0 3 (-1) 0 3 4]
def lit_C_F2_4 : List ℤ := [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 2, 0, 2, 0, 3, 0, 2, 0, 1, 0, 4, 0, 5, 0, 4, 0, 6, 0, 1, 0, 8, 0, 4, 0, 7, 0, 4, 0, 2, 0, 6, 0, 8, 0, 6, 0, 12, 0, 0, 0, 10, 0, 7, 0, 14, 0, 8, 0, 2]
def lf_C_F2_4 : P8Leaf := ⟨p8_C_F2_4, lit_C_F2_4,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 1, 0, 0, 0, 1, 0, 0⟩ p8_C_F2_4 lit_C_F2_4
    (by decide) (by decide) (by decide +kernel)⟩

def p8_C_F2_2 : Poly8 := [mkT 1 0 (-1) 0 0 3 (-1) 0 3 2]
def lit_C_F2_2 : List ℤ := [0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 2, 0, 2, 0, 3, 0, 2, 0, 1, 0, 4, 0, 5, 0, 4, 0, 6, 0, 1, 0, 8, 0, 4, 0, 7, 0, 4, 0, 2, 0, 6, 0, 8, 0, 6, 0, 12, 0, 0, 0, 10, 0, 7, 0, 14, 0, 8, 0, 2, 0, 8]
def lf_C_F2_2 : P8Leaf := ⟨p8_C_F2_2, lit_C_F2_2,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 1, 0, 0, 0, 1, 0, 0⟩ p8_C_F2_2 lit_C_F2_2
    (by decide) (by decide) (by decide +kernel)⟩

def p8_C_F2_1 : Poly8 := [mkT 1 0 (-1) 0 0 3 (-1) 0 3 1]
def lit_C_F2_1 : List ℤ := [0, 1, 0, 1, 0, 2, 0, 0, 0, 2, 0, 2, 0, 3, 0, 2, 0, 1, 0, 4, 0, 5, 0, 4, 0, 6, 0, 1, 0, 8, 0, 4, 0, 7, 0, 4, 0, 2, 0, 6, 0, 8, 0, 6, 0, 12, 0, 0, 0, 10, 0, 7, 0, 14, 0, 8, 0, 2, 0, 8, 0]
def lf_C_F2_1 : P8Leaf := ⟨p8_C_F2_1, lit_C_F2_1,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 1, 0, 0, 0, 1, 0, 0⟩ p8_C_F2_1 lit_C_F2_1
    (by decide) (by decide) (by decide +kernel)⟩

def p8_C_FEa : Poly8 := [mkT 1 (-3) (-1) 3 8 4 4 (-2) (-1) 0]
def lit_C_FEa : List ℤ := [1, 3, 10, 22, 53, 98, 190, 312, 541, 819, 1298, 1858, 2784, 3805, 5400, 7128, 9734, 12454, 16386, 20556, 26369, 32447, 40556, 49352, 60539, 72628, 87416, 104206, 123764, 145812, 170794, 200128, 231881, 268514, 308040, 355182, 404294, 461223, 521588, 592876, 666070, 749759, 839042, 942272, 1049055, 1168261, 1297326, 1441336, 1591916, 1755451, 1935862, 2131438, 2339064, 2559927, 2805416, 3065588, 3342443, 3635377, 3960384, 4303580, 4667428]
def lf_C_FEa : P8Leaf := ⟨p8_C_FEa, lit_C_FEa,
  matchesUpTo_of_clear_pos le_rfl ⟨3, 1, 0, 0, 0, 0, 2, 1⟩ p8_C_FEa lit_C_FEa
    (by decide) (by decide) (by decide +kernel)⟩

def p8_C_FEb : Poly8 := [mkT 1 0 1 0 0 1 1 0 1 2]
def lit_C_FEb : List ℤ := [0, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 0, 0, 3, 0, 1, 0, -1, 0, -4, 0, 1, 0, -2, 0, 0, 0, -1, 0, -1, 0, 2, 0, -1, 0, 4, 0, -1, 0, 0, 0, 4, 0, 0, 0, -3, 0, 1, 0, 2, 0, -1, 0, 0, 0, -2, 0, 1]
def lf_C_FEb : P8Leaf := ⟨p8_C_FEb, lit_C_FEb,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ p8_C_FEb lit_C_FEb
    (by decide) (by decide) (by decide +kernel)⟩

def p8_C_FA0 : Poly8 := [mkT 1 0 3 1 4 0 7 (-1) (-2) 0]
def lit_C_FA0 : List ℤ := [1, 0, -3, -1, 0, -1, 4, 12, 7, -5, -17, -16, 3, -7, 20, 30, -20, -66, -45, 25, 79, 154, 99, 80, -185, -224, -69, -68, 107, 45, -23, -478, -295, -140, 605, 713, 677, 1192, -319, -500, -895, -22, -417, -312, -495, -903, -1379, -2546, 1444, 810, 3050, 3394, 2500, 860, -1745, -616, -907, -832, -2543, 1120, -3705]
def lf_C_FA0 : P8Leaf := ⟨p8_C_FA0, lit_C_FA0,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 1, 2⟩ p8_C_FA0 lit_C_FA0
    (by decide) (by decide) (by decide +kernel)⟩

def p8_C_FA1 : Poly8 := [mkT 1 0 3 1 4 0 7 (-1) (-2) 1]
def lit_C_FA1 : List ℤ := [0, 1, 0, -3, -1, 0, -1, 4, 12, 7, -5, -17, -16, 3, -7, 20, 30, -20, -66, -45, 25, 79, 154, 99, 80, -185, -224, -69, -68, 107, 45, -23, -478, -295, -140, 605, 713, 677, 1192, -319, -500, -895, -22, -417, -312, -495, -903, -1379, -2546, 1444, 810, 3050, 3394, 2500, 860, -1745, -616, -907, -832, -2543, 1120]
def lf_C_FA1 : P8Leaf := ⟨p8_C_FA1, lit_C_FA1,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 1, 2⟩ p8_C_FA1 lit_C_FA1
    (by decide) (by decide) (by decide +kernel)⟩

end LostNotebook.MockTheta.TenthOrder
