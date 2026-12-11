/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.QPochhammer

/-!
# Kernel-Computable Truncated `ℤ⟦X⟧` Evaluation Engine (`ZTrunc`)

Lightweight list-based truncated integer power-series arithmetic (`MatchesUpTo B f p`)
for instant, kernel-verified (`decide`) low-order coefficient checks in Sturm-bound proofs
without `native_decide`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook

namespace LostNotebook.Wave3.SturmModular

/-- Truncated integer power series `∑_{i=0}^B c_i q^i` stored as a `List ℤ`. -/
abbrev ZTrunc := List ℤ

def ztCoeff (p : ZTrunc) (i : ℕ) : ℤ := p.getD i 0

/-- `MatchesUpTo B f p` asserts `f.coeff i = ztCoeff p i` for all `i ≤ B`. -/
def MatchesUpTo (B : ℕ) (f : ℤ⟦X⟧) (p : ZTrunc) : Prop :=
  ∀ i ≤ B, f.coeff i = ztCoeff p i

def ztOfFn (B : ℕ) (f : ℕ → ℤ) : ZTrunc := List.ofFn fun i : Fin (B + 1) ↦ f i.1

lemma ztCoeff_ztOfFn (B : ℕ) (f : ℕ → ℤ) {i : ℕ} (hi : i ≤ B) :
    ztCoeff (ztOfFn B f) i = f i := by
  have hi' : i < B + 1 := Nat.lt_succ_of_le hi
  simp only [ztCoeff, ztOfFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi',
    Option.getD_some]

def ztConst (B : ℕ) (c : ℤ) : ZTrunc := ztOfFn B fun i ↦ if i = 0 then c else 0
def ztAdd (B : ℕ) (p q : ZTrunc) : ZTrunc := ztOfFn B fun i ↦ ztCoeff p i + ztCoeff q i
def ztSub (B : ℕ) (p q : ZTrunc) : ZTrunc := ztOfFn B fun i ↦ ztCoeff p i - ztCoeff q i
def ztSmul (B : ℕ) (c : ℤ) (p : ZTrunc) : ZTrunc := ztOfFn B fun i ↦ c * ztCoeff p i
def ztShift (B k : ℕ) (p : ZTrunc) : ZTrunc :=
  ztOfFn B fun i ↦ if k ≤ i then ztCoeff p (i - k) else 0
def ztScale (B k : ℕ) (p : ZTrunc) : ZTrunc :=
  ztOfFn B fun i ↦ if i % k = 0 then ztCoeff p (i / k) else 0
def ztMul (B : ℕ) (p q : ZTrunc) : ZTrunc :=
  ztOfFn B fun i ↦ ((List.range (i + 1)).map fun j ↦ ztCoeff p j * ztCoeff q (i - j)).foldl (· + ·) 0

def ztPow (B : ℕ) (p : ZTrunc) : ℕ → ZTrunc
  | 0 => ztConst B 1
  | n + 1 => ztMul B (ztPow B p n) p

def ztMulOneSubPow (B m : ℕ) (p : ZTrunc) : ZTrunc :=
  ztOfFn B fun i ↦ ztCoeff p i - if m ≤ i then ztCoeff p (i - m) else 0

def ztEulerProdPow (B k : ℕ) : ZTrunc :=
  (List.range (B / k + 1)).foldl (fun acc j ↦ ztMulOneSubPow B (k * (j + 1)) acc) (ztConst B 1)

def ztInvUnitAux (p : ZTrunc) : ℕ → ZTrunc
  | 0 => [1]
  | n + 1 =>
    let q := ztInvUnitAux p n
    let c := -((List.range (n + 1)).map fun j ↦ ztCoeff q j * ztCoeff p (n + 1 - j)).foldl (· + ·) 0
    q ++ [c]

def ztInvUnit (B : ℕ) (p : ZTrunc) : ZTrunc := ztInvUnitAux p B

lemma foldl_add_eq_sum {α : Type*} (l : List α) (g : α → ℤ) (init : ℤ) :
    (l.map g).foldl (· + ·) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl_cons, List.sum_cons, ih, add_assoc]

lemma list_range_map_sum (n : ℕ) (g : ℕ → ℤ) :
    ((List.range n).map g).foldl (· + ·) 0 = ∑ j ∈ Finset.range n, g j := by
  rw [foldl_add_eq_sum, zero_add]
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]

lemma matchesUpTo_const {B : ℕ} (c : ℤ) : MatchesUpTo B (PowerSeries.C c) (ztConst B c) := fun i hi ↦ by
  rw [ztConst, ztCoeff_ztOfFn B _ hi, PowerSeries.coeff_C]

lemma matchesUpTo_one {B : ℕ} : MatchesUpTo B (1 : ℤ⟦X⟧) (ztConst B 1) := by
  simpa using matchesUpTo_const (B := B) 1

lemma matchesUpTo_add {B : ℕ} {f g : ℤ⟦X⟧} {p q : ZTrunc}
    (hf : MatchesUpTo B f p) (hg : MatchesUpTo B g q) : MatchesUpTo B (f + g) (ztAdd B p q) := fun i hi ↦ by
  rw [ztAdd, ztCoeff_ztOfFn B _ hi, map_add, hf i hi, hg i hi]

lemma matchesUpTo_sub {B : ℕ} {f g : ℤ⟦X⟧} {p q : ZTrunc}
    (hf : MatchesUpTo B f p) (hg : MatchesUpTo B g q) : MatchesUpTo B (f - g) (ztSub B p q) := fun i hi ↦ by
  rw [ztSub, ztCoeff_ztOfFn B _ hi, map_sub, hf i hi, hg i hi]

lemma matchesUpTo_smul {B : ℕ} (c : ℤ) {f : ℤ⟦X⟧} {p : ZTrunc} (hf : MatchesUpTo B f p) :
    MatchesUpTo B (c • f) (ztSmul B c p) := fun i hi ↦ by
  rw [ztSmul, ztCoeff_ztOfFn B _ hi, map_zsmul, zsmul_eq_mul, Int.cast_id, hf i hi]

lemma matchesUpTo_intCast_mul {B : ℕ} (c : ℤ) {f : ℤ⟦X⟧} {p : ZTrunc} (hf : MatchesUpTo B f p) :
    MatchesUpTo B ((c : ℤ⟦X⟧) * f) (ztSmul B c p) := by
  simpa [zsmul_eq_mul] using matchesUpTo_smul c hf

lemma matchesUpTo_X_pow_mul {B k : ℕ} {f : ℤ⟦X⟧} {p : ZTrunc} (hf : MatchesUpTo B f p) :
    MatchesUpTo B ((X : ℤ⟦X⟧) ^ k * f) (ztShift B k p) := fun i hi ↦ by
  rw [ztShift, ztCoeff_ztOfFn B _ hi, PowerSeries.coeff_X_pow_mul']
  split_ifs with h <;> [exact hf (i - k) (by omega); rfl]

lemma matchesUpTo_expand {B k : ℕ} (hk : k ≠ 0) {f : ℤ⟦X⟧} {p : ZTrunc} (hf : MatchesUpTo B f p) :
    MatchesUpTo B (f.expand k hk) (ztScale B k p) := fun i hi ↦ by
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  rw [ztScale, ztCoeff_ztOfFn B _ hi]
  by_cases hd : k ∣ i
  · obtain ⟨m, rfl⟩ := hd
    rw [ite_eq_left (Nat.mul_mod_right k m), PowerSeries.coeff_expand_mul,
      Nat.mul_div_cancel_left m hkpos, hf m (by nlinarith)]
  · rw [ite_eq_right (fun h ↦ hd (Nat.dvd_of_mod_eq_zero h)),
      PowerSeries.coeff_expand_of_not_dvd k hk _ hd]

lemma matchesUpTo_mul {B : ℕ} {f g : ℤ⟦X⟧} {p q : ZTrunc}
    (hf : MatchesUpTo B f p) (hg : MatchesUpTo B g q) : MatchesUpTo B (f * g) (ztMul B p q) := fun i hi ↦ by
  rw [ztMul, ztCoeff_ztOfFn B _ hi, list_range_map_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j m ↦ f.coeff j * g.coeff m) i]
  exact Finset.sum_congr rfl fun j hj ↦ by
    have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hf j (hj'.trans hi), hg (i - j) (by omega)]

lemma matchesUpTo_pow {B : ℕ} {f : ℤ⟦X⟧} {p : ZTrunc} (hf : MatchesUpTo B f p) (e : ℕ) :
    MatchesUpTo B (f ^ e) (ztPow B p e) := by
  induction e with
  | zero => simpa [ztPow] using matchesUpTo_const (B := B) 1
  | succ e ih => rw [pow_succ, ztPow]; exact matchesUpTo_mul ih hf

lemma matchesUpTo_mul_one_sub_pow {B m : ℕ} {f : ℤ⟦X⟧} {p : ZTrunc} (hf : MatchesUpTo B f p) :
    MatchesUpTo B (f * (1 - (X : ℤ⟦X⟧) ^ m)) (ztMulOneSubPow B m p) := fun i hi ↦ by
  rw [ztMulOneSubPow, ztCoeff_ztOfFn B _ hi, mul_sub, mul_one, map_sub, mul_comm f,
    PowerSeries.coeff_X_pow_mul', hf i hi]
  split_ifs with h <;> [rw [hf (i - m) (by omega)]; rfl]

lemma matchesUpTo_eulerProdPow (B : ℕ) {k : ℕ} (hk : k ≠ 0) :
    MatchesUpTo B (eulerProdPow ℤ k) (ztEulerProdPow B k) := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hstep : ∀ M : ℕ, MatchesUpTo B (qPochhammer ((X : ℤ⟦X⟧) ^ k) ((X : ℤ⟦X⟧) ^ k) M)
      ((List.range M).foldl (fun acc j ↦ ztMulOneSubPow B (k * (j + 1)) acc) (ztConst B 1)) := by
    intro M; induction M with
    | zero => simpa [qPochhammer] using matchesUpTo_const (B := B) 1
    | succ M ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, qPochhammer_succ]
      have hpow : (X : ℤ⟦X⟧) ^ k * ((X : ℤ⟦X⟧) ^ k) ^ M = (X : ℤ⟦X⟧) ^ (k * (M + 1)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [hpow]; exact matchesUpTo_mul_one_sub_pow ih
  intro i hi
  have hM := hstep (B / k + 1) i hi
  rw [ztEulerProdPow, ← hM, eulerProdPow, coeff_qPochhammerInf]
  have hge : ∀ n ≥ B / k + 1, (qPochhammer ((X : ℤ⟦X⟧) ^ k) ((X : ℤ⟦X⟧) ^ k) n).coeff i =
      (qPochhammer ((X : ℤ⟦X⟧) ^ k) ((X : ℤ⟦X⟧) ^ k) (B / k + 1)).coeff i := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [qPochhammer_succ, mul_sub, mul_one, map_sub, mul_comm (qPochhammer _ _ _)]
      have hpow : (X : ℤ⟦X⟧) ^ k * ((X : ℤ⟦X⟧) ^ k) ^ m = (X : ℤ⟦X⟧) ^ (k * (m + 1)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [hpow, PowerSeries.coeff_X_pow_mul',
        ite_eq_right (by nlinarith [Nat.div_add_mod B k, Nat.mod_lt B hkpos]), sub_zero, ih]
  by_cases hle : B / k + 1 ≤ i + 1
  · exact hge (i + 1) hle
  · have hcc : ((X : ℤ⟦X⟧) ^ k).constantCoeff = 0 := by simp [zero_pow hk]
    have hinf := coeff_qPochhammer_eq_coeff_qPochhammerInf (a := (X : ℤ⟦X⟧) ^ k) hcc
      (n := i) (N := B / k + 1) (by omega)
    rw [coeff_qPochhammerInf] at hinf
    exact hinf.symm

lemma matchesUpTo_eulerProd (B : ℕ) : MatchesUpTo B (eulerProd ℤ) (ztEulerProdPow B 1) := by
  simpa [eulerProdPow_one] using matchesUpTo_eulerProdPow B (k := 1) one_ne_zero

lemma ztInvUnitAux_length (p : ZTrunc) (n : ℕ) : (ztInvUnitAux p n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ztInvUnitAux, ih]

lemma ztCoeff_ztInvUnitAux_of_le (p : ZTrunc) {m n : ℕ} (hmn : m ≤ n) :
    ztCoeff (ztInvUnitAux p n) m = ztCoeff (ztInvUnitAux p m) m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hlt : m < (ztInvUnitAux p k).length := by rw [ztInvUnitAux_length]; omega
    calc ztCoeff (ztInvUnitAux p (k + 1)) m
        = ztCoeff (ztInvUnitAux p k) m := by
          simp only [ztCoeff, ztInvUnitAux, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hlt]
      _ = ztCoeff (ztInvUnitAux p m) m := ih

lemma matchesUpTo_invOfUnit {B : ℕ} {f : ℤ⟦X⟧} {p : ZTrunc}
    (hf : MatchesUpTo B f p) (h0 : f.constantCoeff = 1) :
    MatchesUpTo B (PowerSeries.invOfUnit f 1) (ztInvUnit B p) := by
  set g := PowerSeries.invOfUnit f 1
  have hmul : g * f = 1 := PowerSeries.invOfUnit_mul f 1 h0
  have hstep : ∀ n ≤ B, g.coeff n = ztCoeff (ztInvUnitAux p n) n := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      cases n with
      | zero =>
        have hc := congrArg (PowerSeries.coeff 0) hmul
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, h0, mul_one, map_one] at hc
        simpa [ztInvUnitAux, ztCoeff] using hc
      | succ k =>
        have hc := congrArg (PowerSeries.coeff (k + 1)) hmul
        rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j m ↦ g.coeff j * f.coeff m) (k + 1),
          Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_one] at hc
        have hlen : (ztInvUnitAux p k).length = k + 1 := ztInvUnitAux_length p k
        have hlast : ztCoeff (ztInvUnitAux p (k + 1)) (k + 1) =
            -((List.range (k + 1)).map fun j ↦ ztCoeff (ztInvUnitAux p k) j * ztCoeff p (k + 1 - j)).foldl (· + ·) 0 := by
          unfold ztCoeff; rw [ztInvUnitAux]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
        rw [hlast, list_range_map_sum]
        have hsum : ∑ j ∈ Finset.range (k + 1), ztCoeff (ztInvUnitAux p k) j * ztCoeff p (k + 1 - j) =
            ∑ j ∈ Finset.range (k + 1), g.coeff j * f.coeff (k + 1 - j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [ztCoeff_ztInvUnitAux_of_le p hjk, ← ih j (by omega) (by omega), ← hf (k + 1 - j) (by omega)]
        rw [hsum]; linarith
  intro i hi
  rw [ztInvUnit, ztCoeff_ztInvUnitAux_of_le p hi, hstep i hi]

lemma coeff_eq_zero_of_matchesUpTo {B : ℕ} {f : ℤ⟦X⟧} {p : ZTrunc}
    (hf : MatchesUpTo B f p) (hz : ∀ i : Fin (B + 1), ztCoeff p i.1 = 0) :
    ∀ n ≤ B, f.coeff n = 0 := fun n hn ↦ by
  rw [hf n hn]; exact hz ⟨n, Nat.lt_succ_of_le hn⟩

end LostNotebook.Wave3.SturmModular
