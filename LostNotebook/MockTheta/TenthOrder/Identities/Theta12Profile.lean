/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Theta34Sturm
public import LostNotebook.MockTheta.TenthOrder.Identities.EtaPoly60

/-!
# Compositional O(AST-size) Cusp-Profile Validity Engine (`Theta12Profile`)

Proves `P8Expr.eval_eq_zero_prof` and `P12Expr.eval_eq_zero_prof`, which certify `Term8.validB k`
/ `Term12.validB k` for every term of an unexpanded `P8Expr` / `P12Expr` in **O(AST size)**
kernel work (zero polynomial multiplication or `p8Collect`/`p12Collect` in the kernel!).
-/

@[expose] public section

open PowerSeries
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: Level-30 Compositional Profile (`Prof8`) -/

structure Prof8 where
  wt : ℤ
  s1d : ℤ
  s2m : ℤ
  c2 : ℤ
  c3 : ℤ
  c5 : ℤ
  o1 : ℤ
  o2 : ℤ
  o3 : ℤ
  o5 : ℤ
  o6 : ℤ
  o10 : ℤ
  o15 : ℤ
  o30 : ℤ
  deriving DecidableEq

def Term8.toProf8 (t : Term8) : Prof8 :=
  let e := t.exp
  ⟨e.a1 + e.a2 + e.a3 + e.a5 + e.a6 + e.a10 + e.a15 + e.a30,
   e.a1 + 2*e.a2 + 3*e.a3 + 5*e.a5 + 6*e.a6 + 10*e.a10 + 15*e.a15 + 30*e.a30 - 24*(t.shift : ℤ),
   (30*e.a1 + 15*e.a2 + 10*e.a3 + 6*e.a5 + 5*e.a6 + 3*e.a10 + 2*e.a15 + e.a30) % 24,
   (e.a2 + e.a6 + e.a10 + e.a30) % 2,
   (e.a3 + e.a6 + e.a15 + e.a30) % 2,
   (e.a5 + e.a10 + e.a15 + e.a30) % 2,
   30*e.a1 + 15*e.a2 + 10*e.a3 + 6*e.a5 + 5*e.a6 + 3*e.a10 + 2*e.a15 + e.a30,
   30*e.a1 + 60*e.a2 + 10*e.a3 + 6*e.a5 + 20*e.a6 + 12*e.a10 + 2*e.a15 + 4*e.a30,
   30*e.a1 + 15*e.a2 + 90*e.a3 + 6*e.a5 + 45*e.a6 + 3*e.a10 + 18*e.a15 + 9*e.a30,
   30*e.a1 + 15*e.a2 + 10*e.a3 + 150*e.a5 + 5*e.a6 + 75*e.a10 + 50*e.a15 + 25*e.a30,
   30*e.a1 + 60*e.a2 + 90*e.a3 + 6*e.a5 + 180*e.a6 + 12*e.a10 + 18*e.a15 + 36*e.a30,
   30*e.a1 + 60*e.a2 + 10*e.a3 + 150*e.a5 + 20*e.a6 + 300*e.a10 + 50*e.a15 + 100*e.a30,
   30*e.a1 + 15*e.a2 + 90*e.a3 + 150*e.a5 + 45*e.a6 + 75*e.a10 + 450*e.a15 + 225*e.a30,
   e.a1 + 2*e.a2 + 3*e.a3 + 5*e.a5 + 6*e.a6 + 10*e.a10 + 15*e.a15 + 30*e.a30⟩

def Prof8.le (p q : Prof8) : Prop :=
  p.wt = q.wt ∧ p.s1d = q.s1d ∧ p.s2m = q.s2m ∧ p.c2 = q.c2 ∧ p.c3 = q.c3 ∧ p.c5 = q.c5 ∧
  p.o1 ≤ q.o1 ∧ p.o2 ≤ q.o2 ∧ p.o3 ≤ q.o3 ∧ p.o5 ≤ q.o5 ∧
  p.o6 ≤ q.o6 ∧ p.o10 ≤ q.o10 ∧ p.o15 ≤ q.o15 ∧ p.o30 ≤ q.o30

def Prof8.join (p q : Prof8) : Option Prof8 :=
  if p.wt == q.wt && p.s1d == q.s1d && p.s2m == q.s2m &&
     p.c2 == q.c2 && p.c3 == q.c3 && p.c5 == q.c5 then
    some ⟨p.wt, p.s1d, p.s2m, p.c2, p.c3, p.c5,
          min p.o1 q.o1, min p.o2 q.o2, min p.o3 q.o3, min p.o5 q.o5,
          min p.o6 q.o6, min p.o10 q.o10, min p.o15 q.o15, min p.o30 q.o30⟩
  else none

def Prof8.mul (p q : Prof8) : Prof8 :=
  ⟨p.wt + q.wt, p.s1d + q.s1d, (p.s2m + q.s2m) % 24,
   (p.c2 + q.c2) % 2, (p.c3 + q.c3) % 2, (p.c5 + q.c5) % 2,
   p.o1 + q.o1, p.o2 + q.o2, p.o3 + q.o3, p.o5 + q.o5,
   p.o6 + q.o6, p.o10 + q.o10, p.o15 + q.o15, p.o30 + q.o30⟩

def Prof8.isValidB (k : ℕ) (p : Prof8) : Bool :=
  (p.wt == 2 * (k : ℤ)) && (p.s1d == 0) && (p.s2m == 0) &&
  (p.c2 == 0) && (p.c3 == 0) && (p.c5 == 0) &&
  (0 ≤ p.o1) && (0 ≤ p.o2) && (0 ≤ p.o3) && (0 ≤ p.o5) &&
  (0 ≤ p.o6) && (0 ≤ p.o10) && (0 ≤ p.o15) && (0 ≤ p.o30)

/-- Optional profile of a `Poly8`: `some none` = empty/zero, `some (some p)` = profile `p`, `none` = mismatch. -/
def joinOpt8 : Option (Option Prof8) → Option (Option Prof8) → Option (Option Prof8)
  | none, _ => none
  | _, none => none
  | some none, x => x
  | x, some none => x
  | some (some p), some (some q) => (Prof8.join p q).map some

def mulOpt8 : Option (Option Prof8) → Option (Option Prof8) → Option (Option Prof8)
  | none, _ => none
  | _, none => none
  | some none, _ => some none
  | _, some none => some none
  | some (some p), some (some q) => some (some (Prof8.mul p q))

def poly8Prof : Poly8 → Option (Option Prof8)
  | [] => some none
  | t :: ts => joinOpt8 (some (some t.toProf8)) (poly8Prof ts)

def P8Expr.toPoly8Raw : P8Expr → Poly8
  | .zero => []
  | .leaf x => x.poly
  | .raw p => p
  | .add a b => p8Add a.toPoly8Raw b.toPoly8Raw
  | .scale c a => p8Scale c a.toPoly8Raw
  | .mul a b => p8Mul a.toPoly8Raw b.toPoly8Raw

def P8Expr.prof8 : P8Expr → Option (Option Prof8)
  | .zero => some none
  | .leaf x => poly8Prof x.poly
  | .raw p => poly8Prof p
  | .add a b => joinOpt8 a.prof8 b.prof8
  | .scale _ a => a.prof8
  | .mul a b => mulOpt8 a.prof8 b.prof8

def P8Expr.validProf8 (k : ℕ) (e : P8Expr) : Bool :=
  match e.prof8 with
  | some none => true
  | some (some p) => p.isValidB k
  | none => false

private lemma Prof8.le_refl (p : Prof8) : p.le p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _,
   Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _⟩

private lemma Prof8.le_trans {p q r : Prof8} (h1 : p.le q) (h2 : q.le r) : p.le r :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma Prof8.join_le {p q r : Prof8} (h : Prof8.join p q = some r) :
    r.le p ∧ r.le q := by
  unfold Prof8.join at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    injection h with hr; subst hr
    rcases hc with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, min_le_left _ _, min_le_left _ _, min_le_left _ _,
      min_le_left _ _, min_le_left _ _, min_le_left _ _, min_le_left _ _, min_le_left _ _⟩,
      ⟨h1, h2, h3, h4, h5, h6, min_le_right _ _, min_le_right _ _, min_le_right _ _,
      min_le_right _ _, min_le_right _ _, min_le_right _ _, min_le_right _ _, min_le_right _ _⟩⟩
  · cases h

private lemma Term8.toProf8_mul (a b : Term8) :
    Term8.toProf8 ⟨a.coeff * b.coeff, a.exp.add b.exp, a.shift + b.shift⟩ =
      Prof8.mul a.toProf8 b.toProf8 := by
  rcases a with ⟨ca, ⟨a1, a2, a3, a5, a6, a10, a15, a30⟩, sa⟩
  rcases b with ⟨cb, ⟨b1, b2, b3, b5, b6, b10, b15, b30⟩, sb⟩
  simp only [Term8.toProf8, Prof8.mul, E8.add, Nat.cast_add]
  congr 1
  · ring
  · ring
  · rw [← Int.add_emod]; congr 1; ring
  · rw [← Int.add_emod]; congr 1; ring
  · rw [← Int.add_emod]; congr 1; ring
  · rw [← Int.add_emod]; congr 1; ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

private lemma Prof8.mul_le {p1 q1 p2 q2 : Prof8} (h1 : p1.le q1) (h2 : p2.le q2) :
    (Prof8.mul p1 p2).le (Prof8.mul q1 q2) := by
  refine ⟨by simp [Prof8.mul, h1.1, h2.1], by simp [Prof8.mul, h1.2.1, h2.2.1],
    by simp [Prof8.mul, h1.2.2.1, h2.2.2.1], by simp [Prof8.mul, h1.2.2.2.1, h2.2.2.2.1],
    by simp [Prof8.mul, h1.2.2.2.2.1, h2.2.2.2.2.1], by simp [Prof8.mul, h1.2.2.2.2.2.1, h2.2.2.2.2.2.1],
    Int.add_le_add h1.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma Term8.validB_of_prof8 (k : ℕ) (p : Prof8) (t : Term8)
    (hp : p.isValidB k = true) (hle : p.le t.toProf8) : t.validB k = true := by
  unfold Prof8.isValidB at hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, hs1⟩, hs2⟩, hc2⟩, hc3⟩, hc5⟩, ho1⟩, ho2⟩, ho3⟩, ho5⟩, ho6⟩, ho10⟩, ho15⟩, ho30⟩
  unfold Term8.validB E8.cuspsNonneg
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rcases hle with ⟨hw', hs1', hs2', hc2', hc3', hc5', ho1', ho2', ho3', ho5', ho6', ho10', ho15', ho30'⟩
  dsimp only [Term8.toProf8] at hw' hs1' hs2' hc2' hc3' hc5' ho1' ho2' ho3' ho5' ho6' ho10' ho15' ho30'
  exact ⟨⟨⟨⟨⟨⟨Int.sub_eq_zero.mp (hs1'.symm.trans hs1), hs2'.symm.trans hs2⟩, hw'.symm.trans hw⟩,
    hc2'.symm.trans hc2⟩, hc3'.symm.trans hc3⟩, hc5'.symm.trans hc5⟩,
    ⟨⟨⟨⟨⟨⟨⟨Int.le_trans ho1 ho1', Int.le_trans ho2 ho2'⟩, Int.le_trans ho3 ho3'⟩,
      Int.le_trans ho5 ho5'⟩, Int.le_trans ho6 ho6'⟩, Int.le_trans ho10 ho10'⟩,
      Int.le_trans ho15 ho15'⟩, Int.le_trans ho30 ho30'⟩⟩

private def SatOpt8 (o : Option (Option Prof8)) (l : Poly8) : Prop :=
  match o with
  | none => False
  | some none => l = []
  | some (some p) => ∀ t ∈ l, p.le t.toProf8

private lemma satOpt8_join {o1 o2 : Option (Option Prof8)} {l1 l2 : Poly8}
    (h1 : SatOpt8 o1 l1) (h2 : SatOpt8 o2 l2) (hne : joinOpt8 o1 o2 ≠ none) :
    SatOpt8 (joinOpt8 o1 o2) (p8Add l1 l2) := by
  cases o1 with
  | none => exact False.elim h1
  | some x1 =>
    cases o2 with
    | none => exact False.elim h2
    | some x2 =>
      cases x1 with
      | none =>
        subst h1; simpa [joinOpt8, p8Add] using h2
      | some p1 =>
        cases x2 with
        | none =>
          subst h2; simpa [joinOpt8, p8Add] using h1
        | some p2 =>
          simp only [joinOpt8] at hne ⊢
          cases hj : Prof8.join p1 p2 with
          | none => simp [hj] at hne
          | some r =>
            simp only [Option.map_some, SatOpt8]
            have ⟨hr1, hr2⟩ := Prof8.join_le hj
            intro t ht
            rcases List.mem_append.mp ht with ht1 | ht2
            · exact Prof8.le_trans hr1 (h1 t ht1)
            · exact Prof8.le_trans hr2 (h2 t ht2)

private lemma satOpt8_poly8Prof (l : Poly8) (hne : poly8Prof l ≠ none) :
    SatOpt8 (poly8Prof l) l := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    have hts : poly8Prof ts ≠ none := by
      intro hc; simp [poly8Prof, hc, joinOpt8] at hne
    have h1 : SatOpt8 (some (some t.toProf8)) [t] := fun u hu ↦ by
      rw [List.mem_singleton.mp hu]; exact Prof8.le_refl _
    simpa [poly8Prof, p8Add] using satOpt8_join h1 (ih hts) hne

private lemma satOpt8_mul {o1 o2 : Option (Option Prof8)} {l1 l2 : Poly8}
    (h1 : SatOpt8 o1 l1) (h2 : SatOpt8 o2 l2) :
    SatOpt8 (mulOpt8 o1 o2) (p8Mul l1 l2) := by
  cases o1 with
  | none => exact False.elim h1
  | some x1 =>
    cases o2 with
    | none => exact False.elim h2
    | some x2 =>
      cases x1 with
      | none => subst h1; simp [mulOpt8, SatOpt8, p8Mul]
      | some p1 =>
        cases x2 with
        | none =>
          subst h2
          simp only [mulOpt8, SatOpt8, p8Mul, p8MulTerm, List.map_nil]
          clear h1
          induction l1 with
          | nil => rfl
          | cons _ _ ih => exact ih
        | some p2 =>
          simp only [mulOpt8, SatOpt8]
          intro t ht
          unfold p8Mul at ht
          rw [List.mem_flatMap] at ht
          obtain ⟨a, ha, hb⟩ := ht
          unfold p8MulTerm at hb
          rw [List.mem_map] at hb
          obtain ⟨b, hb, rfl⟩ := hb
          rw [Term8.toProf8_mul]
          exact Prof8.mul_le (h1 a ha) (h2 b hb)

private lemma satOpt8_expr (e : P8Expr) (hne : e.prof8 ≠ none) :
    SatOpt8 e.prof8 e.toPoly8Raw := by
  induction e with
  | zero => rfl
  | leaf x => exact satOpt8_poly8Prof x.poly hne
  | raw p => exact satOpt8_poly8Prof p hne
  | add a b iha ihb =>
    have ha : a.prof8 ≠ none := by intro hc; simp [P8Expr.prof8, hc, joinOpt8] at hne
    have hb : b.prof8 ≠ none := by intro hc; simp [P8Expr.prof8, hc, joinOpt8] at hne
    exact satOpt8_join (iha ha) (ihb hb) hne
  | scale c a iha =>
    simp only [P8Expr.prof8] at hne ⊢
    have h := iha hne
    cases hp : a.prof8 with
    | none => exact absurd hp hne
    | some x =>
      rw [hp] at h
      cases x with
      | none =>
        simp only [SatOpt8] at h
        simp [P8Expr.toPoly8Raw, h, p8Scale, SatOpt8]
      | some p =>
        simp only [P8Expr.toPoly8Raw, SatOpt8]
        intro t ht
        unfold p8Scale at ht
        split at ht
        · cases ht
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          exact h u hu
  | mul a b iha ihb =>
    have ha : a.prof8 ≠ none := by intro hc; simp [P8Expr.prof8, hc, mulOpt8] at hne
    have hb : b.prof8 ≠ none := by intro hc; simp [P8Expr.prof8, hc, mulOpt8] at hne
    exact satOpt8_mul (iha ha) (ihb hb)

private lemma evalPoly8_toPoly8Raw (e : P8Expr) : evalPoly8 e.toPoly8Raw = e.eval := by
  induction e with
  | zero => rfl
  | leaf _ => rfl
  | raw _ => rfl
  | add a b iha ihb => simp only [P8Expr.toPoly8Raw, P8Expr.eval, evalPoly8_p8Add, iha, ihb]
  | scale c a iha => simp only [P8Expr.toPoly8Raw, P8Expr.eval, evalPoly8_p8Scale, iha]
  | mul a b iha ihb => simp only [P8Expr.toPoly8Raw, P8Expr.eval, evalPoly8_p8Mul, iha, ihb]

/-- **O(AST-size) Compositional `Γ₀(30)` Sturm Theorem**: zero `p8Collect`, zero polynomial expansion! -/
theorem P8Expr.eval_eq_zero_prof (k : ℕ) (hk : Even k) (hkB : 6 * k ≤ 60) (e : P8Expr)
    (hprof : e.validProf8 k = true)
    (hzero : pAllZero (6 * k) (e.toP (6 * k)) = true) :
    e.eval = 0 := by
  rw [← evalPoly8_toPoly8Raw e]
  refine poly8_eq_zero_of_pAllZero k hk e.toPoly8Raw (e.toP (6 * k)) ?_
    (by rw [evalPoly8_toPoly8Raw]; exact e.matchesUpTo_toP hkB) hzero
  rw [List.all_eq_true]
  unfold P8Expr.validProf8 at hprof
  have hne : e.prof8 ≠ none := by intro hc; simp [hc] at hprof
  have hsat := satOpt8_expr e hne
  cases hp : e.prof8 with
  | none => exact absurd hp hne
  | some x =>
    rw [hp] at hprof hsat
    cases x with
    | none => intro t ht; rw [hsat] at ht; cases ht
    | some p => intro t ht; exact Term8.validB_of_prof8 k p t hprof (hsat t ht)

/-! ### Section 2: Level-60 Compositional Profile (`Prof12`) -/

structure Prof12 where
  wt : ℤ
  s1d : ℤ
  s2m : ℤ
  c2 : ℤ
  c3 : ℤ
  c5 : ℤ
  o1 : ℤ
  o2 : ℤ
  o3 : ℤ
  o4 : ℤ
  o5 : ℤ
  o6 : ℤ
  o10 : ℤ
  o12 : ℤ
  o15 : ℤ
  o20 : ℤ
  o30 : ℤ
  o60 : ℤ
  deriving DecidableEq

def Term12.toProf12 (t : Term12) : Prof12 :=
  let e := t.exp
  ⟨e.a1 + e.a2 + e.a3 + e.a4 + e.a5 + e.a6 + e.a10 + e.a12 + e.a15 + e.a20 + e.a30 + e.a60,
   e.a1 + 2*e.a2 + 3*e.a3 + 4*e.a4 + 5*e.a5 + 6*e.a6 + 10*e.a10 + 12*e.a12 + 15*e.a15 + 20*e.a20 + 30*e.a30 + 60*e.a60 - 24*(t.shift : ℤ),
   (60*e.a1 + 30*e.a2 + 20*e.a3 + 15*e.a4 + 12*e.a5 + 10*e.a6 + 6*e.a10 + 5*e.a12 + 4*e.a15 + 3*e.a20 + 2*e.a30 + e.a60) % 24,
   (e.a2 + e.a6 + e.a10 + e.a30) % 2,
   (e.a3 + e.a6 + e.a12 + e.a15 + e.a30 + e.a60) % 2,
   (e.a5 + e.a10 + e.a15 + e.a20 + e.a30 + e.a60) % 2,
   60*e.a1 + 30*e.a2 + 20*e.a3 + 15*e.a4 + 12*e.a5 + 10*e.a6 + 6*e.a10 + 5*e.a12 + 4*e.a15 + 3*e.a20 + 2*e.a30 + e.a60,
   60*e.a1 + 120*e.a2 + 20*e.a3 + 60*e.a4 + 12*e.a5 + 40*e.a6 + 24*e.a10 + 20*e.a12 + 4*e.a15 + 12*e.a20 + 8*e.a30 + 4*e.a60,
   60*e.a1 + 30*e.a2 + 180*e.a3 + 15*e.a4 + 12*e.a5 + 90*e.a6 + 6*e.a10 + 45*e.a12 + 36*e.a15 + 3*e.a20 + 18*e.a30 + 9*e.a60,
   60*e.a1 + 120*e.a2 + 20*e.a3 + 240*e.a4 + 12*e.a5 + 40*e.a6 + 24*e.a10 + 80*e.a12 + 4*e.a15 + 48*e.a20 + 8*e.a30 + 16*e.a60,
   60*e.a1 + 30*e.a2 + 20*e.a3 + 15*e.a4 + 300*e.a5 + 10*e.a6 + 150*e.a10 + 5*e.a12 + 100*e.a15 + 75*e.a20 + 50*e.a30 + 25*e.a60,
   60*e.a1 + 120*e.a2 + 180*e.a3 + 60*e.a4 + 12*e.a5 + 360*e.a6 + 24*e.a10 + 180*e.a12 + 36*e.a15 + 12*e.a20 + 72*e.a30 + 36*e.a60,
   60*e.a1 + 120*e.a2 + 20*e.a3 + 60*e.a4 + 300*e.a5 + 40*e.a6 + 600*e.a10 + 20*e.a12 + 100*e.a15 + 300*e.a20 + 200*e.a30 + 100*e.a60,
   60*e.a1 + 120*e.a2 + 180*e.a3 + 240*e.a4 + 12*e.a5 + 360*e.a6 + 24*e.a10 + 720*e.a12 + 36*e.a15 + 48*e.a20 + 72*e.a30 + 144*e.a60,
   60*e.a1 + 30*e.a2 + 180*e.a3 + 15*e.a4 + 300*e.a5 + 90*e.a6 + 150*e.a10 + 45*e.a12 + 900*e.a15 + 75*e.a20 + 450*e.a30 + 225*e.a60,
   60*e.a1 + 120*e.a2 + 20*e.a3 + 240*e.a4 + 300*e.a5 + 40*e.a6 + 600*e.a10 + 80*e.a12 + 100*e.a15 + 1200*e.a20 + 200*e.a30 + 400*e.a60,
   60*e.a1 + 120*e.a2 + 180*e.a3 + 60*e.a4 + 300*e.a5 + 360*e.a6 + 600*e.a10 + 180*e.a12 + 900*e.a15 + 300*e.a20 + 1800*e.a30 + 900*e.a60,
   e.a1 + 2*e.a2 + 3*e.a3 + 4*e.a4 + 5*e.a5 + 6*e.a6 + 10*e.a10 + 12*e.a12 + 15*e.a15 + 20*e.a20 + 30*e.a30 + 60*e.a60⟩

def Prof12.le (p q : Prof12) : Prop :=
  p.wt = q.wt ∧ p.s1d = q.s1d ∧ p.s2m = q.s2m ∧ p.c2 = q.c2 ∧ p.c3 = q.c3 ∧ p.c5 = q.c5 ∧
  p.o1 ≤ q.o1 ∧ p.o2 ≤ q.o2 ∧ p.o3 ≤ q.o3 ∧ p.o4 ≤ q.o4 ∧ p.o5 ≤ q.o5 ∧ p.o6 ≤ q.o6 ∧
  p.o10 ≤ q.o10 ∧ p.o12 ≤ q.o12 ∧ p.o15 ≤ q.o15 ∧ p.o20 ≤ q.o20 ∧ p.o30 ≤ q.o30 ∧ p.o60 ≤ q.o60

def Prof12.join (p q : Prof12) : Option Prof12 :=
  if p.wt == q.wt && p.s1d == q.s1d && p.s2m == q.s2m &&
     p.c2 == q.c2 && p.c3 == q.c3 && p.c5 == q.c5 then
    some ⟨p.wt, p.s1d, p.s2m, p.c2, p.c3, p.c5,
          min p.o1 q.o1, min p.o2 q.o2, min p.o3 q.o3, min p.o4 q.o4,
          min p.o5 q.o5, min p.o6 q.o6, min p.o10 q.o10, min p.o12 q.o12,
          min p.o15 q.o15, min p.o20 q.o20, min p.o30 q.o30, min p.o60 q.o60⟩
  else none

def Prof12.mul (p q : Prof12) : Prof12 :=
  ⟨p.wt + q.wt, p.s1d + q.s1d, (p.s2m + q.s2m) % 24,
   (p.c2 + q.c2) % 2, (p.c3 + q.c3) % 2, (p.c5 + q.c5) % 2,
   p.o1 + q.o1, p.o2 + q.o2, p.o3 + q.o3, p.o4 + q.o4, p.o5 + q.o5, p.o6 + q.o6,
   p.o10 + q.o10, p.o12 + q.o12, p.o15 + q.o15, p.o20 + q.o20, p.o30 + q.o30, p.o60 + q.o60⟩

def Prof12.isValidB (k : ℕ) (p : Prof12) : Bool :=
  (p.wt == 2 * (k : ℤ)) && (p.s1d == 0) && (p.s2m == 0) &&
  (p.c2 == 0) && (p.c3 == 0) && (p.c5 == 0) &&
  (0 ≤ p.o1) && (0 ≤ p.o2) && (0 ≤ p.o3) && (0 ≤ p.o4) && (0 ≤ p.o5) && (0 ≤ p.o6) &&
  (0 ≤ p.o10) && (0 ≤ p.o12) && (0 ≤ p.o15) && (0 ≤ p.o20) && (0 ≤ p.o30) && (0 ≤ p.o60)

def joinOpt12 : Option (Option Prof12) → Option (Option Prof12) → Option (Option Prof12)
  | none, _ => none
  | _, none => none
  | some none, x => x
  | x, some none => x
  | some (some p), some (some q) => (Prof12.join p q).map some

def mulOpt12 : Option (Option Prof12) → Option (Option Prof12) → Option (Option Prof12)
  | none, _ => none
  | _, none => none
  | some none, _ => some none
  | _, some none => some none
  | some (some p), some (some q) => some (some (Prof12.mul p q))

def poly12Prof : Poly12 → Option (Option Prof12)
  | [] => some none
  | t :: ts => joinOpt12 (some (some t.toProf12)) (poly12Prof ts)

def P12Expr.toPoly12Raw : P12Expr → Poly12
  | .zero => []
  | .leaf x => x.poly
  | .add a b => p12Add a.toPoly12Raw b.toPoly12Raw
  | .scale c a => p12Scale c a.toPoly12Raw
  | .mul a b => p12Mul a.toPoly12Raw b.toPoly12Raw

def P12Expr.prof12 : P12Expr → Option (Option Prof12)
  | .zero => some none
  | .leaf x => poly12Prof x.poly
  | .add a b => joinOpt12 a.prof12 b.prof12
  | .scale _ a => a.prof12
  | .mul a b => mulOpt12 a.prof12 b.prof12

def P12Expr.validProf12 (k : ℕ) (e : P12Expr) : Bool :=
  match e.prof12 with
  | some none => true
  | some (some p) => p.isValidB k
  | none => false

private lemma Prof12.le_refl (p : Prof12) : p.le p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _,
   Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _,
   Int.le_refl _, Int.le_refl _⟩

private lemma Prof12.le_trans {p q r : Prof12} (h1 : p.le q) (h2 : q.le r) : p.le r :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   Int.le_trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma Prof12.join_le {p q r : Prof12} (h : Prof12.join p q = some r) :
    r.le p ∧ r.le q := by
  unfold Prof12.join at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    injection h with hr; subst hr
    rcases hc with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, min_le_left _ _, min_le_left _ _, min_le_left _ _,
      min_le_left _ _, min_le_left _ _, min_le_left _ _, min_le_left _ _, min_le_left _ _,
      min_le_left _ _, min_le_left _ _, min_le_left _ _, min_le_left _ _⟩,
      ⟨h1, h2, h3, h4, h5, h6, min_le_right _ _, min_le_right _ _, min_le_right _ _,
      min_le_right _ _, min_le_right _ _, min_le_right _ _, min_le_right _ _, min_le_right _ _,
      min_le_right _ _, min_le_right _ _, min_le_right _ _, min_le_right _ _⟩⟩
  · cases h

private lemma Term12.toProf12_mul (a b : Term12) :
    Term12.toProf12 ⟨a.coeff * b.coeff, a.exp.add b.exp, a.shift + b.shift⟩ =
      Prof12.mul a.toProf12 b.toProf12 := by
  rcases a with ⟨ca, ⟨a1, a2, a3, a4, a5, a6, a10, a12, a15, a20, a30, a60⟩, sa⟩
  rcases b with ⟨cb, ⟨b1, b2, b3, b4, b5, b6, b10, b12, b15, b20, b30, b60⟩, sb⟩
  simp only [Term12.toProf12, Prof12.mul, E12.add, Nat.cast_add]
  congr 1
  · ring
  · ring
  · rw [← Int.add_emod]; congr 1; ring
  · rw [← Int.add_emod]; congr 1; ring
  · rw [← Int.add_emod]; congr 1; ring
  · rw [← Int.add_emod]; congr 1; ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

private lemma Prof12.mul_le {p1 q1 p2 q2 : Prof12} (h1 : p1.le q1) (h2 : p2.le q2) :
    (Prof12.mul p1 p2).le (Prof12.mul q1 q2) := by
  refine ⟨by simp [Prof12.mul, h1.1, h2.1], by simp [Prof12.mul, h1.2.1, h2.2.1],
    by simp [Prof12.mul, h1.2.2.1, h2.2.2.1], by simp [Prof12.mul, h1.2.2.2.1, h2.2.2.2.1],
    by simp [Prof12.mul, h1.2.2.2.2.1, h2.2.2.2.2.1], by simp [Prof12.mul, h1.2.2.2.2.2.1, h2.2.2.2.2.2.1],
    Int.add_le_add h1.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    Int.add_le_add h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma Term12.validB_of_prof12 (k : ℕ) (p : Prof12) (t : Term12)
    (hp : p.isValidB k = true) (hle : p.le t.toProf12) : t.validB k = true := by
  unfold Prof12.isValidB at hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, hs1⟩, hs2⟩, hc2⟩, hc3⟩, hc5⟩, ho1⟩, ho2⟩, ho3⟩, ho4⟩, ho5⟩, ho6⟩, ho10⟩, ho12⟩, ho15⟩, ho20⟩, ho30⟩, ho60⟩
  unfold Term12.validB E12.cuspsNonneg
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rcases hle with ⟨hw', hs1', hs2', hc2', hc3', hc5', ho1', ho2', ho3', ho4', ho5', ho6', ho10', ho12', ho15', ho20', ho30', ho60'⟩
  dsimp only [Term12.toProf12] at hw' hs1' hs2' hc2' hc3' hc5' ho1' ho2' ho3' ho4' ho5' ho6' ho10' ho12' ho15' ho20' ho30' ho60'
  exact ⟨⟨⟨⟨⟨⟨Int.sub_eq_zero.mp (hs1'.symm.trans hs1), hs2'.symm.trans hs2⟩, hw'.symm.trans hw⟩,
    hc2'.symm.trans hc2⟩, hc3'.symm.trans hc3⟩, hc5'.symm.trans hc5⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Int.le_trans ho1 ho1', Int.le_trans ho2 ho2'⟩, Int.le_trans ho3 ho3'⟩,
      Int.le_trans ho4 ho4'⟩, Int.le_trans ho5 ho5'⟩, Int.le_trans ho6 ho6'⟩,
      Int.le_trans ho10 ho10'⟩, Int.le_trans ho12 ho12'⟩, Int.le_trans ho15 ho15'⟩,
      Int.le_trans ho20 ho20'⟩, Int.le_trans ho30 ho30'⟩, Int.le_trans ho60 ho60'⟩⟩

private def SatOpt12 (o : Option (Option Prof12)) (l : Poly12) : Prop :=
  match o with
  | none => False
  | some none => l = []
  | some (some p) => ∀ t ∈ l, p.le t.toProf12

private lemma satOpt12_join {o1 o2 : Option (Option Prof12)} {l1 l2 : Poly12}
    (h1 : SatOpt12 o1 l1) (h2 : SatOpt12 o2 l2) (hne : joinOpt12 o1 o2 ≠ none) :
    SatOpt12 (joinOpt12 o1 o2) (p12Add l1 l2) := by
  cases o1 with
  | none => exact False.elim h1
  | some x1 =>
    cases o2 with
    | none => exact False.elim h2
    | some x2 =>
      cases x1 with
      | none => subst h1; simpa [joinOpt12, p12Add] using h2
      | some p1 =>
        cases x2 with
        | none => subst h2; simpa [joinOpt12, p12Add] using h1
        | some p2 =>
          simp only [joinOpt12] at hne ⊢
          cases hj : Prof12.join p1 p2 with
          | none => simp [hj] at hne
          | some r =>
            simp only [Option.map_some, SatOpt12]
            have ⟨hr1, hr2⟩ := Prof12.join_le hj
            intro t ht
            rcases List.mem_append.mp ht with ht1 | ht2
            · exact Prof12.le_trans hr1 (h1 t ht1)
            · exact Prof12.le_trans hr2 (h2 t ht2)

private lemma satOpt12_poly12Prof (l : Poly12) (hne : poly12Prof l ≠ none) :
    SatOpt12 (poly12Prof l) l := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    have hts : poly12Prof ts ≠ none := by
      intro hc; simp [poly12Prof, hc, joinOpt12] at hne
    have h1 : SatOpt12 (some (some t.toProf12)) [t] := fun u hu ↦ by
      rw [List.mem_singleton.mp hu]; exact Prof12.le_refl _
    simpa [poly12Prof, p12Add] using satOpt12_join h1 (ih hts) hne

private lemma satOpt12_mul {o1 o2 : Option (Option Prof12)} {l1 l2 : Poly12}
    (h1 : SatOpt12 o1 l1) (h2 : SatOpt12 o2 l2) :
    SatOpt12 (mulOpt12 o1 o2) (p12Mul l1 l2) := by
  cases o1 with
  | none => exact False.elim h1
  | some x1 =>
    cases o2 with
    | none => exact False.elim h2
    | some x2 =>
      cases x1 with
      | none => subst h1; simp [mulOpt12, SatOpt12, p12Mul]
      | some p1 =>
        cases x2 with
        | none =>
          subst h2
          simp only [mulOpt12, SatOpt12, p12Mul, List.map_nil]
          clear h1
          induction l1 with
          | nil => rfl
          | cons _ _ ih => exact ih
        | some p2 =>
          simp only [mulOpt12, SatOpt12]
          intro t ht
          unfold p12Mul at ht
          rw [List.mem_flatMap] at ht
          obtain ⟨a, ha, hb⟩ := ht
          rw [List.mem_map] at hb
          obtain ⟨b, hb, rfl⟩ := hb
          rw [Term12.toProf12_mul]
          exact Prof12.mul_le (h1 a ha) (h2 b hb)

private lemma satOpt12_expr (e : P12Expr) (hne : e.prof12 ≠ none) :
    SatOpt12 e.prof12 e.toPoly12Raw := by
  induction e with
  | zero => rfl
  | leaf x => exact satOpt12_poly12Prof x.poly hne
  | add a b iha ihb =>
    have ha : a.prof12 ≠ none := by intro hc; simp [P12Expr.prof12, hc, joinOpt12] at hne
    have hb : b.prof12 ≠ none := by intro hc; simp [P12Expr.prof12, hc, joinOpt12] at hne
    exact satOpt12_join (iha ha) (ihb hb) hne
  | scale c a iha =>
    simp only [P12Expr.prof12] at hne ⊢
    have h := iha hne
    cases hp : a.prof12 with
    | none => exact absurd hp hne
    | some x =>
      rw [hp] at h
      cases x with
      | none =>
        simp only [SatOpt12] at h
        simp [P12Expr.toPoly12Raw, h, p12Scale, SatOpt12]
      | some p =>
        simp only [P12Expr.toPoly12Raw, SatOpt12]
        intro t ht
        unfold p12Scale at ht
        split at ht
        · cases ht
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          exact h u hu
  | mul a b iha ihb =>
    have ha : a.prof12 ≠ none := by intro hc; simp [P12Expr.prof12, hc, mulOpt12] at hne
    have hb : b.prof12 ≠ none := by intro hc; simp [P12Expr.prof12, hc, mulOpt12] at hne
    exact satOpt12_mul (iha ha) (ihb hb)

private lemma evalPoly12_toPoly12Raw (e : P12Expr) : evalPoly12 e.toPoly12Raw = e.eval := by
  induction e with
  | zero => rfl
  | leaf _ => rfl
  | add a b iha ihb => simp only [P12Expr.toPoly12Raw, P12Expr.eval, evalPoly12_p12Add, iha, ihb]
  | scale c a iha => simp only [P12Expr.toPoly12Raw, P12Expr.eval, evalPoly12_p12Scale, iha]
  | mul a b iha ihb => simp only [P12Expr.toPoly12Raw, P12Expr.eval, evalPoly12_p12Mul, iha, ihb]

private lemma evalPoly12_eq_sum_toFull' (l : Poly12) :
    evalPoly12 l = ((l.map Term12.toFull).map fun t ↦
      (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 60 t.exp)).sum := by
  unfold evalPoly12; rw [List.map_map]; rfl

/-- **O(AST-size) Compositional `Γ₀(60)` Sturm Theorem**: zero `p12Collect`, zero polynomial expansion! -/
theorem P12Expr.eval_eq_zero_prof (k : ℕ) (hk : Even k) (hkB : 12 * k ≤ 96) (e : P12Expr)
    (hprof : e.validProf12 k = true)
    (hzero : pAllZero (12 * k) (e.toP (12 * k)) = true) :
    e.eval = 0 := by
  rw [← evalPoly12_toPoly12Raw e, evalPoly12_eq_sum_toFull']
  apply etaSum60Full_of_coeff_zero k (e.toPoly12Raw.map Term12.toFull)
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    unfold P12Expr.validProf12 at hprof
    have hne : e.prof12 ≠ none := by intro hc; simp [hc] at hprof
    have hsat := satOpt12_expr e hne
    cases hp : e.prof12 with
    | none => exact absurd hp hne
    | some x =>
      rw [hp] at hprof hsat
      cases x with
      | none => rw [hsat] at ht'; cases ht'
      | some p => exact t'.valid_of_validB k hk (Term12.validB_of_prof12 k p t' hprof (hsat t' ht'))
  · intro i hi
    rw [← evalPoly12_eq_sum_toFull', evalPoly12_toPoly12Raw, e.matchesUpTo_toP hkB i hi]
    exact ztCoeff_eq_zero_of_pAllZero hzero i hi

end LostNotebook.MockTheta.TenthOrder
