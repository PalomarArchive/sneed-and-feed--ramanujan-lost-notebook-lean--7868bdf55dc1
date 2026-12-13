/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.HeineHom

/-!
# Kronecker Substitution `(Polynomial ℤ)⟦X⟧ →+* ℤ⟦X⟧` and Polynomial Degree Bounds

Defines the unconditional ring homomorphism `kroneckerHom M hM : (Polynomial ℤ)⟦X⟧ →+* ℤ⟦X⟧`
sending `X ↦ X^M` and `C Polynomial.X ↦ X`, proves its compatibility with `qPochhammer`,
`qPochhammerHom`, `qPochhammerInf`, `invOfUnit`, and `psSum`, and establishes the degree-bounded
uniqueness criterion `coeff_eq_of_kroneckerHom_eq` along with closure lemmas for `DegBound`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

section Kronecker

private lemma sum_antidiagonal_eq_ite {α : Type*} [AddCommMonoid α] {n N : ℕ} (hn : n ≤ N)
    (f : ℕ → ℕ → α) :
    ∑ ij ∈ HasAntidiagonal.antidiagonal n, f ij.1 ij.2 =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), if i + j = n then f i j else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f]
  have h1 : ∀ i ∈ Finset.range (N + 1),
      (∑ j ∈ Finset.range (N + 1), if i + j = n then f i j else 0) =
        if i ≤ n then f i (n - i) else 0 := fun i _ ↦ by
    by_cases hi : i ≤ n
    · rw [ite_eq_left hi, Finset.sum_eq_single (n - i)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hj; rw [ite_eq_right (by omega)]
      · intro hni; exact (hni (Finset.mem_range.mpr (by omega))).elim
    · rw [ite_eq_right hi]; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- The Kronecker substitution homomorphism `(Polynomial ℤ)⟦X⟧ →+* ℤ⟦X⟧` sending
`X ↦ X^M` and `C Polynomial.X ↦ X`, for any `M > 0`. -/
noncomputable def kroneckerHom (M : ℕ) (hM : 0 < M) : (Polynomial ℤ)⟦X⟧ →+* ℤ⟦X⟧ where
  toFun F := PowerSeries.mk fun N ↦
    ∑ k ∈ Finset.range (N / M + 1), (F.coeff k).coeff (N - k * M)
  map_zero' := by ext N; simp
  map_one' := by
    ext N; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases N with
    | zero => simp
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [PowerSeries.coeff_one]; split_ifs with hk0
      · subst hk0; simp [Polynomial.coeff_one]
      · simp
  map_add' F G := by ext N; simp [PowerSeries.coeff_mk, Finset.sum_add_distrib]
  map_mul' F G := by
    ext N
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    set f : ℕ → ℕ → ℤ := fun i a ↦ (F.coeff i).coeff a
    set g : ℕ → ℕ → ℤ := fun j b ↦ (G.coeff j).coeff b
    set R := Finset.range (N + 1)
    have hL : ∑ k ∈ Finset.range (N / M + 1), ((F * G).coeff k).coeff (N - k * M) =
        ∑ i ∈ R, ∑ j ∈ R, ∑ a ∈ R, ∑ b ∈ R,
          if (i + j) * M + (a + b) = N then f i a * g j b else 0 := by
      have hstep : ∀ k ∈ Finset.range (N / M + 1), ((F * G).coeff k).coeff (N - k * M) =
          ∑ i ∈ R, ∑ j ∈ R, ∑ a ∈ R, ∑ b ∈ R,
            if i + j = k ∧ a + b = N - k * M then f i a * g j b else 0 := fun k hk ↦ by
        have hkN : k ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (Nat.div_le_self N M)
        rw [PowerSeries.coeff_mul,
          show (∑ ij ∈ HasAntidiagonal.antidiagonal k, F.coeff ij.1 * G.coeff ij.2).coeff (N - k * M) =
            ∑ ij ∈ HasAntidiagonal.antidiagonal k, (F.coeff ij.1 * G.coeff ij.2).coeff (N - k * M) from
            map_sum (Polynomial.lcoeff ℤ (N - k * M)) _ _,
          sum_antidiagonal_eq_ite hkN (fun i j ↦ (F.coeff i * G.coeff j).coeff (N - k * M))]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i + j = k
        · rw [ite_eq_left hij, Polynomial.coeff_mul,
            sum_antidiagonal_eq_ite (Nat.sub_le N (k * M)) (fun a b ↦ f i a * g j b)]
          simp [hij, R]
        · simp [hij]
      rw [Finset.sum_congr rfl hstep]
      simp_rw [Finset.sum_comm (s := Finset.range (N / M + 1)) (t := R)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hsum : (i + j) * M + (a + b) = N
      · rw [ite_eq_left hsum, Finset.sum_eq_single (i + j)]
        · rw [ite_eq_left ⟨rfl, by omega⟩]
        · intro k _ hk; rw [ite_eq_right (by omega)]
        · intro hmem
          have : i + j ≤ N / M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
          exact (hmem (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right hsum]; refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right ?_
        rintro ⟨rfl, hab⟩
        have : (i + j) * M ≤ N :=
          le_trans (Nat.mul_le_mul_right M (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
            (Nat.div_mul_le_self N M)
        omega
    have hR : ∑ pq ∈ HasAntidiagonal.antidiagonal N,
          (PowerSeries.mk fun n ↦ ∑ i ∈ Finset.range (n / M + 1), f i (n - i * M)).coeff pq.1 *
          (PowerSeries.mk fun n ↦ ∑ j ∈ Finset.range (n / M + 1), g j (n - j * M)).coeff pq.2 =
        ∑ i ∈ R, ∑ j ∈ R, ∑ a ∈ R, ∑ b ∈ R,
          if (i + j) * M + (a + b) = N then f i a * g j b else 0 := by
      have hinner : ∀ (h : ℕ → ℕ → ℤ) (n : ℕ), n ≤ N → (∑ i ∈ Finset.range (n / M + 1), h i (n - i * M)) =
          ∑ i ∈ R, ∑ a ∈ R, if i * M + a = n then h i a else 0 := fun h n hn ↦ by
        have h1 : ∀ i ∈ R, (∑ a ∈ R, if i * M + a = n then h i a else 0) =
            if i ≤ n / M then h i (n - i * M) else 0 := fun i _ ↦ by
          by_cases hi : i ≤ n / M
          · have him : i * M ≤ n := (Nat.le_div_iff_mul_le hM).mp hi
            rw [ite_eq_left hi, Finset.sum_eq_single (n - i * M)]
            · rw [ite_eq_left (by omega)]
            · intro a _ ha; rw [ite_eq_right (by omega)]
            · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
          · rw [ite_eq_right hi]; refine Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun heq ↦ hi ?_
            exact (Nat.le_div_iff_mul_le hM).mpr (by omega)
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
        congr 1; ext i; simp only [R, Finset.mem_filter, Finset.mem_range]
        have := Nat.div_le_self n M; omega
      rw [sum_antidiagonal_eq_ite le_rfl (fun p q ↦
        (PowerSeries.mk fun n ↦ ∑ i ∈ Finset.range (n / M + 1), f i (n - i * M)).coeff p *
        (PowerSeries.mk fun n ↦ ∑ j ∈ Finset.range (n / M + 1), g j (n - j * M)).coeff q)]
      have hrew : ∀ p ∈ R, ∀ q ∈ R,
          (if p + q = N then
              (PowerSeries.mk fun n ↦ ∑ i ∈ Finset.range (n / M + 1), f i (n - i * M)).coeff p *
              (PowerSeries.mk fun n ↦ ∑ j ∈ Finset.range (n / M + 1), g j (n - j * M)).coeff q
            else 0) =
          ∑ i ∈ R, ∑ j ∈ R, ∑ a ∈ R, ∑ b ∈ R,
            if p + q = N ∧ i * M + a = p ∧ j * M + b = q then f i a * g j b else 0 := fun p hp q hq ↦ by
        simp only [PowerSeries.coeff_mk]
        rw [hinner f p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)),
          hinner g q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]
        by_cases hpq : p + q = N
        · rw [ite_eq_left hpq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          split_ifs <;> simp_all
        · simp [hpq]
      rw [Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ hrew p hp q hq]
      have hswap : ∀ F' : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ,
          (∑ p ∈ R, ∑ q ∈ R, ∑ i ∈ R, ∑ j ∈ R, ∑ a ∈ R, ∑ b ∈ R, F' p q i j a b) =
          ∑ i ∈ R, ∑ j ∈ R, ∑ a ∈ R, ∑ b ∈ R, ∑ p ∈ R, ∑ q ∈ R, F' p q i j a b := fun F' ↦ by
        have h1 : (∑ p ∈ R, ∑ q ∈ R, ∑ i ∈ R, ∑ j ∈ R, ∑ a ∈ R, ∑ b ∈ R, F' p q i j a b) =
            ∑ pq ∈ R ×ˢ R, ∑ ijab ∈ (R ×ˢ R) ×ˢ (R ×ˢ R), F' pq.1 pq.2 ijab.1.1 ijab.1.2 ijab.2.1 ijab.2.2 := by
          simp only [Finset.sum_product]
        have h2 : (∑ i ∈ R, ∑ j ∈ R, ∑ a ∈ R, ∑ b ∈ R, ∑ p ∈ R, ∑ q ∈ R, F' p q i j a b) =
            ∑ ijab ∈ (R ×ˢ R) ×ˢ (R ×ˢ R), ∑ pq ∈ R ×ˢ R, F' pq.1 pq.2 ijab.1.1 ijab.1.2 ijab.2.1 ijab.2.2 := by
          simp only [Finset.sum_product]
        rw [h1, h2, Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hsum : (i + j) * M + (a + b) = N
      · rw [ite_eq_left hsum, Finset.sum_eq_single (i * M + a)]
        · rw [Finset.sum_eq_single (j * M + b)]
          · rw [ite_eq_left ⟨by rw [add_mul] at hsum; omega, rfl, rfl⟩]
          · intro q _ hq; rw [ite_eq_right (by tauto)]
          · intro hmem; rw [add_mul] at hsum; exact (hmem (Finset.mem_range.mpr (by omega))).elim
        · intro p _ hp; exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right (by tauto)
        · intro hmem; rw [add_mul] at hsum; exact (hmem (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right hsum]
        refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ite_eq_right ?_
        rintro ⟨hpq, rfl, rfl⟩; rw [add_mul] at hsum; omega
    exact hL.trans hR.symm

private lemma kroneckerHom_coeff (M : ℕ) (hM : 0 < M) (F : (Polynomial ℤ)⟦X⟧) (N : ℕ) :
    (kroneckerHom M hM F).coeff N =
      ∑ k ∈ Finset.range (N / M + 1), (F.coeff k).coeff (N - k * M) := by
  rw [kroneckerHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]

lemma kroneckerHom_X (M : ℕ) (hM : 0 < M) :
    kroneckerHom M hM PowerSeries.X = (X : ℤ⟦X⟧) ^ M := by
  ext N
  rw [kroneckerHom_coeff, PowerSeries.coeff_X_pow]
  by_cases hNM : N = M
  · subst hNM; rw [ite_eq_left rfl, Nat.div_self hM]
    simp [Finset.sum_range_succ, PowerSeries.coeff_X]
  · rw [ite_eq_right hNM]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [PowerSeries.coeff_X]; split_ifs with hk1
    · subst hk1
      have hle : M ≤ N := by
        simpa using (Nat.le_div_iff_mul_le hM).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rw [one_mul, Polynomial.coeff_one, ite_eq_right (by omega)]
    · simp

lemma kroneckerHom_C_X (M : ℕ) (hM : 0 < M) :
    kroneckerHom M hM (PowerSeries.C (Polynomial.X : Polynomial ℤ)) = (X : ℤ⟦X⟧) := by
  ext N
  rw [kroneckerHom_coeff, PowerSeries.coeff_X, Finset.sum_eq_single 0]
  · rw [Nat.zero_mul, Nat.sub_zero, PowerSeries.coeff_zero_C, Polynomial.coeff_X]
    by_cases h : N = 1 <;> simp [h, eq_comm]
  · intro k _ hk0; rw [PowerSeries.coeff_C, ite_eq_right hk0, Polynomial.coeff_zero]
  · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim

lemma kroneckerHom_C_C (M : ℕ) (hM : 0 < M) (c : ℤ) :
    kroneckerHom M hM (PowerSeries.C (Polynomial.C c)) = PowerSeries.C c := by
  ext N
  rw [kroneckerHom_coeff, PowerSeries.coeff_C, Finset.sum_eq_single 0]
  · rw [Nat.zero_mul, Nat.sub_zero, PowerSeries.coeff_zero_C, Polynomial.coeff_C]
  · intro k _ hk0; rw [PowerSeries.coeff_C, ite_eq_right hk0, Polynomial.coeff_zero]
  · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim

lemma kroneckerHom_constantCoeff_eq_zero (M : ℕ) (hM : 0 < M)
    {F : (Polynomial ℤ)⟦X⟧} (hF : F.constantCoeff = 0) :
    (kroneckerHom M hM F).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, kroneckerHom_coeff]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, hF]

lemma kroneckerHom_constantCoeff_eq_one (M : ℕ) (hM : 0 < M)
    {F : (Polynomial ℤ)⟦X⟧} (hF : F.constantCoeff = 1) :
    (kroneckerHom M hM F).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, kroneckerHom_coeff]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, hF]

lemma kroneckerHom_invOfUnit (M : ℕ) (hM : 0 < M)
    {u : (Polynomial ℤ)⟦X⟧} (hu : u.constantCoeff = 1) :
    kroneckerHom M hM (PowerSeries.invOfUnit u 1) =
      PowerSeries.invOfUnit (kroneckerHom M hM u) 1 := by
  have hu' := kroneckerHom_constantCoeff_eq_one M hM hu
  exact (isUnit_of_constantCoeff_eq_one hu').mul_left_cancel <| by
    rw [← map_mul, mul_invOfUnit_of_eq_one hu, map_one, mul_invOfUnit_of_eq_one hu']

lemma kroneckerHom_qPochhammer (M : ℕ) (hM : 0 < M) (a q : (Polynomial ℤ)⟦X⟧) (n : ℕ) :
    kroneckerHom M hM (qPochhammer a q n) =
      qPochhammer (kroneckerHom M hM a) (kroneckerHom M hM q) n := by
  simp [qPochhammer, map_prod]

lemma kroneckerHom_qPochhammerHom (M : ℕ) (hM : 0 < M) (t u q : (Polynomial ℤ)⟦X⟧) (n : ℕ) :
    kroneckerHom M hM (qPochhammerHom t u q n) =
      qPochhammerHom (kroneckerHom M hM t) (kroneckerHom M hM u) (kroneckerHom M hM q) n := by
  simp [qPochhammerHom, map_prod]

lemma kroneckerHom_qPochhammerInf (M : ℕ) (hM : 0 < M)
    {a q : (Polynomial ℤ)⟦X⟧} (hq : q.constantCoeff = 0) :
    kroneckerHom M hM (qPochhammerInf a q) =
      qPochhammerInf (kroneckerHom M hM a) (kroneckerHom M hM q) := by
  ext N
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf (kroneckerHom_constantCoeff_eq_zero M hM hq)
      (N := N + 1) (Nat.lt_succ_self N), ← kroneckerHom_qPochhammer,
    kroneckerHom_coeff, kroneckerHom_coeff]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < N + 1 :=
    lt_of_le_of_lt (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (Nat.div_le_self N M))
      (Nat.lt_succ_self N)
  rw [coeff_qPochhammer_eq_coeff_qPochhammerInf hq hk_lt]

lemma kroneckerHom_psSum (M : ℕ) (hM : 0 < M)
    (f : ℕ → (Polynomial ℤ)⟦X⟧)
    (hf : ∀ n d, d < n → (f n).coeff d = 0)
    (hfk : ∀ n d, d < n → (kroneckerHom M hM (f n)).coeff d = 0) :
    kroneckerHom M hM (psSum f) = psSum (fun n ↦ kroneckerHom M hM (f n)) := by
  ext N
  rw [coeff_psSum_eq_sum hfk (Nat.lt_succ_self N), map_sum, kroneckerHom_coeff]
  simp_rw [kroneckerHom_coeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < N + 1 :=
    lt_of_le_of_lt (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (Nat.div_le_self N M))
      (Nat.lt_succ_self N)
  rw [coeff_psSum_eq_sum hf hk_lt, map_sum]
  exact map_sum (Polynomial.lcoeff ℤ (N - k * M)) _ _

/-- **Kronecker Uniqueness**: if `P, Q ∈ (Polynomial ℤ)⟦X⟧` both have `T`-degree `< M` at all
`X`-degrees `≤ d`, and `kroneckerHom M hM P = kroneckerHom M hM Q`, then `P.coeff d = Q.coeff d`. -/
lemma coeff_eq_of_kroneckerHom_eq {M d : ℕ} (hM : 0 < M)
    {P Q : (Polynomial ℤ)⟦X⟧}
    (hP : ∀ k ≤ d, (P.coeff k).natDegree < M)
    (hQ : ∀ k ≤ d, (Q.coeff k).natDegree < M)
    (heq : kroneckerHom M hM P = kroneckerHom M hM Q) :
    P.coeff d = Q.coeff d := by
  have hcoeff : ∀ (F : (Polynomial ℤ)⟦X⟧), (∀ k ≤ d, (F.coeff k).natDegree < M) →
      ∀ j < M, (kroneckerHom M hM F).coeff (d * M + j) = (F.coeff d).coeff j := by
    intro F hF j hj
    rw [kroneckerHom_coeff,
      show (d * M + j) / M = d by rw [mul_comm d M, Nat.mul_add_div hM, Nat.div_eq_of_lt hj, add_zero],
      Finset.sum_eq_single d]
    · simp
    · intro k hk hkd
      have hklt : k < d := by have := Finset.mem_range.mp hk; omega
      have h2 : (k + 1) * M ≤ d * M := Nat.mul_le_mul_right M hklt
      rw [add_mul, one_mul] at h2
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hF k hklt.le) (by omega))
    · intro hd; exact (hd (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
  ext j
  by_cases hj : j < M
  · rw [← hcoeff P hP j hj, ← hcoeff Q hQ j hj, heq]
  · have hge : M ≤ j := Nat.le_of_not_lt hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hP d le_rfl) hge),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hQ d le_rfl) hge)]

/-! ### Degree-Bound Closure Lemmas -/

def DegBound (K : ℕ) (F : (Polynomial ℤ)⟦X⟧) : Prop :=
  ∀ m, (F.coeff m).natDegree ≤ m + K

lemma degBound_zero (K : ℕ) : DegBound K 0 := fun m ↦ by simp

lemma degBound_one (K : ℕ) : DegBound K 1 := fun m ↦ by
  rw [PowerSeries.coeff_one]; split_ifs <;> simp

lemma degBound_C_poly {p : Polynomial ℤ} {K : ℕ} (hp : p.natDegree ≤ K) :
    DegBound K (PowerSeries.C p) := fun m ↦ by
  rw [PowerSeries.coeff_C]; split_ifs <;> [exact le_trans hp (by omega); simp]

lemma degBound_X (K : ℕ) : DegBound K (PowerSeries.X : (Polynomial ℤ)⟦X⟧) := fun m ↦ by
  rw [PowerSeries.coeff_X]; split_ifs <;> simp

lemma degBound_add {K : ℕ} {F G : (Polynomial ℤ)⟦X⟧}
    (hF : DegBound K F) (hG : DegBound K G) : DegBound K (F + G) := fun m ↦ by
  rw [map_add]; exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (hF m) (hG m))

lemma degBound_neg {K : ℕ} {F : (Polynomial ℤ)⟦X⟧}
    (hF : DegBound K F) : DegBound K (-F) := fun m ↦ by
  rw [map_neg, Polynomial.natDegree_neg]; exact hF m

lemma degBound_sub {K : ℕ} {F G : (Polynomial ℤ)⟦X⟧}
    (hF : DegBound K F) (hG : DegBound K G) : DegBound K (F - G) := by
  rw [sub_eq_add_neg]; exact degBound_add hF (degBound_neg hG)

lemma degBound_mul {K₁ K₂ : ℕ} {F G : (Polynomial ℤ)⟦X⟧}
    (hF : DegBound K₁ F) (hG : DegBound K₂ G) : DegBound (K₁ + K₂) (F * G) := fun m ↦ by
  rw [PowerSeries.coeff_mul]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun ij hij ↦ ?_⟩
  have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
  have h1 := hF ij.1; have h2 := hG ij.2
  exact le_trans Polynomial.natDegree_mul_le (by omega)

lemma degBound_pow_zero {F : (Polynomial ℤ)⟦X⟧} (hF : DegBound 0 F) (n : ℕ) :
    DegBound 0 (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact degBound_one 0
  | succ n ih => rw [pow_succ]; simpa using degBound_mul ih hF

lemma degBound_invOfUnit_zero {u : (Polynomial ℤ)⟦X⟧}
    (hu : u.constantCoeff = 1) (hB : DegBound 0 u) :
    DegBound 0 (PowerSeries.invOfUnit u 1) := by
  set v := PowerSeries.invOfUnit u 1
  have huv : u * v = 1 := mul_invOfUnit_of_eq_one hu
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      have hv0 : v.coeff 0 = 1 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff, hu] using congrArg (PowerSeries.coeff 0) huv
      simp [hv0]
    | succ m =>
      have hm := congrArg (PowerSeries.coeff (m + 1)) huv
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ u.coeff i * v.coeff j),
        Finset.sum_range_succ'] at hm
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hu, one_mul] at hm
      rw [show v.coeff (m + 1) = -(∑ k ∈ Finset.range (m + 1), u.coeff (k + 1) * v.coeff (m + 1 - (k + 1))) by
          linear_combination hm, Polynomial.natDegree_neg]
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
      have hklt : k < m + 1 := Finset.mem_range.mp hk
      have h1 := hB (k + 1); have h2 := ih (m + 1 - (k + 1)) (by omega)
      exact le_trans Polynomial.natDegree_mul_le (by omega)

lemma degBound_qPochhammer_zero {a q : (Polynomial ℤ)⟦X⟧}
    (ha : DegBound 0 a) (hq : DegBound 0 q) (n : ℕ) :
    DegBound 0 (qPochhammer a q n) := by
  induction n with
  | zero => rw [qPochhammer_zero]; exact degBound_one 0
  | succ n ih =>
    rw [qPochhammer_succ]
    simpa using degBound_mul ih (degBound_sub (degBound_one 0) (by simpa using degBound_mul ha (degBound_pow_zero hq n)))

lemma degBound_qPochhammerInf_zero {a q : (Polynomial ℤ)⟦X⟧}
    (hq0 : q.constantCoeff = 0) (ha : DegBound 0 a) (hq : DegBound 0 q) :
    DegBound 0 (qPochhammerInf a q) := fun m ↦ by
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf hq0 (N := m + 1) (Nat.lt_succ_self m)]
  exact degBound_qPochhammer_zero ha hq (m + 1) m

lemma degBound_psSum {K : ℕ} (f : ℕ → (Polynomial ℤ)⟦X⟧)
    (hf : ∀ n, DegBound K (f n)) : DegBound K (psSum f) := fun m ↦ by
  rw [coeff_psSum, map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]; exact ⟨Nat.zero_le _, fun n _ ↦ hf n m⟩

lemma degBound_qPochhammerHom_T_X (n : ℕ) :
    DegBound n (qPochhammerHom (-PowerSeries.C (Polynomial.X : Polynomial ℤ))
      (-PowerSeries.X) (PowerSeries.X ^ 2) n) := by
  induction n with
  | zero => rw [qPochhammerHom_zero]; exact degBound_one 0
  | succ n ih =>
    rw [qPochhammerHom_succ]
    have h0 : DegBound 0 (-PowerSeries.X * (PowerSeries.X ^ 2) ^ n) := by
      simpa using degBound_mul (degBound_neg (degBound_X 0))
        (degBound_pow_zero (degBound_pow_zero (degBound_X 0) 2) n)
    have hq : DegBound 1 (-PowerSeries.X * (PowerSeries.X ^ 2) ^ n) := fun m ↦ le_trans (h0 m) (by omega)
    simpa [Nat.add_comm] using degBound_mul ih (degBound_sub (degBound_neg (degBound_C_poly (by simp))) hq)

lemma degBound_shift_mul {K : ℕ} {F G : (Polynomial ℤ)⟦X⟧}
    (hF : DegBound K F) (hG : ∀ m, K ≤ m → (G.coeff m).natDegree + K ≤ m)
    (hord : ∀ m < K, G.coeff m = 0) :
    DegBound 0 (F * G) := fun m ↦ by
  rw [PowerSeries.coeff_mul]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun ij hij ↦ ?_⟩
  have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
  dsimp only [Function.comp_apply]
  by_cases hlt : ij.2 < K
  · simp [hord ij.2 hlt]
  · have h1 := hF ij.1; have h2 := hG ij.2 (Nat.le_of_not_lt hlt)
    exact le_trans Polynomial.natDegree_mul_le (by omega)

end Kronecker

end LostNotebook.MockTheta.SixthOrder
