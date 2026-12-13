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

/-- The Kronecker substitution homomorphism `(Polynomial ℤ)⟦X⟧ →+* ℤ⟦X⟧` sending
`X ↦ X^M` and `C Polynomial.X ↦ X`, for any `M > 0`. -/
noncomputable def kroneckerHom (M : ℕ) (hM : 0 < M) : (Polynomial ℤ)⟦X⟧ →+* ℤ⟦X⟧ where
  toFun F := PowerSeries.mk fun N ↦
    ∑ k ∈ Finset.range (N / M + 1), (F.coeff k).coeff (N - k * M)
  map_zero' := by ext N; simp
  map_one' := by
    ext N
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases N with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [PowerSeries.coeff_one]
      split_ifs with hk0
      · subst hk0; rw [Nat.zero_mul, Nat.sub_zero, Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
      · simp
  map_add' F G := by
    ext N; simp [PowerSeries.coeff_mk, Finset.sum_add_distrib]
  map_mul' F G := by
    ext N
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hL : ∑ k ∈ Finset.range (N / M + 1), ((F * G).coeff k).coeff (N - k * M) =
        ∑ k ∈ Finset.range (N / M + 1),
          ∑ ij ∈ HasAntidiagonal.antidiagonal k,
            ∑ ab ∈ HasAntidiagonal.antidiagonal (N - k * M),
              (F.coeff ij.1).coeff ab.1 * (G.coeff ij.2).coeff ab.2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_mul]
      have hsum_coeff : (∑ ij ∈ HasAntidiagonal.antidiagonal k, F.coeff ij.1 * G.coeff ij.2).coeff (N - k * M) =
          ∑ ij ∈ HasAntidiagonal.antidiagonal k, (F.coeff ij.1 * G.coeff ij.2).coeff (N - k * M) :=
        map_sum (Polynomial.lcoeff ℤ (N - k * M)) _ _
      rw [hsum_coeff]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [Polynomial.coeff_mul]
    have hR : ∑ pq ∈ HasAntidiagonal.antidiagonal N,
          (PowerSeries.mk fun n ↦ ∑ i ∈ Finset.range (n / M + 1), (F.coeff i).coeff (n - i * M)).coeff pq.1 *
          (PowerSeries.mk fun n ↦ ∑ j ∈ Finset.range (n / M + 1), (G.coeff j).coeff (n - j * M)).coeff pq.2 =
        ∑ pq ∈ HasAntidiagonal.antidiagonal N,
          ∑ i ∈ Finset.range (pq.1 / M + 1),
            ∑ j ∈ Finset.range (pq.2 / M + 1),
              (F.coeff i).coeff (pq.1 - i * M) * (G.coeff j).coeff (pq.2 - j * M) := by
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hL, hR]
    let S : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)) ×ˢ
        (Finset.range (N + 1) ×ˢ Finset.range (N + 1))).filter
        fun x ↦ (x.1.1 + x.1.2) * M + (x.2.1 + x.2.2) = N
    have hLS : (∑ k ∈ Finset.range (N / M + 1),
          ∑ ij ∈ HasAntidiagonal.antidiagonal k,
            ∑ ab ∈ HasAntidiagonal.antidiagonal (N - k * M),
              (F.coeff ij.1).coeff ab.1 * (G.coeff ij.2).coeff ab.2) =
        ∑ x ∈ S, (F.coeff x.1.1).coeff x.2.1 * (G.coeff x.1.2).coeff x.2.2 := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij (fun p ↦ ((p.1.2.1, p.1.2.2), (p.2.1, p.2.2))) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, HasAntidiagonal.mem_antidiagonal] at hp
        obtain ⟨⟨hk, hij⟩, hab⟩ := hp
        have hkm : p.1.1 * M ≤ N :=
          le_trans (Nat.mul_le_mul_right M (Nat.lt_succ_iff.mp hk)) (Nat.div_mul_le_self N M)
        have hsum : (p.1.2.1 + p.1.2.2) * M + (p.2.1 + p.2.2) = N := by rw [hij]; omega
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by omega, by omega⟩⟩, hsum⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, HasAntidiagonal.mem_antidiagonal] at hp1 hp2
        have h11 : p1.1.2.1 = p2.1.2.1 := congrArg (fun x ↦ x.1.1) heq
        have h12 : p1.1.2.2 = p2.1.2.2 := congrArg (fun x ↦ x.1.2) heq
        have h21 : p1.2.1 = p2.2.1 := congrArg (fun x ↦ x.2.1) heq
        have h22 : p1.2.2 = p2.2.2 := congrArg (fun x ↦ x.2.2) heq
        have hk : p1.1.1 = p2.1.1 := by omega
        refine Sigma.ext (Sigma.ext hk (heq_of_eq (Prod.ext h11 h12))) (heq_of_eq (Prod.ext h21 h22))
      · intro x hx
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
        obtain ⟨_, hsum⟩ := hx
        have hk_le : x.1.1 + x.1.2 ≤ N / M := by rw [Nat.le_div_iff_mul_le hM]; omega
        refine ⟨⟨⟨x.1.1 + x.1.2, (x.1.1, x.1.2)⟩, (x.2.1, x.2.2)⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, HasAntidiagonal.mem_antidiagonal]
        exact ⟨⟨Nat.lt_succ_of_le hk_le, trivial⟩, by omega⟩
      · intro _ _; rfl
    have hRS : (∑ pq ∈ HasAntidiagonal.antidiagonal N,
          ∑ i ∈ Finset.range (pq.1 / M + 1),
            ∑ j ∈ Finset.range (pq.2 / M + 1),
              (F.coeff i).coeff (pq.1 - i * M) * (G.coeff j).coeff (pq.2 - j * M)) =
        ∑ x ∈ S, (F.coeff x.1.1).coeff x.2.1 * (G.coeff x.1.2).coeff x.2.2 := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij
        (fun p ↦ ((p.1.2, p.2), (p.1.1.1 - p.1.2 * M, p.1.1.2 - p.2 * M))) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, HasAntidiagonal.mem_antidiagonal] at hp
        obtain ⟨⟨hpq, hi⟩, hj⟩ := hp
        have him : p.1.2 * M ≤ p.1.1.1 :=
          le_trans (Nat.mul_le_mul_right M (Nat.lt_succ_iff.mp hi)) (Nat.div_mul_le_self _ M)
        have hjm : p.2 * M ≤ p.1.1.2 :=
          le_trans (Nat.mul_le_mul_right M (Nat.lt_succ_iff.mp hj)) (Nat.div_mul_le_self _ M)
        have hsum : (p.1.2 + p.2) * M + ((p.1.1.1 - p.1.2 * M) + (p.1.1.2 - p.2 * M)) = N := by
          rw [add_mul]; omega
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by omega, by omega⟩⟩, hsum⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, HasAntidiagonal.mem_antidiagonal] at hp1 hp2
        have him1 : p1.1.2 * M ≤ p1.1.1.1 :=
          le_trans (Nat.mul_le_mul_right M (Nat.lt_succ_iff.mp hp1.1.2)) (Nat.div_mul_le_self _ M)
        have hjm1 : p1.2 * M ≤ p1.1.1.2 :=
          le_trans (Nat.mul_le_mul_right M (Nat.lt_succ_iff.mp hp1.2)) (Nat.div_mul_le_self _ M)
        have him2 : p2.1.2 * M ≤ p2.1.1.1 :=
          le_trans (Nat.mul_le_mul_right M (Nat.lt_succ_iff.mp hp2.1.2)) (Nat.div_mul_le_self _ M)
        have hjm2 : p2.2 * M ≤ p2.1.1.2 :=
          le_trans (Nat.mul_le_mul_right M (Nat.lt_succ_iff.mp hp2.2)) (Nat.div_mul_le_self _ M)
        have hi : p1.1.2 = p2.1.2 := congrArg (fun x ↦ x.1.1) heq
        have hj : p1.2 = p2.2 := congrArg (fun x ↦ x.1.2) heq
        have ha : p1.1.1.1 - p1.1.2 * M = p2.1.1.1 - p2.1.2 * M := congrArg (fun x ↦ x.2.1) heq
        have hb : p1.1.1.2 - p1.2 * M = p2.1.1.2 - p2.2 * M := congrArg (fun x ↦ x.2.2) heq
        rw [hi] at ha him1; rw [hj] at hb hjm1
        have hp1_eq : p1.1.1 = p2.1.1 := Prod.ext (by omega) (by omega)
        refine Sigma.ext (Sigma.ext hp1_eq (heq_of_eq hi)) (heq_of_eq hj)
      · intro x hx
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
        obtain ⟨_, hsum⟩ := hx
        let p1 := x.1.1 * M + x.2.1
        let p2 := x.1.2 * M + x.2.2
        have hpq : p1 + p2 = N := by dsimp [p1, p2]; rw [add_mul] at hsum; omega
        have hi : x.1.1 ≤ p1 / M := by rw [Nat.le_div_iff_mul_le hM]; omega
        have hj : x.1.2 ≤ p2 / M := by rw [Nat.le_div_iff_mul_le hM]; omega
        refine ⟨⟨⟨(p1, p2), x.1.1⟩, x.1.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, HasAntidiagonal.mem_antidiagonal]
          exact ⟨⟨hpq, Nat.lt_succ_of_le hi⟩, Nat.lt_succ_of_le hj⟩
        · simp [p1, p2]
      · intro _ _; rfl
    rw [hLS, hRS]

lemma kroneckerHom_X (M : ℕ) (hM : 0 < M) :
    kroneckerHom M hM PowerSeries.X = (X : ℤ⟦X⟧) ^ M := by
  ext N
  rw [kroneckerHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  by_cases hNM : N = M
  · subst hNM
    rw [ite_eq_left rfl, Nat.div_self hM]
    simp [Finset.sum_range_succ, PowerSeries.coeff_X]
  · rw [ite_eq_right hNM]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [PowerSeries.coeff_X]
    split_ifs with hk1
    · subst hk1
      rw [one_mul, Polynomial.coeff_one, ite_eq_right]
      have hle : M ≤ N := by
        have : 1 ≤ N / M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact le_trans (by simpa using Nat.mul_le_mul_right M this) (Nat.div_mul_le_self N M)
      omega
    · simp

lemma kroneckerHom_C_X (M : ℕ) (hM : 0 < M) :
    kroneckerHom M hM (PowerSeries.C (Polynomial.X : Polynomial ℤ)) = (X : ℤ⟦X⟧) := by
  ext N
  rw [kroneckerHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_X]
  rw [Finset.sum_eq_single 0]
  · rw [Nat.zero_mul, Nat.sub_zero, PowerSeries.coeff_zero_C, Polynomial.coeff_X]
    by_cases h : N = 1 <;> simp [h, eq_comm]
  · intro k _ hk0; simp [PowerSeries.coeff_C, hk0]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))

lemma kroneckerHom_C_C (M : ℕ) (hM : 0 < M) (c : ℤ) :
    kroneckerHom M hM (PowerSeries.C (Polynomial.C c)) = PowerSeries.C c := by
  ext N
  rw [kroneckerHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rw [Finset.sum_eq_single 0]
  · rw [Nat.zero_mul, Nat.sub_zero, PowerSeries.coeff_zero_C, Polynomial.coeff_C]
  · intro k _ hk0
    rw [PowerSeries.coeff_C, ite_eq_right hk0, Polynomial.coeff_zero]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))

lemma kroneckerHom_constantCoeff_eq_zero (M : ℕ) (hM : 0 < M)
    {F : (Polynomial ℤ)⟦X⟧} (hF : F.constantCoeff = 0) :
    (kroneckerHom M hM F).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, kroneckerHom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, hF]

lemma kroneckerHom_constantCoeff_eq_one (M : ℕ) (hM : 0 < M)
    {F : (Polynomial ℤ)⟦X⟧} (hF : F.constantCoeff = 1) :
    (kroneckerHom M hM F).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, kroneckerHom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, hF]

lemma kroneckerHom_invOfUnit (M : ℕ) (hM : 0 < M)
    {u : (Polynomial ℤ)⟦X⟧} (hu : u.constantCoeff = 1) :
    kroneckerHom M hM (PowerSeries.invOfUnit u 1) =
      PowerSeries.invOfUnit (kroneckerHom M hM u) 1 := by
  have hu' := kroneckerHom_constantCoeff_eq_one M hM hu
  apply (isUnit_of_constantCoeff_eq_one hu').mul_left_cancel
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
  have hq' := kroneckerHom_constantCoeff_eq_zero M hM hq
  ext N
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf hq' (N := N + 1) (Nat.lt_succ_self N),
    ← kroneckerHom_qPochhammer]
  rw [kroneckerHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < N + 1 := by
    have h1 : k ≤ N / M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2 : N / M ≤ N := Nat.div_le_self N M
    omega
  rw [coeff_qPochhammer_eq_coeff_qPochhammerInf hq hk_lt]

lemma kroneckerHom_psSum (M : ℕ) (hM : 0 < M)
    (f : ℕ → (Polynomial ℤ)⟦X⟧)
    (hf : ∀ n d, d < n → (f n).coeff d = 0)
    (hfk : ∀ n d, d < n → (kroneckerHom M hM (f n)).coeff d = 0) :
    kroneckerHom M hM (psSum f) = psSum (fun n ↦ kroneckerHom M hM (f n)) := by
  ext N
  rw [coeff_psSum_eq_sum hfk (Nat.lt_succ_self N), map_sum,
    kroneckerHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  have hsum_comm : ∑ n ∈ Finset.range (N + 1),
        (∑ k ∈ Finset.range (N / M + 1), ((f n).coeff k).coeff (N - k * M)) =
      ∑ k ∈ Finset.range (N / M + 1),
        ∑ n ∈ Finset.range (N + 1), ((f n).coeff k).coeff (N - k * M) := Finset.sum_comm
  rw [show ∑ x ∈ Finset.range (N + 1),
      (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n / M + 1), ((f x).coeff k).coeff (n - k * M)).coeff N =
      ∑ x ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N / M + 1), ((f x).coeff k).coeff (N - k * M) from
    Finset.sum_congr rfl fun _ _ ↦ PowerSeries.coeff_mk _ _, hsum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < N + 1 := by
    have : k ≤ N / M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact lt_of_le_of_lt (le_trans this (Nat.div_le_self N M)) (Nat.lt_succ_self N)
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
    rw [kroneckerHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
    have hdiv : (d * M + j) / M = d := by
      rw [mul_comm d M, Nat.mul_add_div hM, Nat.div_eq_of_lt hj, add_zero]
    rw [hdiv, Finset.sum_eq_single d]
    · simp
    · intro k hk hkd
      have hklt : k < d := by have := Finset.mem_range.mp hk; omega
      have hdeg : (F.coeff k).natDegree < d * M + j - k * M := by
        have h1 := hF k (le_of_lt hklt)
        have h2 : (k + 1) * M ≤ d * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hklt)
        rw [add_mul, one_mul] at h2; omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
    · intro hd; exfalso; exact hd (Finset.mem_range.mpr (Nat.lt_succ_self d))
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
  rw [PowerSeries.coeff_C]
  split_ifs with h
  · exact le_trans hp (by omega)
  · simp

lemma degBound_X (K : ℕ) : DegBound K (PowerSeries.X : (Polynomial ℤ)⟦X⟧) := fun m ↦ by
  rw [PowerSeries.coeff_X]; split_ifs <;> simp

lemma degBound_add {K : ℕ} {F G : (Polynomial ℤ)⟦X⟧}
    (hF : DegBound K F) (hG : DegBound K G) : DegBound K (F + G) := fun m ↦ by
  rw [map_add]
  exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (hF m) (hG m))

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
        have h0 := congrArg (PowerSeries.coeff 0) huv
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hu, one_mul, map_one] at h0
        rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact h0
      simp [hv0]
    | succ m =>
      have hm := congrArg (PowerSeries.coeff (m + 1)) huv
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ u.coeff i * v.coeff j),
        Finset.sum_range_succ'] at hm
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hu, one_mul] at hm
      have hv_eq : v.coeff (m + 1) =
          -(∑ k ∈ Finset.range (m + 1), u.coeff (k + 1) * v.coeff (m + 1 - (k + 1))) := by
        linear_combination hm
      rw [hv_eq, Polynomial.natDegree_neg]
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
      have hklt : k < m + 1 := Finset.mem_range.mp hk
      have h1 := hB (k + 1)
      have h2 := ih (m + 1 - (k + 1)) (by omega)
      exact le_trans Polynomial.natDegree_mul_le (by omega)

lemma degBound_qPochhammer_zero {a q : (Polynomial ℤ)⟦X⟧}
    (ha : DegBound 0 a) (hq : DegBound 0 q) (n : ℕ) :
    DegBound 0 (qPochhammer a q n) := by
  induction n with
  | zero => rw [qPochhammer_zero]; exact degBound_one 0
  | succ n ih =>
    rw [qPochhammer_succ]
    have hfac : DegBound 0 (1 - a * q ^ n) :=
      degBound_sub (degBound_one 0) (by simpa using degBound_mul ha (degBound_pow_zero hq n))
    simpa using degBound_mul ih hfac

lemma degBound_qPochhammerInf_zero {a q : (Polynomial ℤ)⟦X⟧}
    (hq0 : q.constantCoeff = 0) (ha : DegBound 0 a) (hq : DegBound 0 q) :
    DegBound 0 (qPochhammerInf a q) := fun m ↦ by
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf hq0 (N := m + 1) (Nat.lt_succ_self m)]
  exact degBound_qPochhammer_zero ha hq (m + 1) m

lemma degBound_psSum {K : ℕ} (f : ℕ → (Polynomial ℤ)⟦X⟧)
    (hf : ∀ n, DegBound K (f n)) : DegBound K (psSum f) := fun m ↦ by
  rw [coeff_psSum, map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun n _ ↦ hf n m⟩

lemma degBound_qPochhammerHom_T_X (n : ℕ) :
    DegBound n (qPochhammerHom (-PowerSeries.C (Polynomial.X : Polynomial ℤ))
      (-PowerSeries.X) (PowerSeries.X ^ 2) n) := by
  induction n with
  | zero => rw [qPochhammerHom_zero]; exact degBound_one 0
  | succ n ih =>
    rw [qPochhammerHom_succ]
    have hT : DegBound 1 (-PowerSeries.C (Polynomial.X : Polynomial ℤ)) :=
      degBound_neg (degBound_C_poly (by simp))
    have hq : DegBound 1 (-PowerSeries.X * (PowerSeries.X ^ 2) ^ n) := by
      have h0 : DegBound 0 (-PowerSeries.X * (PowerSeries.X ^ 2) ^ n) := by
        simpa using degBound_mul (degBound_neg (degBound_X 0))
          (degBound_pow_zero (degBound_pow_zero (degBound_X 0) 2) n)
      intro m; exact le_trans (h0 m) (by omega)
    simpa [Nat.add_comm] using degBound_mul ih (degBound_sub hT hq)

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
  · rw [hord ij.2 hlt, mul_zero]; simp
  · have h1 := hF ij.1; have h2 := hG ij.2 (Nat.le_of_not_lt hlt)
    exact le_trans Polynomial.natDegree_mul_le (by omega)

end Kronecker

end LostNotebook.MockTheta.SixthOrder
