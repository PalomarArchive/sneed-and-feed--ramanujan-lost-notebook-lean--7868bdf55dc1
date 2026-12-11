/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.Basic
public import LostNotebook.Core.ModularSturm.EtaQuotients

/-!
# Kernel-Verified Truncated `ℤ⟦X⟧` Power-Series Checker

Provides computable `List ℤ` truncated power-series operations (`tZero`, `tOne`, `tAdd`, `tSub`,
`tScale`, `tMul`, `tPow`, `tShift`, `tExpand`, `tDiv`, `tTheta1D`) together with soundness
theorems relating them to `ℤ⟦X⟧` power series (`eulerProd ℤ`, `eulerProdUnit ℤ`, `rogersG ℤ`,
`rogersH ℤ`, `etaFormalProd ℤ N r`) up to degree `M`.

Used to close the finite Sturm-bound coefficient checks (`i ≤ B`, with `B ≤ 64`) via pure kernel
`decide` with zero `native_decide` or external axioms.
-/

@[expose] public section

open Finset PowerSeries LostNotebook LostNotebook.Core.ModularSturm

namespace LostNotebook.FortyIdentities.SturmP236

/-! ### Section 1: Agreement Predicate and Basic `List ℤ` Operations -/

/-- `L : List ℤ` agrees with `f : ℤ⟦X⟧` on all coefficients `i < M`. -/
def Agrees (M : ℕ) (L : List ℤ) (f : ℤ⟦X⟧) : Prop :=
  ∀ i < M, L.getD i 0 = f.coeff i

theorem Agrees.mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) {L : List ℤ} {f : ℤ⟦X⟧}
    (hf : Agrees M₂ L f) : Agrees M₁ L f :=
  fun i hi ↦ hf i (lt_of_lt_of_le hi h)

theorem agrees_zero_iff {M : ℕ} {L : List ℤ} {f : ℤ⟦X⟧} (hf : Agrees M L f)
    (hL : ∀ i < M, L.getD i 0 = 0) : ∀ i < M, f.coeff i = 0 :=
  fun i hi ↦ (hf i hi).symm.trans (hL i hi)

theorem agrees_le_of_lt {B : ℕ} {L : List ℤ} {f : ℤ⟦X⟧} (hf : Agrees (B + 1) L f)
    (hL : L.take (B + 1) = List.replicate (B + 1) 0) :
    ∀ i ≤ B, f.coeff i = 0 := by
  intro i hi
  have hi' : i < B + 1 := Nat.lt_succ_of_le hi
  rw [← hf i hi']
  have h1 : (L.take (B + 1)).getD i 0 = L.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi']
  rw [← h1, hL]
  simp [List.getD_eq_getElem?_getD, hi']

private lemma getD_of_mem_range {M : ℕ} (g : ℕ → ℤ) {i : ℕ} (hi : i < M) :
    ((List.range M).map g).getD i 0 = g i := by
  simp [List.getD_eq_getElem?_getD, hi]

def tZero (M : ℕ) : List ℤ := (List.range M).map (fun _ ↦ 0)

def tOne (M : ℕ) : List ℤ := (List.range M).map (fun i ↦ if i = 0 then 1 else 0)

def tAdd (M : ℕ) (A B : List ℤ) : List ℤ :=
  (List.range M).map (fun i ↦ A.getD i 0 + B.getD i 0)

def tSub (M : ℕ) (A B : List ℤ) : List ℤ :=
  (List.range M).map (fun i ↦ A.getD i 0 - B.getD i 0)

def tScale (M : ℕ) (c : ℤ) (A : List ℤ) : List ℤ :=
  (List.range M).map (fun i ↦ c * A.getD i 0)

/-- Sum of `g j` for `j ∈ [0, n)` via tail-safe fold. -/
def sumRange (n : ℕ) (g : ℕ → ℤ) : ℤ :=
  (List.range n).foldl (fun acc j ↦ acc + g j) 0

private lemma foldl_add_eq (l : List ℕ) (g : ℕ → ℤ) (init : ℤ) :
    l.foldl (fun acc j ↦ acc + g j) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma sumRange_eq_finset_sum (n : ℕ) (g : ℕ → ℤ) :
    sumRange n g = ∑ j ∈ Finset.range n, g j := by
  rw [sumRange, foldl_add_eq, zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

def tMul (M : ℕ) (A B : List ℤ) : List ℤ :=
  (List.range M).map (fun i ↦ sumRange (i + 1) (fun j ↦ A.getD j 0 * B.getD (i - j) 0))

def tPow (M : ℕ) (A : List ℤ) : ℕ → List ℤ
  | 0 => tOne M
  | 1 => A
  | k + 1 => tMul M (tPow M A k) A

def tShift (M v : ℕ) (A : List ℤ) : List ℤ :=
  (List.range M).map (fun i ↦ if v ≤ i then A.getD (i - v) 0 else 0)

def tExpand (M d : ℕ) (A : List ℤ) : List ℤ :=
  (List.range M).map (fun i ↦ if i % d = 0 then A.getD (i / d) 0 else 0)

/-- Computable truncated power-series division `C / A` assuming `A.getD 0 0 = 1`. -/
def tDivAux (C A : List ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 =>
    let prev := tDivAux C A n
    let s := sumRange n (fun j ↦ prev.getD j 0 * A.getD (n - j) 0)
    prev ++ [C.getD n 0 - s]

def tDiv (M : ℕ) (C A : List ℤ) : List ℤ := tDivAux C A M

/-! ### Section 2: Soundness Lemmas for `Agrees` -/

theorem agrees_zero (M : ℕ) : Agrees M (tZero M) 0 := by
  intro i hi; simp [tZero]

theorem agrees_one (M : ℕ) : Agrees M (tOne M) 1 := by
  intro i hi
  rw [tOne, getD_of_mem_range _ hi, PowerSeries.coeff_one]

theorem agrees_add {M : ℕ} {A B : List ℤ} {f g : ℤ⟦X⟧}
    (hf : Agrees M A f) (hg : Agrees M B g) :
    Agrees M (tAdd M A B) (f + g) := by
  intro i hi
  rw [tAdd, getD_of_mem_range _ hi, map_add, hf i hi, hg i hi]

theorem agrees_sub {M : ℕ} {A B : List ℤ} {f g : ℤ⟦X⟧}
    (hf : Agrees M A f) (hg : Agrees M B g) :
    Agrees M (tSub M A B) (f - g) := by
  intro i hi
  rw [tSub, getD_of_mem_range _ hi, map_sub, hf i hi, hg i hi]

theorem agrees_scale {M : ℕ} {c : ℤ} {A : List ℤ} {f : ℤ⟦X⟧}
    (hf : Agrees M A f) :
    Agrees M (tScale M c A) (PowerSeries.C c * f) := by
  intro i hi
  rw [tScale, getD_of_mem_range _ hi, PowerSeries.coeff_C_mul, hf i hi]

theorem agrees_mul {M : ℕ} {A B : List ℤ} {f g : ℤ⟦X⟧}
    (hf : Agrees M A f) (hg : Agrees M B g) :
    Agrees M (tMul M A B) (f * g) := by
  intro i hi
  rw [tMul, getD_of_mem_range _ hi, sumRange_eq_finset_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * g.coeff b)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < M := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hi
  have hij : i - j < M := lt_of_le_of_lt (Nat.sub_le i j) hi
  rw [hf j hj', hg (i - j) hij]

theorem agrees_pow {M : ℕ} {A : List ℤ} {f : ℤ⟦X⟧} (hf : Agrees M A f) (k : ℕ) :
    Agrees M (tPow M A k) (f ^ k) := by
  induction k with
  | zero => simpa [tPow] using agrees_one M
  | succ k ih =>
    cases k with
    | zero => simpa [tPow] using hf
    | succ k' =>
      change Agrees M (tMul M (tPow M A (k' + 1)) A) (f ^ (k' + 1 + 1))
      rw [pow_succ]
      exact agrees_mul ih hf

theorem agrees_shift {M v : ℕ} {A : List ℤ} {f : ℤ⟦X⟧} (hf : Agrees M A f) :
    Agrees M (tShift M v A) ((X : ℤ⟦X⟧) ^ v * f) := by
  intro i hi
  rw [tShift, getD_of_mem_range _ hi, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · exact hf (i - v) (lt_of_le_of_lt (Nat.sub_le i v) hi)
  · rfl

theorem agrees_expand {M d : ℕ} (hd : d ≠ 0) {A : List ℤ} {f : ℤ⟦X⟧} (hf : Agrees M A f) :
    Agrees M (tExpand M d A) (f.expand d hd) := by
  intro i hi
  rw [tExpand, getD_of_mem_range _ hi]
  by_cases hdiv : d ∣ i
  · have hmod : i % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
    rw [ite_eq_left hmod]
    obtain ⟨k, rfl⟩ := hdiv
    have hkd : d * k / d = k := Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd)
    rw [hkd, PowerSeries.coeff_expand_mul]
    have hkM : k < M := by
      have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
      nlinarith
    exact hf k hkM
  · have hmod : i % d ≠ 0 := fun h ↦ hdiv (Nat.dvd_of_mod_eq_zero h)
    rw [ite_eq_right hmod, PowerSeries.coeff_expand_of_not_dvd d hd f hdiv]

/-- Verification-based division soundness: if `LA` agrees with `a` (`a.coeff 0 = 1`),
`LC` agrees with `c = a * b`, and `tMul M LA LB = LC.take M` (or matches `LC` entrywise),
then `LB` agrees with `b`! -/
theorem agrees_of_mul_eq {M : ℕ} {LA LB LC : List ℤ} {a b c : ℤ⟦X⟧}
    (ha : Agrees M LA a) (hc : Agrees M LC c)
    (h0 : a.coeff 0 = 1) (hmul : a * b = c)
    (hcheck : tMul M LA LB = LC) :
    Agrees M LB b := by
  have hchk : ∀ i < M, (tMul M LA LB).getD i 0 = LC.getD i 0 := fun i _ ↦ by rw [hcheck]
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have h1 := hchk i hi
    rw [tMul, getD_of_mem_range _ hi, sumRange_eq_finset_sum, hc i hi, ← hmul,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ a.coeff x * b.coeff y)] at h1
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h1
    have h0L : LA.getD 0 0 = 1 := (ha 0 (Nat.zero_lt_of_lt hi)).trans h0
    simp only [Nat.sub_zero, h0L, h0, one_mul] at h1
    have htail : ∑ j ∈ Finset.range i, LA.getD (j + 1) 0 * LB.getD (i - (j + 1)) 0 =
        ∑ j ∈ Finset.range i, a.coeff (j + 1) * b.coeff (i - (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < i := Finset.mem_range.mp hj
      rw [ha (j + 1) (lt_of_le_of_lt (Nat.succ_le_of_lt hj_lt) hi),
        ih (i - (j + 1)) (by omega) (by omega)]
    rw [htail] at h1
    linarith

/-! ### Section 3: Computable `theta1D` and Pre-Verified Base Series up to Degree `65` -/

/-- Computable coefficient `i` of `theta1D Q s` summing over `m ∈ [-K, K]`. -/
def tTheta1DBoundedCoeff (K : ℕ) (Q : ℤ → ℕ) (s : ℤ → ℤ) (i : ℕ) : ℤ :=
  let pos := sumRange (K + 1) (fun k ↦ if Q (k : ℤ) = i then s (k : ℤ) else 0)
  let neg := sumRange K (fun k ↦ if Q (-((k + 1 : ℕ) : ℤ)) = i then s (-((k + 1 : ℕ) : ℤ)) else 0)
  pos + neg

def tTheta1DBounded (M K : ℕ) (Q : ℤ → ℕ) (s : ℤ → ℤ) : List ℤ :=
  (List.range M).map (tTheta1DBoundedCoeff K Q s)

theorem agrees_theta1D_bounded {M K : ℕ} {Q : ℤ → ℕ} (hQ : ∀ m : ℤ, m.natAbs ≤ Q m + 1)
    (hK : ∀ m : ℤ, Q m < M → m.natAbs ≤ K) (s : ℤ → ℤ) :
    Agrees M (tTheta1DBounded M K Q s) (theta1D Q s) := by
  intro i hi
  rw [tTheta1DBounded, getD_of_mem_range _ hi, tTheta1DBoundedCoeff, sumRange_eq_finset_sum,
    sumRange_eq_finset_sum, coeff_theta1D_eq_finsum hQ]
  let f : ℤ → ℤ := fun m ↦ if Q m = i then s m else 0
  have hsub : Function.support f ⊆ ↑(Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
    intro m hm
    simp only [Function.mem_support, ne_eq, f] at hm
    have hQm : Q m = i := by by_contra hne; exact hm (ite_eq_right hne)
    have hle := hK m (hQm ▸ hi)
    simp only [Finset.coe_Icc, Set.mem_Icc]; omega
  rw [finsum_eq_sum_of_support_subset _ hsub]
  change (∑ k ∈ Finset.range (K + 1), f (k : ℤ)) +
      (∑ k ∈ Finset.range K, f (-((k + 1 : ℕ) : ℤ))) =
    ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f m
  have hdisj : Disjoint
      ((Finset.range (K + 1)).image (fun k : ℕ ↦ (k : ℤ)))
      ((Finset.range K).image (fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
    omega
  have hunion :
      (Finset.range (K + 1)).image (fun k : ℕ ↦ (k : ℤ)) ∪
      (Finset.range K).image (fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ)) =
      Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    · intro ⟨hm1, hm2⟩
      rcases le_or_gt 0 m with h0 | h0
      · left; exact ⟨m.toNat, by omega, by omega⟩
      · right; exact ⟨(-m - 1).toNat, by omega, by omega⟩
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · exact (Finset.sum_image (f := f) (g := fun k : ℕ ↦ (k : ℤ))
      (fun a _ b _ h ↦ Int.ofNat.inj h)).symm
  · exact (Finset.sum_image (f := f) (g := fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ))
      (fun a _ b _ h ↦ by dsimp only at h; omega)).symm

private lemma agrees_of_list_eq {M : ℕ} {L₁ L₂ : List ℤ} {f : ℤ⟦X⟧}
    (h1 : Agrees M L₁ f) (heq : L₂ = L₁) :
    Agrees M L₂ f := heq ▸ h1

/-- Pre-verified literal 65-term truncations of `eulerProd ℤ`, `theta1D qA sAlt`, `theta1D qB sAlt`,
`(eulerProdUnit ℤ)⁻¹`, `rogersG ℤ`, and `rogersH ℤ`. -/
def tEuler65 : List ℤ :=
  [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1,
   0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
   0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

def tThetaA65 : List ℤ :=
  [1, 0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, -1, 0, 0, 0, 0]

def tThetaB65 : List ℤ :=
  [1, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0,
   -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
   -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def tEulerInv65 : List ℤ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627,
   792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310,
   14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558,
   124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823,
   614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630]

def tRogersG65 : List ℤ :=
  [1, 1, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 9, 10, 12, 14, 17, 19, 23, 26, 31, 35, 41, 46, 54,
   61, 70, 79, 91, 102, 117, 131, 149, 167, 189, 211, 239, 266, 299, 333, 374, 415, 465,
   515, 575, 637, 709, 783, 871, 961, 1065, 1174, 1299, 1429, 1579, 1735, 1913, 2100,
   2311, 2533, 2785, 3049, 3345, 3659, 4010]

def tRogersH65 : List ℤ :=
  [1, 0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 6, 6, 8, 9, 11, 12, 15, 16, 20, 22, 26, 29, 35,
   38, 45, 50, 58, 64, 75, 82, 95, 105, 120, 133, 152, 167, 190, 210, 237, 261, 295, 324,
   364, 401, 448, 493, 551, 604, 673, 739, 820, 899, 997, 1091, 1207, 1321, 1457, 1593,
   1756, 1916, 2108, 2301, 2525]

theorem agrees_tEuler65 : Agrees 65 tEuler65 (eulerProd ℤ) := by
  rw [eulerProd_eq_theta1D]
  refine agrees_of_list_eq (agrees_theta1D_bounded (M := 65) (K := 7) bound_qPent ?_ sAlt) (by decide)
  intro m hm
  have h := two_mul_qPent m
  rcases le_or_gt 0 m with h0 | h0
  · have : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg h0
    by_contra hgt; have : 8 ≤ m := by omega
    nlinarith
  · have : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos h0.le
    by_contra hgt; have : m ≤ -8 := by omega
    nlinarith

theorem agrees_tThetaA65 : Agrees 65 tThetaA65 (rogersG ℤ * eulerProd ℤ) := by
  rw [rogersG_mul_eulerProd_eq_theta1D]
  refine agrees_of_list_eq (agrees_theta1D_bounded (M := 65) (K := 6) bound_qA ?_ sAlt) (by decide)
  intro m hm
  have h := two_mul_qA m
  rcases le_or_gt 0 m with h0 | h0
  · have : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg h0
    by_contra hgt; have : 7 ≤ m := by omega
    nlinarith
  · have : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos h0.le
    by_contra hgt; have : m ≤ -7 := by omega
    nlinarith

theorem agrees_tThetaB65 : Agrees 65 tThetaB65 (rogersH ℤ * eulerProd ℤ) := by
  rw [rogersH_mul_eulerProd_eq_theta1D]
  refine agrees_of_list_eq (agrees_theta1D_bounded (M := 65) (K := 6) bound_qB ?_ sAlt) (by decide)
  intro m hm
  have h := two_mul_qB m
  rcases le_or_gt 0 m with h0 | h0
  · have : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg h0
    by_contra hgt; have : 7 ≤ m := by omega
    nlinarith
  · have : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos h0.le
    by_contra hgt; have : m ≤ -7 := by omega
    nlinarith

theorem agrees_tEulerInv65 :
    Agrees 65 tEulerInv65 (((eulerProdUnit ℤ one_ne_zero)⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
  refine agrees_of_mul_eq (LA := tEuler65) (LB := tEulerInv65) (LC := tOne 65)
    agrees_tEuler65 (agrees_one 65) ?_ ?_ (by decide +kernel)
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProd]
  · have h : eulerProd ℤ = (eulerProdUnit ℤ one_ne_zero : ℤ⟦X⟧) := by
      simp [coe_eulerProdUnit, eulerProdPow_one]
    rw [h, Units.mul_inv]

theorem agrees_tRogersG65 : Agrees 65 tRogersG65 (rogersG ℤ) := by
  refine agrees_of_mul_eq (LA := tEuler65) (LB := tRogersG65) (LC := tThetaA65)
    agrees_tEuler65 agrees_tThetaA65 ?_ (mul_comm _ _) (by decide +kernel)
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProd]

theorem agrees_tRogersH65 : Agrees 65 tRogersH65 (rogersH ℤ) := by
  refine agrees_of_mul_eq (LA := tEuler65) (LB := tRogersH65) (LC := tThetaB65)
    agrees_tEuler65 agrees_tThetaB65 ?_ (mul_comm _ _) (by decide +kernel)
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProd]

/-! ### Section 4: Computable `etaFormalProd` and `rrU`/`rrV` Formal Series -/

/-- Computable truncation of `((eulerProdUnit ℤ hδ) ^ e)` for `δ > 0` and `e : ℤ`, assuming `M ≤ 65`. -/
def tEulerPowZ (M δ : ℕ) (e : ℤ) : List ℤ :=
  if 0 ≤ e then
    tPow M (tExpand M δ tEuler65) e.toNat
  else
    tPow M (tExpand M δ tEulerInv65) (-e).toNat

theorem agrees_tEulerPowZ {M δ : ℕ} (hM : M ≤ 65) (hδ : δ ≠ 0) (e : ℤ) :
    Agrees M (tEulerPowZ M δ e) (((eulerProdUnit ℤ hδ ^ e : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) := by
  have hunit_pos : (eulerProdUnit ℤ hδ : ℤ⟦X⟧) = (eulerProd ℤ).expand δ hδ := by
    rw [coe_eulerProdUnit, eulerProdPow_eq_expand ℤ hδ]
  have hunit_inv : (((eulerProdUnit ℤ hδ)⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
      (((eulerProdUnit ℤ one_ne_zero)⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧).expand δ hδ := by
    have hmul : (eulerProdUnit ℤ hδ : ℤ⟦X⟧) *
        ((((eulerProdUnit ℤ one_ne_zero)⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧).expand δ hδ) = 1 := by
      rw [hunit_pos, ← map_mul]
      have h1 : eulerProd ℤ * (((eulerProdUnit ℤ one_ne_zero)⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) = 1 := by
        have he : eulerProd ℤ = (eulerProdUnit ℤ one_ne_zero : ℤ⟦X⟧) := by
          simp [coe_eulerProdUnit, eulerProdPow_one]
        rw [he, Units.mul_inv]
      rw [h1, map_one]
    exact (Units.isUnit (eulerProdUnit ℤ hδ)).mul_left_cancel
      (by rw [Units.mul_inv, hmul])
  rw [tEulerPowZ]
  split_ifs with he
  · lift e to ℕ using he
    simp only [Int.toNat_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hunit_pos]
    exact agrees_pow (agrees_expand hδ (agrees_tEuler65.mono hM)) e
  · have hneg : 0 ≤ -e := by omega
    lift -e to ℕ using hneg with n hn
    have he' : e = -(n : ℤ) := by omega
    rw [he', Int.toNat_natCast, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
      hunit_inv]
    exact agrees_pow (agrees_expand hδ (agrees_tEulerInv65.mono hM)) n

/-- Computable truncation of `etaFormalProd ℤ N r` over a divisor list `ds` (with `ds = N.divisors.toList`
or explicit sorted divisor list). -/
def tEtaList (M : ℕ) (ds : List ℕ) (r : ℕ → ℤ) : List ℤ :=
  ds.foldl (fun acc δ ↦ if r δ = 0 then acc else tMul M acc (tEulerPowZ M δ (r δ))) (tOne M)

private lemma agrees_tEtaList_aux {M : ℕ} (hM : M ≤ 65) (ds : List ℕ) (hnd : ds.Nodup)
    (hpos : ∀ δ ∈ ds, δ ≠ 0) (r : ℕ → ℤ) {acc : List ℤ} {f : ℤ⟦X⟧} (hacc : Agrees M acc f) :
    Agrees M (ds.foldl (fun a δ ↦ if r δ = 0 then a else tMul M a (tEulerPowZ M δ (r δ))) acc)
      (f * ∏ δ ∈ ds.toFinset, if h : δ = 0 then 1 else ((eulerProdUnit ℤ h ^ r δ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) := by
  induction ds generalizing acc f with
  | nil => simpa using hacc
  | cons d ds ih =>
    simp only [List.foldl_cons, List.toFinset_cons]
    have hd_not : d ∉ ds.toFinset := by
      rw [List.mem_toFinset]; exact (List.nodup_cons.mp hnd).1
    have hd0 : d ≠ 0 := hpos d (List.mem_cons_self ..)
    rw [Finset.prod_insert hd_not, dite_eq_right hd0, ← mul_assoc]
    refine ih (List.nodup_cons.mp hnd).2 (fun δ hδ ↦ hpos δ (List.mem_cons_of_mem d hδ)) ?_
    split_ifs with hr
    · simpa [hr] using hacc
    · exact agrees_mul hacc (agrees_tEulerPowZ hM hd0 (r d))

theorem agrees_tEtaList {M N : ℕ} (hM : M ≤ 65) {ds : List ℕ} (hnd : ds.Nodup)
    (hds : ds.toFinset = N.divisors) (r : ℕ → ℤ) :
    Agrees M (tEtaList M ds r) (etaFormalProd ℤ N r) := by
  have hpos : ∀ δ ∈ ds, δ ≠ 0 := fun δ hδ ↦ by
    have hmem : δ ∈ N.divisors := hds ▸ List.mem_toFinset.mpr hδ
    exact (Nat.pos_of_mem_divisors hmem).ne'
  have h := agrees_tEtaList_aux hM ds hnd hpos r (agrees_one M)
  simpa [tEtaList, etaFormalProd, hds] using h

/-- Formal `U_{a,b}(X) = G(X^a) G(X^b) + X^{(a+b)/5} H(X^a) H(X^b)` in `ℤ⟦X⟧`. -/
noncomputable def formalU (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : ℤ⟦X⟧ :=
  (rogersG ℤ).expand a ha * (rogersG ℤ).expand b hb +
    (X : ℤ⟦X⟧) ^ ((a + b) / 5) * ((rogersH ℤ).expand a ha * (rogersH ℤ).expand b hb)

/-- Formal `V_{a,b}(X) = G(X^a) H(X^b) - X^{(a-b)/5} G(X^b) H(X^a)` in `ℤ⟦X⟧`. -/
noncomputable def formalV (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : ℤ⟦X⟧ :=
  (rogersG ℤ).expand a ha * (rogersH ℤ).expand b hb -
    (X : ℤ⟦X⟧) ^ ((a - b) / 5) * ((rogersG ℤ).expand b hb * (rogersH ℤ).expand a ha)

def tFormalU (M a b : ℕ) : List ℤ :=
  tAdd M (tMul M (tExpand M a tRogersG65) (tExpand M b tRogersG65))
    (tShift M ((a + b) / 5) (tMul M (tExpand M a tRogersH65) (tExpand M b tRogersH65)))

def tFormalV (M a b : ℕ) : List ℤ :=
  tSub M (tMul M (tExpand M a tRogersG65) (tExpand M b tRogersH65))
    (tShift M ((a - b) / 5) (tMul M (tExpand M b tRogersG65) (tExpand M a tRogersH65)))

theorem agrees_tFormalU {M a b : ℕ} (hM : M ≤ 65) (ha : a ≠ 0) (hb : b ≠ 0) :
    Agrees M (tFormalU M a b) (formalU a b ha hb) :=
  agrees_add (agrees_mul (agrees_expand ha (agrees_tRogersG65.mono hM))
      (agrees_expand hb (agrees_tRogersG65.mono hM)))
    (agrees_shift (agrees_mul (agrees_expand ha (agrees_tRogersH65.mono hM))
      (agrees_expand hb (agrees_tRogersH65.mono hM))))

theorem agrees_tFormalV {M a b : ℕ} (hM : M ≤ 65) (ha : a ≠ 0) (hb : b ≠ 0) :
    Agrees M (tFormalV M a b) (formalV a b ha hb) :=
  agrees_sub (agrees_mul (agrees_expand ha (agrees_tRogersG65.mono hM))
      (agrees_expand hb (agrees_tRogersH65.mono hM)))
    (agrees_shift (agrees_mul (agrees_expand hb (agrees_tRogersG65.mono hM))
      (agrees_expand ha (agrees_tRogersH65.mono hM))))

end LostNotebook.FortyIdentities.SturmP236
