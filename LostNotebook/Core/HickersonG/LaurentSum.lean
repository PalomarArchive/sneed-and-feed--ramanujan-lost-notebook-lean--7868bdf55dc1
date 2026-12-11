/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import LostNotebook.Core.AppellLerch

/-!
# Formal Laurent Series (`LSQ = HahnSeries ℤ ℚ`) and Locally-Finite Bilateral Sums

Foundational formal Laurent-series infrastructure for Hickerson's (1988) `g(x, q)` calculus:
* `LSQ`: formal Laurent series `HahnSeries ℤ ℚ` (a `Field`).
* `qPow`, `zC`, `zSignPow`: integer powers `q^k`, scalar constants, and sign powers `s^n`.
* `toLSQ`: injective ring homomorphism `ℤ⟦X⟧ →+* LSQ`.
* `IsSummableLS`, `lsSum`: locally-finite bilateral sums `∑_{n ∈ ℤ} f n` in `LSQ`, with
  linearity, multiplication, index shifting, negation, even/odd splitting, and Fubini swap.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook

namespace LostNotebook.Core.HickersonG

/-- Formal Laurent series over `ℚ` (`ℚ⸨X⸩`), a `Field` into which `ℤ⟦X⟧` embeds injectively. -/
abbrev LSQ := HahnSeries ℤ ℚ

/-- Integer power `q^k` in `LSQ`. -/
noncomputable def qPow (k : ℤ) : LSQ := HahnSeries.single k (1 : ℚ)

/-- Scalar embedding `ℤ →+* LSQ`. -/
noncomputable def zC (n : ℤ) : LSQ := HahnSeries.single 0 (n : ℚ)

@[simp] lemma qPow_zero : qPow 0 = 1 := rfl

lemma qPow_add (a b : ℤ) : qPow (a + b) = qPow a * qPow b := by
  simp [qPow, HahnSeries.single_mul_single]

lemma qPow_mul_qPow (a b : ℤ) : qPow a * qPow b = qPow (a + b) :=
  (qPow_add a b).symm

lemma qPow_ne_zero (a : ℤ) : qPow a ≠ 0 := by
  intro h
  have hc := congrArg (fun f : LSQ ↦ f.coeff a) h
  simp [qPow] at hc

@[simp] lemma qPow_inv (a : ℤ) : (qPow a)⁻¹ = qPow (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [qPow_mul_qPow, add_neg_cancel, qPow_zero]

lemma qPow_pow (a : ℤ) (n : ℕ) : (qPow a) ^ n = qPow (a * n) := by
  induction n with
  | zero => simp [qPow_zero]
  | succ n ih =>
    rw [pow_succ, ih, qPow_mul_qPow]
    congr 1; push_cast; ring

lemma qPow_zpow (a b : ℤ) : (qPow a) ^ b = qPow (a * b) := by
  cases b with
  | ofNat n => simpa [Int.ofNat_eq_natCast] using qPow_pow a n
  | negSucc n =>
    rw [zpow_negSucc, qPow_pow, qPow_inv]
    congr 1
    rw [Int.negSucc_eq]
    push_cast
    ring

@[simp] lemma coeff_qPow (a d : ℤ) : (qPow a).coeff d = if a = d then 1 else 0 := by
  simp [qPow, HahnSeries.coeff_single, eq_comm]

lemma coeff_qPow_mul (a : ℤ) (f : LSQ) (d : ℤ) :
    (qPow a * f).coeff d = f.coeff (d - a) := by
  rw [qPow, HahnSeries.coeff_single_mul, one_mul]

lemma coeff_mul_qPow (f : LSQ) (a : ℤ) (d : ℤ) :
    (f * qPow a).coeff d = f.coeff (d - a) := by
  rw [mul_comm, coeff_qPow_mul]

@[simp] lemma zC_zero : zC 0 = 0 := by simp [zC]
@[simp] lemma zC_one : zC 1 = 1 := rfl
@[simp] lemma zC_neg (n : ℤ) : zC (-n) = -zC n := by
  ext d; simp [zC, HahnSeries.coeff_single]
@[simp] lemma zC_add (m n : ℤ) : zC (m + n) = zC m + zC n := by
  ext d; simp [zC, HahnSeries.coeff_single]
@[simp] lemma zC_mul (m n : ℤ) : zC (m * n) = zC m * zC n := by
  simp [zC, HahnSeries.single_mul_single]

lemma zC_pow (n : ℤ) (k : ℕ) : (zC n) ^ k = zC (n ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, ← zC_mul]

lemma zC_ne_zero {n : ℤ} (hn : n ≠ 0) : zC n ≠ 0 := by
  intro h
  have hc := congrArg (fun f : LSQ ↦ f.coeff 0) h
  simp only [zC, HahnSeries.coeff_single_same, HahnSeries.coeff_zero, Int.cast_eq_zero] at hc
  exact hn hc

lemma coeff_zC_mul (n : ℤ) (f : LSQ) (d : ℤ) :
    (zC n * f).coeff d = (n : ℚ) * f.coeff d := by
  rw [zC, HahnSeries.coeff_single_zero_mul]

/-- Sign power `s^n` in `LSQ` for `s : ℤ` with `s^2 = 1` (depends only on `n % 2`). -/
noncomputable def zSignPow (s : ℤ) (n : ℤ) : LSQ :=
  if n % 2 = 0 then 1 else zC s

@[simp] lemma zSignPow_zero (s : ℤ) : zSignPow s 0 = 1 := by simp [zSignPow]
@[simp] lemma zSignPow_one (s : ℤ) : zSignPow s 1 = zC s := by simp [zSignPow]

lemma zSignPow_add {s : ℤ} (hs : s ^ 2 = 1) (m n : ℤ) :
    zSignPow s (m + n) = zSignPow s m * zSignPow s n := by
  have hs2 : zC s * zC s = 1 := by
    rw [← zC_mul, ← sq, hs, zC_one]
  unfold zSignPow
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hn with hn | hn
  · have hmn : (m + n) % 2 = 0 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 = 1 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 = 1 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 = 0 := by omega
    simp [hm, hn, hmn, hs2]

lemma zSignPow_ofNat {s : ℤ} (hs : s ^ 2 = 1) (n : ℕ) :
    zSignPow s (n : ℤ) = (zC s) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, zSignPow_add hs, ih, zSignPow_one, pow_succ]

lemma zSignPow_neg (s n : ℤ) : zSignPow s (-n) = zSignPow s n := by
  unfold zSignPow
  simp

lemma zSignPow_mul_sign (s₁ s₂ n : ℤ) :
    zSignPow (s₁ * s₂) n = zSignPow s₁ n * zSignPow s₂ n := by
  unfold zSignPow
  split_ifs <;> simp

lemma zSignPow_one_base (n : ℤ) : zSignPow 1 n = 1 := by
  unfold zSignPow; split_ifs <;> simp

lemma zSignPow_sq {s : ℤ} (hs : s ^ 2 = 1) (n : ℤ) :
    zSignPow s n * zSignPow s n = 1 := by
  rw [← zSignPow_add hs, show n + n = 2 * n by ring]
  unfold zSignPow
  simp [Int.mul_emod_right]

lemma zSignPow_two_mul (s m : ℤ) : zSignPow s (2 * m) = 1 := by
  unfold zSignPow; simp

lemma zSignPow_two_mul_add_one (s m : ℤ) : zSignPow s (2 * m + 1) = zC s := by
  unfold zSignPow
  have h : (2 * m + 1) % 2 = 1 := by omega
  simp [h]

lemma zSignPow_ne_zero {s : ℤ} (hs : s ^ 2 = 1) (n : ℤ) : zSignPow s n ≠ 0 := by
  intro h
  have h1 := zSignPow_sq hs n
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

lemma coeff_zSignPow_mul (s n : ℤ) (f : LSQ) (d : ℤ) :
    (zSignPow s n * f).coeff d = (if n % 2 = 0 then (1 : ℚ) else (s : ℚ)) * f.coeff d := by
  unfold zSignPow
  split_ifs <;> simp [coeff_zC_mul]

/-- Injective ring homomorphism embedding `ℤ⟦X⟧` into `LSQ = HahnSeries ℤ ℚ`. -/
noncomputable def toLSQ : ℤ⟦X⟧ →+* LSQ :=
  (HahnSeries.ofPowerSeries ℤ ℚ).comp (PowerSeries.map (Int.castRingHom ℚ))

lemma toLSQ_injective : Function.Injective toLSQ := by
  intro f g h
  have h1 : PowerSeries.map (Int.castRingHom ℚ) f = PowerSeries.map (Int.castRingHom ℚ) g :=
    HahnSeries.ofPowerSeries_injective h
  ext n
  have hn := congrArg (PowerSeries.coeff n) h1
  simp only [PowerSeries.coeff_map, Int.coe_castRingHom] at hn
  exact Int.cast_injective hn

@[simp] lemma coeff_toLSQ_ofNat (f : ℤ⟦X⟧) (n : ℕ) :
    (toLSQ f).coeff (n : ℤ) = (f.coeff n : ℚ) := by
  simp only [toLSQ, RingHom.comp_apply, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_map, eq_intCast]

lemma coeff_toLSQ_neg (f : ℤ⟦X⟧) {d : ℤ} (hd : d < 0) :
    (toLSQ f).coeff d = 0 := by
  simp only [toLSQ, RingHom.comp_apply, HahnSeries.ofPowerSeries_apply]
  rw [HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  simp at hn
  omega

@[simp] lemma toLSQ_X : toLSQ (X : ℤ⟦X⟧) = qPow 1 := by
  ext d
  cases d with
  | ofNat n =>
    change (toLSQ (X : ℤ⟦X⟧)).coeff (n : ℤ) = (qPow 1).coeff (n : ℤ)
    rw [coeff_toLSQ_ofNat, coeff_qPow, PowerSeries.coeff_X]
    by_cases h1 : n = 1
    · subst h1; simp
    · have h1z : (1 : ℤ) ≠ (n : ℤ) := by omega
      simp [h1, h1z]
  | negSucc n =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero n), coeff_qPow, ite_eq_right (by omega)]

lemma toLSQ_X_pow (n : ℕ) : toLSQ ((X : ℤ⟦X⟧) ^ n) = qPow (n : ℤ) := by
  rw [map_pow, toLSQ_X, qPow_pow, one_mul]

lemma toLSQ_intCast (n : ℤ) : toLSQ (n : ℤ⟦X⟧) = zC n := by
  ext d
  cases d with
  | ofNat k =>
    change (toLSQ (n : ℤ⟦X⟧)).coeff (k : ℤ) = (zC n).coeff (k : ℤ)
    rw [coeff_toLSQ_ofNat, zC, HahnSeries.coeff_single]
    cases k with
    | zero => simp
    | succ k =>
      have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hk]
      have : (n : ℤ⟦X⟧) = PowerSeries.C n := by simp
      rw [this, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k), Int.cast_zero]
  | negSucc k =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero k), zC, HahnSeries.coeff_single,
      ite_eq_right (by omega)]

lemma toLSQ_invOfUnit {u : ℤ⟦X⟧} (hu : u.constantCoeff = 1) :
    toLSQ (PowerSeries.invOfUnit u 1) = (toLSQ u)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one]

/-- Every upper half-line `Set.Ici B ⊆ ℤ` is partially well-ordered. -/
lemma isPWO_Ici_int (B : ℤ) : (Set.Ici B).IsPWO := by
  have hwf : Set.IsWF (Set.Ici B) := by
    refine WellFounded.mono
      (InvImage.wf (fun x : Set.Ici B ↦ ((x : ℤ) - B).toNat) wellFounded_lt) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    change (a - B).toNat < (b - B).toNat
    simp only [Set.mem_Ici] at ha hb
    change a < b at hab
    omega
  exact hwf.isPWO

/-- Construct a Laurent series from a coefficient function bounded below by `B : ℤ`. -/
noncomputable def mkLS (c : ℤ → ℚ) (B : ℤ) (hB : ∀ d < B, c d = 0) : LSQ where
  coeff := c
  isPWO_support' := by
    have hsub : Function.support c ⊆ Set.Ici B := by
      intro d hd
      by_contra hlt
      exact hd (hB d (not_le.mp hlt))
    exact (isPWO_Ici_int B).mono hsub

@[simp] lemma coeff_mkLS (c : ℤ → ℚ) (B : ℤ) (hB : ∀ d < B, c d = 0) (d : ℤ) :
    (mkLS c B hB).coeff d = c d := rfl

/-- Predicate for a bilaterally summable family `f : ℤ → LSQ`:
uniform lower support bound `B` and coefficientwise finite cutoff. -/
structure IsSummableLS (f : ℤ → LSQ) : Prop where
  bddBelow : ∃ B : ℤ, ∀ n : ℤ, ∀ d < B, (f n).coeff d = 0
  finCutoff : ∀ d : ℤ, ∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → (f n).coeff d = 0

/-- Bilateral sum `∑_{n ∈ ℤ} f n` in `LSQ` for a summable family `f`. -/
noncomputable def lsSum (f : ℤ → LSQ) (hf : IsSummableLS f) : LSQ :=
  mkLS
    (fun d ↦
      let N : ℕ := Classical.choose (hf.finCutoff d)
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (f n).coeff d)
    (Classical.choose hf.bddBelow)
    (fun d hd ↦ Finset.sum_eq_zero fun n _ ↦ Classical.choose_spec hf.bddBelow n d hd)

lemma coeff_lsSum_eq_Icc {f : ℤ → LSQ} (hf : IsSummableLS f) {d : ℤ} {M : ℕ}
    (hM : ∀ n : ℤ, M < n.natAbs → (f n).coeff d = 0) :
    (lsSum f hf).coeff d = ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (f n).coeff d := by
  let N : ℕ := Classical.choose (hf.finCutoff d)
  change ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (f n).coeff d = _
  have hN : ∀ n : ℤ, N < n.natAbs → (f n).coeff d = 0 := Classical.choose_spec (hf.finCutoff d)
  set K := max N M
  have h1 : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (f n).coeff d =
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (f n).coeff d := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun n _ hnotin ↦ ?_
    apply hN
    simp only [Finset.mem_Icc] at hnotin
    omega
  have h2 : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (f n).coeff d =
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (f n).coeff d := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun n _ hnotin ↦ ?_
    apply hM
    simp only [Finset.mem_Icc] at hnotin
    omega
  exact h1.trans h2.symm

lemma coeff_lsSum_eq_sum_coeff {f : ℤ → LSQ} (hf : IsSummableLS f) {d : ℤ} {M : ℕ}
    (hM : ∀ n : ℤ, M < n.natAbs → (f n).coeff d = 0) :
    (lsSum f hf).coeff d = (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f n).coeff d := by
  rw [coeff_lsSum_eq_Icc hf hM, HahnSeries.coeff_sum]

lemma lsSum_congr {f g : ℤ → LSQ} (hf : IsSummableLS f) (hg : IsSummableLS g)
    (h : ∀ n, f n = g n) : lsSum f hf = lsSum g hg := by
  ext d
  obtain ⟨N₁, hN₁⟩ := hf.finCutoff d
  obtain ⟨N₂, hN₂⟩ := hg.finCutoff d
  set M := max N₁ N₂
  rw [coeff_lsSum_eq_Icc hf (M := M) (fun n hn ↦ hN₁ n (by omega)),
    coeff_lsSum_eq_Icc hg (M := M) (fun n hn ↦ hN₂ n (by omega))]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]

lemma lsSum_eq_zero_of_forall {f : ℤ → LSQ} (hf : IsSummableLS f) (h : ∀ n, f n = 0) :
    lsSum f hf = 0 := by
  ext d
  rw [coeff_lsSum_eq_Icc hf (M := 0) (fun n _ ↦ by simp [h n])]
  simp [h]

lemma isSummableLS_add {f g : ℤ → LSQ} (hf : IsSummableLS f) (hg : IsSummableLS g) :
    IsSummableLS (fun n ↦ f n + g n) where
  bddBelow := by
    obtain ⟨B₁, hB₁⟩ := hf.bddBelow
    obtain ⟨B₂, hB₂⟩ := hg.bddBelow
    exact ⟨min B₁ B₂, fun n d hd ↦ by
      simp [hB₁ n d (lt_of_lt_of_le hd (min_le_left _ _)),
        hB₂ n d (lt_of_lt_of_le hd (min_le_right _ _))]⟩
  finCutoff d := by
    obtain ⟨N₁, hN₁⟩ := hf.finCutoff d
    obtain ⟨N₂, hN₂⟩ := hg.finCutoff d
    exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [hN₁ n (by omega), hN₂ n (by omega)]⟩

lemma lsSum_add {f g : ℤ → LSQ} (hf : IsSummableLS f) (hg : IsSummableLS g) :
    lsSum (fun n ↦ f n + g n) (isSummableLS_add hf hg) = lsSum f hf + lsSum g hg := by
  ext d
  obtain ⟨N₁, hN₁⟩ := hf.finCutoff d
  obtain ⟨N₂, hN₂⟩ := hg.finCutoff d
  set M := max N₁ N₂
  rw [HahnSeries.coeff_add,
    coeff_lsSum_eq_Icc (isSummableLS_add hf hg) (M := M) (fun n hn ↦ by
      simp [hN₁ n (by omega), hN₂ n (by omega)]),
    coeff_lsSum_eq_Icc hf (M := M) (fun n hn ↦ hN₁ n (by omega)),
    coeff_lsSum_eq_Icc hg (M := M) (fun n hn ↦ hN₂ n (by omega)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ HahnSeries.coeff_add

lemma isSummableLS_neg {f : ℤ → LSQ} (hf : IsSummableLS f) :
    IsSummableLS (fun n ↦ -f n) where
  bddBelow := by
    obtain ⟨B, hB⟩ := hf.bddBelow
    exact ⟨B, fun n d hd ↦ by simp [hB n d hd]⟩
  finCutoff d := by
    obtain ⟨N, hN⟩ := hf.finCutoff d
    exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩

lemma lsSum_neg {f : ℤ → LSQ} (hf : IsSummableLS f) :
    lsSum (fun n ↦ -f n) (isSummableLS_neg hf) = -lsSum f hf := by
  ext d
  obtain ⟨N, hN⟩ := hf.finCutoff d
  rw [HahnSeries.coeff_neg,
    coeff_lsSum_eq_Icc (isSummableLS_neg hf) (M := N) (fun n hn ↦ by simp [hN n hn]),
    coeff_lsSum_eq_Icc hf (M := N) hN, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ HahnSeries.coeff_neg

lemma isSummableLS_sub {f g : ℤ → LSQ} (hf : IsSummableLS f) (hg : IsSummableLS g) :
    IsSummableLS (fun n ↦ f n - g n) := by
  simpa [sub_eq_add_neg] using isSummableLS_add hf (isSummableLS_neg hg)

lemma lsSum_sub {f g : ℤ → LSQ} (hf : IsSummableLS f) (hg : IsSummableLS g) :
    lsSum (fun n ↦ f n - g n) (isSummableLS_sub hf hg) = lsSum f hf - lsSum g hg := by
  have h1 := lsSum_add hf (isSummableLS_neg hg)
  rw [lsSum_neg hg, ← sub_eq_add_neg] at h1
  exact (lsSum_congr _ _ (fun n ↦ sub_eq_add_neg (f n) (g n))).trans h1

/-- Lower support bound for any single Laurent series `c : LSQ`. -/
lemma exists_bddBelow_ls (c : LSQ) : ∃ B : ℤ, ∀ d < B, c.coeff d = 0 := by
  by_cases hc : c = 0
  · exact ⟨0, fun d _ ↦ by simp [hc]⟩
  · exact ⟨c.order, fun d hd ↦ HahnSeries.coeff_eq_zero_of_lt_order hd⟩

/-- Coefficient of a product `c * g` in `LSQ` as an explicit finite `Icc` sum whenever
`c` is supported on `[Bc, ∞)` and `g` is supported on `[Bg, ∞)`. -/
lemma coeff_mul_eq_sum_Icc (c g : LSQ) {Bc Bg : ℤ}
    (hBc : ∀ d < Bc, c.coeff d = 0) (hBg : ∀ d < Bg, g.coeff d = 0) (d : ℤ) :
    (c * g).coeff d =
      ∑ k ∈ Finset.Icc Bc (d - Bg), c.coeff k * g.coeff (d - k) := by
  classical
  have hcsub : c.support ⊆ Set.Ici Bc := fun x hx ↦
    not_lt.mp fun hlt ↦ hx (hBc x hlt)
  have hgsub : g.support ⊆ Set.Ici Bg := fun x hx ↦
    not_lt.mp fun hlt ↦ hx (hBg x hlt)
  rw [HahnSeries.coeff_mul_left' (isPWO_Ici_int Bc) hcsub]
  have hsub_eq : ∑ ij ∈ Finset.antidiagonal (isPWO_Ici_int Bc) g.isPWO_support d,
      c.coeff ij.1 * g.coeff ij.2 =
      ∑ ij ∈ Finset.antidiagonal (isPWO_Ici_int Bc) (isPWO_Ici_int Bg) d,
      c.coeff ij.1 * g.coeff ij.2 := by
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      rw [Finset.mem_antidiagonal] at hx ⊢
      exact ⟨hx.1, hgsub hx.2.1, hx.2.2⟩
    · intro x hx hnot
      rw [Finset.mem_antidiagonal] at hx hnot
      have hg0 : g.coeff x.2 = 0 := by
        by_contra hne
        exact hnot ⟨hx.1, hne, hx.2.2⟩
      rw [hg0, mul_zero]
  rw [hsub_eq]
  refine Finset.sum_nbij' (fun x ↦ x.1) (fun k ↦ (k, d - k)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    simp only [Set.mem_Ici] at hx
    simp only [Finset.mem_Icc]
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [Finset.mem_antidiagonal]
    exact ⟨hk.1, by simp only [Set.mem_Ici]; omega, by ring⟩
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    ext <;> [rfl; omega]
  · intro k _; rfl
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [show d - x.1 = x.2 by omega]

lemma isSummableLS_mul_left (c : LSQ) {f : ℤ → LSQ} (hf : IsSummableLS f) :
    IsSummableLS (fun n ↦ c * f n) where
  bddBelow := by
    obtain ⟨Bc, hBc⟩ := exists_bddBelow_ls c
    obtain ⟨Bf, hBf⟩ := hf.bddBelow
    refine ⟨Bc + Bf, fun n d hd ↦ ?_⟩
    rw [coeff_mul_eq_sum_Icc c (f n) hBc (hBf n)]
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  finCutoff d := by
    obtain ⟨Bc, hBc⟩ := exists_bddBelow_ls c
    obtain ⟨Bf, hBf⟩ := hf.bddBelow
    let Nk : ℤ → ℕ := fun k ↦ Classical.choose (hf.finCutoff (d - k))
    have hNk : ∀ k (n : ℤ), Nk k < n.natAbs → (f n).coeff (d - k) = 0 :=
      fun k ↦ Classical.choose_spec (hf.finCutoff (d - k))
    let M : ℕ := (Finset.Icc Bc (d - Bf)).sup Nk
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [coeff_mul_eq_sum_Icc c (f n) hBc (hBf n)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hle : Nk k ≤ M := Finset.le_sup (f := Nk) hk
    rw [hNk k n (by omega), mul_zero]

lemma lsSum_mul_left (c : LSQ) {f : ℤ → LSQ} (hf : IsSummableLS f) :
    lsSum (fun n ↦ c * f n) (isSummableLS_mul_left c hf) = c * lsSum f hf := by
  ext d
  obtain ⟨Bc, hBc⟩ := exists_bddBelow_ls c
  obtain ⟨Bf, hBf⟩ := hf.bddBelow
  have hBf_sum : ∀ e < Bf, (lsSum f hf).coeff e = 0 := fun e he ↦ by
    obtain ⟨N, hN⟩ := hf.finCutoff e
    rw [coeff_lsSum_eq_Icc hf hN]
    exact Finset.sum_eq_zero fun n _ ↦ hBf n e he
  let Nk : ℤ → ℕ := fun k ↦ Classical.choose (hf.finCutoff (d - k))
  have hNk : ∀ k (n : ℤ), Nk k < n.natAbs → (f n).coeff (d - k) = 0 :=
    fun k ↦ Classical.choose_spec (hf.finCutoff (d - k))
  let M : ℕ := (Finset.Icc Bc (d - Bf)).sup Nk
  have hM_mul : ∀ n : ℤ, M < n.natAbs → (c * f n).coeff d = 0 := fun n hn ↦ by
    rw [coeff_mul_eq_sum_Icc c (f n) hBc (hBf n)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hle : Nk k ≤ M := Finset.le_sup (f := Nk) hk
    rw [hNk k n (by omega), mul_zero]
  rw [coeff_lsSum_eq_Icc (isSummableLS_mul_left c hf) hM_mul,
    coeff_mul_eq_sum_Icc c (lsSum f hf) hBc hBf_sum]
  calc ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c * f n).coeff d
      = ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ k ∈ Finset.Icc Bc (d - Bf), c.coeff k * (f n).coeff (d - k) :=
        Finset.sum_congr rfl fun n _ ↦ coeff_mul_eq_sum_Icc c (f n) hBc (hBf n) d
    _ = ∑ k ∈ Finset.Icc Bc (d - Bf),
          ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c.coeff k * (f n).coeff (d - k) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc Bc (d - Bf), c.coeff k * (lsSum f hf).coeff (d - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        symm
        apply coeff_lsSum_eq_Icc hf
        intro n hn
        have hle : Nk k ≤ M := Finset.le_sup (f := Nk) hk
        exact hNk k n (by omega)

lemma isSummableLS_mul_right {f : ℤ → LSQ} (hf : IsSummableLS f) (c : LSQ) :
    IsSummableLS (fun n ↦ f n * c) := by
  simpa [mul_comm] using isSummableLS_mul_left c hf

lemma lsSum_mul_right {f : ℤ → LSQ} (hf : IsSummableLS f) (c : LSQ) :
    lsSum (fun n ↦ f n * c) (isSummableLS_mul_right hf c) = lsSum f hf * c := by
  rw [mul_comm, ← lsSum_mul_left c hf]
  exact lsSum_congr _ _ fun n ↦ mul_comm (f n) c

lemma isSummableLS_shift {f : ℤ → LSQ} (hf : IsSummableLS f) (k : ℤ) :
    IsSummableLS (fun n ↦ f (n + k)) where
  bddBelow := by
    obtain ⟨B, hB⟩ := hf.bddBelow
    exact ⟨B, fun n d hd ↦ hB (n + k) d hd⟩
  finCutoff d := by
    obtain ⟨N, hN⟩ := hf.finCutoff d
    refine ⟨N + k.natAbs, fun n hn ↦ hN (n + k) ?_⟩
    omega

lemma lsSum_shift {f : ℤ → LSQ} (hf : IsSummableLS f) (k : ℤ) :
    lsSum (fun n ↦ f (n + k)) (isSummableLS_shift hf k) = lsSum f hf := by
  ext d
  obtain ⟨N, hN⟩ := hf.finCutoff d
  set M := N + k.natAbs
  rw [coeff_lsSum_eq_Icc (isSummableLS_shift hf k) (M := M) (fun n hn ↦ hN (n + k) (by omega)),
    coeff_lsSum_eq_Icc hf (M := M + k.natAbs) (fun n hn ↦ hN n (by omega))]
  have h1 : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (f (n + k)).coeff d =
      ∑ m ∈ Finset.Icc (-(M : ℤ) + k) ((M : ℤ) + k), (f m).coeff d := by
    refine Finset.sum_nbij' (fun n ↦ n + k) (fun m ↦ m - k) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro n _; ring
    · intro m _; ring
    · intro n _; rfl
  rw [h1]
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun m _ hnotin ↦ ?_
  apply hN
  simp only [Finset.mem_Icc] at hnotin
  omega

lemma isSummableLS_neg_idx {f : ℤ → LSQ} (hf : IsSummableLS f) :
    IsSummableLS (fun n ↦ f (-n)) where
  bddBelow := by
    obtain ⟨B, hB⟩ := hf.bddBelow
    exact ⟨B, fun n d hd ↦ hB (-n) d hd⟩
  finCutoff d := by
    obtain ⟨N, hN⟩ := hf.finCutoff d
    exact ⟨N, fun n hn ↦ hN (-n) (by simpa using hn)⟩

lemma lsSum_neg_idx {f : ℤ → LSQ} (hf : IsSummableLS f) :
    lsSum (fun n ↦ f (-n)) (isSummableLS_neg_idx hf) = lsSum f hf := by
  ext d
  obtain ⟨N, hN⟩ := hf.finCutoff d
  rw [coeff_lsSum_eq_Icc (isSummableLS_neg_idx hf) (M := N) (fun n hn ↦ hN (-n) (by simpa using hn)),
    coeff_lsSum_eq_Icc hf (M := N) hN]
  refine Finset.sum_nbij' (fun n ↦ -n) (fun m ↦ -m) ?_ ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  · intro n _; ring
  · intro m _; ring
  · intro n _; rfl

lemma isSummableLS_even {f : ℤ → LSQ} (hf : IsSummableLS f) :
    IsSummableLS (fun n ↦ f (2 * n)) where
  bddBelow := by
    obtain ⟨B, hB⟩ := hf.bddBelow
    exact ⟨B, fun n d hd ↦ hB (2 * n) d hd⟩
  finCutoff d := by
    obtain ⟨N, hN⟩ := hf.finCutoff d
    exact ⟨N, fun n hn ↦ hN (2 * n) (by omega)⟩

lemma isSummableLS_odd {f : ℤ → LSQ} (hf : IsSummableLS f) :
    IsSummableLS (fun n ↦ f (2 * n + 1)) where
  bddBelow := by
    obtain ⟨B, hB⟩ := hf.bddBelow
    exact ⟨B, fun n d hd ↦ hB (2 * n + 1) d hd⟩
  finCutoff d := by
    obtain ⟨N, hN⟩ := hf.finCutoff d
    exact ⟨N + 1, fun n hn ↦ hN (2 * n + 1) (by omega)⟩

lemma lsSum_even_add_odd {f : ℤ → LSQ} (hf : IsSummableLS f) :
    lsSum f hf =
      lsSum (fun n ↦ f (2 * n)) (isSummableLS_even hf) +
      lsSum (fun n ↦ f (2 * n + 1)) (isSummableLS_odd hf) := by
  ext d
  obtain ⟨N, hN⟩ := hf.finCutoff d
  set M := N + 1
  rw [HahnSeries.coeff_add,
    coeff_lsSum_eq_Icc hf (M := 2 * M + 1) (fun n hn ↦ hN n (by omega)),
    coeff_lsSum_eq_Icc (isSummableLS_even hf) (M := M) (fun n hn ↦ hN (2 * n) (by omega)),
    coeff_lsSum_eq_Icc (isSummableLS_odd hf) (M := M) (fun n hn ↦ hN (2 * n + 1) (by omega))]
  have h1 : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (f (2 * n)).coeff d =
      ∑ m ∈ (Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ) + 1)).filter (fun m ↦ m % 2 = 0),
        (f m).coeff d := by
    refine Finset.sum_nbij' (fun n ↦ 2 * n) (fun m ↦ m / 2) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢; omega
    · intro n _; omega
    · intro m hm; simp only [Finset.mem_filter] at hm; omega
    · intro n _; rfl
  have h2 : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (f (2 * n + 1)).coeff d =
      ∑ m ∈ (Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ) + 1)).filter (fun m ↦ m % 2 ≠ 0),
        (f m).coeff d := by
    have hsplit : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (f (2 * n + 1)).coeff d =
        ∑ n ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1), (f (2 * n + 1)).coeff d +
          (f (2 * (M : ℤ) + 1)).coeff d := by
      have hsub : Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
        Finset.Icc_subset_Icc (by omega) (by omega)
      have hdiff : Finset.Icc (-(M : ℤ)) (M : ℤ) =
          insert (M : ℤ) (Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hdiff, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
    -- Simpler: use Finset.sum_subset on `Icc (-M) M` -> `Icc (-M) (M+1)`? No, `2*n+1` for `n ∈ [-M, M]` covers all odd m in `[-2M+1, 2M+1]`!
    -- Even better: `Icc (-(2M)) (2M+1)` has odd elements in `[-2M+1, 2M+1]` = image of `n ∈ [-M, M]`!
    -- Wait: `2*(-M) + 1 = -2M + 1`, `2*M + 1 = 2M + 1`! So `n ∈ [-M, M]` bijects onto ALL odd m in `[-2M, 2M+1]`!!
    clear hsplit
    refine Finset.sum_nbij' (fun n ↦ 2 * n + 1) (fun m ↦ (m - 1) / 2) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢; omega
    · intro n _; omega
    · intro m hm; simp only [Finset.mem_filter] at hm; omega
    · intro n _; rfl
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by push_cast; omega) (by push_cast; omega))
    fun m _ hnotin ↦ ?_
  apply hN
  simp only [Finset.mem_Icc] at hnotin
  omega

/-- Product of two bilateral sums as an iterated sum (Cauchy product in `LSQ`). -/
lemma lsSum_mul_lsSum {f g : ℤ → LSQ} (hf : IsSummableLS f) (hg : IsSummableLS g) :
    lsSum f hf * lsSum g hg =
      lsSum (fun m ↦ f m * lsSum g hg) (isSummableLS_mul_right hf (lsSum g hg)) :=
  (lsSum_mul_right hf (lsSum g hg)).symm

/-- Bridge from `toLSQ (psBilateralSum f)` to `lsSum` when `f : ℤ → ℤ⟦X⟧` vanishes below `m.natAbs`. -/
lemma toLSQ_psBilateralSum {f : ℤ → ℤ⟦X⟧}
    (hf : ∀ (m : ℤ) (d : ℕ), d < m.natAbs → (f m).coeff d = 0) :
    ∃ hsum : IsSummableLS (fun m ↦ toLSQ (f m)),
      toLSQ (psBilateralSum f) = lsSum (fun m ↦ toLSQ (f m)) hsum := by
  have hsum : IsSummableLS (fun m ↦ toLSQ (f m)) :=
    { bddBelow := ⟨0, fun m d hd ↦ coeff_toLSQ_neg (f m) hd⟩
      finCutoff := fun d ↦ by
        cases d with
        | ofNat k =>
          refine ⟨k, fun m hm ↦ ?_⟩
          change (toLSQ (f m)).coeff (k : ℤ) = 0
          rw [coeff_toLSQ_ofNat, hf m k hm, Int.cast_zero]
        | negSucc k =>
          exact ⟨0, fun m _ ↦ coeff_toLSQ_neg (f m) (Int.negSucc_lt_zero k)⟩ }
  refine ⟨hsum, ?_⟩
  ext d
  cases d with
  | ofNat k =>
    change (toLSQ (psBilateralSum f)).coeff (k : ℤ) = (lsSum (fun m ↦ toLSQ (f m)) hsum).coeff (k : ℤ)
    rw [coeff_toLSQ_ofNat, coeff_psBilateralSum_eq_Icc hf (N := k + 1) (by omega),
      map_sum, Int.cast_sum]
    rw [coeff_lsSum_eq_Icc hsum (M := k + 1) (fun m hm ↦ by
      rw [coeff_toLSQ_ofNat, hf m k (by omega), Int.cast_zero])]
    exact Finset.sum_congr rfl fun m _ ↦ (coeff_toLSQ_ofNat (f m) k).symm
  | negSucc k =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero k),
      coeff_lsSum_eq_Icc hsum (M := 0) (fun m _ ↦ coeff_toLSQ_neg (f m) (Int.negSucc_lt_zero k))]
    simp [coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)]

/-- Quadratic growth helper: for `Q > 0`, `Q * n * (n - 1) / 2 + a * n` is bounded below
and grows arbitrarily large with `n.natAbs`. -/
lemma quad_exp_ge_linear {Q : ℤ} (hQ : 0 < Q) (a : ℤ) :
    ∃ (B : ℤ) (C : ℕ), ∀ n : ℤ,
      B ≤ Q * (n * (n - 1) / 2) + a * n ∧
      (∀ d : ℤ, d < (n.natAbs : ℤ) - C → d < Q * (n * (n - 1) / 2) + a * n) := by
  let A : ℕ := a.natAbs
  let C : ℕ := (2 * A + 5) * (2 * A + 5)
  refine ⟨-(C : ℤ), C, fun n ↦ ?_⟩
  have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    have heven : 2 ∣ n * (n - 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
    exact Int.mul_ediv_cancel' heven
  have han : -((A : ℤ) * (n.natAbs : ℤ)) ≤ a * n := by
    have h1 : |a * n| = (A : ℤ) * (n.natAbs : ℤ) := by
      rw [abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    linarith [neg_abs_le (a * n)]
  have hnn_ge : (n.natAbs : ℤ) * ((n.natAbs : ℤ) - 1) ≤ n * (n - 1) := by
    cases n with
    | ofNat m => simp
    | negSucc m =>
      have h1 : (Int.negSucc m : ℤ) = -((m : ℤ) + 1) := Int.negSucc_eq m
      have h2' : ((Int.negSucc m).natAbs : ℤ) = (m : ℤ) + 1 := by simp [Int.natAbs_negSucc]
      rw [h2', h1]
      nlinarith
  have hnn0 : 0 ≤ n * (n - 1) := by
    rcases le_or_gt n 0 with h | h <;> nlinarith
  have hQ_step : n * (n - 1) ≤ Q * (n * (n - 1)) := by nlinarith
  have hkey : (n.natAbs : ℤ) * ((n.natAbs : ℤ) - 1) - 2 * (A : ℤ) * (n.natAbs : ℤ) ≤
      2 * (Q * (n * (n - 1) / 2) + a * n) := by
    have : 2 * (Q * (n * (n - 1) / 2)) = Q * (n * (n - 1)) := by
      calc 2 * (Q * (n * (n - 1) / 2)) = Q * (2 * (n * (n - 1) / 2)) := by ring
        _ = Q * (n * (n - 1)) := by rw [h2]
    linarith
  have hC_def : (C : ℤ) = (2 * (A : ℤ) + 5) * (2 * (A : ℤ) + 5) := by
    simp only [C]; push_cast; ring
  have hnn_nonneg : (0 : ℤ) ≤ (n.natAbs : ℤ) := Int.natCast_nonneg _
  have hA_nonneg : (0 : ℤ) ≤ (A : ℤ) := Int.natCast_nonneg _
  constructor
  · by_cases hbig : (n.natAbs : ℤ) ≤ 2 * (A : ℤ) + 5
    · nlinarith
    · nlinarith
  · intro d hd
    by_cases hbig : (n.natAbs : ℤ) ≤ 2 * (A : ℤ) + 5
    · nlinarith
    · nlinarith

end LostNotebook.Core.HickersonG
