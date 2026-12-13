/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.AppellLerch

/-!
# Book p. 14 Uchimura Divisor-Lambert Chain (`LN_p014_qs_01`, `LN_p014_qs_02`, `LN_p014_qs_03`)

Formalizes all three equalities of Ramanujan's `S = (-q; q)_∞` Uchimura divisor-generating
chain on Book p. 14 over any commutative ring `R`, using formal dual numbers `R[ε]/(ε²)`,
contraction recurrences, Jackson's `₂φ₁` transformation, and Uchimura's divisor identity.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook LostNotebook.Core.BilateralTheta

namespace LostNotebook.Wave3.UchimuraLambert

/-! ### Section 1: Formal Dual Numbers `R[ε]/(ε²)` and Logarithmic Differentiation -/

section DualNumbers

/-- Concrete dual numbers `R[ε]/(ε²)` for formal first-order differentiation in `R⟦X⟧`. -/
@[ext]
structure DualNum (R : Type*) where
  re : R
  eps : R

namespace DualNum

variable {R : Type*} [CommRing R]

instance : Zero (DualNum R) := ⟨⟨0, 0⟩⟩
instance : One (DualNum R) := ⟨⟨1, 0⟩⟩
instance : Add (DualNum R) := ⟨fun a b ↦ ⟨a.re + b.re, a.eps + b.eps⟩⟩
instance : Neg (DualNum R) := ⟨fun a ↦ ⟨-a.re, -a.eps⟩⟩
instance : Sub (DualNum R) := ⟨fun a b ↦ ⟨a.re - b.re, a.eps - b.eps⟩⟩
instance : Mul (DualNum R) := ⟨fun a b ↦ ⟨a.re * b.re, a.re * b.eps + a.eps * b.re⟩⟩
instance : NatCast (DualNum R) := ⟨fun n ↦ ⟨n, 0⟩⟩
instance : IntCast (DualNum R) := ⟨fun n ↦ ⟨n, 0⟩⟩
@[simp] lemma zero_re : (0 : DualNum R).re = 0 := rfl
@[simp] lemma zero_eps : (0 : DualNum R).eps = 0 := rfl
@[simp] lemma one_re : (1 : DualNum R).re = 1 := rfl
@[simp] lemma one_eps : (1 : DualNum R).eps = 0 := rfl
@[simp] lemma add_re (a b : DualNum R) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_eps (a b : DualNum R) : (a + b).eps = a.eps + b.eps := rfl
@[simp] lemma neg_re (a : DualNum R) : (-a).re = -a.re := rfl
@[simp] lemma neg_eps (a : DualNum R) : (-a).eps = -a.eps := rfl
@[simp] lemma sub_re (a b : DualNum R) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_eps (a b : DualNum R) : (a - b).eps = a.eps - b.eps := rfl
@[simp] lemma mul_re (a b : DualNum R) : (a * b).re = a.re * b.re := rfl
@[simp] lemma mul_eps (a b : DualNum R) : (a * b).eps = a.re * b.eps + a.eps * b.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : DualNum R).re = n := rfl
@[simp] lemma natCast_eps (n : ℕ) : (n : DualNum R).eps = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : DualNum R).re = n := rfl
@[simp] lemma intCast_eps (n : ℤ) : (n : DualNum R).eps = 0 := rfl

instance : CommRing (DualNum R) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp

def reHom : DualNum R →+* R :=
  { toFun := DualNum.re, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

def liftHom : R →+* DualNum R :=
  { toFun := fun r ↦ ⟨r, 0⟩, map_one' := rfl, map_mul' := fun _ _ ↦ by ext <;> simp,
    map_zero' := rfl, map_add' := fun _ _ ↦ by ext <;> simp }

def epsGen : DualNum R := ⟨0, 1⟩
@[simp] lemma epsGen_re : (epsGen : DualNum R).re = 0 := rfl
@[simp] lemma epsGen_eps : (epsGen : DualNum R).eps = 1 := rfl

@[simp] lemma sum_eps {ι : Type*} (s : Finset ι) (f : ι → DualNum R) :
    (∑ i ∈ s, f i).eps = ∑ i ∈ s, (f i).eps := by
  classical induction s using Finset.induction <;> simp_all

noncomputable def psRe : (DualNum R)⟦X⟧ →+* R⟦X⟧ := PowerSeries.map reHom
noncomputable def psLift : R⟦X⟧ →+* (DualNum R)⟦X⟧ := PowerSeries.map liftHom
noncomputable def psEps (f : (DualNum R)⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun n ↦ (f.coeff n).eps

@[simp] lemma coeff_psRe (f : (DualNum R)⟦X⟧) (n : ℕ) : (psRe f).coeff n = (f.coeff n).re := PowerSeries.coeff_map reHom n f
@[simp] lemma coeff_psLift (f : R⟦X⟧) (n : ℕ) : (psLift f).coeff n = ⟨f.coeff n, 0⟩ := PowerSeries.coeff_map liftHom n f
@[simp] lemma coeff_psEps (f : (DualNum R)⟦X⟧) (n : ℕ) : (psEps f).coeff n = (f.coeff n).eps := PowerSeries.coeff_mk n _
@[simp] lemma psRe_psLift (f : R⟦X⟧) : psRe (psLift f) = f := by ext n; simp
@[simp] lemma psEps_psLift (f : R⟦X⟧) : psEps (psLift f) = 0 := by ext n; simp
@[simp] lemma psEps_zero : psEps (0 : (DualNum R)⟦X⟧) = 0 := by ext n; simp
@[simp] lemma psEps_one : psEps (1 : (DualNum R)⟦X⟧) = 0 := by ext n; cases n <;> simp
@[simp] lemma psEps_add (f g : (DualNum R)⟦X⟧) : psEps (f + g) = psEps f + psEps g := by ext n; simp
@[simp] lemma psEps_sub (f g : (DualNum R)⟦X⟧) : psEps (f - g) = psEps f - psEps g := by ext n; simp
@[simp] lemma psEps_neg (f : (DualNum R)⟦X⟧) : psEps (-f) = -psEps f := by ext n; simp
lemma psEps_mul (f g : (DualNum R)⟦X⟧) : psEps (f * g) = psRe f * psEps g + psEps f * psRe g := by
  ext n; simp [PowerSeries.coeff_mul, Finset.sum_add_distrib]
lemma psEps_psLift_mul (f : R⟦X⟧) (g : (DualNum R)⟦X⟧) : psEps (psLift f * g) = f * psEps g := by
  rw [psEps_mul, psRe_psLift, psEps_psLift, zero_mul, add_zero]
lemma psEps_C_epsGen_mul (f : (DualNum R)⟦X⟧) : psEps (PowerSeries.C (epsGen : DualNum R) * f) = psRe f := by ext n; simp
lemma C_epsGen_mul_eq (f : (DualNum R)⟦X⟧) :
    PowerSeries.C (epsGen : DualNum R) * f = PowerSeries.C epsGen * psLift (psRe f) := by
  ext n <;> simp [PowerSeries.coeff_C_mul]
lemma psEps_psSum (f : ℕ → (DualNum R)⟦X⟧) : psEps (psSum f) = psSum (fun n ↦ psEps (f n)) := by
  ext d; simp [coeff_psSum, map_sum]
lemma psRe_invOfUnit {f : (DualNum R)⟦X⟧} (hf : f.constantCoeff = 1) :
    psRe (PowerSeries.invOfUnit f 1) = PowerSeries.invOfUnit (psRe f) 1 := map_invOfUnit_of_eq_one reHom hf
lemma psRe_qPochhammer (a q : (DualNum R)⟦X⟧) (n : ℕ) :
    psRe (qPochhammer a q n) = qPochhammer (psRe a) (psRe q) n := map_qPochhammer psRe a q n
lemma psRe_qPochhammerInf (a q : (DualNum R)⟦X⟧) :
    psRe (qPochhammerInf a q) = qPochhammerInf (psRe a) (psRe q) := map_qPochhammerInf reHom a q
lemma psLift_qPochhammer (a q : R⟦X⟧) (n : ℕ) :
    psLift (qPochhammer a q n) = qPochhammer (psLift a) (psLift q) n := map_qPochhammer psLift a q n
lemma psLift_qPochhammerInf (a q : R⟦X⟧) :
    psLift (qPochhammerInf a q) = qPochhammerInf (psLift a) (psLift q) := map_qPochhammerInf liftHom a q
lemma constantCoeff_psLift {f : R⟦X⟧} (hf : f.constantCoeff = 0) : (psLift f).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_psLift, PowerSeries.coeff_zero_eq_constantCoeff, hf]; rfl
lemma psRe_C (x : DualNum R) : psRe (PowerSeries.C x) = PowerSeries.C x.re := PowerSeries.map_C reHom x
lemma psEps_C_eps (c : R) : psEps (PowerSeries.C (⟨0, c⟩ : DualNum R)) = PowerSeries.C c := by ext k; cases k <;> simp

lemma psEps_qPochhammer_mul_eps (c : R) {a q : R⟦X⟧} (ha : a.constantCoeff = 0) (N : ℕ) :
    psEps (qPochhammer ((1 + PowerSeries.C (⟨0, c⟩ : DualNum R)) * psLift a) (psLift q) N) =
      -(PowerSeries.C c * qPochhammer a q N *
        ∑ k ∈ Finset.range N, a * q ^ k * PowerSeries.invOfUnit (1 - a * q ^ k) 1) := by
  set t : (DualNum R)⟦X⟧ := 1 + PowerSeries.C ⟨0, c⟩
  have htre : psRe t = 1 := by simp [t, psRe_C]
  have hteps : psEps t = PowerSeries.C c := by simp [t, psEps_C_eps]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [qPochhammer_succ, psEps_mul, ih, psRe_qPochhammer,
      show t * psLift a * (psLift q) ^ N = psLift (a * q ^ N) * t by rw [map_mul, map_pow]; ring,
      psEps_sub, psEps_one, zero_sub, psEps_psLift_mul, hteps, Finset.sum_range_succ, qPochhammer_succ]
    simp only [map_sub, map_one, map_mul, map_pow, htre, one_mul, mul_one, psRe_psLift]
    linear_combination (PowerSeries.C c * qPochhammer a q N * (a * q ^ N)) *
      mul_invOfUnit_of_eq_one (u := 1 - a * q ^ N) (by simp [ha])

lemma psEps_qPochhammerInf_mul_eps (c : R) {a q : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    psEps (qPochhammerInf ((1 + PowerSeries.C (⟨0, c⟩ : DualNum R)) * psLift a) (psLift q)) =
      -(PowerSeries.C c * qPochhammerInf a q *
        psSum fun k ↦ a * q ^ k * PowerSeries.invOfUnit (1 - a * q ^ k) 1) := by
  have hord : ∀ k d, d < k → (a * q ^ k * PowerSeries.invOfUnit (1 - a * q ^ k) 1).coeff d = 0 :=
    fun _ _ hd ↦ by rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hq hd
  ext d
  rw [coeff_psEps, ← coeff_qPochhammer_eq_coeff_qPochhammerInf (constantCoeff_psLift hq) (by omega : d < d + 1),
    ← coeff_psEps, psEps_qPochhammer_mul_eps c ha (d + 1), map_neg, map_neg]
  congr 1
  exact coeff_mul_eq_of_forall_coeff_eq
    (fun _ _ ↦ by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)])
    (fun _ _ ↦ (coeff_psSum_eq_sum hord (by omega)).symm)

lemma qPochhammer_one_sub_eps (q : R⟦X⟧) (n : ℕ) :
    qPochhammer (1 - PowerSeries.C (epsGen : DualNum R)) (psLift q) (n + 1) =
      PowerSeries.C epsGen * psLift (qPochhammer q q n) := by
  rw [qPochhammer_succ', sub_sub_cancel, C_epsGen_mul_eq, psRe_qPochhammer]; simp [psRe_C]

lemma one_add_mul_eps_pow (c : R) (n : ℕ) :
    (1 + PowerSeries.C (⟨0, c⟩ : DualNum R) : (DualNum R)⟦X⟧) ^ n =
      1 + PowerSeries.C (⟨0, (n : R) * c⟩ : DualNum R) := by
  induction n with
  | zero => simp [show (⟨0, (0 : R)⟩ : DualNum R) = 0 from rfl]
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, ← map_mul, ← map_add, add_assoc, ← map_add]
    congr 2; ext <;> simp; ring

end DualNum
end DualNumbers

/-! ### Section 2: Book p. 14 Uchimura Divisor-Lambert Chain (`LN_p014_qs_01`..`03`) -/

section UchimuraBook14

variable {R : Type*} [CommRing R]

/-- Left-hand series of the Book p. 14 Uchimura chain: `∑_{n ≥ 0} q^{n(n+1)/2} / (-q; q)_n`. -/
noncomputable def uchimuraLHS (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * (n + 1) / 2) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1

/-- Alternating polynomial series `∑_{n ≥ 0} (-1)^n q^n (q; q)_n`. -/
noncomputable def uchimuraAltPoly (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) X n

/-- Divisor-generating Lambert series `∑_{n ≥ 1} q^n / (1 - q^n)`. -/
noncomputable def lambertDivisorSum (q : R⟦X⟧) : R⟦X⟧ :=
  psSum fun n ↦ q ^ (n + 1) * PowerSeries.invOfUnit (1 - q ^ (n + 1)) 1

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := two_mul_triNat n

private lemma two_mul_tri_sub (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  cases n with | zero => rfl | succ k => rw [Nat.add_sub_cancel, mul_comm (k + 1) k]; exact two_mul_tri k

private lemma tri_le_self (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  have h := two_mul_tri n; cases n with | zero => simp | succ k => nlinarith

private lemma tri_succ (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h1 := two_mul_tri n; have h2 := two_mul_tri (n + 1); rw [show n + 1 + 1 = n + 2 by omega] at h2; nlinarith

private lemma tri_sub_add (m : ℕ) : m * (m - 1) / 2 + m = m * (m + 1) / 2 := by
  cases m with | zero => rfl | succ k => rw [Nat.add_sub_cancel, mul_comm (k + 1) k, ← tri_succ k]

private lemma mul_invOfUnit_eq_invOfUnit {u v w : R⟦X⟧} (h : v = w * u)
    (hv : v.constantCoeff = 1) (hw : w.constantCoeff = 1) :
    u * PowerSeries.invOfUnit v 1 = PowerSeries.invOfUnit w 1 := by
  apply (isUnit_of_constantCoeff_eq_one hw).mul_left_cancel
  rw [← mul_assoc, ← h, mul_invOfUnit_of_eq_one hv, mul_invOfUnit_of_eq_one hw]

private lemma inv_mul_one_sub_sq {c u : R⟦X⟧} (hc : c.constantCoeff = 1) (hu : u.constantCoeff = 0) :
    (1 - u) * PowerSeries.invOfUnit (c * (1 - u ^ 2)) 1 = PowerSeries.invOfUnit (c * (1 + u)) 1 :=
  mul_invOfUnit_eq_invOfUnit (by ring) (by simp [hc, hu]) (by simp [hc, hu])

private lemma inv_mul_one_add_sq {c u : R⟦X⟧} (hc : c.constantCoeff = 1) (hu : u.constantCoeff = 0) :
    (1 + u) * PowerSeries.invOfUnit (c * (1 - u ^ 2)) 1 = PowerSeries.invOfUnit (c * (1 - u)) 1 :=
  mul_invOfUnit_eq_invOfUnit (by ring) (by simp [hc, hu]) (by simp [hc, hu])

private lemma qPoch_cube_inv {s : R⟦X⟧} (hs : s.constantCoeff = 0) (m : ℕ) :
    qPochhammer s X m * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) *
        qPochhammer (-X : R⟦X⟧) X (m + 1) * qPochhammer s X (m + 1)) 1 =
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - s * (X : R⟦X⟧) ^ m)) 1 :=
  mul_invOfUnit_eq_invOfUnit (by rw [qPochhammer_neg_mul, qPochhammer_succ s X m]; ring)
    (by simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X,
      constantCoeff_qPochhammer_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0), constantCoeff_qPochhammer_eq_one hs])
    (by simp [constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0), hs])

private lemma qPochhammerInf_mul_invOfUnit {a q : R⟦X⟧} (ha : a.constantCoeff = 0) (hq : q.constantCoeff = 0) (n : ℕ) :
    qPochhammerInf a q * PowerSeries.invOfUnit (qPochhammer a q n) 1 = qPochhammerInf (a * q ^ n) q := by
  rw [qPochhammerInf_eq_qPochhammer_mul_shift hq n]
  linear_combination qPochhammerInf (a * q ^ n) q * mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one ha n)

private lemma psSum_geom_eq {r : R⟦X⟧} (hr : r.constantCoeff = 0) :
    psSum (fun j ↦ r ^ j) = PowerSeries.invOfUnit (1 - r) 1 := by
  have hcc : (1 - r).constantCoeff = 1 := by simp [hr]
  have hord : ∀ j d, d < j → (r ^ j).coeff d = 0 := fun _ _ hd ↦ coeff_pow_eq_zero_of_lt hr hd
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  rw [mul_invOfUnit_of_eq_one hcc, sub_mul, one_mul, ← psSum_mul_left r hord,
    psSum_succ hord, pow_zero, psSum_congr fun n ↦ pow_succ' r n, add_sub_cancel_right]

private lemma coeff_one_sub_qPochhammerInf_mul_pow {a q : R⟦X⟧} (hq : q.constantCoeff = 0)
    {k d : ℕ} (hd : d < k) : (1 - qPochhammerInf (a * q ^ k) q).coeff d = 0 := by
  rw [map_sub, ← coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := d + 1) (by omega)]
  suffices ∀ N, (qPochhammer (a * q ^ k) q N).coeff d = (1 : R⟦X⟧).coeff d by rw [this, sub_self]
  intro N; induction N with
  | zero => simp
  | succ N ih =>
    rw [qPochhammer_succ, show a * q ^ k * q ^ N = a * q ^ N * q ^ k by ring,
      coeff_mul_one_sub_mul_pow_eq hq hd, ih]

private lemma psSum_one_sub_qPochhammerInf {a q : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    psSum (fun j ↦ 1 - qPochhammerInf (a * q ^ j) q) =
      psSum fun m ↦ (-1 : R⟦X⟧) ^ m * q ^ (m * (m + 1) / 2) * a ^ (m + 1) *
        PowerSeries.invOfUnit (qPochhammer q q (m + 1) * (1 - q ^ (m + 1))) 1 := by
  let H : ℕ → ℕ → R⟦X⟧ := fun j m ↦ (-1 : R⟦X⟧) ^ m * q ^ (m * (m + 1) / 2) * a ^ (m + 1) *
    PowerSeries.invOfUnit (qPochhammer q q (m + 1)) 1 * (q ^ (m + 1)) ^ j
  have h1 : (psSum fun j ↦ 1 - qPochhammerInf (a * q ^ j) q) = psSum fun j ↦ psSum (H j) := by
    refine psSum_congr fun j ↦ ?_
    rw [← euler_qBinom_alt hq (by simp [ha]),
      psSum_succ (fun _ _ hd ↦ coeff_mul_pow_eq_zero_of_lt (by simp [ha] : (a * q ^ j).constantCoeff = 0) hd)]
    simp only [qPochhammer_zero, Nat.zero_mul, Nat.zero_div, pow_zero, mul_one, invOfUnit_one_eq_one, sub_add_cancel_left]
    rw [← psSum_neg]; refine psSum_congr fun m ↦ ?_; dsimp only [H]
    rw [pow_succ (-1 : R⟦X⟧) m, mul_pow, ← pow_mul, ← pow_mul, mul_comm j (m + 1), Nat.add_sub_cancel,
      mul_comm (m + 1) m]; ring
  rw [h1, psSum_swap]; refine psSum_congr fun m ↦ ?_
  have hordJ : ∀ j d, d < j → ((q ^ (m + 1)) ^ j).coeff d = 0 := fun _ _ hd ↦ by
    rw [← pow_mul]; exact coeff_pow_eq_zero_of_lt hq (by nlinarith)
  rw [show (fun j ↦ H j m) = fun j ↦ ((-1 : R⟦X⟧) ^ m * q ^ (m * (m + 1) / 2) * a ^ (m + 1) *
      PowerSeries.invOfUnit (qPochhammer q q (m + 1)) 1) * (q ^ (m + 1)) ^ j from rfl,
    psSum_mul_left _ hordJ, psSum_geom_eq (by simp [hq]), mul_assoc,
    invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _) (by simp [hq])]

private lemma psSum_eq_psSum_mul_diff {f : ℕ → R⟦X⟧}
    (hord : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum f = psSum fun n ↦ ((n + 1 : ℕ) : R⟦X⟧) * (f n - f (n + 1)) := by
  have hsum : ∀ M : ℕ, ∑ n ∈ Finset.range M, f n =
      (∑ n ∈ Finset.range M, ((n + 1 : ℕ) : R⟦X⟧) * (f n - f (n + 1))) + (M : R⟦X⟧) * f M := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring
  ext d
  rw [coeff_psSum, coeff_psSum, hsum (d + 1), map_add,
    show ((d + 1 : ℕ) : R⟦X⟧) = PowerSeries.C ((d + 1 : ℕ) : R) by simp,
    PowerSeries.coeff_C_mul, hord (d + 1) d (by omega), mul_zero, add_zero]

private lemma contract_eq_psSum {F A B P : ℕ → R⟦X⟧}
    (hP0 : P 0 = 1) (hPs : ∀ k, P (k + 1) = P k * B k)
    (hstep : ∀ k, F k = A k + B k * F (k + 1))
    (hord : ∀ k d, d < k → (P k).coeff d = 0) :
    F 0 = psSum fun k ↦ P k * A k := by
  have hiter : ∀ N, F 0 = (∑ k ∈ Finset.range N, P k * A k) + P N * F N := fun N ↦ by
    induction N with
    | zero => simp [hP0]
    | succ N ih => rw [ih, hstep N, Finset.sum_range_succ, mul_add, ← mul_assoc, ← hPs, add_assoc]
  have hordP : ∀ (g : ℕ → R⟦X⟧) k d, d < k → (P k * g k).coeff d = 0 := fun g k d hd ↦ by
    rw [mul_comm]; exact coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ hord k j (by omega)
  ext d
  rw [hiter (d + 1), map_add, coeff_psSum_eq_sum (hordP A) (N := d + 1) (by omega),
    hordP F (d + 1) d (by omega), add_zero]

private lemma psSum_double_eq_diag {G : ℕ → ℕ → R⟦X⟧}
    (hG : ∀ j k d, d < j + k → (G j k).coeff d = 0) :
    psSum (fun j ↦ psSum (G j)) = psSum fun N ↦ ∑ j ∈ Finset.range (N + 1), G j (N - j) := by
  ext d; simp only [coeff_psSum, map_sum, Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ fun _ _ _ ↦ by simp
  · rintro ⟨j, k⟩ _ hne
    have hle : j + k ≤ d := not_lt.mp fun h ↦ hne (hG j k d h)
    simp only [Finset.mem_sigma, Finset.mem_range]; omega
  · rintro ⟨j₁, k₁⟩ _ _ ⟨j₂, k₂⟩ _ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Sigma.ext h.2 (heq_of_eq (by dsimp only at h ⊢; omega))
  · rintro ⟨N, j⟩ hp hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact ⟨⟨j, N - j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, hne,
      Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)⟩

private lemma psEps_psLift_mul_one_add_eps_pow (f : R⟦X⟧) (c : R) (n : ℕ) :
    DualNum.psEps (DualNum.psLift f * (1 + PowerSeries.C (⟨0, c⟩ : DualNum R)) ^ n) =
      f * PowerSeries.C ((n : R) * c) := by
  rw [DualNum.one_add_mul_eps_pow, DualNum.psEps_psLift_mul, DualNum.psEps_add, DualNum.psEps_one,
    zero_add, DualNum.psEps_C_eps]

private lemma uchimura_p014_qs_01_aux {z q : R⟦X⟧} (hz : z.constantCoeff = 0) :
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * z ^ n * qPochhammer q q n) =
      psSum (fun n ↦ z ^ n * q ^ (n * (n + 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-z) q (n + 1)) 1) := by
  let F : R⟦X⟧ → R⟦X⟧ := fun w ↦ psSum fun n ↦ (-1 : R⟦X⟧) ^ n * w ^ n * qPochhammer q q n
  have hordF : ∀ {w : R⟦X⟧}, w.constantCoeff = 0 → ∀ n d, d < n →
      ((-1 : R⟦X⟧) ^ n * w ^ n * qPochhammer q q n).coeff d = 0 := fun {w} hw _ _ hd ↦ by
    rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hw hd
  have hstep : ∀ {w : R⟦X⟧}, w.constantCoeff = 0 →
      F w = PowerSeries.invOfUnit (1 + w) 1 + w * q * PowerSeries.invOfUnit (1 + w) 1 * F (w * q) := by
    intro w hw
    have hrec : (1 + w) * F w = 1 + w * q * F (w * q) := by
      rw [add_mul, one_mul]; conv_lhs => arg 1; dsimp only [F]; rw [psSum_succ (hordF hw), pow_zero, pow_zero, qPochhammer_zero, mul_one, mul_one]
      dsimp only [F]; rw [add_assoc, ← psSum_mul_left w (hordF hw), ← psSum_add, ← psSum_mul_left (w * q) (hordF (by simp [hw]))]
      congr 1; exact psSum_congr fun n ↦ by rw [qPochhammer_succ, pow_succ, pow_succ, mul_pow]; ring
    have h := congrArg (PowerSeries.invOfUnit (1 + w) 1 * ·) hrec
    rw [← mul_assoc, invOfUnit_mul_of_eq_one (by simp [hw]), one_mul, mul_add, mul_one] at h; rw [h]; ring
  have hinv_s : ∀ k, PowerSeries.invOfUnit (qPochhammer (-z) q k) 1 * PowerSeries.invOfUnit (1 + z * q ^ k) 1 =
      PowerSeries.invOfUnit (qPochhammer (-z) q (k + 1)) 1 := fun k ↦ by
    rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one (by simp [hz]) k) (by simp [hz]),
      qPochhammer_succ, neg_mul, sub_neg_eq_add]
  have hC := contract_eq_psSum
    (F := fun k ↦ F (z * q ^ k)) (A := fun k ↦ PowerSeries.invOfUnit (1 + z * q ^ k) 1)
    (B := fun k ↦ z * q ^ k * q * PowerSeries.invOfUnit (1 + z * q ^ k) 1)
    (P := fun k ↦ z ^ k * q ^ (k * (k + 1) / 2) * PowerSeries.invOfUnit (qPochhammer (-z) q k) 1)
    (by simp [invOfUnit_one_eq_one])
    (fun k ↦ by rw [tri_succ k, pow_add q _ (k + 1), pow_succ z k, pow_succ q k, ← hinv_s k]; ring)
    (fun k ↦ by simpa [mul_assoc, ← pow_succ] using hstep (w := z * q ^ k) (by simp [hz]))
    (fun _ _ hd ↦ by rw [mul_assoc, mul_comm (z ^ _)]; exact coeff_mul_pow_eq_zero_of_lt hz hd)
  simpa [F] using hC.trans (psSum_congr fun k ↦ by rw [mul_assoc, hinv_s k])

/-- Catalog ID: LN_p014_qs_01
Book p. 14, first equality of Ramanujan's `S = (-q; q)_∞` Uchimura chain:
`∑_{n ≥ 0} q^{n(n+1)/2} / (-q; q)_n = 1 + q * ∑_{n ≥ 0} (-1)^n q^n (q; q)_n`. -/
theorem uchimura_p014_qs_01 (R : Type*) [CommRing R] :
    uchimuraLHS R = 1 + (X : R⟦X⟧) * uchimuraAltPoly R := by
  have hord : ∀ n d, d < n → ((X : R⟦X⟧) ^ (n * (n + 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1).coeff d = 0 := fun n _ hd ↦ by
    rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (lt_of_lt_of_le hd (tri_le_self n))
  have hord2 : ∀ n d, d < n → ((X : R⟦X⟧) ^ n * X ^ (n * (n + 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1).coeff d = 0 := fun _ _ hd ↦ by
    rw [mul_assoc, mul_comm ((X : R⟦X⟧) ^ _)]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hd
  unfold uchimuraLHS uchimuraAltPoly
  rw [psSum_succ hord, pow_zero, qPochhammer_zero, invOfUnit_one_eq_one, mul_one,
    uchimura_p014_qs_01_aux (q := (X : R⟦X⟧)) PowerSeries.constantCoeff_X, ← psSum_mul_left (X : R⟦X⟧) hord2]
  congr 1; exact psSum_congr fun n ↦ by rw [tri_succ n, pow_add, pow_succ]; ring

/-- Dual Jackson transformation (arbitrary `a`, `c, w, q` with `constantCoeff = 0`). -/
private lemma dual_jackson_transform (a : R⟦X⟧) {c w q : R⟦X⟧}
    (hc : c.constantCoeff = 0) (hw : w.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    qPochhammerInf c q * qPochhammerInf w q *
      psSum (fun n ↦ qPochhammer a q n * w ^ n *
        PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer c q n) 1) =
      qPochhammerInf (a * w) q *
        psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * c ^ m * qPochhammer w q m *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer (a * w) q m) 1) := by
  let A : ℕ → R⟦X⟧ := fun n ↦ qPochhammer a q n * w ^ n * PowerSeries.invOfUnit (qPochhammer q q n) 1
  let F : ℕ → ℕ → R⟦X⟧ := fun n m ↦
    A n * ((-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * PowerSeries.invOfUnit (qPochhammer q q m) 1 * (c * q ^ n) ^ m)
  have hordSw : ∀ m d, d < m → (psSum fun n ↦ F n m).coeff d = 0 := fun m d hd ↦ by
    rw [coeff_psSum, map_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [show F n m = (A n * ((-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * PowerSeries.invOfUnit (qPochhammer q q m) 1 *
      (q ^ n) ^ m)) * c ^ m by dsimp only [F]; rw [mul_pow]; ring]
    exact coeff_mul_pow_eq_zero_of_lt hc hd
  have hL : qPochhammerInf c q * psSum (fun n ↦ qPochhammer a q n * w ^ n *
      PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer c q n) 1) = psSum fun n ↦ psSum (F n) := by
    rw [← psSum_mul_left (qPochhammerInf c q) (fun _ _ hd ↦ by rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hw hd)]
    refine psSum_congr fun n ↦ ?_
    rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq n) (constantCoeff_qPochhammer_eq_one hc n),
      show qPochhammerInf c q * (qPochhammer a q n * w ^ n * (PowerSeries.invOfUnit (qPochhammer q q n) 1 *
        PowerSeries.invOfUnit (qPochhammer c q n) 1)) =
        A n * (qPochhammerInf c q * PowerSeries.invOfUnit (qPochhammer c q n) 1) by dsimp only [A]; ring,
      qPochhammerInf_mul_invOfUnit hc hq n, ← euler_qBinom_alt hq (by simp [hc]),
      ← psSum_mul_left _ (fun _ _ hd ↦ coeff_mul_pow_eq_zero_of_lt (by simp [hc] : (c * q ^ n).constantCoeff = 0) hd)]
  rw [mul_assoc, mul_comm (qPochhammerInf w q), ← mul_assoc, hL, psSum_swap,
    mul_comm _ (qPochhammerInf w q), ← psSum_mul_left (qPochhammerInf w q) hordSw,
    ← psSum_mul_left (qPochhammerInf (a * w) q) (fun _ _ hd ↦ by
      rw [mul_assoc ((-1 : R⟦X⟧) ^ _ * _ * c ^ _), mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hc hd)]
  refine psSum_congr fun m ↦ ?_
  have hinner : psSum (fun n ↦ F n m) = ((-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * c ^ m *
      PowerSeries.invOfUnit (qPochhammer q q m) 1) * qBinomSeries a q (w * q ^ m) := by
    rw [qBinomSeries, ← psSum_mul_left _ (coeff_qBinomTerm_eq_zero_of_lt a q (by simp [hw]))]
    exact psSum_congr fun n ↦ by dsimp only [F, A, qBinomTerm]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n m]; ring
  have haw : (a * w).constantCoeff = 0 := by simp [hw]
  rw [hinner, ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq m) (constantCoeff_qPochhammer_eq_one haw m),
    qPochhammerInf_eq_qPochhammer_mul_shift hq m (a := w)]
  calc _ = (-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * c ^ m * qPochhammer w q m *
        PowerSeries.invOfUnit (qPochhammer q q m) 1 * (qPochhammerInf (w * q ^ m) q * qBinomSeries a q (w * q ^ m)) := by ring
    _ = _ := by rw [qBinom_mul_qPochhammerInf a hq (by simp [hw]), ← mul_assoc a w (q ^ m),
        ← qPochhammerInf_mul_invOfUnit haw hq m]; ring

private lemma dual_jackson_q (a : R⟦X⟧) {c q : R⟦X⟧} (hc : c.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    qPochhammerInf c q * qPochhammerInf q q *
      psSum (fun n ↦ qPochhammer a q n * q ^ n *
        PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer c q n) 1) =
      qPochhammerInf (a * q) q *
        psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * c ^ m *
          PowerSeries.invOfUnit (qPochhammer (a * q) q m) 1) := by
  rw [dual_jackson_transform a hc hq hq]; congr 1; refine psSum_congr fun m ↦ ?_
  have hrel := mul_invOfUnit_eq_invOfUnit (mul_comm (qPochhammer q q m) (qPochhammer (a * q) q m))
    (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one (by simp [hq] : (a * q).constantCoeff = 0)])
    (constantCoeff_qPochhammer_eq_one (by simp [hq]) m)
  rw [mul_assoc _ (qPochhammer q q m), hrel]

private lemma jackson_finite_sum (a w : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
      (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * qPochhammer a q j *
        qPochhammer (a * w * q ^ j) q (N - j) * w ^ j *
        PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1 =
      qPochhammer w q N * PowerSeries.invOfUnit (qPochhammer q q N) 1 := by
  let T : ℕ → R⟦X⟧ → ℕ → R⟦X⟧ := fun M b j ↦
    (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * qPochhammer b q j * qPochhammer (b * w * q ^ j) q (M - j) *
      w ^ j * PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (M - j)) 1
  have hinvL : ∀ j k, (1 - q ^ (j + 1)) * PowerSeries.invOfUnit (qPochhammer q q (j + 1) * qPochhammer q q k) 1 =
      PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q k) 1 := fun j k ↦
    mul_invOfUnit_eq_invOfUnit (by rw [qPochhammer_succ, ← pow_succ']; ring)
      (by simp [constantCoeff_qPochhammer_eq_one hq]) (by simp [constantCoeff_qPochhammer_eq_one hq])
  change ∑ j ∈ Finset.range (N + 1), T N a j = _
  induction N generalizing a with
  | zero => simp [T, invOfUnit_one_eq_one]
  | succ N ih =>
    apply (isUnit_of_constantCoeff_eq_one (u := 1 - q ^ (N + 1)) (by simp [hq])).mul_left_cancel
    rw [Finset.mul_sum, mul_left_comm,
      mul_invOfUnit_eq_invOfUnit (show qPochhammer q q (N + 1) = qPochhammer q q N * (1 - q ^ (N + 1)) by
        rw [qPochhammer_succ, ← pow_succ']) (constantCoeff_qPochhammer_eq_one hq _) (constantCoeff_qPochhammer_eq_one hq _),
      Finset.sum_congr rfl fun j hj ↦ show (1 - q ^ (N + 1)) * T (N + 1) a j =
          (1 - q ^ (N + 1 - j)) * T (N + 1) a j + q ^ (N + 1 - j) * (1 - q ^ j) * T (N + 1) a j by
        rw [← add_mul, show (1 - q ^ (N + 1 - j)) + q ^ (N + 1 - j) * (1 - q ^ j) = 1 - q ^ (N + 1) by
          rw [mul_sub, mul_one, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring],
      Finset.sum_add_distrib]
    conv_lhs => arg 1; rw [Finset.sum_range_succ]
    conv_lhs => arg 2; rw [Finset.sum_range_succ']
    simp only [Nat.sub_self, pow_zero, sub_self, zero_mul, add_zero]
    have hS1 : ∑ j ∈ Finset.range (N + 1), (1 - q ^ (N + 1 - j)) * T (N + 1) a j =
        (1 - a * w * q ^ N) * (qPochhammer w q N * PowerSeries.invOfUnit (qPochhammer q q N) 1) := by
      rw [← ih a, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [T]
      rw [show N + 1 - j = N - j + 1 by omega, qPochhammer_succ (a * w * q ^ j), mul_assoc (a * w),
        ← pow_add, Nat.add_sub_cancel' hj', mul_comm (qPochhammer q q j) (qPochhammer q q (N - j + 1)),
        mul_comm (qPochhammer q q j) (qPochhammer q q (N - j)), ← hinvL (N - j) j]; ring
    have hS2 : ∑ j ∈ Finset.range (N + 1), q ^ (N + 1 - (j + 1)) * (1 - q ^ (j + 1)) * T (N + 1) a (j + 1) =
        -(w * q ^ N * (1 - a)) * (qPochhammer w q N * PowerSeries.invOfUnit (qPochhammer q q N) 1) := by
      rw [← ih (a * q), Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : q ^ (N - j) * q ^ ((j + 1) * j / 2) = q ^ N * q ^ (j * (j - 1) / 2) := by
        rw [← pow_add, ← pow_add]; congr 1; have := tri_sub_add j; rw [mul_comm (j + 1) j]; omega
      dsimp only [T]
      rw [Nat.add_sub_add_right, Nat.add_sub_cancel, qPochhammer_succ' a, pow_succ (-1 : R⟦X⟧), pow_succ w,
        show a * w * q ^ (j + 1) = a * q * w * q ^ j by rw [pow_succ']; ring, ← hinvL j (N - j)]
      calc _ = -(w * (1 - a)) * (q ^ (N - j) * q ^ ((j + 1) * j / 2)) * (-1 : R⟦X⟧) ^ j *
            qPochhammer (a * q) q j * qPochhammer (a * q * w * q ^ j) q (N - j) * w ^ j *
            ((1 - q ^ (j + 1)) * PowerSeries.invOfUnit (qPochhammer q q (j + 1) * qPochhammer q q (N - j)) 1) := by ring
        _ = _ := by rw [hexp]; ring
    rw [hS1, hS2, qPochhammer_succ]; ring

/-- **Jackson's `₂φ₁` Transformation** (derived from `dual_jackson_transform` + `jackson_finite_sum`). -/
private lemma jackson_transform (a : R⟦X⟧) {c w q : R⟦X⟧}
    (hc : c.constantCoeff = 0) (hw : w.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    qPochhammerInf w q *
      psSum (fun n ↦ qPochhammer a q n * w ^ n *
        PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer c q n) 1) =
      qPochhammerInf (a * w) q *
        psSum (fun m ↦ qPochhammer a q m * (c * w) ^ m * q ^ (m * (m - 1)) *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer c q m * qPochhammer (a * w) q m) 1) := by
  have haw : (a * w).constantCoeff = 0 := by simp [hw]
  apply (isUnit_qPochhammerInf hc).mul_left_cancel
  rw [← mul_assoc, dual_jackson_transform a hc hw hq, mul_left_comm (qPochhammerInf c q)]; congr 1
  let A : ℕ → R⟦X⟧ := fun j ↦ qPochhammer a q j * (c * w) ^ j * q ^ (j * (j - 1)) *
    PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer (a * w) q j) 1
  let G : ℕ → ℕ → R⟦X⟧ := fun j k ↦
    A j * ((-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) * PowerSeries.invOfUnit (qPochhammer q q k) 1 * (c * q ^ j) ^ k)
  have hRHS : qPochhammerInf c q * psSum (fun m ↦ qPochhammer a q m * (c * w) ^ m * q ^ (m * (m - 1)) *
      PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer c q m * qPochhammer (a * w) q m) 1) =
      psSum fun j ↦ psSum (G j) := by
    rw [← psSum_mul_left (qPochhammerInf c q) (fun m d hd ↦ by
      rw [mul_pow, show qPochhammer a q m * (c ^ m * w ^ m) * q ^ (m * (m - 1)) *
        PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer c q m * qPochhammer (a * w) q m) 1 =
        (qPochhammer a q m * w ^ m * q ^ (m * (m - 1)) *
        PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer c q m * qPochhammer (a * w) q m) 1) * c ^ m by ring]
      exact coeff_mul_pow_eq_zero_of_lt hc hd)]
    refine psSum_congr fun j ↦ ?_
    have hccQA : (qPochhammer q q j * qPochhammer (a * w) q j).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one haw]
    rw [show qPochhammer q q j * qPochhammer c q j * qPochhammer (a * w) q j =
        qPochhammer q q j * qPochhammer (a * w) q j * qPochhammer c q j by ring,
      ← invOfUnit_mul_invOfUnit hccQA (constantCoeff_qPochhammer_eq_one hc j),
      show qPochhammerInf c q * (qPochhammer a q j * (c * w) ^ j * q ^ (j * (j - 1)) *
        (PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer (a * w) q j) 1 * PowerSeries.invOfUnit (qPochhammer c q j) 1)) =
        A j * (qPochhammerInf c q * PowerSeries.invOfUnit (qPochhammer c q j) 1) by dsimp only [A]; ring,
      qPochhammerInf_mul_invOfUnit hc hq j, ← euler_qBinom_alt hq (by simp [hc]),
      ← psSum_mul_left _ (fun _ _ hd ↦ coeff_mul_pow_eq_zero_of_lt (by simp [hc] : (c * q ^ j).constantCoeff = 0) hd)]
  have hG : ∀ j k d, d < j + k → (G j k).coeff d = 0 := fun j k d hd ↦ by
    rw [show G j k = (qPochhammer a q j * w ^ j * q ^ (j * (j - 1)) *
      PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer (a * w) q j) 1 *
      ((-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) * PowerSeries.invOfUnit (qPochhammer q q k) 1 * (q ^ j) ^ k)) *
      c ^ (j + k) by dsimp only [G, A]; rw [mul_pow, mul_pow, pow_add]; ring]
    exact coeff_mul_pow_eq_zero_of_lt hc hd
  rw [hRHS, psSum_double_eq_diag hG]; refine psSum_congr fun N ↦ ?_
  rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq N) (constantCoeff_qPochhammer_eq_one haw N),
    show (-1 : R⟦X⟧) ^ N * q ^ (N * (N - 1) / 2) * c ^ N * qPochhammer w q N *
      (PowerSeries.invOfUnit (qPochhammer q q N) 1 * PowerSeries.invOfUnit (qPochhammer (a * w) q N) 1) =
      (-1 : R⟦X⟧) ^ N * q ^ (N * (N - 1) / 2) * c ^ N * PowerSeries.invOfUnit (qPochhammer (a * w) q N) 1 *
      (qPochhammer w q N * PowerSeries.invOfUnit (qPochhammer q q N) 1) by ring,
    ← jackson_finite_sum a w hq N, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsign : (-1 : R⟦X⟧) ^ (N - j) = (-1 : R⟦X⟧) ^ N * (-1 : R⟦X⟧) ^ j := by
    rw [← Nat.sub_add_cancel hj', pow_add, mul_assoc, ← mul_pow]; norm_num
  have hqpow : q ^ (j * (j - 1)) * q ^ ((N - j) * (N - j - 1) / 2) * q ^ (j * (N - j)) =
      q ^ (N * (N - 1) / 2) * q ^ (j * (j - 1) / 2) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj'; rw [Nat.add_sub_cancel_left]
    have h1 := two_mul_tri_sub j; have h2 := two_mul_tri_sub k; have h3 := two_mul_tri_sub (j + k)
    cases j <;> cases k <;> simp_all <;> nlinarith
  have hcpow : c ^ j * c ^ (N - j) = c ^ N := by rw [← pow_add, Nat.add_sub_cancel' hj']
  have haw_inv := mul_invOfUnit_eq_invOfUnit
    (show qPochhammer (a * w) q N = qPochhammer (a * w) q j * qPochhammer (a * w * q ^ j) q (N - j) by
      rw [← qPochhammer_add, Nat.add_sub_cancel' hj'])
    (constantCoeff_qPochhammer_eq_one haw N) (constantCoeff_qPochhammer_eq_one haw j)
  dsimp only [G, A]
  rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq j) (constantCoeff_qPochhammer_eq_one hq (N - j)),
    ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq j) (constantCoeff_qPochhammer_eq_one haw j),
    ← haw_inv, mul_pow, mul_pow, ← pow_mul, hsign, ← hcpow]
  calc _ = (q ^ (N * (N - 1) / 2) * q ^ (j * (j - 1) / 2)) * ((-1 : R⟦X⟧) ^ N * (-1 : R⟦X⟧) ^ j *
        (c ^ j * c ^ (N - j)) * qPochhammer a q j * w ^ j * qPochhammer (a * w * q ^ j) q (N - j) *
        PowerSeries.invOfUnit (qPochhammer q q j) 1 * PowerSeries.invOfUnit (qPochhammer q q (N - j)) 1 *
        PowerSeries.invOfUnit (qPochhammer (a * w) q N) 1) := by ring
    _ = _ := by rw [← hqpow]; ring

/-- **Uchimura's Divisor Identity** for any `q` with `q.constantCoeff = 0`. -/
theorem uchimura_divisor_identity {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    lambertDivisorSum q =
      psSum fun m ↦ (-1 : R⟦X⟧) ^ m * q ^ ((m + 1) * (m + 2) / 2) *
        PowerSeries.invOfUnit (qPochhammer q q (m + 1) * (1 - q ^ (m + 1))) 1 := by
  set t : (DualNum R)⟦X⟧ := 1 + PowerSeries.C (⟨0, (1 : R)⟩ : DualNum R)
  have hql := DualNum.constantCoeff_psLift hq
  have heul := euler_qBinom_zero hql (by simp [hql] : (t * DualNum.psLift q).constantCoeff = 0)
  have hreP : DualNum.psRe (qPochhammerInf (t * DualNum.psLift q) (DualNum.psLift q)) = qPochhammerInf q q := by
    rw [DualNum.psRe_qPochhammerInf, map_mul, show DualNum.psRe t = 1 by simp [t, DualNum.psRe_C],
      one_mul, DualNum.psRe_psLift]
  have hreS : DualNum.psRe (psSum fun n ↦
      PowerSeries.invOfUnit (qPochhammer (DualNum.psLift q) (DualNum.psLift q) n) 1 * (t * DualNum.psLift q) ^ n) =
      PowerSeries.invOfUnit (qPochhammerInf q q) 1 := by
    have hreE := congrArg DualNum.psRe heul; rw [map_mul, map_one, hreP] at hreE
    exact (isUnit_qPochhammerInf hq).mul_left_cancel
      (hreE.trans (mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one hq)).symm)
  have hepsP : DualNum.psEps (qPochhammerInf (t * DualNum.psLift q) (DualNum.psLift q)) =
      -(qPochhammerInf q q * lambertDivisorSum q) := by
    simpa [lambertDivisorSum, ← pow_succ'] using DualNum.psEps_qPochhammerInf_mul_eps (1 : R) hq hq
  have hepsS : DualNum.psEps (psSum fun n ↦
      PowerSeries.invOfUnit (qPochhammer (DualNum.psLift q) (DualNum.psLift q) n) 1 * (t * DualNum.psLift q) ^ n) =
      psSum fun n ↦ (n : R⟦X⟧) * q ^ n * PowerSeries.invOfUnit (qPochhammer q q n) 1 := by
    rw [DualNum.psEps_psSum]; refine psSum_congr fun n ↦ ?_
    rw [← DualNum.psLift_qPochhammer,
      show PowerSeries.invOfUnit (DualNum.psLift (qPochhammer q q n)) 1 =
        DualNum.psLift (PowerSeries.invOfUnit (qPochhammer q q n) 1) from
        (map_invOfUnit_of_eq_one DualNum.liftHom (constantCoeff_qPochhammer_eq_one hq n)).symm,
      mul_pow, show DualNum.psLift (PowerSeries.invOfUnit (qPochhammer q q n) 1) * (t ^ n * (DualNum.psLift q) ^ n) =
        DualNum.psLift (PowerSeries.invOfUnit (qPochhammer q q n) 1 * q ^ n) * t ^ n by rw [map_mul, map_pow]; ring,
      psEps_psLift_mul_one_add_eps_pow, mul_one, map_natCast]; ring
  have hA := congrArg DualNum.psEps heul
  rw [DualNum.psEps_mul, DualNum.psEps_one, hreP, hreS, hepsP, hepsS] at hA
  have hstep1 : lambertDivisorSum q = psSum fun n ↦ (n : R⟦X⟧) * q ^ n * qPochhammerInf (q * q ^ n) q := by
    rw [show lambertDivisorSum q = qPochhammerInf q q *
          psSum fun n ↦ (n : R⟦X⟧) * q ^ n * PowerSeries.invOfUnit (qPochhammer q q n) 1 by
        linear_combination -hA - lambertDivisorSum q * mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one hq),
      ← psSum_mul_left (qPochhammerInf q q) (fun _ _ hd ↦ by rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hq hd)]
    exact psSum_congr fun n ↦ by rw [mul_left_comm, mul_assoc, qPochhammerInf_mul_invOfUnit hq hq n]; ring
  have hstep2 : psSum (fun n ↦ (n : R⟦X⟧) * q ^ n * qPochhammerInf (q * q ^ n) q) =
      psSum fun j ↦ 1 - qPochhammerInf (q * q ^ j) q := by
    rw [psSum_eq_psSum_mul_diff (fun _ _ hd ↦ coeff_one_sub_qPochhammerInf_mul_pow hq hd),
      psSum_succ (fun _ _ hd ↦ by rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hq hd),
      Nat.cast_zero, zero_mul, zero_mul, zero_add]
    refine psSum_congr fun n ↦ ?_
    have hs := qPochhammerInf_shift (a := q * q ^ n) hq
    rw [show q * q ^ n * q = q * q ^ (n + 1) by rw [pow_succ]; ring,
      show 1 - q * q ^ n = 1 - q ^ (n + 1) by rw [pow_succ']] at hs
    linear_combination ((n + 1 : ℕ) : R⟦X⟧) * hs
  rw [hstep1, hstep2, psSum_one_sub_qPochhammerInf hq hq]
  exact psSum_congr fun m ↦ by rw [mul_assoc ((-1 : R⟦X⟧) ^ m), ← pow_add, ← tri_succ]

private lemma uchimuraLHS_eq_S_mul_series (R : Type*) [CommRing R] :
    uchimuraLHS R = qPochhammerInf (-X : R⟦X⟧) X *
      (1 + (2 : R⟦X⟧) * psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
          (1 + (X : R⟦X⟧) ^ (m + 1))) 1) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hDJ := dual_jackson_q (-1 : R⟦X⟧) (c := -X) (q := X) hnX hX
  rw [neg_one_mul] at hDJ
  have hLHS_2phi1 : uchimuraLHS R = qPochhammerInf (X : R⟦X⟧) X *
      psSum (fun n ↦ qPochhammer (-1 : R⟦X⟧) X n * (X : R⟦X⟧) ^ n *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n * qPochhammer (-X : R⟦X⟧) X n) 1) := by
    apply (isUnit_qPochhammerInf hnX).mul_left_cancel
    rw [← mul_assoc, hDJ]; congr 1; unfold uchimuraLHS; refine psSum_congr fun m ↦ ?_
    rw [mul_right_comm ((-1 : R⟦X⟧) ^ m), ← mul_pow, neg_one_mul, neg_neg, mul_comm ((X : R⟦X⟧) ^ m),
      ← pow_add, tri_sub_add]
  have hJ := jackson_transform (-1 : R⟦X⟧) (c := -X) (w := X) (q := X) hnX hX hX
  rw [neg_one_mul] at hJ; rw [hLHS_2phi1, hJ]; congr 1
  rw [psSum_succ (fun m d hd ↦ by
      rw [show qPochhammer (-1 : R⟦X⟧) X m * (-X * X) ^ m * X ^ (m * (m - 1)) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m * qPochhammer (-X : R⟦X⟧) X m * qPochhammer (-X : R⟦X⟧) X m) 1 =
        (qPochhammer (-1 : R⟦X⟧) X m * (-X : R⟦X⟧) ^ m * X ^ (m * (m - 1)) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m * qPochhammer (-X : R⟦X⟧) X m * qPochhammer (-X : R⟦X⟧) X m) 1) *
        X ^ m by rw [mul_pow]; ring]
      exact coeff_mul_pow_eq_zero_of_lt hX hd)]
  simp only [qPochhammer_zero, Nat.zero_mul, pow_zero, mul_one, invOfUnit_one_eq_one]
  rw [← psSum_mul_left (2 : R⟦X⟧) (fun _ _ hd ↦ by rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hX (by nlinarith))]
  congr 1; refine psSum_congr fun m ↦ ?_
  have hrel := qPoch_cube_inv hnX m
  rw [neg_mul, sub_neg_eq_add, ← pow_succ'] at hrel
  rw [show qPochhammer (-1 : R⟦X⟧) X (m + 1) = (2 : R⟦X⟧) * qPochhammer (-X : R⟦X⟧) X m by rw [qPochhammer_succ', neg_one_mul]; ring,
    show (-X : R⟦X⟧) * X = (-1 : R⟦X⟧) * X ^ 2 by ring, mul_pow, ← pow_mul, Nat.add_sub_cancel,
    show (m + 1) * (m + 2) = 2 * (m + 1) + (m + 1) * m by ring, pow_add, ← hrel]; ring

/-- Catalog ID: LN_p014_qs_03
Book p. 14, third equality of Ramanujan's `S = (-q; q)_∞` Uchimura chain:
`∑_{n ≥ 0} q^{n(n+1)/2} / (-q; q)_n =
  S + 2 ∑_{n ≥ 1} (S - 1/(q; q²)_n) - 2 S ∑_{n ≥ 1} q^{2n}/(1 - q^{2n})`, `S = (-q; q)_∞`. -/
theorem uchimura_p014_qs_03 (R : Type*) [CommRing R] :
    uchimuraLHS R =
      qPochhammerInf (-X : R⟦X⟧) X +
        (2 : R⟦X⟧) * psSum (fun n ↦ qPochhammerInf (-X : R⟦X⟧) X -
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1) -
        (2 : R⟦X⟧) * qPochhammerInf (-X : R⟦X⟧) X * lambertDivisorSum ((X : R⟦X⟧) ^ 2) := by
  set S : R⟦X⟧ := qPochhammerInf (-X : R⟦X⟧) X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have htail_eq : ∀ n : ℕ, S - PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 =
      S * (1 - qPochhammerInf ((X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 2) ^ n) (X ^ 2)) := fun n ↦ by
    have hcc := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) PowerSeries.constantCoeff_X (n + 1)
    have hprod : S * qPochhammerInf ((X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 2) ^ n) (X ^ 2) =
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 := by
      apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
      rw [mul_invOfUnit_of_eq_one hcc, mul_left_comm,
        show (X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 2) ^ n = X * (X ^ 2) ^ (n + 1) by rw [pow_succ']; ring,
        ← qPochhammerInf_eq_qPochhammer_mul_shift hX2 (n + 1), mul_comm, euler_odd_distinct R]
    rw [mul_sub, mul_one, hprod]
  rw [uchimuraLHS_eq_S_mul_series R, psSum_congr htail_eq,
    psSum_mul_left S (fun _ _ hd ↦ coeff_one_sub_qPochhammerInf_mul_pow hX2 hd),
    psSum_one_sub_qPochhammerInf (by simp : ((X : R⟦X⟧) ^ 3).constantCoeff = 0) hX2,
    uchimura_divisor_identity hX2,
    show ∀ A B : R⟦X⟧, S + (2 : R⟦X⟧) * (S * A) - (2 : R⟦X⟧) * S * B = S * (1 + (2 : R⟦X⟧) * (A - B)) by intros; ring]
  congr 3; rw [← psSum_sub]; refine psSum_congr fun m ↦ ?_
  have hrel := inv_mul_one_sub_sq (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 (m + 1))
    (by simp : ((X : R⟦X⟧) ^ (m + 1)).constantCoeff = 0)
  rw [show ((X : R⟦X⟧) ^ (m + 1)) ^ 2 = ((X : R⟦X⟧) ^ 2) ^ (m + 1) by rw [← pow_mul, ← pow_mul, mul_comm]] at hrel
  rw [← pow_mul (X : R⟦X⟧) 2 (m * (m + 1) / 2), ← pow_mul (X : R⟦X⟧) 3 (m + 1),
    ← pow_mul (X : R⟦X⟧) 2 ((m + 1) * (m + 2) / 2), two_mul_tri m,
    show 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) from two_mul_tri (m + 1),
    mul_assoc ((-1 : R⟦X⟧) ^ m), ← pow_add,
    show m * (m + 1) + 3 * (m + 1) = (m + 1) * (m + 2) + (m + 1) by ring,
    ← hrel, pow_add (X : R⟦X⟧) ((m + 1) * (m + 2)), pow_succ (-1 : R⟦X⟧) m]; ring

private lemma uchimura_p014_qs_02_contract (t : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    1 + psSum (fun n ↦ q ^ (n + 1) * qPochhammer (-q) q n * t ^ (n + 1)) =
      psSum fun m ↦ q ^ (m * (m + 1) / 2) * t ^ m * PowerSeries.invOfUnit (qPochhammer (t * q) q m) 1 := by
  let S : R⟦X⟧ → R⟦X⟧ := fun w ↦ psSum fun n ↦ q ^ (n + 1) * qPochhammer (-q) q n * w ^ (n + 1)
  have hordF : ∀ w n d, d < n → (q ^ (n + 1) * qPochhammer (-q) q n * w ^ (n + 1)).coeff d = 0 :=
    fun _ _ _ hd ↦ by rw [mul_assoc, mul_comm (q ^ _)]; exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
  have hstep : ∀ w : R⟦X⟧, 1 + S w = 1 + w * q * PowerSeries.invOfUnit (1 - w * q) 1 * (1 + S (w * q)) := by
    intro w
    have hS : S w = q * w + w * q * S w + w * q * S (w * q) := by
      conv_lhs => rw [show S w = q * w + psSum fun n ↦ q ^ (n + 2) * qPochhammer (-q) q (n + 1) * w ^ (n + 2) by
          dsimp only [S]; rw [psSum_succ (hordF w), pow_one, qPochhammer_zero, pow_one, mul_one]]
      rw [add_assoc, ← psSum_mul_left (w * q) (hordF w), ← psSum_mul_left (w * q) (hordF (w * q)), ← psSum_add]
      congr 1; refine psSum_congr fun n ↦ ?_
      rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, mul_pow, pow_succ q (n + 1), pow_succ w (n + 1), ← pow_succ']; ring
    have hrec : (1 - w * q) * (1 + S w) = 1 - w * q + w * q * (1 + S (w * q)) := by linear_combination hS
    have hcc : (1 - w * q).constantCoeff = 1 := by simp [hq]
    have h := congrArg (PowerSeries.invOfUnit (1 - w * q) 1 * ·) hrec
    rw [← mul_assoc, invOfUnit_mul_of_eq_one hcc, one_mul, mul_add, invOfUnit_mul_of_eq_one hcc] at h; rw [h]; ring
  have hinv_s : ∀ k, PowerSeries.invOfUnit (qPochhammer (t * q) q k) 1 * PowerSeries.invOfUnit (1 - t * q ^ (k + 1)) 1 =
      PowerSeries.invOfUnit (qPochhammer (t * q) q (k + 1)) 1 := fun k ↦ by
    rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one (by simp [hq]) k) (by simp [hq]),
      qPochhammer_succ, show t * q * q ^ k = t * q ^ (k + 1) by rw [pow_succ']; ring]
  simpa [S] using contract_eq_psSum
    (F := fun k ↦ 1 + S (t * q ^ k)) (A := fun _ ↦ 1)
    (B := fun k ↦ t * q ^ k * q * PowerSeries.invOfUnit (1 - t * q ^ k * q) 1)
    (P := fun k ↦ q ^ (k * (k + 1) / 2) * t ^ k * PowerSeries.invOfUnit (qPochhammer (t * q) q k) 1)
    (by simp [invOfUnit_one_eq_one])
    (fun k ↦ by rw [tri_succ k, pow_add q _ (k + 1), pow_succ t k, mul_assoc t (q ^ k) q, ← pow_succ q k, ← hinv_s k]; ring)
    (fun k ↦ by simpa [mul_assoc, ← pow_succ] using hstep (t * q ^ k))
    (fun k _ hd ↦ by rw [mul_assoc, mul_comm (q ^ _)]; exact coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (tri_le_self k)))

private lemma uchimura_p014_qs_02_dual_rel (R : Type*) [CommRing R] :
    (psSum fun n ↦ qPochhammerInf (-X : R⟦X⟧) X - qPochhammer (-X : R⟦X⟧) X n) -
      qPochhammerInf (-X : R⟦X⟧) X * lambertDivisorSum (X : R⟦X⟧) =
    qPochhammerInf (-X : R⟦X⟧) X *
      ((psSum fun k ↦ (X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1) -
        lambertDivisorSum (X : R⟦X⟧) -
        psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - (X : R⟦X⟧) ^ (m + 1))) 1) := by
  set S : R⟦X⟧ := qPochhammerInf (-X : R⟦X⟧) X
  set P : R⟦X⟧ := qPochhammerInf (X : R⟦X⟧) X
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  set t : (DualNum R)⟦X⟧ := 1 - PowerSeries.C (DualNum.epsGen : DualNum R)
  set qL : (DualNum R)⟦X⟧ := DualNum.psLift (X : R⟦X⟧)
  have hqL : qL.constantCoeff = 0 := DualNum.constantCoeff_psLift hX
  have htq0 : (t * qL).constantCoeff = 0 := by simp [hqL]
  have hntq0 : (-t * qL).constantCoeff = 0 := by simp [hqL]
  have htre : DualNum.psRe t = 1 := by simp [t, DualNum.psRe_C]
  have hreqL : DualNum.psRe qL = X := DualNum.psRe_psLift _
  have h1m : t = 1 + PowerSeries.C (⟨0, (-1 : R)⟩ : DualNum R) := by
    dsimp only [t]; rw [sub_eq_add_neg, ← map_neg]; congr 2; ext <;> simp
  have hre_tq : DualNum.psRe (qPochhammerInf (t * qL) qL) = P := by
    rw [DualNum.psRe_qPochhammerInf, map_mul, htre, one_mul, hreqL]
  have heps_tq : DualNum.psEps (qPochhammerInf (t * qL) qL) = P * lambertDivisorSum (X : R⟦X⟧) := by
    simpa [h1m, lambertDivisorSum, ← pow_succ'] using DualNum.psEps_qPochhammerInf_mul_eps (-1 : R) hX hX
  have hre_ntq : DualNum.psRe (qPochhammerInf (-t * qL) qL) = S := by
    rw [DualNum.psRe_qPochhammerInf, map_mul, map_neg, htre, hreqL, neg_one_mul]
  have heps_ntq : DualNum.psEps (qPochhammerInf (-t * qL) qL) =
      -(S * psSum fun k ↦ (X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1) := by
    rw [show -t * qL = (1 + PowerSeries.C (⟨0, (-1 : R)⟩ : DualNum R)) * DualNum.psLift (-X : R⟦X⟧) by rw [← h1m, map_neg]; ring,
      DualNum.psEps_qPochhammerInf_mul_eps (-1 : R) hnX hX, map_neg, map_one, neg_mul, one_mul, neg_mul, neg_neg,
      ← mul_neg, ← psSum_neg]
    congr 1; exact psSum_congr fun k ↦ by rw [neg_mul, ← pow_succ', sub_neg_eq_add]; ring
  have hsplit_t : ∀ f : ℕ → (DualNum R)⟦X⟧, f 0 = 1 → (∀ m d, d < m → (f m).coeff d = 0) →
      psSum (fun m ↦ qPochhammer t qL m * f m) = 1 + psSum (fun m ↦ qPochhammer t qL (m + 1) * f (m + 1)) :=
    fun f h0 hord ↦ by
      rw [psSum_succ (fun m d hd ↦ coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ hord m j (by omega)),
        qPochhammer_zero, h0, mul_one]
  have hre_t : ∀ f : ℕ → (DualNum R)⟦X⟧, f 0 = 1 → (∀ m d, d < m → (f m).coeff d = 0) →
      DualNum.psRe (psSum fun m ↦ qPochhammer t qL m * f m) = 1 := fun f h0 hord ↦ by
    rw [hsplit_t f h0 hord, map_add, map_one, DualNum.psRe, map_psSum, psSum_congr fun n ↦ by
      rw [DualNum.qPochhammer_one_sub_eps (X : R⟦X⟧) n, map_mul, map_mul, PowerSeries.map_C,
        show DualNum.reHom (DualNum.epsGen : DualNum R) = 0 from rfl, map_zero, zero_mul, zero_mul]]
    ext d; simp [coeff_psSum]
  let fG : ℕ → (DualNum R)⟦X⟧ := fun n ↦ qL ^ n * PowerSeries.invOfUnit (qPochhammer qL qL n * qPochhammer (-t * qL) qL n) 1
  set G : (DualNum R)⟦X⟧ := psSum fun n ↦ qPochhammer t qL n * fG n
  have hreG : DualNum.psRe G = 1 :=
    hre_t fG (by simp [fG, invOfUnit_one_eq_one]) (fun _ _ hd ↦ by dsimp only [fG]; rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt hqL hd)
  set F : (DualNum R)⟦X⟧ := 1 + psSum fun n ↦ qL ^ (n + 1) * qPochhammer (-qL) qL n * t ^ (n + 1)
  have hDJ : qPochhammerInf (-t * qL) qL * qPochhammerInf qL qL * G = qPochhammerInf (t * qL) qL * F := by
    have hGq : G = psSum fun n ↦ qPochhammer t qL n * qL ^ n *
        PowerSeries.invOfUnit (qPochhammer qL qL n * qPochhammer (-t * qL) qL n) 1 := psSum_congr fun n ↦ by dsimp [fG]; ring
    rw [hGq, dual_jackson_q t hntq0 hqL]; congr 1; dsimp only [F]; rw [uchimura_p014_qs_02_contract t hqL]
    refine psSum_congr fun m ↦ ?_
    rw [mul_right_comm ((-1 : (DualNum R)⟦X⟧) ^ m), ← mul_pow,
      show (-1 : (DualNum R)⟦X⟧) * (-t * qL) = t * qL by ring, mul_pow,
      mul_comm (t ^ m), mul_right_comm (qL ^ m), ← pow_add, add_comm m, tri_sub_add]
  have hreF : DualNum.psRe F = S := by
    have h1 : DualNum.psRe F = 1 + psSum fun n ↦ (X : R⟦X⟧) ^ (n + 1) * qPochhammer (-X : R⟦X⟧) X n := by
      dsimp only [F]; rw [map_add, map_one, DualNum.psRe, map_psSum]; congr 1; refine psSum_congr fun n ↦ ?_
      change DualNum.psRe (qL ^ (n + 1) * qPochhammer (-qL) qL n * t ^ (n + 1)) = _
      simp only [map_mul, map_pow, DualNum.psRe_qPochhammer, map_neg, hreqL, htre, one_pow, mul_one]
    have htel : ∀ M, (1 : R⟦X⟧) + ∑ n ∈ Finset.range M, (X : R⟦X⟧) ^ (n + 1) * qPochhammer (-X : R⟦X⟧) X n =
        qPochhammer (-X : R⟦X⟧) X M := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ← add_assoc, ih, qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_succ']; ring
    rw [h1]; ext d
    rw [map_add, coeff_psSum, ← map_add, htel, coeff_qPochhammer_eq_coeff_qPochhammerInf hX (by omega)]
  have hepsF : DualNum.psEps F = -psSum fun n ↦ S - qPochhammer (-X : R⟦X⟧) X n := by
    have h1 : DualNum.psEps F = -psSum fun n ↦ ((n + 1 : ℕ) : R⟦X⟧) * (X : R⟦X⟧) ^ (n + 1) * qPochhammer (-X : R⟦X⟧) X n := by
      dsimp only [F]; rw [DualNum.psEps_add, DualNum.psEps_one, zero_add, DualNum.psEps_psSum, ← psSum_neg]
      refine psSum_congr fun n ↦ ?_
      rw [h1m, show qL ^ (n + 1) * qPochhammer (-qL) qL n = DualNum.psLift ((X : R⟦X⟧) ^ (n + 1) * qPochhammer (-X : R⟦X⟧) X n) by
          rw [map_mul, map_pow, DualNum.psLift_qPochhammer, map_neg],
        psEps_psLift_mul_one_add_eps_pow, mul_neg_one, map_neg, map_natCast]; ring
    rw [h1]; congr 1; symm
    rw [psSum_eq_psSum_mul_diff (fun _ _ hd ↦ by rw [map_sub, coeff_qPochhammer_eq_coeff_qPochhammerInf hX hd, sub_self])]
    exact psSum_congr fun n ↦ by rw [qPochhammer_succ (-X : R⟦X⟧) X n, neg_mul, sub_neg_eq_add, ← pow_succ']; ring
  have hreP : DualNum.psRe (qPochhammerInf qL qL) = P := by rw [DualNum.psRe_qPochhammerInf, hreqL]
  have hepsP : DualNum.psEps (qPochhammerInf qL qL) = 0 := by rw [← DualNum.psLift_qPochhammerInf, DualNum.psEps_psLift]
  let fH : ℕ → (DualNum R)⟦X⟧ := fun m ↦ (-t * qL * qL) ^ m * qL ^ (m * (m - 1)) *
    PowerSeries.invOfUnit (qPochhammer qL qL m * qPochhammer (-t * qL) qL m * qPochhammer (t * qL) qL m) 1
  have hordH : ∀ m d, d < m → (fH m).coeff d = 0 := fun m d hd ↦ by
    rw [show fH m = ((-t * qL) ^ m * qL ^ (m * (m - 1)) *
      PowerSeries.invOfUnit (qPochhammer qL qL m * qPochhammer (-t * qL) qL m * qPochhammer (t * qL) qL m) 1) *
      qL ^ m by dsimp only [fH]; rw [mul_pow]; ring]
    exact coeff_mul_pow_eq_zero_of_lt hqL hd
  set H : (DualNum R)⟦X⟧ := psSum fun m ↦ qPochhammer t qL m * fH m
  have hreH : DualNum.psRe H = 1 := hre_t fH (by simp [fH, invOfUnit_one_eq_one]) hordH
  have hepsH : DualNum.psEps H = psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 2)) *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - (X : R⟦X⟧) ^ (m + 1))) 1 := by
    rw [show H = 1 + psSum fun m ↦ qPochhammer t qL (m + 1) * fH (m + 1) from
        hsplit_t fH (by simp [fH, invOfUnit_one_eq_one]) hordH,
      DualNum.psEps_add, DualNum.psEps_one, zero_add, DualNum.psEps_psSum]
    refine psSum_congr fun m ↦ ?_
    have hcc : (qPochhammer qL qL (m + 1) * qPochhammer (-t * qL) qL (m + 1) * qPochhammer (t * qL) qL (m + 1)).constantCoeff = 1 := by
      rw [map_mul, map_mul, constantCoeff_qPochhammer_eq_one hqL, constantCoeff_qPochhammer_eq_one hntq0,
        constantCoeff_qPochhammer_eq_one htq0, mul_one, mul_one]
    dsimp only [fH]
    rw [Nat.add_sub_cancel, DualNum.qPochhammer_one_sub_eps (X : R⟦X⟧) m, mul_assoc, DualNum.psEps_C_epsGen_mul]
    simp only [map_mul, map_pow, map_neg, DualNum.psRe_psLift, hreqL, DualNum.psRe_invOfUnit hcc,
      DualNum.psRe_qPochhammer, htre, one_mul, neg_one_mul]
    have hrel := qPoch_cube_inv hX m
    rw [← pow_succ'] at hrel
    rw [show (-X : R⟦X⟧) * X = (-1 : R⟦X⟧) * X ^ 2 by ring, mul_pow, ← pow_mul,
      show (m + 1) * (m + 2) = 2 * (m + 1) + (m + 1) * m by ring, pow_add, ← hrel]; ring
  have h2 : DualNum.psEps G = lambertDivisorSum (X : R⟦X⟧) + DualNum.psEps H := by
    have he := congrArg DualNum.psEps (jackson_transform t hntq0 hqL hqL)
    have hJeq : DualNum.psEps (qPochhammerInf qL qL * G) = DualNum.psEps (qPochhammerInf (t * qL) qL * H) := by
      simpa [G, H, fG, fH, mul_assoc] using he
    rw [DualNum.psEps_mul, DualNum.psEps_mul, hreP, hepsP, zero_mul, add_zero, hre_tq, heps_tq, hreH, mul_one,
      ← mul_add, add_comm (DualNum.psEps H)] at hJeq
    exact (isUnit_qPochhammerInf hX).mul_left_cancel hJeq
  have h1 := congrArg DualNum.psEps hDJ
  rw [DualNum.psEps_mul, DualNum.psEps_mul, DualNum.psEps_mul, map_mul,
    hre_ntq, hreP, hreG, heps_ntq, hepsP, hre_tq, heps_tq, hreF, hepsF, h2, hepsH] at h1
  exact (isUnit_qPochhammerInf hX).mul_left_cancel (by linear_combination h1)

/-- Catalog ID: LN_p014_qs_02
Book p. 14, second equality of Ramanujan's `S = (-q; q)_∞` Uchimura chain:
`∑_{n ≥ 0} q^{n(n+1)/2} / (-q; q)_n =
  S + 2 ∑_{n ≥ 0} (S - (-q; q)_n) - 2 S ∑_{n ≥ 1} q^n/(1 - q^n)`, `S = (-q; q)_∞`. -/
theorem uchimura_p014_qs_02 (R : Type*) [CommRing R] :
    uchimuraLHS R =
      qPochhammerInf (-X : R⟦X⟧) X +
        (2 : R⟦X⟧) * psSum (fun n ↦ qPochhammerInf (-X : R⟦X⟧) X - qPochhammer (-X : R⟦X⟧) X n) -
        (2 : R⟦X⟧) * qPochhammerInf (-X : R⟦X⟧) X * lambertDivisorSum (X : R⟦X⟧) := by
  set S : R⟦X⟧ := qPochhammerInf (-X : R⟦X⟧) X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hpow2 : ∀ k, ((X : R⟦X⟧) ^ (k + 1)) ^ 2 = ((X : R⟦X⟧) ^ 2) ^ (k + 1) := fun k ↦ by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hdiff_lam : (psSum fun k ↦ (X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1) -
      lambertDivisorSum (X : R⟦X⟧) = -(2 : R⟦X⟧) * lambertDivisorSum ((X : R⟦X⟧) ^ 2) := by
    unfold lambertDivisorSum
    rw [← psSum_sub, ← psSum_mul_left (-(2 : R⟦X⟧)) (fun _ _ hd ↦ by rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt hX2 (by omega))]
    refine psSum_congr fun k ↦ ?_
    have hP := inv_mul_one_sub_sq (c := 1) (u := (X : R⟦X⟧) ^ (k + 1)) (map_one _) (by simp)
    have hM := inv_mul_one_add_sq (c := 1) (u := (X : R⟦X⟧) ^ (k + 1)) (map_one _) (by simp)
    simp only [one_mul, hpow2] at hP hM
    rw [← hP, ← hM, ← hpow2 k]; ring
  have hcomb : (-(2 : R⟦X⟧) * lambertDivisorSum ((X : R⟦X⟧) ^ 2)) -
      (psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - (X : R⟦X⟧) ^ (m + 1))) 1) =
      psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) 1 := by
    rw [uchimura_divisor_identity hX2, ← psSum_mul_left (-(2 : R⟦X⟧)) (fun m d hd ↦ by
      have ht := tri_le_self (m + 1); rw [show m + 1 + 1 = m + 2 by omega] at ht
      rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hX2 (by omega)), ← psSum_sub]
    refine psSum_congr fun m ↦ ?_
    have hccQ := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 (m + 1)
    have hP := inv_mul_one_sub_sq hccQ (by simp : ((X : R⟦X⟧) ^ (m + 1)).constantCoeff = 0)
    have hM := inv_mul_one_add_sq hccQ (by simp : ((X : R⟦X⟧) ^ (m + 1)).constantCoeff = 0)
    rw [hpow2] at hP hM
    rw [← pow_mul (X : R⟦X⟧) 2 ((m + 1) * (m + 2) / 2),
      show 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) from two_mul_tri (m + 1),
      ← hP, ← hM, pow_succ (-1 : R⟦X⟧) m]; ring
  have hdual := uchimura_p014_qs_02_dual_rel R
  rw [uchimuraLHS_eq_S_mul_series R]
  linear_combination -(2 : R⟦X⟧) * hdual - (2 : R⟦X⟧) * S * hdiff_lam - (2 : R⟦X⟧) * S * hcomb

end UchimuraBook14

end LostNotebook.Wave3.UchimuraLambert
