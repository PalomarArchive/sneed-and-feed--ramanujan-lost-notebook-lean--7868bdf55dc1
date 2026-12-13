/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
import LostNotebook.MockTheta.FifthOrderConjectures

/-!
# Ramanujan's Ten Mock Theta Conjectures — Verified Solution

Complete machine-checked proofs of all ten fifth-order Mock Theta Conjectures from
Srinivasa Ramanujan's *Lost Notebook* (Narosa Publishing House, 1988, pp. 19–20), matching the
self-contained `Palomar.MockThetaConjectures.Challenge` specification verbatim and discharging
every target theorem via `LostNotebook.MockTheta.FifthOrderConjectures` (Hickerson 1988 formal
Appell–Lerch `g(x, q)` calculus and Andrews–Garvan 1989 equivalence reductions).
-/

@[expose] public section

namespace Palomar.MockThetaConjectures

open PowerSeries
open scoped Classical

universe u

/-- Triangular number `n(n + 1) / 2`. -/
def triNat (n : ℕ) : ℕ :=
  n * (n + 1) / 2

/-- Finite `q`-Pochhammer symbol `(a; q)_n = ∏_{k=0}^{n-1} (1 - a q^k)`. -/
def qPochhammer {R : Type u} [CommRing R] (a q : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, (1 - a * q ^ k)

/-- Formal infinite `q`-Pochhammer symbol `(a; q)_∞` defined coefficientwise via stabilization. -/
noncomputable def qPochhammerInf {R : Type u} [CommRing R] (a q : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (qPochhammer a q (n + 1)).coeff n

/-- Formal infinite sum `∑_{n ≥ 0} f n` in `R⟦X⟧`, evaluated coefficientwise by finite truncation. -/
noncomputable def psSum {R : Type u} [CommRing R] (f : ℕ → R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ (∑ n ∈ Finset.range (d + 1), f n).coeff d

/-- Alternating sign substitution `q ↦ -q` on `R⟦X⟧`. -/
noncomputable def negSubst (R : Type u) [CommRing R] (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (-1 : R) ^ n * f.coeff n

/-- Ramanujan's classical theta function `φ(q) = 1 + 2 ∑_{k ≥ 1} q^{k²}`. -/
noncomputable def ramanujanPhi (R : Type u) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else if IsSquare n then 2 else 0

/-- Ramanujan's classical theta function `ψ(q) = ∑_{k ≥ 0} q^{k(k+1)/2}`. -/
noncomputable def ramanujanPsi (R : Type u) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if ∃ k : ℕ, triNat k = n then 1 else 0

/-- Ramanujan's general two-variable theta function `f(a, b) = (-a; ab)_∞ (-b; ab)_∞ (ab; ab)_∞`. -/
noncomputable def fTheta {R : Type u} [CommRing R] (a b : R⟦X⟧) : R⟦X⟧ :=
  qPochhammerInf (-a) (a * b) * qPochhammerInf (-b) (a * b) * qPochhammerInf (a * b) (a * b)

/-- Denominator `(q; q⁵)_∞ (q⁴; q⁵)_∞` of the first Rogers–Ramanujan function `G(q)`. -/
noncomputable def rogersGDenom (R : Type u) [CommRing R] : R⟦X⟧ :=
  qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5)

/-- Denominator `(q²; q⁵)_∞ (q³; q⁵)_∞` of the second Rogers–Ramanujan function `H(q)`. -/
noncomputable def rogersHDenom (R : Type u) [CommRing R] : R⟦X⟧ :=
  qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5)

/-- First Rogers–Ramanujan function `G(q) = 1 / ((q; q⁵)_∞ (q⁴; q⁵)_∞)`. -/
noncomputable def rogersG (R : Type u) [CommRing R] : R⟦X⟧ :=
  PowerSeries.invOfUnit (rogersGDenom R) 1

/-- Second Rogers–Ramanujan function `H(q) = 1 / ((q²; q⁵)_∞ (q³; q⁵)_∞)`. -/
noncomputable def rogersH (R : Type u) [CommRing R] : R⟦X⟧ :=
  PowerSeries.invOfUnit (rogersHDenom R) 1

/-- Fifth-order mock theta function `f₀(q) = ∑_{n ≥ 0} q^{n²} / (-q; q)_n`. -/
noncomputable def f0_5 (R : Type u) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1

/-- Fifth-order mock theta function `φ₀(q) = ∑_{n ≥ 0} q^{n²} (-q; q²)_n`. -/
noncomputable def phi0_5 (R : Type u) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * n) * qPochhammer (-X : R⟦X⟧) (X ^ 2) n

/-- Fifth-order mock theta function `ψ₀(q) = ∑_{n ≥ 0} q^{(n+1)(n+2)/2} (-q; q)_n`. -/
noncomputable def psi0_5 (R : Type u) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ triNat (n + 1) * qPochhammer (-X : R⟦X⟧) X n

/-- Fifth-order mock theta function `F₀(q) = ∑_{n ≥ 0} q^{2n²} / (q; q²)_n`. -/
noncomputable def F0_5 (R : Type u) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (2 * n * n) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1

/-- Fifth-order mock theta function `χ₀(q) = ∑_{n ≥ 0} q^n / (q^{n+1}; q)_n`. -/
noncomputable def chi0_5 (R : Type u) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ n *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n) 1

/-- Fifth-order mock theta function `f₁(q) = ∑_{n ≥ 0} q^{n(n+1)} / (-q; q)_n`. -/
noncomputable def f1_5 (R : Type u) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * (n + 1)) *
    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1

/-- Fifth-order mock theta function `φ₁(q) = ∑_{n ≥ 0} q^{(n+1)²} (-q; q²)_n`. -/
noncomputable def phi1_5 (R : Type u) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) * qPochhammer (-X : R⟦X⟧) (X ^ 2) n

/-- Fifth-order mock theta function `ψ₁(q) = ∑_{n ≥ 0} q^{n(n+1)/2} (-q; q)_n`. -/
noncomputable def psi1_5 (R : Type u) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ triNat n * qPochhammer (-X : R⟦X⟧) X n

/-- Fifth-order mock theta function `F₁(q) = ∑_{n ≥ 0} q^{2n(n+1)} / (q; q²)_{n+1}`. -/
noncomputable def F1_5 (R : Type u) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

/-- Fifth-order mock theta function `χ₁(q) = ∑_{n ≥ 0} q^n / (q^{n+1}; q)_{n+1}`. -/
noncomputable def chi1_5 (R : Type u) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ n *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1)) 1

/-- Ramanujan's Group-0 generating series `Φ₅(q) = -1 + ∑_{n ≥ 0} q^{5n²} / ((q; q⁵)_{n+1} (q⁴; q⁵)_n)`. -/
noncomputable def Phi5 (R : Type u) [CommRing R] : R⟦X⟧ :=
  -1 + psSum fun n ↦ (X : R⟦X⟧) ^ (5 * n * n) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 5) (n + 1) *
      qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 5) n) 1

/-- Ramanujan's Group-1 generating series `Ψ₅(q) = -1 + ∑_{n ≥ 0} q^{5n²} / ((q²; q⁵)_{n+1} (q³; q⁵)_n)`. -/
noncomputable def Psi5 (R : Type u) [CommRing R] : R⟦X⟧ :=
  -1 + psSum fun n ↦ (X : R⟦X⟧) ^ (5 * n * n) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 5) (n + 1) *
      qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 5) n) 1

/-- Mock Theta Conjecture #1 (Lost Notebook p. 19, Group 0):
`φ₀(-q) = f(q², q³) G(q²) - Φ₅(q)`. -/
theorem mock_theta_conjecture_01 (R : Type u) [CommRing R] :
    negSubst R (phi0_5 R) =
      fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * (rogersG R).expand 2 (Nat.succ_ne_zero 1) -
        Phi5 R :=
  LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof.LN_p019_mtc_01 R

/-- Mock Theta Conjecture #2 (Lost Notebook p. 19, Group 1):
`-φ₁(-q) = q f(q, q⁴) H(q²) - Ψ₅(q)`. -/
theorem mock_theta_conjecture_02 (R : Type u) [CommRing R] :
    -negSubst R (phi1_5 R) =
      X * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) * (rogersH R).expand 2 (Nat.succ_ne_zero 1) -
        Psi5 R :=
  LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof.LN_p019_mtc_02 R

/-- Mock Theta Conjecture #3 (Lost Notebook p. 19, Group 0):
`ψ₀(q) = Φ₅(q²) + q f(-q, -q⁹) H(q)`. -/
theorem mock_theta_conjecture_03 (R : Type u) [CommRing R] :
    psi0_5 R =
      (Phi5 R).expand 2 (Nat.succ_ne_zero 1) +
        X * fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) * rogersH R :=
  LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof.LN_p019_mtc_03 R

/-- Mock Theta Conjecture #4 (Lost Notebook p. 19, Group 1, division-free):
`q ψ₁(q) = Ψ₅(q²) + q f(-q³, -q⁷) G(q)`. -/
theorem mock_theta_conjecture_04 (R : Type u) [CommRing R] :
    X * psi1_5 R =
      (Psi5 R).expand 2 (Nat.succ_ne_zero 1) +
        X * fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) * rogersG R :=
  LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof.LN_p019_mtc_04 R

/-- Mock Theta Conjecture #5 (Lost Notebook p. 19, Group 0):
`f₀(q) = φ(-q⁵) G(q) - 2 Φ₅(q²)`. -/
theorem mock_theta_conjecture_05 (R : Type u) [CommRing R] :
    f0_5 R =
      (negSubst R (ramanujanPhi R)).expand 5 (Nat.succ_ne_zero 4) * rogersG R -
        2 * (Phi5 R).expand 2 (Nat.succ_ne_zero 1) :=
  LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof.LN_p019_mtc_05 R

/-- Mock Theta Conjecture #6 (Lost Notebook p. 19, Group 1, division-free):
`q f₁(q) = q φ(-q⁵) H(q) - 2 Ψ₅(q²)`. -/
theorem mock_theta_conjecture_06 (R : Type u) [CommRing R] :
    X * f1_5 R =
      X * ((negSubst R (ramanujanPhi R)).expand 5 (Nat.succ_ne_zero 4) * rogersH R) -
        2 * (Psi5 R).expand 2 (Nat.succ_ne_zero 1) :=
  LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof.LN_p019_mtc_06 R

/-- Mock Theta Conjecture #7 (Lost Notebook p. 20, Group 0):
`χ₀(q) - 1 = 3 Φ₅(q) + 1 - f(-q², -q³) G(q)²`. -/
theorem mock_theta_conjecture_07 (R : Type u) [CommRing R] :
    chi0_5 R - 1 =
      3 * Phi5 R + 1 - fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * rogersG R ^ 2 :=
  LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof.LN_p020_mtc_07 R

/-- Mock Theta Conjecture #8 (Lost Notebook p. 20, Group 1):
`q χ₁(q) = 3 Ψ₅(q) + q f(-q, -q⁴) H(q)²`. -/
theorem mock_theta_conjecture_08 (R : Type u) [CommRing R] :
    X * chi1_5 R =
      3 * Psi5 R + X * fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * rogersH R ^ 2 :=
  LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof.LN_p020_mtc_08 R

/-- Mock Theta Conjecture #9 (Lost Notebook p. 20, Group 0):
`F₀(q) - 1 = Φ₅(q) - q ψ(q⁵) H(q²)`. -/
theorem mock_theta_conjecture_09 (R : Type u) [CommRing R] :
    F0_5 R - 1 =
      Phi5 R - X * (ramanujanPsi R).expand 5 (Nat.succ_ne_zero 4) *
        (rogersH R).expand 2 (Nat.succ_ne_zero 1) :=
  LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof.LN_p020_mtc_09 R

/-- Mock Theta Conjecture #10 (Lost Notebook p. 20, Group 1):
`q F₁(q) = Ψ₅(q) + q ψ(q⁵) G(q²)`. -/
theorem mock_theta_conjecture_10 (R : Type u) [CommRing R] :
    X * F1_5 R =
      Psi5 R + X * (ramanujanPsi R).expand 5 (Nat.succ_ne_zero 4) *
        (rogersG R).expand 2 (Nat.succ_ne_zero 1) :=
  LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof.LN_p020_mtc_10 R

end Palomar.MockThetaConjectures
