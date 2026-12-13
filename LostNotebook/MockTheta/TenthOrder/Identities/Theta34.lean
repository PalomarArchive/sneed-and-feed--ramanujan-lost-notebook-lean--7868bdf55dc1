/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Theta34Bridge

/-!
# Proof of 10th-Order Mock Theta Identities `LN_p009_mt10_04` and `LN_p009_mt10_03_corrected`

Completes Step 6 (`FA_X` and `FA_chi` via the `G4` homomorphism), connects the 3-dissections of
`A_X, A_chi, G_X, G_chi` (`Dissect3M`, `Theta34Core`, `Theta34Norms`) to `FA + FE = E₄`, and proves:
- `LN_p009_mt10_04` (Ramanujan's Lost Notebook p. 9, id (4)) over any commutative ring `R`.
- `LN_p009_mt10_03_corrected` (corrected form of p. 9, id (3)) over any commutative ring `R`.
-/

@[expose] public section

open PowerSeries
open LostNotebook LostNotebook.Core.BilateralTheta LostNotebook.Core.HickersonG
open LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular
open LostNotebook.Wave3.Level5Dissections
open LostNotebook.MockTheta.SixthOrder (lsExpand lsExpand_toLSQ lsExpand_qPow)

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 4: Step 6 (`FA_X` & `FA_chi`) via `G4` Homomorphism -/

private noncomputable def evalG4 (g : G4) (s : LSQ) : LSQ :=
  (toLSQ g.a0.eval + s * toLSQ g.a1.eval) + (toLSQ g.b0.eval + s * toLSQ g.b1.eval) * (s * lxi2)

private lemma evalG4_add (x y : G4) (s : LSQ) : evalG4 (G4.add x y) s = evalG4 x s + evalG4 y s := by
  simp only [evalG4, G4.add, P8Expr.eval, map_add]; ring

private lemma evalG4_sub (x y : G4) (s : LSQ) : evalG4 (G4.sub x y) s = evalG4 x s - evalG4 y s := by
  simp only [evalG4, G4.sub, P8Expr.sub, P8Expr.eval, map_add, map_mul, toLSQ_of_intCast]
  push_cast; ring

private lemma lsDissect3_expand3_zero (g : LSQ) : lsDissect3 0 (lsExpand 3 (by decide) g) = g := by
  have h := lsDissect3_expand3_mul 0 g 1
  have h1 : lsDissect3 0 (1 : LSQ) = 1 := by
    have h0 := lsDissect3_toLSQ_lt 0 (by omega) (1 : ℤ⟦X⟧)
    simp only [Nat.cast_zero, map_one] at h0
    rw [h0]
    have hex : dissect 3 0 (1 : ℤ⟦X⟧) = 1 := by
      ext n; rw [coeff_dissect]; cases n <;> simp
    rw [hex, map_one]
  simpa only [mul_one, h1] using h

private lemma evalG4_scale (c : ℤ) (x : G4) (s : LSQ) : evalG4 (G4.scale c x) s = (c : LSQ) * evalG4 x s := by
  simp only [evalG4, G4.scale, P8Expr.eval, map_mul, toLSQ_of_intCast]; ring

private lemma evalG4_mul (x y : G4) (s : LSQ) (hs : s ^ 2 = 1) :
    evalG4 (G4.mul x y) s = evalG4 x s * evalG4 y s := by
  simp only [evalG4, G4.mul, P8Expr.eval, lf_xi2_sq, map_add, map_mul, ← lxi2_sq_eq]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

private noncomputable def lctVal (x y : LSQ) : LSQ :=
  -((qPow 1 * lP p8_m0J - qPow 1 * lP p8_m1J * y) * (2 * x ^ 3 + qPow 4) +
    (qPow 1 * lP p8_m1J - lP p8_m2J * y) * (x ^ 4 + 2 * qPow 4 * x) +
    (qPow 3 * lP p8_m2J - lP p8_m0J * y) * (3 * qPow 1 * x ^ 2))

private lemma evalG4_g4ct_eq (s x y : LSQ) (hs : s ^ 2 = 1)
    (h2x : 2 * (s * lxi2) * x = (s * lP p8_Pb0) * (lP p8_Qs2 + s * lxi2))
    (hxy_sub : x - y = s * lP p8_Pb0)
    (hxy_mul : x * y = (s * lP p8_Qb2) * (s * lxi2)) :
    evalG4 g_4ct s = 4 * lxi2 ^ 2 * lctVal x y := by
  set ξ := s * lxi2
  set Pb := s * lP p8_Pb0
  set Qb := s * lP p8_Qb2
  have hξ2 : ξ ^ 2 = lxi2 ^ 2 := by
    dsimp only [ξ]; rw [mul_pow, hs, one_mul]
  have hPb : evalG4 g_Pb s = Pb := by
    simp [evalG4, g_Pb, P8Expr.eval, lf_Pb0, lP, Pb]
  have hQb : evalG4 g_Qb s = Qb := by
    simp [evalG4, g_Qb, P8Expr.eval, lf_Qb2, lP, Qb]
  have hxi2sq : evalG4 g_xi2_sq s = lxi2 ^ 2 := by
    simp [evalG4, g_xi2_sq, P8Expr.eval, lf_xi2_sq, ← lxi2_sq_eq]
  have h2x' : 2 * ξ * x = Pb * (lP p8_Qs2 + ξ) := h2x
  have hsub' : x - y = Pb := hxy_sub
  have hmul' : x * y = Qb * ξ := hxy_mul
  have h2qb : evalG4 g_2qb s = 2 * ξ * x := by
    simp only [evalG4, g_2qb, P8Expr.eval, lf_Pb0, lf_Qs2, map_zero, map_mul, zero_add]
    rw [h2x']; dsimp only [Pb, ξ, lP]; ring
  have hsq : Pb * x + Qb * ξ = x ^ 2 := by
    have : x * (x - y) + x * y = x ^ 2 := by ring
    rw [hsub', hmul'] at this; linear_combination this
  have h2al : evalG4 g_2al s = 2 * ξ * y := by
    rw [g_2al, evalG4_sub, h2qb]
    simp only [evalG4, P8Expr.eval, lf_Pb0, map_zero, map_mul, toLSQ_of_intCast, zero_add, mul_zero]
    push_cast
    have hP : s * (2 * toLSQ (evalPoly8 p8_Pb0)) * (s * lxi2) = 2 * ξ * Pb := by
      dsimp only [Pb, ξ, lP]; ring
    rw [hP]; linear_combination 2 * ξ * hsub'
  have h2qb2 : evalG4 g_2qb2 s = 2 * ξ * x ^ 2 := by
    rw [g_2qb2, evalG4_add, evalG4_mul _ _ _ hs, evalG4_scale, evalG4_mul _ _ _ hs,
      hPb, hQb, hxi2sq, h2qb]
    push_cast
    linear_combination 2 * ξ * hsq - 2 * Qb * hξ2
  have h2qb3 : evalG4 g_2qb3 s = 2 * ξ * x ^ 3 := by
    rw [g_2qb3, evalG4_add, evalG4_mul _ _ _ hs, evalG4_scale, h2qb]
    have hL : evalG4 ⟨.mul (.leaf lf_Pb0) (.leaf lf_Pb0), .zero, .zero, .leaf lf_Qb2⟩ s =
        Pb ^ 2 + Qb * ξ := by
      simp only [evalG4, P8Expr.eval, lf_Pb0, lf_Qb2, map_zero, map_mul, zero_add, lP, Pb, Qb, ξ]
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
    have hR : evalG4 ⟨.mul (.mul (.leaf lf_Pb0) (.leaf lf_Qb2)) (.leaf lf_xi2_sq), .zero, .zero, .zero⟩ s =
        Pb * Qb * ξ ^ 2 := by
      simp only [evalG4, P8Expr.eval, lf_Pb0, lf_Qb2, lf_xi2_sq, map_zero, map_mul, zero_add,
        ← lxi2_sq_eq, lP, Pb, Qb, ξ]
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
    rw [hL, hR]
    have h3 : (Pb ^ 2 + Qb * ξ) * x + Pb * Qb * ξ = x ^ 3 := by linear_combination (Pb + x) * hsq
    push_cast; linear_combination 2 * ξ * h3
  have h2qb4 : evalG4 g_2qb4 s = 2 * ξ * x ^ 4 := by
    rw [g_2qb4, evalG4_add, evalG4_mul _ _ _ hs, evalG4_scale, h2qb]
    have hL : evalG4 ⟨.zero, .mul (.leaf lf_Pb0) (.mul (.leaf lf_Pb0) (.leaf lf_Pb0)),
        .scale 2 (.mul (.leaf lf_Pb0) (.leaf lf_Qb2)), .zero⟩ s =
        Pb ^ 3 + 2 * Pb * Qb * ξ := by
      simp only [evalG4, P8Expr.eval, lf_Pb0, lf_Qb2, map_zero, map_mul, toLSQ_of_intCast,
        zero_add, lP, Pb, Qb, ξ]
      push_cast; rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
    have hR : evalG4 ⟨.zero,
        .mul (.mul (.leaf lf_Pb0) (.mul (.leaf lf_Pb0) (.leaf lf_Qb2))) (.leaf lf_xi2_sq),
        .mul (.mul (.leaf lf_Qb2) (.leaf lf_Qb2)) (.leaf lf_xi2_sq), .zero⟩ s =
        (Pb ^ 2 * Qb + Qb ^ 2 * ξ) * ξ ^ 2 := by
      simp only [evalG4, P8Expr.eval, lf_Pb0, lf_Qb2, lf_xi2_sq, map_zero, map_mul, zero_add,
        ← lxi2_sq_eq, lP, Pb, Qb, ξ]
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
    rw [hL, hR]
    have h4 : (Pb ^ 3 + 2 * Pb * Qb * ξ) * x + (Pb ^ 2 * Qb + Qb ^ 2 * ξ) * ξ = x ^ 4 := by
      linear_combination (Pb ^ 2 + Pb * x + x ^ 2 + Qb * ξ) * hsq
    push_cast; linear_combination 2 * ξ * h4
  have hX1 : toLSQ (evalPoly8 p8_X) = qPow 1 := by
    simp [p8_X, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, toLSQ_E30_eq]
  have hX3 : toLSQ (evalPoly8 p8_X3) = qPow 3 := by
    simp [p8_X3, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, toLSQ_E30_eq]
  have hX4 : toLSQ (evalPoly8 p8_X4) = qPow 4 := by
    simp [p8_X4, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, toLSQ_E30_eq]
  have ht1a : evalG4 g_t1a s = 2 * ξ * (qPow 1 * lP p8_m0J - qPow 1 * lP p8_m1J * y) := by
    rw [g_t1a, evalG4_sub, evalG4_mul _ _ _ hs, h2al]
    simp only [evalG4, P8Expr.eval, lf_X, lf_m0J, lf_m1J, map_zero, map_mul, toLSQ_of_intCast,
      hX1, lP, ξ]; push_cast; ring
  have ht1b : evalG4 g_t1b s = 2 * ξ * (2 * x ^ 3 + qPow 4) := by
    rw [g_t1b, evalG4_add, evalG4_scale, h2qb3]
    simp only [evalG4, P8Expr.eval, lf_X4, map_zero, map_mul, toLSQ_of_intCast,
      hX4, ξ]; push_cast; ring
  have ht2a : evalG4 g_t2a s = 2 * ξ * (qPow 1 * lP p8_m1J - lP p8_m2J * y) := by
    rw [g_t2a, evalG4_sub, evalG4_mul _ _ _ hs, h2al]
    simp only [evalG4, P8Expr.eval, lf_X, lf_m1J, lf_m2J, map_zero, map_mul, toLSQ_of_intCast,
      hX1, lP, ξ]; push_cast; ring
  have ht2b : evalG4 g_t2b s = 2 * ξ * (x ^ 4 + 2 * qPow 4 * x) := by
    rw [g_t2b, evalG4_add, evalG4_scale, evalG4_mul _ _ _ hs, h2qb4, h2qb]
    simp only [evalG4, P8Expr.eval, lf_X4, map_zero, hX4, ξ]; push_cast; ring
  have ht3a : evalG4 g_t3a s = 2 * ξ * (qPow 3 * lP p8_m2J - lP p8_m0J * y) := by
    rw [g_t3a, evalG4_sub, evalG4_mul _ _ _ hs, h2al]
    simp only [evalG4, P8Expr.eval, lf_X3, lf_m2J, lf_m0J, map_zero, map_mul, toLSQ_of_intCast,
      hX3, lP, ξ]; push_cast; ring
  have ht3b : evalG4 g_t3b s = 2 * ξ * (3 * qPow 1 * x ^ 2) := by
    rw [g_t3b, evalG4_scale, evalG4_mul _ _ _ hs, h2qb2]
    simp only [evalG4, P8Expr.eval, lf_X, map_zero, hX1, ξ]; push_cast; ring
  rw [g_4ct, evalG4_scale, evalG4_add, evalG4_add, evalG4_mul _ _ _ hs, evalG4_mul _ _ _ hs,
    evalG4_mul _ _ _ hs, ht1a, ht1b, ht2a, ht2b, ht3a, ht3b]
  push_cast
  have hfact : (-1 : LSQ) * (2 * ξ * (qPow 1 * lP p8_m0J - qPow 1 * lP p8_m1J * y) *
        (2 * ξ * (2 * x ^ 3 + qPow 4)) +
      2 * ξ * (qPow 1 * lP p8_m1J - lP p8_m2J * y) * (2 * ξ * (x ^ 4 + 2 * qPow 4 * x)) +
      2 * ξ * (qPow 3 * lP p8_m2J - lP p8_m0J * y) * (2 * ξ * (3 * qPow 1 * x ^ 2))) =
      4 * ξ ^ 2 * lctVal x y := by rw [lctVal]; ring
  rw [hfact, hξ2]

private noncomputable def lpreA_0 : LSQ := toLSQ (E30 0 (-4) 0 0 3 (-7) 0 6)

/-- Step 6: `450 * M4 * ξ₂ * (preA_0 * t₂ (1+v₂) * ct(qb, q² al)) = 3 NPA ξ₂ + NQA`, and
`450 * M4 * ξ₂ * (-preA_0 * (1+v₂)/(v₂ t₂) * ct(q² al, qb)) = 3 NPA ξ₂ - NQA`! -/
private lemma step6_FA :
    450 * lP p8_M4 * lxi2 * (lpreA_0 * lt2 * (1 + lv2) * lctVal lqb (qPow 2 * lal)) =
      3 * lP p8_NPA * lxi2 + lP p8_NQA ∧
    450 * lP p8_M4 * lxi2 * (-(lpreA_0 * ((1 + lv2) / (lv2 * lt2)) * lctVal (qPow 2 * lal) lqb)) =
      3 * lP p8_NPA * lxi2 - lP p8_NQA := by
  have hPb_eq : lP p8_Pb0 = lJ 2 ^ 2 / (lJ 6 * lJ 30) := by
    simp only [lP, p8_Pb0, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      qPow_nat0, Int.cast_one, one_mul, zpow_neg, zpow_ofNat, lJ]
    have h6 := lJ_ne 6 (by decide); have h30 := lJ_ne 30 (by decide); dsimp only [lJ] at h6 h30
    field_simp
  have hQb_eq : lP p8_Qb2 = qPow 2 * lJ 10 ^ 2 / (lJ 6 * lJ 30) := by
    simp only [lP, p8_Qb2, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      Int.cast_one, Nat.cast_ofNat, one_mul, zpow_neg, zpow_ofNat, lJ]
    have h6 := lJ_ne 6 (by decide); have h30 := lJ_ne 30 (by decide); dsimp only [lJ] at h6 h30
    field_simp
  have hpair : ∀ {q x u v0 u1 v2 J2 J630 Q : LSQ},
      u ≠ 0 → v2 ≠ 0 → J630 ≠ 0 → u * v0 - q * u1 * v2 = J2 →
      (u * v0 + q * u1 * v2) * x = J2 * Q → u * v2 = J630 →
      2 * x * (v0 / v2) = J2 / J630 * (Q + x) ∧
      2 * x * (q * (u1 / u)) = J2 / J630 * (Q - x) := by
    intro q x u v0 u1 v2 J2 J630 Q hu hv2 hJ h1 h2 h3
    constructor
    · field_simp
      calc 2 * x * v0 * J630 = 2 * x * v0 * (u * v2) := by rw [← h3]
        _ = v2 * ((u * v0 + q * u1 * v2) * x + (u * v0 - q * u1 * v2) * x) := by ring
        _ = v2 * (J2 * Q + J2 * x) := by rw [h2, h1]
        _ = _ := by ring
    · field_simp
      calc 2 * x * q * u1 * J630 = 2 * x * q * u1 * (u * v2) := by rw [← h3]
        _ = u * ((u * v0 + q * u1 * v2) * x - (u * v0 - q * u1 * v2) * x) := by ring
        _ = u * (J2 * Q - J2 * x) := by rw [h2, h1]
        _ = _ := by ring
  have h2pair := hpair lu0_2_ne lv2t_2_ne
    (mul_ne_zero (lJ_ne 6 (by decide)) (lJ_ne 30 (by decide)))
    lu0_2_lv0_2_sub_q2_lu1_2_lv2t_2 lR0_2_mul_lxi2 lu0_2_mul_lv2t_2
  have h2qb : 2 * lxi2 * lqb = lP p8_Pb0 * (lP p8_Qs2 + lxi2) := by
    rw [hPb_eq]; exact h2pair.1
  have h2al : 2 * lxi2 * (qPow 2 * lal) = lP p8_Pb0 * (lP p8_Qs2 - lxi2) := by
    rw [hPb_eq]; exact h2pair.2
  have hsub : lqb - qPow 2 * lal = lP p8_Pb0 := by
    rw [hPb_eq, lqb, lal]
    have hu := lu0_2_ne; have hv := lv2t_2_ne
    have h6 := lJ_ne 6 (by decide); have h30 := lJ_ne 30 (by decide)
    field_simp
    linear_combination (lv0_2 * lu0_2 - lv2t_2 * qPow 2 * lu1_2) * lu0_2_mul_lv2t_2.symm +
      lv2t_2 * lu0_2 * lu0_2_lv0_2_sub_q2_lu1_2_lv2t_2
  have hmul : lqb * (qPow 2 * lal) = lP p8_Qb2 * lxi2 := by
    rw [hQb_eq, lqb, lal]
    have hu := lu0_2_ne; have hv := lv2t_2_ne
    have h6 := lJ_ne 6 (by decide); have h30 := lJ_ne 30 (by decide)
    field_simp
    linear_combination (lv0_2 * qPow 2 * lu1_2) * lu0_2_mul_lv2t_2.symm +
      lv2t_2 * qPow 2 * lu0_2 * lu1_2_mul_lv0_2
  -- Evaluate `g_4ct` at `s = 1` and `s = -1`:
  have hg_pos : evalG4 g_4ct 1 = 4 * lxi2 ^ 2 * lctVal lqb (qPow 2 * lal) :=
    evalG4_g4ct_eq 1 lqb (qPow 2 * lal) (by ring)
      (by simpa using h2qb) (by simpa using hsub) (by simpa using hmul)
  have hg_neg : evalG4 g_4ct (-1) = 4 * lxi2 ^ 2 * lctVal (qPow 2 * lal) lqb :=
    evalG4_g4ct_eq (-1) (qPow 2 * lal) lqb (by ring)
      (by linear_combination -h2al) (by linear_combination -hsub) (by linear_combination hmul)
  -- Express `evalG4 g_4ct s * preAM4_0 * (2tv2B + 2tv2A * (s * lxi2))` in terms of `e_L0_ev..e_L1_ev`!
  have hg0 : toLSQ g_4ct.a0.eval = qPow 2 * lP p8_g0d := by
    have := congrArg toLSQ X_sq_mul_g0d
    simpa only [map_mul, toLSQ_X_pow, Nat.cast_ofNat, lP] using this.symm
  have hg1 : toLSQ g_4ct.a1.eval = lP p8_g1c := (congrArg toLSQ g1c_eq).symm
  have hg2 : toLSQ g_4ct.b0.eval = qPow 2 * lP p8_g2d := by
    have := congrArg toLSQ X_sq_mul_g2d
    simpa only [map_mul, toLSQ_X_pow, Nat.cast_ofNat, lP] using this.symm
  have hg3 : toLSQ g_4ct.b1.eval = lP p8_g3c := (congrArg toLSQ g3c_eq).symm
  have hL_split : ∀ (s : LSQ), s ^ 2 = 1 →
      evalG4 g_4ct s * lP p8_preAM4_0 * (toLSQ e_2tv2B_s.eval + toLSQ e_2tv2A_s.eval * (s * lxi2)) =
        s * (toLSQ e_L0_ev.eval + qPow 2 * toLSQ e_L1_od.eval * lxi2) +
        (qPow 2 * toLSQ e_L0_od.eval + toLSQ e_L1_ev.eval * lxi2) := by
    intro s hs
    simp only [evalG4, hg0, hg1, hg2, hg3, e_L0_ev, e_L1_od, e_L0_od, e_L1_ev, P8Expr.eval,
      lf_preAM4_0, lf_g0d, lf_g1c, lf_g2d, lf_g3c, lf_xi2_sq, map_add, map_mul, ← lxi2_sq_eq, lP]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
  -- Lift `sturm_FA_QA` and `sturm_FA_PA`:
  have hQA : 225 * (toLSQ e_L0_ev.eval + qPow 2 * toLSQ e_L1_od.eval * lxi2) =
      4 * qPow 1 * lP p8_NQA * lxi2 ^ 2 := by
    have h := congrArg toLSQ sturm_FA_QA
    simp only [map_mul, map_add, map_pow, toLSQ_X,
      show toLSQ (225 : ℤ⟦X⟧) = 225 from map_ofNat toLSQ 225,
      show toLSQ (45 : ℤ⟦X⟧) = 45 from map_ofNat toLSQ 45,
      show toLSQ (4 : ℤ⟦X⟧) = 4 from map_ofNat toLSQ 4] at h
    rw [← lxi2_eq_p8, ← lxi2_sq_eq] at h
    have hq2 : qPow 1 ^ 2 = qPow 2 := by rw [sq, qPow_mul_qPow]; norm_num
    have hq3 : qPow 1 ^ 3 = qPow 2 * qPow 1 := by rw [pow_three, qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; norm_num
    rw [hq2, hq3] at h
    apply mul_left_cancel₀ (qPow_ne_zero 2)
    dsimp only [lP]; linear_combination h
  have hPA : 75 * (qPow 2 * toLSQ e_L0_od.eval + toLSQ e_L1_ev.eval * lxi2) =
      4 * qPow 1 * lP p8_NPA * lxi2 ^ 3 := by
    have h := congrArg toLSQ sturm_FA_PA
    simp only [map_mul, map_add, map_pow, toLSQ_X,
      show toLSQ (15 : ℤ⟦X⟧) = 15 from map_ofNat toLSQ 15,
      show toLSQ (75 : ℤ⟦X⟧) = 75 from map_ofNat toLSQ 75,
      show toLSQ (4 : ℤ⟦X⟧) = 4 from map_ofNat toLSQ 4] at h
    rw [← lxi2_eq_p8, ← lxi2_sq_eq] at h
    have hq2 : qPow 1 ^ 2 = qPow 2 := by rw [sq, qPow_mul_qPow]; norm_num
    have hq3 : qPow 1 ^ 3 = qPow 2 * qPow 1 := by rw [pow_three, qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; norm_num
    rw [hq2, hq3] at h
    apply mul_left_cancel₀ (mul_ne_zero (qPow_ne_zero 2) lxi2_ne)
    dsimp only [lP]; linear_combination h
  have hM4_preA : lP p8_M4 * lpreA_0 = qPow 3 * lP p8_preAM4_0 := by
    simp only [lP, lpreA_0, p8_M4, p8_preAM4_0, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil,
      add_zero, toLSQ_E30_eq, qPow_nat0, Int.cast_one, Nat.cast_ofNat, one_mul, zpow_zero, mul_one]
    have h1 := lJ_ne 1 (by decide); have h2 := lJ_ne 2 (by decide); have h3 := lJ_ne 3 (by decide)
    have h5 := lJ_ne 5 (by decide); have h6 := lJ_ne 6 (by decide); have h10 := lJ_ne 10 (by decide)
    have h15 := lJ_ne 15 (by decide); have h30 := lJ_ne 30 (by decide)
    dsimp only [lJ] at h1 h2 h3 h5 h6 h10 h15 h30
    simp only [zpow_neg, zpow_ofNat]; field_simp
  have hq13 : qPow 1 * qPow 3 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
  have hne : 4 * qPow 1 * lxi2 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (lsq_nat_ne 4 (by decide)) (qPow_ne_zero 1)) (pow_ne_zero 2 lxi2_ne)
  constructor
  · apply mul_left_cancel₀ hne
    have hsp := hL_split 1 (by ring)
    rw [hg_pos, one_mul, one_mul, add_comm (toLSQ e_2tv2B_s.eval), ← two_q4_t2_v2_both.1] at hsp
    have hL : 4 * qPow 1 * lxi2 ^ 2 *
          (450 * lP p8_M4 * lxi2 * (lpreA_0 * lt2 * (1 + lv2) * lctVal lqb (qPow 2 * lal))) =
        225 * (4 * lxi2 ^ 2 * lctVal lqb (qPow 2 * lal) * lP p8_preAM4_0 *
          (2 * qPow 4 * lt2 * (1 + lv2) * lxi2)) := by
      calc _ = 225 * (4 * lxi2 ^ 2 * lctVal lqb (qPow 2 * lal) * (lP p8_M4 * lpreA_0) *
                (2 * qPow 1 * lt2 * (1 + lv2) * lxi2)) := by ring
        _ = 225 * (4 * lxi2 ^ 2 * lctVal lqb (qPow 2 * lal) * lP p8_preAM4_0 *
                (2 * (qPow 1 * qPow 3) * lt2 * (1 + lv2) * lxi2)) := by rw [hM4_preA]; ring
        _ = _ := by rw [hq13]
    rw [hL, hsp]
    linear_combination hQA + 3 * hPA
  · apply mul_left_cancel₀ hne
    have hsp := hL_split (-1) (by ring)
    have hneg_xi : (-1 : LSQ) * lxi2 = -lxi2 := by ring
    rw [hg_neg, hneg_xi, add_comm (toLSQ e_2tv2B_s.eval), ← two_q4_t2_v2_both.2] at hsp
    have hL : 4 * qPow 1 * lxi2 ^ 2 *
          (450 * lP p8_M4 * lxi2 * (-(lpreA_0 * ((1 + lv2) / (lv2 * lt2)) * lctVal (qPow 2 * lal) lqb))) =
        225 * (4 * lxi2 ^ 2 * lctVal (qPow 2 * lal) lqb * lP p8_preAM4_0 *
          (2 * qPow 4 * ((1 + lv2) / (lv2 * lt2)) * (-lxi2))) := by
      calc _ = 225 * (4 * lxi2 ^ 2 * lctVal (qPow 2 * lal) lqb * (lP p8_M4 * lpreA_0) *
                (2 * qPow 1 * ((1 + lv2) / (lv2 * lt2)) * (-lxi2))) := by ring
        _ = 225 * (4 * lxi2 ^ 2 * lctVal (qPow 2 * lal) lqb * lP p8_preAM4_0 *
                (2 * (qPow 1 * qPow 3) * ((1 + lv2) / (lv2 * lt2)) * (-lxi2))) := by rw [hM4_preA]; ring
        _ = _ := by rw [hq13]
    rw [hL, hsp]
    linear_combination -hQA + 3 * hPA

/-! ### Section 5: 3-Dissections of `A_X, A_chi, G_X, G_chi` & Final Proofs of `04` and `03_corrected` -/

private noncomputable def lj15 : LSQ := toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4)))
private noncomputable def lj25 : LSQ := toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3)))
private noncomputable def lj210 : LSQ := toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 8)))
private noncomputable def lj410 : LSQ := toLSQ (fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 6)))

private lemma lj15_ne : lj15 ≠ 0 :=
  toLSQ_ne_zero_of_cc_one (by rw [show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp]; exact cc_fTheta_neg (by decide) (by decide))
private lemma lj25_ne : lj25 ≠ 0 := toLSQ_ne_zero_of_cc_one (cc_fTheta_neg (by decide) (by decide))
private lemma lj210_ne : lj210 ≠ 0 := toLSQ_ne_zero_of_cc_one (cc_fTheta_neg (by decide) (by decide))
private lemma lj410_ne : lj410 ≠ 0 := toLSQ_ne_zero_of_cc_one (cc_fTheta_neg (by decide) (by decide))

private lemma lj_prod_15 : lj15 * lj25 = lJ 1 * lJ 5 := by
  have h1 := congrArg toLSQ (fTheta_neg_one_four ℤ)
  have h2 := congrArg toLSQ (fTheta_neg_two_three ℤ)
  have hgh := toLSQ_rogersG_H_prod 1 (by decide)
  simp only [PowerSeries.expand_one, AlgHom.id_apply, mul_one, map_mul, ← eulerProdPow_one] at h1 h2 hgh
  rw [lj15, lj25, h1, h2]; dsimp only [lJ]
  linear_combination toLSQ (eulerProdPow ℤ 1) * hgh

private lemma lj_prod_210 : lj210 * lj410 = lJ 2 * lJ 10 := by
  have h := congrArg (lsExpand 2 (by decide)) lj_prod_15
  have h1 : lsExpand 2 (by decide) lj15 = lj210 := by
    rw [lj15, lj210, lsExpand_toLSQ, show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp,
      fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)]
  have h2 : lsExpand 2 (by decide) lj25 = lj410 := by
    rw [lj25, lj410, lsExpand_toLSQ, fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)]
  simp only [map_mul, h1, h2, lJ, toLSQ_expand2_euler _ (by decide : (1:ℕ)≠0),
    toLSQ_expand2_euler _ (by decide : (5:ℕ)≠0)] at h
  exact h

private lemma lj_ratios :
    lj15 = lc1 * lj25 ∧ lj210 = lc2 * lj410 ∧ lv2t = lc3 * lu0 ∧ lv2t_2 = lc6 * lu0_2 := by
  have h1 : lj15 = lc1 * lj25 := toLSQ_rogersCF_eq_ratio.symm
  have h2 : lj210 = lc2 * lj410 := by
    have h := congrArg (lsExpand 2 (by decide)) h1
    have ha : lsExpand 2 (by decide) lj15 = lj210 := by
      rw [lj15, lj210, lsExpand_toLSQ, show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp,
        fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)]
    have hb : lsExpand 2 (by decide) lj25 = lj410 := by
      rw [lj25, lj410, lsExpand_toLSQ, fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)]
    simpa only [map_mul, ha, hb, lc1, lc2, lsExpand_toLSQ] using h
  have h3 : lv2t = lc3 * lu0 := by
    have h := congrArg (lsExpand 3 (by decide)) h1
    have ha : lsExpand 3 (by decide) lj15 = lv2t := by
      rw [lj15, lv2t, v2_15, lsExpand_toLSQ, show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp,
        fTheta_expand_eq 1 4 3 (by decide) (by decide) (by decide)]
    have hb : lsExpand 3 (by decide) lj25 = lu0 := by
      rw [lj25, lu0, u0_15, lsExpand_toLSQ, fTheta_expand_eq 2 3 3 (by decide) (by decide) (by decide)]
    simpa only [map_mul, ha, hb, lc1, lc3, lsExpand_toLSQ] using h
  have h4 : lv2t_2 = lc6 * lu0_2 := by
    have h := congrArg (lsExpand 2 (by decide)) h3
    have h6 : ((rogersCF ℤ).expand 3 (by decide)).expand 2 (by decide) = (rogersCF ℤ).expand 6 (by decide) :=
      expand_expand_ls 3 2 (by decide) (by decide) (rogersCF ℤ)
    simpa only [map_mul, lv2t, lu0, lv2t_2, lu0_2, lc3, lc6, lsExpand_toLSQ, h6] using h
  exact ⟨h1, h2, h3, h4⟩

/-- Helper to prove `A = B` in `LSQ` from `A^2 = B^2` when both `A, B` are products of `cc = 1` series! -/
private lemma lsq_cc1_div_eq {f1 g1 f2 g2 : ℤ⟦X⟧}
    (hf1 : f1.constantCoeff = 1) (hg1 : g1.constantCoeff = 1)
    (hf2 : f2.constantCoeff = 1) (hg2 : g2.constantCoeff = 1)
    (hsq : (toLSQ f1 / toLSQ g1) ^ 2 = (toLSQ f2 / toLSQ g2) ^ 2) :
    toLSQ f1 / toLSQ g1 = toLSQ f2 / toLSQ g2 :=
  lsq_eq_of_sq_eq_cc1 hsq
    (mul_div_cancel₀ _ (toLSQ_ne_zero_of_cc_one hg1)) hf1 hg1
    (mul_div_cancel₀ _ (toLSQ_ne_zero_of_cc_one hg2)) hf2 hg2

/-- Prefactor identity for `FA_X` and `FA_chi`:
`u₀(q²) v₂(q²)⁶ / (j(q⁴;10)² j(q²;10)⁷) = preA_0 * t₂ * (1 + v₂)` and dual! -/
private lemma preA_fac_both :
    lu0_2 * lv2t_2 ^ 6 / (lj410 ^ 2 * lj210 ^ 7) = lpreA_0 * lt2 * (1 + lv2) ∧
    lv2t_2 * lu0_2 ^ 6 / (lj210 ^ 2 * lj410 ^ 7) = qPow 4 * lpreA_0 * ((1 + lv2) / (lv2 * lt2)) := by
  have h12 := lj_prod_210; have h34 := lu0_2_mul_lv2t_2; have hr := lj_ratios
  have hv2_sq : (1 + lv2) ^ 2 = lv2 * (lJ 6 * lJ 10 ^ 5) / (qPow 4 * lJ 2 * lJ 30 ^ 5) := by
    have h := lv2_div_sq
    simp only [p8_invE30, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      Int.cast_one, Nat.cast_ofNat, one_mul, zpow_neg, zpow_ofNat] at h
    have h2 := lJ_ne 2 (by decide); have h6 := lJ_ne 6 (by decide)
    have h10 := lJ_ne 10 (by decide); have h30 := lJ_ne 30 (by decide)
    have hv := one_add_lv2_ne; have hq := qPow_ne_zero 4
    dsimp only [lJ] at h2 h6 h10 h30 ⊢
    field_simp at h ⊢; linear_combination -h
  have hpreA : lpreA_0 = lJ 6 ^ 3 * lJ 30 ^ 6 / (lJ 2 ^ 4 * lJ 10 ^ 7) := by
    simp only [lpreA_0, toLSQ_E30_eq, zpow_neg, zpow_ofNat, lJ]
    have h2 := lJ_ne 2 (by decide); have h10 := lJ_ne 10 (by decide); dsimp only [lJ] at h2 h10
    field_simp
  have hu2_sq : lu0_2 ^ 2 = lJ 6 * lJ 30 / lc6 := by
    rw [← h34, hr.2.2.2]; have := lc6_ne; field_simp
  have hv2t_sq : lv2t_2 ^ 2 = lJ 6 * lJ 30 * lc6 := by
    rw [← h34, hr.2.2.2]; ring
  have hj4_sq : lj410 ^ 2 = lJ 2 * lJ 10 / lc2 := by
    rw [← h12, hr.2.1]; have := lc2_ne; field_simp
  have hj2_sq : lj210 ^ 2 = lJ 2 * lJ 10 * lc2 := by
    rw [← h12, hr.2.1]; ring
  have hcc_u02 : (u0_15.expand 2 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand]; exact cc_fTheta_neg (by decide) (by decide)
  have hcc_v22 : (v2_15.expand 2 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand]; exact cc_fTheta_neg (by decide) (by decide)
  have hcc_j2 : (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 8))).constantCoeff = 1 := cc_fTheta_neg (by decide) (by decide)
  have hcc_j4 : (fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 6))).constantCoeff = 1 := cc_fTheta_neg (by decide) (by decide)
  have hcc_c2 : ((rogersCF ℤ).expand 2 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, cc_rogersCF]
  have hcc_c6 : ((rogersCF ℤ).expand 6 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, cc_rogersCF]
  have hcc_1v2 : (1 + (X : ℤ⟦X⟧) ^ 4 * (rogersCF ℤ).expand 2 (by decide) *
      ((rogersCF ℤ).expand 6 (by decide)) ^ 3).constantCoeff = 1 := by simp
  constructor
  · have hsq : (lu0_2 * lv2t_2 ^ 6 / (lj410 ^ 2 * lj210 ^ 7)) ^ 2 = (lpreA_0 * lt2 * (1 + lv2)) ^ 2 := by
      have hL : (lu0_2 * lv2t_2 ^ 6 / (lj410 ^ 2 * lj210 ^ 7)) ^ 2 =
          lu0_2 ^ 2 * (lv2t_2 ^ 2) ^ 6 / ((lj410 ^ 2) ^ 2 * (lj210 ^ 2) ^ 7) := by ring
      have hR : (lpreA_0 * lt2 * (1 + lv2)) ^ 2 = lpreA_0 ^ 2 * lt2 ^ 2 * (1 + lv2) ^ 2 := by ring
      rw [hL, hR, hu2_sq, hv2t_sq, hj4_sq, hj2_sq, hpreA, hv2_sq, lv2, lt2]
      have h2 := lJ_ne 2 (by decide); have h6 := lJ_ne 6 (by decide)
      have h10 := lJ_ne 10 (by decide); have h30 := lJ_ne 30 (by decide)
      have hc2 := lc2_ne; have hc6 := lc6_ne; have hq := qPow_ne_zero 4
      field_simp
    refine lsq_eq_of_sq_eq_cc1 hsq
      (f := u0_15.expand 2 (by decide) * (v2_15.expand 2 (by decide)) ^ 6)
      (g := fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 6)) ^ 2 * fTheta (-(X ^ 2)) (-(X ^ 8)) ^ 7)
      (by simp only [map_mul, map_pow]; exact mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 lj410_ne) (pow_ne_zero 7 lj210_ne)))
      (by simp [hcc_u02, hcc_v22]) (by simp [hcc_j4, hcc_j2])
      (f' := eulerProdPow ℤ 6 ^ 3 * eulerProdPow ℤ 30 ^ 6 * (rogersCF ℤ).expand 6 (by decide) *
        (1 + X ^ 4 * (rogersCF ℤ).expand 2 (by decide) * ((rogersCF ℤ).expand 6 (by decide)) ^ 3))
      (g' := eulerProdPow ℤ 2 ^ 4 * eulerProdPow ℤ 10 ^ 7 * ((rogersCF ℤ).expand 2 (by decide)) ^ 3)
      ?_ (by simp [hcc_c6, hcc_1v2, constantCoeff_eulerProdPow])
      (by simp [hcc_c2, constantCoeff_eulerProdPow])
    rw [hpreA, lt2]
    simp only [map_mul, map_add, map_one, map_pow, toLSQ_X, qPow1_pow4]
    change (lJ 2 ^ 4 * lJ 10 ^ 7 * lc2 ^ 3) * ((lJ 6 ^ 3 * lJ 30 ^ 6 / (lJ 2 ^ 4 * lJ 10 ^ 7)) *
      (lc6 / lc2 ^ 3) * (1 + lv2)) = lJ 6 ^ 3 * lJ 30 ^ 6 * lc6 * (1 + lv2)
    have h2 := lJ_ne 2 (by decide); have h10 := lJ_ne 10 (by decide); have hc2 := lc2_ne
    field_simp
  · have hsq : (lv2t_2 * lu0_2 ^ 6 / (lj210 ^ 2 * lj410 ^ 7)) ^ 2 =
        (qPow 4 * lpreA_0 * ((1 + lv2) / (lv2 * lt2))) ^ 2 := by
      have hL : (lv2t_2 * lu0_2 ^ 6 / (lj210 ^ 2 * lj410 ^ 7)) ^ 2 =
          lv2t_2 ^ 2 * (lu0_2 ^ 2) ^ 6 / ((lj210 ^ 2) ^ 2 * (lj410 ^ 2) ^ 7) := by ring
      have hR : (qPow 4 * lpreA_0 * ((1 + lv2) / (lv2 * lt2))) ^ 2 =
          qPow 4 ^ 2 * lpreA_0 ^ 2 * (1 + lv2) ^ 2 / (lv2 ^ 2 * lt2 ^ 2) := by ring
      rw [hL, hR, hu2_sq, hv2t_sq, hj4_sq, hj2_sq, hpreA, hv2_sq, lv2, lt2]
      have h2 := lJ_ne 2 (by decide); have h6 := lJ_ne 6 (by decide)
      have h10 := lJ_ne 10 (by decide); have h30 := lJ_ne 30 (by decide)
      have hc2 := lc2_ne; have hc6 := lc6_ne; have hq := qPow_ne_zero 4
      field_simp
    refine lsq_eq_of_sq_eq_cc1 hsq
      (f := v2_15.expand 2 (by decide) * (u0_15.expand 2 (by decide)) ^ 6)
      (g := fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 8)) ^ 2 * fTheta (-(X ^ 4)) (-(X ^ 6)) ^ 7)
      (by simp only [map_mul, map_pow]; exact mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 lj210_ne) (pow_ne_zero 7 lj410_ne)))
      (by simp [hcc_u02, hcc_v22]) (by simp [hcc_j4, hcc_j2])
      (f' := eulerProdPow ℤ 6 ^ 3 * eulerProdPow ℤ 30 ^ 6 * ((rogersCF ℤ).expand 2 (by decide)) ^ 2 *
        (1 + X ^ 4 * (rogersCF ℤ).expand 2 (by decide) * ((rogersCF ℤ).expand 6 (by decide)) ^ 3))
      (g' := eulerProdPow ℤ 2 ^ 4 * eulerProdPow ℤ 10 ^ 7 * ((rogersCF ℤ).expand 6 (by decide)) ^ 4)
      ?_ (by simp [hcc_c2, hcc_1v2, constantCoeff_eulerProdPow])
      (by simp [hcc_c6, constantCoeff_eulerProdPow])
    rw [hpreA, lt2]
    simp only [map_mul, map_add, map_one, map_pow, toLSQ_X, qPow1_pow4]
    change (lJ 2 ^ 4 * lJ 10 ^ 7 * lc6 ^ 4) * (qPow 4 * (lJ 6 ^ 3 * lJ 30 ^ 6 / (lJ 2 ^ 4 * lJ 10 ^ 7)) *
      ((1 + lv2) / (lv2 * (lc6 / lc2 ^ 3)))) =
      lJ 6 ^ 3 * lJ 30 ^ 6 * lc2 ^ 2 * (1 + lv2)
    have h2 := lJ_ne 2 (by decide); have h10 := lJ_ne 10 (by decide)
    have hc2 := lc2_ne; have hc6 := lc6_ne; have hq := qPow_ne_zero 4
    have hv2ne : lv2 ≠ 0 := mul_ne_zero (mul_ne_zero hq hc2) (pow_ne_zero 3 hc6)
    have hdiv : qPow 4 / (lv2 * (lc6 / lc2 ^ 3)) = lc2 ^ 2 / lc6 ^ 4 := by
      rw [lv2]; field_simp
    calc (lJ 2 ^ 4 * lJ 10 ^ 7 * lc6 ^ 4) * (qPow 4 * (lJ 6 ^ 3 * lJ 30 ^ 6 / (lJ 2 ^ 4 * lJ 10 ^ 7)) *
            ((1 + lv2) / (lv2 * (lc6 / lc2 ^ 3))))
        = (lJ 2 ^ 4 * lJ 10 ^ 7 * lc6 ^ 4) * (lJ 6 ^ 3 * lJ 30 ^ 6 / (lJ 2 ^ 4 * lJ 10 ^ 7)) *
            (qPow 4 / (lv2 * (lc6 / lc2 ^ 3))) * (1 + lv2) := by ring
      _ = (lJ 2 ^ 4 * lJ 10 ^ 7 * lc6 ^ 4) * (lJ 6 ^ 3 * lJ 30 ^ 6 / (lJ 2 ^ 4 * lJ 10 ^ 7)) *
            (lc2 ^ 2 / lc6 ^ 4) * (1 + lv2) := by rw [hdiv]
      _ = _ := by field_simp

/-- Prefactor identity for `FE_X` and `FE_chi`! -/
private lemma preE_fac_both :
    (lJ 5 ^ 2 * lJ 10 * lJ 15 / lJ 30 ^ 2) * (lu0 * lv2t_2 ^ 3) / (lj25 * lj410 * lj210 ^ 4) =
      lpreE_J * (1 + lv2) * lF2_X ∧
    (lJ 5 ^ 2 * lJ 10 * lJ 15 / lJ 30 ^ 2) * (lv2t * lu0_2 ^ 3) / (lj15 * lj210 * lj410 ^ 4) =
      qPow 2 * lpreE_J * ((1 + lv2) / lv2) * lF2_chi := by
  have h15 := lj_prod_15; have h210 := lj_prod_210
  have h315 := lu0_mul_lv2t; have h630 := lu0_2_mul_lv2t_2; have hr := lj_ratios
  have hv1_sq : (1 + lv1) ^ 2 = lv1 * (lJ 3 * lJ 5 ^ 5) / (qPow 2 * lJ 1 * lJ 15 ^ 5) := by
    have h := lv1_div_sq
    simp only [p8_invE15, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      Int.cast_one, Nat.cast_ofNat, one_mul, zpow_neg, zpow_ofNat] at h
    have h1 := lJ_ne 1 (by decide); have h3 := lJ_ne 3 (by decide)
    have h5 := lJ_ne 5 (by decide); have h15 := lJ_ne 15 (by decide)
    have hv := one_add_lv1_ne; have hq := qPow_ne_zero 2
    dsimp only [lJ] at h1 h3 h5 h15 ⊢
    field_simp at h ⊢; linear_combination -h
  have hv2_sq : (1 + lv2) ^ 2 = lv2 * (lJ 6 * lJ 10 ^ 5) / (qPow 4 * lJ 2 * lJ 30 ^ 5) := by
    have h := lv2_div_sq
    simp only [p8_invE30, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      Int.cast_one, Nat.cast_ofNat, one_mul, zpow_neg, zpow_ofNat] at h
    have h2 := lJ_ne 2 (by decide); have h6 := lJ_ne 6 (by decide)
    have h10 := lJ_ne 10 (by decide); have h30 := lJ_ne 30 (by decide)
    have hv := one_add_lv2_ne; have hq := qPow_ne_zero 4
    dsimp only [lJ] at h2 h6 h10 h30 ⊢
    field_simp at h ⊢; linear_combination -h
  have hpreE : lpreE_J = lJ 3 * lJ 5 ^ 4 * lJ 6 * lJ 30 ^ 2 / (lJ 1 * lJ 2 ^ 2 * lJ 10 ^ 4 * lJ 15) := by
    simp only [lpreE_J, toLSQ_E30_eq, zpow_neg, zpow_ofNat, lJ]
    have h1 := lJ_ne 1 (by decide); have h2 := lJ_ne 2 (by decide)
    have h10 := lJ_ne 10 (by decide); have h15 := lJ_ne 15 (by decide)
    dsimp only [lJ] at h1 h2 h10 h15
    field_simp
  have hk_sq : (1 - lk1) ^ 2 / (1 + lk1) ^ 2 = lc1 ^ 4 / lc2 ^ 2 := by
    have h := congrArg (· ^ 2) lc1_sq_div_lc2
    have hc2 := lc2_ne; have hk := one_add_lk1_ne
    rw [div_pow, div_pow] at h; linear_combination -h
  have hk_inv : (1 + lk1) ^ 2 / (1 - lk1) ^ 2 = lc2 ^ 2 / lc1 ^ 4 := by
    have h := congrArg Inv.inv hk_sq
    simpa only [inv_div] using h
  have hu_sq : lu0 ^ 2 = lJ 3 * lJ 15 / lc3 := by rw [← h315, hr.2.2.1]; have := lc3_ne; field_simp
  have hv_sq : lv2t ^ 2 = lJ 3 * lJ 15 * lc3 := by rw [← h315, hr.2.2.1]; ring
  have hu2_sq : lu0_2 ^ 2 = lJ 6 * lJ 30 / lc6 := by rw [← h630, hr.2.2.2]; have := lc6_ne; field_simp
  have hv2t_sq : lv2t_2 ^ 2 = lJ 6 * lJ 30 * lc6 := by rw [← h630, hr.2.2.2]; ring
  have hj25_sq : lj25 ^ 2 = lJ 1 * lJ 5 / lc1 := by rw [← h15, hr.1]; have := lc1_ne; field_simp
  have hj15_sq : lj15 ^ 2 = lJ 1 * lJ 5 * lc1 := by rw [← h15, hr.1]; ring
  have hj410_sq : lj410 ^ 2 = lJ 2 * lJ 10 / lc2 := by rw [← h210, hr.2.1]; have := lc2_ne; field_simp
  have hj210_sq : lj210 ^ 2 = lJ 2 * lJ 10 * lc2 := by rw [← h210, hr.2.1]; ring
  have hcc_u0 : u0_15.constantCoeff = 1 := cc_fTheta_neg (by decide) (by decide)
  have hcc_v2 : v2_15.constantCoeff = 1 := cc_fTheta_neg (by decide) (by decide)
  have hcc_u02 : (u0_15.expand 2 (by decide)).constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand]; exact hcc_u0
  have hcc_v22 : (v2_15.expand 2 (by decide)).constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand]; exact hcc_v2
  have hcc_j15 : (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))).constantCoeff = 1 := by
    rw [show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp]; exact cc_fTheta_neg (by decide) (by decide)
  have hcc_j25 : (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3))).constantCoeff = 1 := cc_fTheta_neg (by decide) (by decide)
  have hcc_j210 : (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 8))).constantCoeff = 1 := cc_fTheta_neg (by decide) (by decide)
  have hcc_j410 : (fTheta (-(X ^ 4) : ℤ⟦X⟧) (-(X ^ 6))).constantCoeff = 1 := cc_fTheta_neg (by decide) (by decide)
  have hcc_c1 : (rogersCF ℤ).constantCoeff = 1 := cc_rogersCF
  have hcc_c2 : ((rogersCF ℤ).expand 2 (by decide)).constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, cc_rogersCF]
  have hcc_c3 : ((rogersCF ℤ).expand 3 (by decide)).constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, cc_rogersCF]
  have hcc_c6 : ((rogersCF ℤ).expand 6 (by decide)).constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, cc_rogersCF]
  have hcc_1v1 : (1 + (X : ℤ⟦X⟧) ^ 2 * rogersCF ℤ * ((rogersCF ℤ).expand 3 (by decide)) ^ 3).constantCoeff = 1 := by simp
  have hcc_1v2 : (1 + (X : ℤ⟦X⟧) ^ 4 * (rogersCF ℤ).expand 2 (by decide) *
      ((rogersCF ℤ).expand 6 (by decide)) ^ 3).constantCoeff = 1 := by simp
  have hq22 : qPow 2 ^ 2 = qPow 4 := by rw [sq, qPow_mul_qPow]; norm_num
  constructor
  · have hsq : ((lJ 5 ^ 2 * lJ 10 * lJ 15 / lJ 30 ^ 2) * (lu0 * lv2t_2 ^ 3) / (lj25 * lj410 * lj210 ^ 4)) ^ 2 =
        (lpreE_J * (1 + lv2) * lF2_X) ^ 2 := by
      rw [lF2_X, hk_sq]
      have hL : ((lJ 5 ^ 2 * lJ 10 * lJ 15 / lJ 30 ^ 2) * (lu0 * lv2t_2 ^ 3) / (lj25 * lj410 * lj210 ^ 4)) ^ 2 =
          (lJ 5 ^ 2 * lJ 10 * lJ 15 / lJ 30 ^ 2) ^ 2 * (lu0 ^ 2 * (lv2t_2 ^ 2) ^ 3) /
          (lj25 ^ 2 * lj410 ^ 2 * (lj210 ^ 2) ^ 4) := by ring
      have hR : (lpreE_J * (1 + lv2) * (lt1 * (lc1 ^ 4 / lc2 ^ 2) / (1 + lv1))) ^ 2 =
          lpreE_J ^ 2 * (1 + lv2) ^ 2 * lt1 ^ 2 * (lc1 ^ 4 / lc2 ^ 2) ^ 2 / (1 + lv1) ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, mul_pow]; ring
      rw [hL, hR, hu_sq, hv2t_sq, hj25_sq, hj410_sq, hj210_sq, hpreE, hv1_sq, hv2_sq, lv1, lv2, lt1]
      have h1 := lJ_ne 1 (by decide); have h2 := lJ_ne 2 (by decide); have h3 := lJ_ne 3 (by decide)
      have h5 := lJ_ne 5 (by decide); have h6 := lJ_ne 6 (by decide); have h10 := lJ_ne 10 (by decide)
      have h15 := lJ_ne 15 (by decide); have h30 := lJ_ne 30 (by decide)
      have hc1 := lc1_ne; have hc2 := lc2_ne; have hc3 := lc3_ne; have hc6 := lc6_ne
      have hq2 := qPow_ne_zero 2; have hq4 := qPow_ne_zero 4
      rw [← hq22]; field_simp
    refine lsq_eq_of_sq_eq_cc1 hsq
      (f := eulerProdPow ℤ 5 ^ 2 * eulerProdPow ℤ 10 * eulerProdPow ℤ 15 * u0_15 * (v2_15.expand 2 (by decide)) ^ 3)
      (g := eulerProdPow ℤ 30 ^ 2 * fTheta (-(X ^ 2)) (-(X ^ 3)) * fTheta (-(X ^ 4)) (-(X ^ 6)) *
        fTheta (-(X ^ 2)) (-(X ^ 8)) ^ 4)
      ?_ (by simp [hcc_u0, hcc_v22, constantCoeff_eulerProdPow])
      (by simp [hcc_j25, hcc_j410, hcc_j210, constantCoeff_eulerProdPow])
      (f' := eulerProdPow ℤ 3 * eulerProdPow ℤ 5 ^ 4 * eulerProdPow ℤ 6 * eulerProdPow ℤ 30 ^ 2 *
        rogersCF ℤ * (rogersCF ℤ).expand 3 (by decide) *
        (1 + X ^ 4 * (rogersCF ℤ).expand 2 (by decide) * ((rogersCF ℤ).expand 6 (by decide)) ^ 3))
      (g' := eulerProdPow ℤ 1 * eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 10 ^ 4 * eulerProdPow ℤ 15 *
        ((rogersCF ℤ).expand 2 (by decide)) ^ 2 *
        (1 + X ^ 2 * rogersCF ℤ * ((rogersCF ℤ).expand 3 (by decide)) ^ 3))
      ?_ (by simp [hcc_c1, hcc_c3, hcc_1v2, constantCoeff_eulerProdPow])
      (by simp [hcc_c2, hcc_1v1, constantCoeff_eulerProdPow])
    · simp only [map_mul, map_pow]
      have h30 := lJ_ne 30 (by decide)
      have hj25 := lj25_ne; have hj410 := lj410_ne; have hj210 := lj210_ne
      change (lJ 30 ^ 2 * lj25 * lj410 * lj210 ^ 4) * _ = lJ 5 ^ 2 * lJ 10 * lJ 15 * lu0 * lv2t_2 ^ 3
      field_simp
    · rw [lF2_X, hk_sq, hpreE, lt1]
      simp only [map_mul, map_add, map_one, map_pow, toLSQ_X, qPow1_sq, qPow1_pow4]
      have h1 := lJ_ne 1 (by decide); have h2 := lJ_ne 2 (by decide)
      have h10 := lJ_ne 10 (by decide); have h15 := lJ_ne 15 (by decide)
      have hc1 := lc1_ne; have hc2 := lc2_ne; have hv1 := one_add_lv1_ne
      change (lJ 1 * lJ 2 ^ 2 * lJ 10 ^ 4 * lJ 15 * lc2 ^ 2 * (1 + lv1)) *
        ((lJ 3 * lJ 5 ^ 4 * lJ 6 * lJ 30 ^ 2 / (lJ 1 * lJ 2 ^ 2 * lJ 10 ^ 4 * lJ 15)) * (1 + lv2) *
          (lc3 / lc1 ^ 3 * (lc1 ^ 4 / lc2 ^ 2) / (1 + lv1))) =
        lJ 3 * lJ 5 ^ 4 * lJ 6 * lJ 30 ^ 2 * lc1 * lc3 * (1 + lv2)
      field_simp
  · have hsq : ((lJ 5 ^ 2 * lJ 10 * lJ 15 / lJ 30 ^ 2) * (lv2t * lu0_2 ^ 3) / (lj15 * lj210 * lj410 ^ 4)) ^ 2 =
        (qPow 2 * lpreE_J * ((1 + lv2) / lv2) * lF2_chi) ^ 2 := by
      rw [lF2_chi, hk_inv]
      have hL : ((lJ 5 ^ 2 * lJ 10 * lJ 15 / lJ 30 ^ 2) * (lv2t * lu0_2 ^ 3) / (lj15 * lj210 * lj410 ^ 4)) ^ 2 =
          (lJ 5 ^ 2 * lJ 10 * lJ 15 / lJ 30 ^ 2) ^ 2 * (lv2t ^ 2 * (lu0_2 ^ 2) ^ 3) /
          (lj15 ^ 2 * lj210 ^ 2 * (lj410 ^ 2) ^ 4) := by ring
      have hR : (qPow 2 * lpreE_J * ((1 + lv2) / lv2) * (lv1 * (lc2 ^ 2 / lc1 ^ 4) / (lt1 * (1 + lv1)))) ^ 2 =
          qPow 2 ^ 2 * lpreE_J ^ 2 * (1 + lv2) ^ 2 * lv1 ^ 2 * (lc2 ^ 2 / lc1 ^ 4) ^ 2 /
          (lv2 ^ 2 * lt1 ^ 2 * (1 + lv1) ^ 2) := by
        have hv1 := one_add_lv1_ne; have hc1 := lc1_ne; have hc3 := lc3_ne
        have hv2ne : lv2 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 4) lc2_ne) (pow_ne_zero 3 lc6_ne)
        have ht1ne : lt1 ≠ 0 := div_ne_zero hc3 (pow_ne_zero 3 hc1)
        field_simp
      rw [hL, hR, hv_sq, hu2_sq, hj15_sq, hj210_sq, hj410_sq, hpreE, hv1_sq, hv2_sq, lv1, lv2, lt1]
      have h1 := lJ_ne 1 (by decide); have h2 := lJ_ne 2 (by decide); have h3 := lJ_ne 3 (by decide)
      have h5 := lJ_ne 5 (by decide); have h6 := lJ_ne 6 (by decide); have h10 := lJ_ne 10 (by decide)
      have h15 := lJ_ne 15 (by decide); have h30 := lJ_ne 30 (by decide)
      have hc1 := lc1_ne; have hc2 := lc2_ne; have hc3 := lc3_ne; have hc6 := lc6_ne
      have hq2 := qPow_ne_zero 2; have hq4 := qPow_ne_zero 4
      rw [← hq22]; field_simp
    refine lsq_eq_of_sq_eq_cc1 hsq
      (f := eulerProdPow ℤ 5 ^ 2 * eulerProdPow ℤ 10 * eulerProdPow ℤ 15 * v2_15 * (u0_15.expand 2 (by decide)) ^ 3)
      (g := eulerProdPow ℤ 30 ^ 2 * fTheta (-X) (-(X ^ 4)) * fTheta (-(X ^ 2)) (-(X ^ 8)) *
        fTheta (-(X ^ 4)) (-(X ^ 6)) ^ 4)
      ?_ (by simp [hcc_v2, hcc_u02, constantCoeff_eulerProdPow])
      (by simp [hcc_j15, hcc_j210, hcc_j410, constantCoeff_eulerProdPow])
      (f' := eulerProdPow ℤ 3 * eulerProdPow ℤ 5 ^ 4 * eulerProdPow ℤ 6 * eulerProdPow ℤ 30 ^ 2 *
        (rogersCF ℤ).expand 2 (by decide) * ((rogersCF ℤ).expand 3 (by decide)) ^ 2 *
        (1 + X ^ 4 * (rogersCF ℤ).expand 2 (by decide) * ((rogersCF ℤ).expand 6 (by decide)) ^ 3))
      (g' := eulerProdPow ℤ 1 * eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 10 ^ 4 * eulerProdPow ℤ 15 *
        ((rogersCF ℤ).expand 6 (by decide)) ^ 3 *
        (1 + X ^ 2 * rogersCF ℤ * ((rogersCF ℤ).expand 3 (by decide)) ^ 3))
      ?_ (by simp [hcc_c2, hcc_c3, hcc_1v2, constantCoeff_eulerProdPow])
      (by simp [hcc_c6, hcc_1v1, constantCoeff_eulerProdPow])
    · simp only [map_mul, map_pow]
      have h30 := lJ_ne 30 (by decide)
      have hj15 := lj15_ne; have hj210 := lj210_ne; have hj410 := lj410_ne
      change (lJ 30 ^ 2 * lj15 * lj210 * lj410 ^ 4) * _ = lJ 5 ^ 2 * lJ 10 * lJ 15 * lv2t * lu0_2 ^ 3
      field_simp
    · rw [lF2_chi, hk_inv, hpreE, lt1]
      simp only [map_mul, map_add, map_one, map_pow, toLSQ_X, qPow1_sq, qPow1_pow4]
      have h1 := lJ_ne 1 (by decide); have h2 := lJ_ne 2 (by decide)
      have h10 := lJ_ne 10 (by decide); have h15 := lJ_ne 15 (by decide)
      have hc1 := lc1_ne; have hc2 := lc2_ne; have hc3 := lc3_ne; have hc6 := lc6_ne
      have hv1 := one_add_lv1_ne; have hq2 := qPow_ne_zero 2; have hq4 := qPow_ne_zero 4
      change (lJ 1 * lJ 2 ^ 2 * lJ 10 ^ 4 * lJ 15 * lc6 ^ 3 * (1 + lv1)) *
        (qPow 2 * (lJ 3 * lJ 5 ^ 4 * lJ 6 * lJ 30 ^ 2 / (lJ 1 * lJ 2 ^ 2 * lJ 10 ^ 4 * lJ 15)) *
          ((1 + lv2) / lv2) * (lv1 * (lc2 ^ 2 / lc1 ^ 4) / (lc3 / lc1 ^ 3 * (1 + lv1)))) =
        lJ 3 * lJ 5 ^ 4 * lJ 6 * lJ 30 ^ 2 * lc2 * lc3 ^ 2 * (1 + lv2)
      have hv12 : lv1 / lv2 = qPow 2 * lc1 * lc3 ^ 3 / (qPow 4 * lc2 * lc6 ^ 3) := by rw [lv1, lv2]
      have hl : qPow 2 * (lJ 3 * lJ 5 ^ 4 * lJ 6 * lJ 30 ^ 2 / (lJ 1 * lJ 2 ^ 2 * lJ 10 ^ 4 * lJ 15)) *
          ((1 + lv2) / lv2) * (lv1 * (lc2 ^ 2 / lc1 ^ 4) / (lc3 / lc1 ^ 3 * (1 + lv1))) =
          qPow 2 * (lJ 3 * lJ 5 ^ 4 * lJ 6 * lJ 30 ^ 2 / (lJ 1 * lJ 2 ^ 2 * lJ 10 ^ 4 * lJ 15)) *
          (1 + lv2) * (lv1 / lv2) * (lc2 ^ 2 / lc1 ^ 4) / (lc3 / lc1 ^ 3 * (1 + lv1)) := by ring
      rw [hl, hv12, ← hq22]; field_simp

/-- 3-dissection of `G_X` and `G_chi`:
`2 * lsDissect3 2 G_X * j(q⁴;10) j(q²;10)³ = q v₂(q²)² (q u₀ v₂(q²) - u₁ v₀(q²))` and dual! -/
private lemma lsDissect3_GX_Gchi
    (G_X G_chi : LSQ)
    (hGX : jTheta (-1) 0 5 (by omega) * G_X = jTheta 1 1 10 (by omega))
    (hGchi : jTheta (-1) 0 5 (by omega) * G_chi = jTheta 1 3 10 (by omega)) :
    2 * lsDissect3 2 G_X * lj410 * lj210 ^ 3 = qPow 1 * lv2t_2 ^ 2 * (qPow 1 * lu0 * lv2t_2 - lu1 * lv0_2) ∧
    2 * lsDissect3 2 G_chi * lj210 * lj410 ^ 3 = lu0_2 ^ 2 * (lv0 * lu1_2 - lv2t * lu0_2) := by
  have hj15_d := congrArg toLSQ fTheta_1_5_dissect3
  have hj25_d := congrArg toLSQ fTheta_2_5_dissect3
  simp only [map_sub, map_mul, toLSQ_X, toLSQ_X_pow, Nat.cast_ofNat, ← lsExpand_toLSQ 3 (by decide)] at hj15_d hj25_d
  have hj210_d : lj210 = lsExpand 3 (by decide) lu0_2 - qPow 2 * lsExpand 3 (by decide) lu1_2 := by
    have h := congrArg (lsExpand 2 (by decide)) hj15_d
    have ha : lsExpand 2 (by decide) lj15 = lj210 := by
      rw [lj15, lj210, lsExpand_toLSQ, show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp,
        fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)]
    have hc : ∀ f : ℤ⟦X⟧, lsExpand 2 (by decide) (lsExpand 3 (by decide) (toLSQ f)) =
        lsExpand 3 (by decide) (toLSQ (f.expand 2 (by decide))) := fun f ↦ by
      rw [lsExpand_toLSQ, lsExpand_toLSQ, lsExpand_toLSQ, expand_expand_ls 3 2, expand_expand_ls 2 3]
    simp only [map_sub, map_mul, lsExpand_qPow, Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num] at h
    rw [hc, hc] at h; exact ha.symm.trans h
  have hj410_d : lj410 = lsExpand 3 (by decide) lv0_2 - qPow 4 * lsExpand 3 (by decide) lv2t_2 := by
    have h := congrArg (lsExpand 2 (by decide)) hj25_d
    have ha : lsExpand 2 (by decide) lj25 = lj410 := by
      rw [lj25, lj410, lsExpand_toLSQ, fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)]
    have hc : ∀ f : ℤ⟦X⟧, lsExpand 2 (by decide) (lsExpand 3 (by decide) (toLSQ f)) =
        lsExpand 3 (by decide) (toLSQ (f.expand 2 (by decide))) := fun f ↦ by
      rw [lsExpand_toLSQ, lsExpand_toLSQ, lsExpand_toLSQ, expand_expand_ls 3 2, expand_expand_ls 2 3]
    simp only [map_sub, map_mul, lsExpand_qPow, Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] at h
    rw [hc, hc] at h; exact ha.symm.trans h
  have hnorm_u : (lu0_2 ^ 3 - qPow 2 * lu1_2 ^ 3) * lu0_2 = lj210 * lj410 ^ 3 := by
    have h := congrArg (lsExpand 2 (by decide) ∘ toLSQ) u0_cube_sub_X_u1_cube
    have ha : lsExpand 2 (by decide) lj15 = lj210 := by
      rw [lj15, lj210, lsExpand_toLSQ, show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp,
        fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)]
    have hb : lsExpand 2 (by decide) lj25 = lj410 := by
      rw [lj25, lj410, lsExpand_toLSQ, fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)]
    simp only [Function.comp_apply, map_mul, map_sub, map_pow, toLSQ_X, lsExpand_qPow,
      Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num] at h
    dsimp only [lj15, lj25] at ha hb; rw [ha, hb, lsExpand_toLSQ, lsExpand_toLSQ] at h; exact h
  have hnorm_v : (lv0_2 ^ 3 - qPow 4 * lv2t_2 ^ 3) * lv2t_2 = lj410 * lj210 ^ 3 := by
    have h := congrArg (lsExpand 2 (by decide) ∘ toLSQ) v0_cube_sub_X2_v2_cube
    have ha : lsExpand 2 (by decide) lj15 = lj210 := by
      rw [lj15, lj210, lsExpand_toLSQ, show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp,
        fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)]
    have hb : lsExpand 2 (by decide) lj25 = lj410 := by
      rw [lj25, lj410, lsExpand_toLSQ, fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)]
    simp only [Function.comp_apply, map_mul, map_sub, map_pow, toLSQ_X, qPow1_sq, lsExpand_qPow,
      Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] at h
    dsimp only [lj15, lj25] at ha hb; rw [ha, hb, lsExpand_toLSQ, lsExpand_toLSQ] at h; exact h
  have hd_zero : ∀ (r : ℤ), (r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 6 ∨ r = 7 ∨ r = 9) →
      ∀ x : LSQ, lsDissect3 2 (qPow r * lsExpand 3 (by decide) x) = 0 := by
    intro r hr x
    rw [lsDissect3_qPow_mul]
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lsDissect3_expand3_eq_zero (by decide) x
    · exact lsDissect3_expand3_eq_zero (by decide) x
    · rw [show (2 : ℤ) - 3 = 2 + 3 * (-1) by norm_num, lsDissect3_shift,
        lsDissect3_expand3_eq_zero (by decide) x, mul_zero]
    · rw [show (2 : ℤ) - 4 = 1 + 3 * (-1) by norm_num, lsDissect3_shift,
        lsDissect3_expand3_eq_zero (by decide) x, mul_zero]
    · rw [show (2 : ℤ) - 6 = 2 + 3 * (-2) by norm_num, lsDissect3_shift,
        lsDissect3_expand3_eq_zero (by decide) x, mul_zero]
    · rw [show (2 : ℤ) - 7 = 1 + 3 * (-2) by norm_num, lsDissect3_shift,
        lsDissect3_expand3_eq_zero (by decide) x, mul_zero]
    · rw [show (2 : ℤ) - 9 = 2 + 3 * (-3) by norm_num, lsDissect3_shift,
        lsDissect3_expand3_eq_zero (by decide) x, mul_zero]
  have hd_2 : ∀ x : LSQ, lsDissect3 2 (qPow 2 * lsExpand 3 (by decide) x) = x := fun x ↦ by
    rw [lsDissect3_qPow_mul, show (2 : ℤ) - 2 = 0 by norm_num, lsDissect3_expand3_zero]
  have hd_5 : ∀ x : LSQ, lsDissect3 2 (qPow 5 * lsExpand 3 (by decide) x) = qPow 1 * x := fun x ↦ by
    rw [lsDissect3_qPow_mul, show (2 : ℤ) - 5 = 0 + 3 * (-1) by norm_num, lsDissect3_shift,
      lsDissect3_expand3_zero]; norm_num
  have hd_8 : ∀ x : LSQ, lsDissect3 2 (qPow 8 * lsExpand 3 (by decide) x) = qPow 2 * x := fun x ↦ by
    rw [lsDissect3_qPow_mul, show (2 : ℤ) - 8 = 0 + 3 * (-2) by norm_num, lsDissect3_shift,
      lsDissect3_expand3_zero]; norm_num
  constructor
  · -- `2 * G_X * j(q⁴;10) = j(q;5)` from `jTheta_1_10_mul_4_10`!
    have hG_prod : 2 * G_X * lj410 = lj15 := by
      have h := jTheta_1_10_mul_4_10
      have hne : jTheta (-1) 0 5 (by omega) ≠ 0 := jTheta_ne_zero (by norm_num) 0 (by omega) (by omega)
      apply mul_left_cancel₀ hne
      have hj1 : jTheta 1 1 5 (by omega) = lj15 := by
        rw [lj15, show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp]
        exact jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
      have hj4 : jTheta 1 4 10 (by omega) = lj410 := jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
      rw [← hj1, ← hj4]
      linear_combination 2 * jTheta 1 4 10 (by omega) * hGX + h
    have hmul : lsExpand 3 (by decide) (lj410 * lj210 ^ 3) * (2 * G_X) =
        lsExpand 3 (by decide) lv2t_2 * (lsExpand 3 (by decide) lu0 - qPow 1 * lsExpand 3 (by decide) lu1) *
          (lsExpand 3 (by decide) lv0_2 ^ 2 + qPow 4 * lsExpand 3 (by decide) lv0_2 * lsExpand 3 (by decide) lv2t_2 +
            qPow 8 * lsExpand 3 (by decide) lv2t_2 ^ 2) := by
      have hn3 := congrArg (lsExpand 3 (by decide)) hnorm_v
      simp only [map_mul, map_sub, map_pow, lsExpand_qPow, Nat.cast_ofNat, show (3 : ℤ) * 4 = 12 by norm_num] at hn3
      rw [map_mul, map_pow, ← hn3]
      have hfac : lsExpand 3 (by decide) lv0_2 ^ 3 - qPow 12 * lsExpand 3 (by decide) lv2t_2 ^ 3 =
          lj410 * (lsExpand 3 (by decide) lv0_2 ^ 2 + qPow 4 * lsExpand 3 (by decide) lv0_2 * lsExpand 3 (by decide) lv2t_2 +
            qPow 8 * lsExpand 3 (by decide) lv2t_2 ^ 2) := by
        rw [hj410_d]
        have h8 : qPow 4 ^ 2 = qPow 8 := by rw [sq, qPow_mul_qPow]; norm_num
        have h12 : qPow 4 * qPow 8 = qPow 12 := by rw [qPow_mul_qPow]; norm_num
        linear_combination lsExpand 3 (by decide) lv0_2 * lsExpand 3 (by decide) lv2t_2 ^ 2 * h8 +
          lsExpand 3 (by decide) lv2t_2 ^ 3 * h12
      rw [hfac]
      have : lj15 = lsExpand 3 (by decide) lu0 - qPow 1 * lsExpand 3 (by decide) lu1 := hj15_d
      rw [← this]
      linear_combination lsExpand 3 (by decide) lv2t_2 *
        (lsExpand 3 (by decide) lv0_2 ^ 2 + qPow 4 * lsExpand 3 (by decide) lv0_2 * lsExpand 3 (by decide) lv2t_2 +
          qPow 8 * lsExpand 3 (by decide) lv2t_2 ^ 2) * hG_prod
    have hd := congrArg (lsDissect3 2) hmul
    have h2G : lsDissect3 2 (2 * G_X) = 2 * lsDissect3 2 G_X := by
      simpa only [Nat.cast_ofNat] using lsDissect3_ofNat_mul 2 2 G_X
    rw [lsDissect3_expand3_mul, h2G] at hd
    -- Expand RHS into 6 terms of the form `qPow r * lsExpand 3 (...)`!
    have hq5 : qPow 1 * qPow 4 = qPow 5 := by rw [qPow_mul_qPow]; norm_num
    have hq9 : qPow 1 * qPow 8 = qPow 9 := by rw [qPow_mul_qPow]; norm_num
    have hRHS : lsExpand 3 (by decide) lv2t_2 * (lsExpand 3 (by decide) lu0 - qPow 1 * lsExpand 3 (by decide) lu1) *
        (lsExpand 3 (by decide) lv0_2 ^ 2 + qPow 4 * lsExpand 3 (by decide) lv0_2 * lsExpand 3 (by decide) lv2t_2 +
          qPow 8 * lsExpand 3 (by decide) lv2t_2 ^ 2) =
      qPow 0 * lsExpand 3 (by decide) (lv2t_2 * lu0 * lv0_2 ^ 2) +
      qPow 4 * lsExpand 3 (by decide) (lv2t_2 * lu0 * lv0_2 * lv2t_2) +
      qPow 8 * lsExpand 3 (by decide) (lv2t_2 * lu0 * lv2t_2 ^ 2) -
      qPow 1 * lsExpand 3 (by decide) (lv2t_2 * lu1 * lv0_2 ^ 2) -
      qPow 5 * lsExpand 3 (by decide) (lv2t_2 * lu1 * lv0_2 * lv2t_2) -
      qPow 9 * lsExpand 3 (by decide) (lv2t_2 * lu1 * lv2t_2 ^ 2) := by
      simp only [map_mul, map_pow, qPow_zero, one_mul]
      linear_combination -(lsExpand 3 (by decide) lv2t_2 * lsExpand 3 (by decide) lu1 *
        lsExpand 3 (by decide) lv0_2 * lsExpand 3 (by decide) lv2t_2) * hq5 -
        (lsExpand 3 (by decide) lv2t_2 * lsExpand 3 (by decide) lu1 * lsExpand 3 (by decide) lv2t_2 ^ 2) * hq9
    rw [hRHS, lsDissect3_sub, lsDissect3_sub, lsDissect3_sub, lsDissect3_add, lsDissect3_add,
      hd_zero 0 (by simp), hd_zero 4 (by simp), hd_8, hd_zero 1 (by simp), hd_5, hd_zero 9 (by simp)] at hd
    have hq2 : qPow 2 = qPow 1 ^ 2 := by rw [sq, qPow_mul_qPow]; norm_num
    linear_combination hd + lv2t_2 ^ 3 * lu0 * hq2
  · -- `2 * G_chi * j(q²;10) = j(q²;5)` from `jTheta_3_10_mul_2_10`!
    have hG_prod : 2 * G_chi * lj210 = lj25 := by
      have h := jTheta_3_10_mul_2_10
      have hne : jTheta (-1) 0 5 (by omega) ≠ 0 := jTheta_ne_zero (by norm_num) 0 (by omega) (by omega)
      apply mul_left_cancel₀ hne
      have hj2 : jTheta 1 2 5 (by omega) = lj25 := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
      have hj210 : jTheta 1 2 10 (by omega) = lj210 := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
      rw [← hj2, ← hj210]
      linear_combination 2 * jTheta 1 2 10 (by omega) * hGchi + h
    have hmul : lsExpand 3 (by decide) (lj210 * lj410 ^ 3) * (2 * G_chi) =
        lsExpand 3 (by decide) lu0_2 * (lsExpand 3 (by decide) lv0 - qPow 2 * lsExpand 3 (by decide) lv2t) *
          (lsExpand 3 (by decide) lu0_2 ^ 2 + qPow 2 * lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lu1_2 +
            qPow 4 * lsExpand 3 (by decide) lu1_2 ^ 2) := by
      have hn3 := congrArg (lsExpand 3 (by decide)) hnorm_u
      simp only [map_mul, map_sub, map_pow, lsExpand_qPow, Nat.cast_ofNat, show (3 : ℤ) * 2 = 6 by norm_num] at hn3
      rw [map_mul, map_pow, ← hn3]
      have hfac : lsExpand 3 (by decide) lu0_2 ^ 3 - qPow 6 * lsExpand 3 (by decide) lu1_2 ^ 3 =
          lj210 * (lsExpand 3 (by decide) lu0_2 ^ 2 + qPow 2 * lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lu1_2 +
            qPow 4 * lsExpand 3 (by decide) lu1_2 ^ 2) := by
        rw [hj210_d]
        have h4 : qPow 2 ^ 2 = qPow 4 := by rw [sq, qPow_mul_qPow]; norm_num
        have h6 : qPow 2 * qPow 4 = qPow 6 := by rw [qPow_mul_qPow]; norm_num
        linear_combination lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lu1_2 ^ 2 * h4 +
          lsExpand 3 (by decide) lu1_2 ^ 3 * h6
      rw [hfac]
      have : lj25 = lsExpand 3 (by decide) lv0 - qPow 2 * lsExpand 3 (by decide) lv2t := hj25_d
      rw [← this]
      linear_combination lsExpand 3 (by decide) lu0_2 *
        (lsExpand 3 (by decide) lu0_2 ^ 2 + qPow 2 * lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lu1_2 +
          qPow 4 * lsExpand 3 (by decide) lu1_2 ^ 2) * hG_prod
    have hd := congrArg (lsDissect3 2) hmul
    have h2G : lsDissect3 2 (2 * G_chi) = 2 * lsDissect3 2 G_chi := by
      simpa only [Nat.cast_ofNat] using lsDissect3_ofNat_mul 2 2 G_chi
    rw [lsDissect3_expand3_mul, h2G] at hd
    have hq4 : qPow 2 * qPow 2 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
    have hq6 : qPow 2 * qPow 4 = qPow 6 := by rw [qPow_mul_qPow]; norm_num
    have hRHS : lsExpand 3 (by decide) lu0_2 * (lsExpand 3 (by decide) lv0 - qPow 2 * lsExpand 3 (by decide) lv2t) *
        (lsExpand 3 (by decide) lu0_2 ^ 2 + qPow 2 * lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lu1_2 +
          qPow 4 * lsExpand 3 (by decide) lu1_2 ^ 2) =
      qPow 0 * lsExpand 3 (by decide) (lu0_2 * lv0 * lu0_2 ^ 2) +
      qPow 2 * lsExpand 3 (by decide) (lu0_2 * lv0 * lu0_2 * lu1_2) +
      qPow 4 * lsExpand 3 (by decide) (lu0_2 * lv0 * lu1_2 ^ 2) -
      qPow 2 * lsExpand 3 (by decide) (lu0_2 * lv2t * lu0_2 ^ 2) -
      qPow 4 * lsExpand 3 (by decide) (lu0_2 * lv2t * lu0_2 * lu1_2) -
      qPow 6 * lsExpand 3 (by decide) (lu0_2 * lv2t * lu1_2 ^ 2) := by
      simp only [map_mul, map_pow, qPow_zero, one_mul]
      linear_combination -(lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lv2t *
        lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lu1_2) * hq4 -
        (lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lv2t * lsExpand 3 (by decide) lu1_2 ^ 2) * hq6
    rw [hRHS, lsDissect3_sub, lsDissect3_sub, lsDissect3_sub, lsDissect3_add, lsDissect3_add,
      hd_zero 0 (by simp), hd_2, hd_zero 4 (by simp), hd_2, hd_zero 4 (by simp), hd_zero 6 (by simp)] at hd
    linear_combination hd

/-- 3-dissection of `A_X` and `A_chi` in terms of `lctVal`! -/
private lemma lsDissect3_AX_Achi
    (A_X A_chi : LSQ)
    (hAX : jTheta 1 4 10 (by omega) ^ 2 * A_X =
      -(qPow 1 * toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10) * jTheta 1 2 10 (by omega)))
    (hAchi : jTheta 1 2 10 (by omega) ^ 2 * A_chi =
      -(toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10) * jTheta 1 4 10 (by omega))) :
    lsDissect3 2 A_X / lj210 = lpreA_0 * lt2 * (1 + lv2) * lctVal lqb (qPow 2 * lal) ∧
    lsDissect3 1 A_chi / lj410 = -(lpreA_0 * ((1 + lv2) / (lv2 * lt2)) * lctVal (qPow 2 * lal) lqb) := by
  -- Lift `eulerProdPow_5_mul_10_dissect3`, `fTheta_1_5_dissect3`, `fTheta_2_5_dissect3`, cubic norms!
  have hm510 := congrArg toLSQ eulerProdPow_5_mul_10_dissect3
  simp only [map_mul, map_add, toLSQ_X, toLSQ_X_pow, Nat.cast_ofNat, ← lsExpand_toLSQ 3 (by decide)] at hm510
  have hm0 : toLSQ m0_30 = lP p8_m0J := by
    simp only [m0_30, lP, p8_m0J, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
      toLSQ_E30_eq, qPow_nat0, Int.cast_one, one_mul, zpow_zero, mul_one]
  have hm1 : toLSQ m1_30 = qPow 1 * lP p8_m1J := by
    simp only [m1_30, lP, p8_m1J, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
      toLSQ_E30_eq, map_mul, map_neg, toLSQ_X_pow, show toLSQ (2 : ℤ⟦X⟧) = 2 from map_ofNat toLSQ 2,
      Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, zpow_zero, one_mul, mul_one]
    have hq3 : qPow 3 = qPow 1 * qPow 2 := by rw [qPow_mul_qPow]; norm_num
    rw [hq3]; ring
  have hm2 : toLSQ m2_30 = qPow 1 * lP p8_m2J := by
    simp only [m2_30, lP, p8_m2J, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
      toLSQ_E30_eq, map_mul, map_neg, toLSQ_X, qPow_nat0, Int.cast_neg, Int.cast_one, zpow_zero,
      one_mul, mul_one]; ring
  rw [hm0, hm1, hm2] at hm510
  have hj15_d := congrArg toLSQ fTheta_1_5_dissect3
  have hj25_d := congrArg toLSQ fTheta_2_5_dissect3
  simp only [map_sub, map_mul, toLSQ_X, toLSQ_X_pow, Nat.cast_ofNat, ← lsExpand_toLSQ 3 (by decide)] at hj15_d hj25_d
  have hj210_d : lj210 = lsExpand 3 (by decide) lu0_2 - qPow 2 * lsExpand 3 (by decide) lu1_2 := by
    have h := congrArg (lsExpand 2 (by decide)) hj15_d
    have ha : lsExpand 2 (by decide) lj15 = lj210 := by
      rw [lj15, lj210, lsExpand_toLSQ, show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp,
        fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)]
    have hc : ∀ f : ℤ⟦X⟧, lsExpand 2 (by decide) (lsExpand 3 (by decide) (toLSQ f)) =
        lsExpand 3 (by decide) (toLSQ (f.expand 2 (by decide))) := fun f ↦ by
      rw [lsExpand_toLSQ, lsExpand_toLSQ, lsExpand_toLSQ, expand_expand_ls 3 2, expand_expand_ls 2 3]
    simp only [map_sub, map_mul, lsExpand_qPow, Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num] at h
    rw [hc, hc] at h; exact ha.symm.trans h
  have hj410_d : lj410 = lsExpand 3 (by decide) lv0_2 - qPow 4 * lsExpand 3 (by decide) lv2t_2 := by
    have h := congrArg (lsExpand 2 (by decide)) hj25_d
    have ha : lsExpand 2 (by decide) lj25 = lj410 := by
      rw [lj25, lj410, lsExpand_toLSQ, fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)]
    have hc : ∀ f : ℤ⟦X⟧, lsExpand 2 (by decide) (lsExpand 3 (by decide) (toLSQ f)) =
        lsExpand 3 (by decide) (toLSQ (f.expand 2 (by decide))) := fun f ↦ by
      rw [lsExpand_toLSQ, lsExpand_toLSQ, lsExpand_toLSQ, expand_expand_ls 3 2, expand_expand_ls 2 3]
    simp only [map_sub, map_mul, lsExpand_qPow, Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] at h
    rw [hc, hc] at h; exact ha.symm.trans h
  have hnorm_u : (lu0_2 ^ 3 - qPow 2 * lu1_2 ^ 3) * lu0_2 = lj210 * lj410 ^ 3 := by
    have h := congrArg (lsExpand 2 (by decide) ∘ toLSQ) u0_cube_sub_X_u1_cube
    have ha : lsExpand 2 (by decide) lj15 = lj210 := by
      rw [lj15, lj210, lsExpand_toLSQ, show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp,
        fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)]
    have hb : lsExpand 2 (by decide) lj25 = lj410 := by
      rw [lj25, lj410, lsExpand_toLSQ, fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)]
    simp only [Function.comp_apply, map_mul, map_sub, map_pow, toLSQ_X, lsExpand_qPow,
      Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num] at h
    dsimp only [lj15, lj25] at ha hb; rw [ha, hb, lsExpand_toLSQ, lsExpand_toLSQ] at h; exact h
  have hnorm_v : (lv0_2 ^ 3 - qPow 4 * lv2t_2 ^ 3) * lv2t_2 = lj410 * lj210 ^ 3 := by
    have h := congrArg (lsExpand 2 (by decide) ∘ toLSQ) v0_cube_sub_X2_v2_cube
    have ha : lsExpand 2 (by decide) lj15 = lj210 := by
      rw [lj15, lj210, lsExpand_toLSQ, show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp,
        fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)]
    have hb : lsExpand 2 (by decide) lj25 = lj410 := by
      rw [lj25, lj410, lsExpand_toLSQ, fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)]
    simp only [Function.comp_apply, map_mul, map_sub, map_pow, toLSQ_X, qPow1_sq, lsExpand_qPow,
      Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] at h
    dsimp only [lj15, lj25] at ha hb; rw [ha, hb, lsExpand_toLSQ, lsExpand_toLSQ] at h; exact h
  have hd3_exp : ∀ (a0 a1 a2 b0 b1 b2 : LSQ),
      (lsExpand 3 (by decide) a0 + qPow 1 * lsExpand 3 (by decide) a1 + qPow 2 * lsExpand 3 (by decide) a2) *
      (lsExpand 3 (by decide) b0 + qPow 1 * lsExpand 3 (by decide) b1 + qPow 2 * lsExpand 3 (by decide) b2) =
      lsExpand 3 (by decide) (a0 * b0 + qPow 1 * (a1 * b2 + a2 * b1)) +
      qPow 1 * lsExpand 3 (by decide) (a0 * b1 + a1 * b0 + qPow 1 * (a2 * b2)) +
      qPow 2 * lsExpand 3 (by decide) (a0 * b2 + a1 * b1 + a2 * b0) := by
    intro a0 a1 a2 b0 b1 b2
    simp only [map_add, map_mul, lsExpand_qPow, Nat.cast_ofNat, show (3 : ℤ) * 1 = 3 by norm_num]
    have h2 : qPow 1 * qPow 1 = qPow 2 := by rw [qPow_mul_qPow]; norm_num
    have h3 : qPow 1 * qPow 2 = qPow 3 := by rw [qPow_mul_qPow]; norm_num
    have h4 : qPow 2 * qPow 2 = qPow 1 * qPow 3 := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
    linear_combination (lsExpand 3 (by decide) a1 * lsExpand 3 (by decide) b1) * h2 +
      (lsExpand 3 (by decide) a1 * lsExpand 3 (by decide) b2 + lsExpand 3 (by decide) a2 * lsExpand 3 (by decide) b1) * h3 +
      (lsExpand 3 (by decide) a2 * lsExpand 3 (by decide) b2) * h4
  have hd3_mul_2 : ∀ (a0 a1 a2 b0 b1 b2 : LSQ),
      lsDissect3 2
        ((lsExpand 3 (by decide) a0 + qPow 1 * lsExpand 3 (by decide) a1 + qPow 2 * lsExpand 3 (by decide) a2) *
         (lsExpand 3 (by decide) b0 + qPow 1 * lsExpand 3 (by decide) b1 + qPow 2 * lsExpand 3 (by decide) b2)) =
      a0 * b2 + a1 * b1 + a2 * b0 := by
    intro a0 a1 a2 b0 b1 b2
    rw [hd3_exp, lsDissect3_add, lsDissect3_add, lsDissect3_qPow_mul, lsDissect3_qPow_mul,
      lsDissect3_expand3_eq_zero (by decide), show (2 : ℤ) - 1 = 1 by norm_num,
      lsDissect3_expand3_eq_zero (by decide), show (2 : ℤ) - 2 = 0 by norm_num,
      lsDissect3_expand3_zero]; ring
  have hd3_mul_1 : ∀ (a0 a1 a2 b0 b1 b2 : LSQ),
      lsDissect3 1
        ((lsExpand 3 (by decide) a0 + qPow 1 * lsExpand 3 (by decide) a1 + qPow 2 * lsExpand 3 (by decide) a2) *
         (lsExpand 3 (by decide) b0 + qPow 1 * lsExpand 3 (by decide) b1 + qPow 2 * lsExpand 3 (by decide) b2)) =
      a0 * b1 + a1 * b0 + qPow 1 * (a2 * b2) := by
    intro a0 a1 a2 b0 b1 b2
    rw [hd3_exp, lsDissect3_add, lsDissect3_add, lsDissect3_qPow_mul, lsDissect3_qPow_mul,
      lsDissect3_expand3_eq_zero (by decide), show (1 : ℤ) - 1 = 0 by norm_num,
      lsDissect3_expand3_zero, show (1 : ℤ) - 2 = 2 + 3 * (-1) by norm_num,
      lsDissect3_shift, lsDissect3_expand3_eq_zero (by decide)]; ring
  have hpre := preA_fac_both
  constructor
  · -- `A_X`: multiply by `lsExpand 3 (lj410^2 * lj210^6)` and take `lsDissect3 2`!
    rw [← hpre.1]
    have hmul : lsExpand 3 (by decide) (lj410 ^ 2 * lj210 ^ 6) * A_X =
        -(qPow 1 * (lsExpand 3 (by decide) (lP p8_m0J) + qPow 1 * lsExpand 3 (by decide) (qPow 1 * lP p8_m1J) +
            qPow 2 * lsExpand 3 (by decide) (qPow 1 * lP p8_m2J)) *
          (lsExpand 3 (by decide) lu0_2 - qPow 2 * lsExpand 3 (by decide) lu1_2) *
          (lsExpand 3 (by decide) lv2t_2 ^ 2 *
            (lsExpand 3 (by decide) lv0_2 ^ 2 + qPow 4 * lsExpand 3 (by decide) lv0_2 * lsExpand 3 (by decide) lv2t_2 +
              qPow 8 * lsExpand 3 (by decide) lv2t_2 ^ 2) ^ 2)) := by
      have hn3 := congrArg (fun x : LSQ ↦ lsExpand 3 (by decide) (x ^ 2)) hnorm_v
      simp only [map_mul, map_sub, map_pow, lsExpand_qPow, Nat.cast_ofNat, show (3 : ℤ) * 4 = 12 by norm_num] at hn3
      have hfac : lsExpand 3 (by decide) lv0_2 ^ 3 - qPow 12 * lsExpand 3 (by decide) lv2t_2 ^ 3 =
          lj410 * (lsExpand 3 (by decide) lv0_2 ^ 2 + qPow 4 * lsExpand 3 (by decide) lv0_2 * lsExpand 3 (by decide) lv2t_2 +
            qPow 8 * lsExpand 3 (by decide) lv2t_2 ^ 2) := by
        rw [hj410_d]
        have h8 : qPow 4 ^ 2 = qPow 8 := by rw [sq, qPow_mul_qPow]; norm_num
        have h12 : qPow 4 * qPow 8 = qPow 12 := by rw [qPow_mul_qPow]; norm_num
        linear_combination lsExpand 3 (by decide) lv0_2 * lsExpand 3 (by decide) lv2t_2 ^ 2 * h8 +
          lsExpand 3 (by decide) lv2t_2 ^ 3 * h12
      have hAX' : lj410 ^ 2 * A_X = -(qPow 1 * (toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10)) * lj210) := by
        have h2 : jTheta 1 2 10 (by omega) = lj210 := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
        have h4 : jTheta 1 4 10 (by omega) = lj410 := jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
        rw [← h2, ← h4]; linear_combination hAX
      have h1 : lsExpand 3 (by decide) (lj410 ^ 2 * lj210 ^ 6) =
          lj410 ^ 2 * (lsExpand 3 (by decide) lv2t_2 ^ 2 *
            (lsExpand 3 (by decide) lv0_2 ^ 2 + qPow 4 * lsExpand 3 (by decide) lv0_2 * lsExpand 3 (by decide) lv2t_2 +
              qPow 8 * lsExpand 3 (by decide) lv2t_2 ^ 2) ^ 2) := by
        have h2 : (lj410 * lj210 ^ 3) ^ 2 = lj410 ^ 2 * lj210 ^ 6 := by ring
        rw [← h2, map_pow, map_mul, map_pow, ← hn3, hfac]; ring
      rw [h1, ← hm510, ← hj210_d]
      linear_combination (lsExpand 3 (by decide) lv2t_2 ^ 2 *
        (lsExpand 3 (by decide) lv0_2 ^ 2 + qPow 4 * lsExpand 3 (by decide) lv0_2 * lsExpand 3 (by decide) lv2t_2 +
          qPow 8 * lsExpand 3 (by decide) lv2t_2 ^ 2) ^ 2) * hAX'
    -- Rewrite RHS into `(a0 + q a1 + q^2 a2) * (b0 + q b1 + q^2 b2)` and apply `hd3_mul_2`!
    have hfac1 : -(qPow 1 * (lsExpand 3 (by decide) (lP p8_m0J) + qPow 1 * lsExpand 3 (by decide) (qPow 1 * lP p8_m1J) +
            qPow 2 * lsExpand 3 (by decide) (qPow 1 * lP p8_m2J)) *
          (lsExpand 3 (by decide) lu0_2 - qPow 2 * lsExpand 3 (by decide) lu1_2)) =
        lsExpand 3 (by decide) (-(qPow 2 * lP p8_m2J * lu0_2 - qPow 1 * lP p8_m0J * lu1_2)) +
        qPow 1 * lsExpand 3 (by decide) (-(lP p8_m0J * lu0_2 - qPow 2 * lP p8_m1J * lu1_2)) +
        qPow 2 * lsExpand 3 (by decide) (-(qPow 1 * lP p8_m1J * lu0_2 - qPow 2 * lP p8_m2J * lu1_2)) := by
      simp only [map_neg, map_sub, map_mul, lsExpand_qPow, Nat.cast_ofNat, show (3 : ℤ) * 1 = 3 by norm_num,
        show (3 : ℤ) * 2 = 6 by norm_num]
      have h2 : qPow 1 * qPow 1 = qPow 2 := by rw [qPow_mul_qPow]; norm_num
      have h3 : qPow 1 * qPow 2 = qPow 3 := by rw [qPow_mul_qPow]; norm_num
      have h6 : qPow 1 * qPow 2 * qPow 3 = qPow 6 := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
      have h7 : qPow 1 * qPow 1 * qPow 2 * qPow 3 = qPow 1 * qPow 6 := by rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; norm_num
      have h8 : qPow 1 * qPow 2 * qPow 2 * qPow 3 = qPow 2 * qPow 6 := by rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; norm_num
      set M0 := lsExpand 3 (by decide) (lP p8_m0J)
      set M1 := lsExpand 3 (by decide) (lP p8_m1J)
      set M2 := lsExpand 3 (by decide) (lP p8_m2J)
      set U0 := lsExpand 3 (by decide) lu0_2
      set U1 := lsExpand 3 (by decide) lu1_2
      linear_combination -(M1 * U0 * qPow 3) * h2 + (M0 * U1) * h3 - (M2 * U0) * h6 +
        (M1 * U1) * h7 + (M2 * U1) * h8
    have hfac2 : lsExpand 3 (by decide) lv2t_2 ^ 2 *
        (lsExpand 3 (by decide) lv0_2 ^ 2 + qPow 4 * lsExpand 3 (by decide) lv0_2 * lsExpand 3 (by decide) lv2t_2 +
          qPow 8 * lsExpand 3 (by decide) lv2t_2 ^ 2) ^ 2 =
        lsExpand 3 (by decide) (lv2t_2 ^ 2 * (lv0_2 ^ 4 + 2 * qPow 4 * lv0_2 * lv2t_2 ^ 3)) +
        qPow 1 * lsExpand 3 (by decide) (lv2t_2 ^ 2 * (2 * qPow 1 * lv0_2 ^ 3 * lv2t_2 + qPow 5 * lv2t_2 ^ 4)) +
        qPow 2 * lsExpand 3 (by decide) (lv2t_2 ^ 2 * (3 * qPow 2 * lv0_2 ^ 2 * lv2t_2 ^ 2)) := by
      simp only [map_add, map_mul, map_pow, map_ofNat, lsExpand_qPow, Nat.cast_ofNat,
        show (3 : ℤ) * 1 = 3 by norm_num, show (3 : ℤ) * 2 = 6 by norm_num,
        show (3 : ℤ) * 4 = 12 by norm_num, show (3 : ℤ) * 5 = 15 by norm_num]
      have h4 : qPow 1 * qPow 3 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
      have h8a : qPow 4 ^ 2 = qPow 8 := by rw [sq, qPow_mul_qPow]; norm_num
      have h8b : qPow 2 * qPow 6 = qPow 8 := by rw [qPow_mul_qPow]; norm_num
      have h12 : qPow 4 * qPow 8 = qPow 12 := by rw [qPow_mul_qPow]; norm_num
      have h16 : qPow 8 ^ 2 = qPow 1 * qPow 15 := by rw [sq, qPow_mul_qPow, qPow_mul_qPow]; norm_num
      set V0 := lsExpand 3 (by decide) lv0_2
      set V2 := lsExpand 3 (by decide) lv2t_2
      linear_combination -(2 * V0 ^ 3 * V2 ^ 3) * h4 + (V0 ^ 2 * V2 ^ 4) * h8a -
        (3 * V0 ^ 2 * V2 ^ 4) * h8b + (2 * V0 * V2 ^ 5) * h12 + V2 ^ 6 * h16
    have hd := congrArg (lsDissect3 2) hmul
    rw [lsDissect3_expand3_mul, neg_mul_eq_neg_mul, hfac1, hfac2, hd3_mul_2] at hd
    have hq2 : qPow 2 = qPow 1 ^ 2 := qPow1_sq.symm
    have hq3 : qPow 3 = qPow 1 ^ 3 := by rw [pow_three, qPow_mul_qPow, qPow_mul_qPow]; norm_num
    have hq4 : qPow 4 = qPow 1 ^ 4 := qPow1_pow4.symm
    have hq5 : qPow 5 = qPow 1 ^ 5 := by rw [pow_succ, qPow1_pow4, qPow_mul_qPow]; norm_num
    rw [lctVal, lqb, lal]
    set M0 := lP p8_m0J; set M1 := lP p8_m1J; set M2 := lP p8_m2J
    have hu := lu0_2_ne; have hv := lv2t_2_ne
    have hj4 := lj410_ne; have hj2 := lj210_ne
    have hmul_eq : lj410 ^ 2 * lj210 ^ 7 * (lsDissect3 2 A_X / lj210) =
        lj410 ^ 2 * lj210 ^ 6 * lsDissect3 2 A_X := by field_simp
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hj4) (pow_ne_zero 7 hj2))
    rw [hmul_eq, hd]
    have hR : lj410 ^ 2 * lj210 ^ 7 *
        (lu0_2 * lv2t_2 ^ 6 / (lj410 ^ 2 * lj210 ^ 7) *
          -((qPow 1 * M0 - qPow 1 * M1 * (qPow 2 * (lu1_2 / lu0_2))) * (2 * (lv0_2 / lv2t_2) ^ 3 + qPow 4) +
            (qPow 1 * M1 - M2 * (qPow 2 * (lu1_2 / lu0_2))) * ((lv0_2 / lv2t_2) ^ 4 + 2 * qPow 4 * (lv0_2 / lv2t_2)) +
            (qPow 3 * M2 - M0 * (qPow 2 * (lu1_2 / lu0_2))) * (3 * qPow 1 * (lv0_2 / lv2t_2) ^ 2))) =
        -(lu0_2 * lv2t_2 ^ 6 *
          ((qPow 1 * M0 - qPow 1 * M1 * (qPow 2 * (lu1_2 / lu0_2))) * (2 * (lv0_2 / lv2t_2) ^ 3 + qPow 4) +
            (qPow 1 * M1 - M2 * (qPow 2 * (lu1_2 / lu0_2))) * ((lv0_2 / lv2t_2) ^ 4 + 2 * qPow 4 * (lv0_2 / lv2t_2)) +
            (qPow 3 * M2 - M0 * (qPow 2 * (lu1_2 / lu0_2))) * (3 * qPow 1 * (lv0_2 / lv2t_2) ^ 2))) := by
      field_simp
    rw [hR]
    field_simp
    rw [hq2, hq3, hq4, hq5]
    ring
  · -- `A_chi`: multiply by `lsExpand 3 (lj210^2 * lj410^6)` and take `lsDissect3 1`!
    have hpre_c : lpreA_0 * ((1 + lv2) / (lv2 * lt2)) =
        lv2t_2 * lu0_2 ^ 6 / (qPow 4 * lj210 ^ 2 * lj410 ^ 7) := by
      have hq4 := qPow_ne_zero 4
      have hdn : lj210 ^ 2 * lj410 ^ 7 ≠ 0 := mul_ne_zero (pow_ne_zero 2 lj210_ne) (pow_ne_zero 7 lj410_ne)
      have h2 := hpre.2
      field_simp at h2 ⊢; linear_combination -h2
    rw [hpre_c]
    have hmul : lsExpand 3 (by decide) (lj210 ^ 2 * lj410 ^ 6) * A_chi =
        -((lsExpand 3 (by decide) (lP p8_m0J) + qPow 1 * lsExpand 3 (by decide) (qPow 1 * lP p8_m1J) +
            qPow 2 * lsExpand 3 (by decide) (qPow 1 * lP p8_m2J)) *
          (lsExpand 3 (by decide) lv0_2 - qPow 4 * lsExpand 3 (by decide) lv2t_2) *
          (lsExpand 3 (by decide) lu0_2 ^ 2 *
            (lsExpand 3 (by decide) lu0_2 ^ 2 + qPow 2 * lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lu1_2 +
              qPow 4 * lsExpand 3 (by decide) lu1_2 ^ 2) ^ 2)) := by
      have hn3 := congrArg (fun x : LSQ ↦ lsExpand 3 (by decide) (x ^ 2)) hnorm_u
      simp only [map_mul, map_sub, map_pow, lsExpand_qPow, Nat.cast_ofNat, show (3 : ℤ) * 2 = 6 by norm_num] at hn3
      have hfac : lsExpand 3 (by decide) lu0_2 ^ 3 - qPow 6 * lsExpand 3 (by decide) lu1_2 ^ 3 =
          lj210 * (lsExpand 3 (by decide) lu0_2 ^ 2 + qPow 2 * lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lu1_2 +
            qPow 4 * lsExpand 3 (by decide) lu1_2 ^ 2) := by
        rw [hj210_d]
        have h4 : qPow 2 ^ 2 = qPow 4 := by rw [sq, qPow_mul_qPow]; norm_num
        have h6 : qPow 2 * qPow 4 = qPow 6 := by rw [qPow_mul_qPow]; norm_num
        linear_combination lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lu1_2 ^ 2 * h4 +
          lsExpand 3 (by decide) lu1_2 ^ 3 * h6
      have hAchi' : lj210 ^ 2 * A_chi = -(toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10) * lj410) := by
        have h2 : jTheta 1 2 10 (by omega) = lj210 := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
        have h4 : jTheta 1 4 10 (by omega) = lj410 := jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
        rw [← h2, ← h4]; exact hAchi
      have h1 : lsExpand 3 (by decide) (lj210 ^ 2 * lj410 ^ 6) =
          lj210 ^ 2 * (lsExpand 3 (by decide) lu0_2 ^ 2 *
            (lsExpand 3 (by decide) lu0_2 ^ 2 + qPow 2 * lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lu1_2 +
              qPow 4 * lsExpand 3 (by decide) lu1_2 ^ 2) ^ 2) := by
        have h2 : (lj210 * lj410 ^ 3) ^ 2 = lj210 ^ 2 * lj410 ^ 6 := by ring
        rw [← h2, map_pow, map_mul, map_pow, ← hn3, hfac]; ring
      rw [h1, ← hm510, ← hj410_d]
      linear_combination (lsExpand 3 (by decide) lu0_2 ^ 2 *
        (lsExpand 3 (by decide) lu0_2 ^ 2 + qPow 2 * lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lu1_2 +
          qPow 4 * lsExpand 3 (by decide) lu1_2 ^ 2) ^ 2) * hAchi'
    have hfac1 : -((lsExpand 3 (by decide) (lP p8_m0J) + qPow 1 * lsExpand 3 (by decide) (qPow 1 * lP p8_m1J) +
            qPow 2 * lsExpand 3 (by decide) (qPow 1 * lP p8_m2J)) *
          (lsExpand 3 (by decide) lv0_2 - qPow 4 * lsExpand 3 (by decide) lv2t_2)) =
        lsExpand 3 (by decide) (-(lP p8_m0J * lv0_2 - qPow 3 * lP p8_m2J * lv2t_2)) +
        qPow 1 * lsExpand 3 (by decide) (-(qPow 1 * lP p8_m1J * lv0_2 - qPow 1 * lP p8_m0J * lv2t_2)) +
        qPow 2 * lsExpand 3 (by decide) (-(qPow 1 * lP p8_m2J * lv0_2 - qPow 2 * lP p8_m1J * lv2t_2)) := by
      simp only [map_neg, map_sub, map_mul, lsExpand_qPow, Nat.cast_ofNat, show (3 : ℤ) * 1 = 3 by norm_num,
        show (3 : ℤ) * 2 = 6 by norm_num, show (3 : ℤ) * 3 = 9 by norm_num]
      have h4 : qPow 1 * qPow 3 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
      have h8 : qPow 1 * qPow 3 * qPow 4 = qPow 2 * qPow 6 := by rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; norm_num
      have h9 : qPow 2 * qPow 3 * qPow 4 = qPow 9 := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
      set M0 := lsExpand 3 (by decide) (lP p8_m0J)
      set M1 := lsExpand 3 (by decide) (lP p8_m1J)
      set M2 := lsExpand 3 (by decide) (lP p8_m2J)
      set V0 := lsExpand 3 (by decide) lv0_2
      set V2 := lsExpand 3 (by decide) lv2t_2
      linear_combination -(M0 * V2) * h4 + (M1 * V2) * h8 + (M2 * V2) * h9
    have hfac2 : lsExpand 3 (by decide) lu0_2 ^ 2 *
        (lsExpand 3 (by decide) lu0_2 ^ 2 + qPow 2 * lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) lu1_2 +
          qPow 4 * lsExpand 3 (by decide) lu1_2 ^ 2) ^ 2 =
        lsExpand 3 (by decide) (lu0_2 ^ 2 * (lu0_2 ^ 4 + 2 * qPow 2 * lu0_2 * lu1_2 ^ 3)) +
        qPow 1 * lsExpand 3 (by decide) (lu0_2 ^ 2 * (3 * qPow 1 * lu0_2 ^ 2 * lu1_2 ^ 2)) +
        qPow 2 * lsExpand 3 (by decide) (lu0_2 ^ 2 * (2 * lu0_2 ^ 3 * lu1_2 + qPow 2 * lu1_2 ^ 4)) := by
      simp only [map_add, map_mul, map_pow, map_ofNat, lsExpand_qPow, Nat.cast_ofNat,
        show (3 : ℤ) * 1 = 3 by norm_num, show (3 : ℤ) * 2 = 6 by norm_num]
      have h4a : qPow 2 ^ 2 = qPow 4 := by rw [sq, qPow_mul_qPow]; norm_num
      have h4b : qPow 1 * qPow 3 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
      have h6 : qPow 2 * qPow 4 = qPow 6 := by rw [qPow_mul_qPow]; norm_num
      have h8 : qPow 4 ^ 2 = qPow 2 * qPow 6 := by rw [sq, qPow_mul_qPow, qPow_mul_qPow]; norm_num
      set U0 := lsExpand 3 (by decide) lu0_2
      set U1 := lsExpand 3 (by decide) lu1_2
      linear_combination (U0 ^ 4 * U1 ^ 2) * h4a - (3 * U0 ^ 4 * U1 ^ 2) * h4b +
        (2 * U0 ^ 3 * U1 ^ 3) * h6 + (U0 ^ 2 * U1 ^ 4) * h8
    have hd := congrArg (lsDissect3 1) hmul
    rw [lsDissect3_expand3_mul, neg_mul_eq_neg_mul, hfac1, hfac2, hd3_mul_1] at hd
    rw [lctVal, lqb, lal]
    set M0 := lP p8_m0J; set M1 := lP p8_m1J; set M2 := lP p8_m2J
    have hu := lu0_2_ne; have hv := lv2t_2_ne
    have hq4 := qPow_ne_zero 4; have hj4 := lj410_ne; have hj2 := lj210_ne
    have hdn : qPow 4 * lj210 ^ 2 * lj410 ^ 7 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hq4 (pow_ne_zero 2 hj2)) (pow_ne_zero 7 hj4)
    have hq2 : qPow 2 = qPow 1 ^ 2 := qPow1_sq.symm
    have hq3 : qPow 3 = qPow 1 ^ 3 := by rw [pow_three, qPow_mul_qPow, qPow_mul_qPow]; norm_num
    have hq4 : qPow 4 = qPow 1 ^ 4 := qPow1_pow4.symm
    have hmul_eq : qPow 4 * lj210 ^ 2 * lj410 ^ 7 * (lsDissect3 1 A_chi / lj410) =
        qPow 4 * (lj210 ^ 2 * lj410 ^ 6 * lsDissect3 1 A_chi) := by field_simp
    apply mul_left_cancel₀ hdn
    rw [hmul_eq, hd]
    have hR : qPow 4 * lj210 ^ 2 * lj410 ^ 7 *
        (-(lv2t_2 * lu0_2 ^ 6 / (qPow 4 * lj210 ^ 2 * lj410 ^ 7) *
          -((qPow 1 * M0 - qPow 1 * M1 * (lv0_2 / lv2t_2)) * (2 * (qPow 2 * (lu1_2 / lu0_2)) ^ 3 + qPow 4) +
            (qPow 1 * M1 - M2 * (lv0_2 / lv2t_2)) * ((qPow 2 * (lu1_2 / lu0_2)) ^ 4 + 2 * qPow 4 * (qPow 2 * (lu1_2 / lu0_2))) +
            (qPow 3 * M2 - M0 * (lv0_2 / lv2t_2)) * (3 * qPow 1 * (qPow 2 * (lu1_2 / lu0_2)) ^ 2)))) =
        lv2t_2 * lu0_2 ^ 6 *
          ((qPow 1 * M0 - qPow 1 * M1 * (lv0_2 / lv2t_2)) * (2 * (qPow 2 * (lu1_2 / lu0_2)) ^ 3 + qPow 4) +
            (qPow 1 * M1 - M2 * (lv0_2 / lv2t_2)) * ((qPow 2 * (lu1_2 / lu0_2)) ^ 4 + 2 * qPow 4 * (qPow 2 * (lu1_2 / lu0_2))) +
            (qPow 3 * M2 - M0 * (lv0_2 / lv2t_2)) * (3 * qPow 1 * (qPow 2 * (lu1_2 / lu0_2)) ^ 2)) := by
      field_simp
    rw [hR]
    field_simp
    rw [hq2, hq3, hq4]
    ring

/-- `lP p8_E4 = jTheta (-1) 0 3 * J₁ / (jTheta (-1) 0 1 * J₂)`. -/
private lemma lE4_eq_psi_ratio :
    jTheta (-1) 0 1 (by omega) * lJ 2 * lP p8_E4 = jTheta (-1) 0 3 (by omega) * lJ 1 := by
  have h1 : jTheta (-1) 0 1 (by omega) = 2 * lJ 2 ^ 2 / lJ 1 := by
    have hψ1 : jTheta (-1) 0 1 (by omega) = 2 * toLSQ (ramanujanPsi ℤ) := by
      have := jTheta_psi (k := 1) (by decide)
      simpa only [PowerSeries.expand_one, AlgHom.id_apply, Nat.cast_one] using this
    have hp := congrArg toLSQ (ramanujanPsi_mul_eulerProd ℤ)
    simp only [map_mul, map_pow, ← eulerProdPow_one] at hp
    rw [hψ1]; have hne := lJ_ne 1 (by decide); dsimp only [lJ] at hp hne ⊢
    field_simp; linear_combination 2 * hp
  have h3 : jTheta (-1) 0 3 (by omega) = 2 * lJ 6 ^ 2 / lJ 3 := by
    have h := congrArg (lsExpand 3 (by decide)) h1
    have hψ3 : lsExpand 3 (by decide) (jTheta (-1) 0 1 (by omega)) = jTheta (-1) 0 3 (by omega) := by
      have h1' : jTheta (-1) 0 1 (by omega) = 2 * toLSQ (ramanujanPsi ℤ) := by
        have := jTheta_psi (k := 1) (by decide)
        simpa only [PowerSeries.expand_one, AlgHom.id_apply, Nat.cast_one] using this
      have h3' : jTheta (-1) 0 3 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) := by
        simpa only [Nat.cast_ofNat] using jTheta_psi (k := 3) (by decide)
      rw [h1', h3', map_mul, map_ofNat, lsExpand_toLSQ]
    have he1 : lsExpand 3 (by decide) (lJ 1) = lJ 3 := by
      rw [lJ, lJ, lsExpand_toLSQ, expand_eulerProdPow ℤ (m := 1) (n := 3) (by decide) (by decide)]
    have he2 : lsExpand 3 (by decide) (lJ 2) = lJ 6 := by
      rw [lJ, lJ, lsExpand_toLSQ, expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide)]
    simpa only [map_div₀, map_mul, map_pow, map_ofNat, hψ3, he1, he2] using h
  rw [h1, h3]
  simp only [lP, p8_E4, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
    qPow_nat0, Int.cast_one, one_mul, zpow_neg, zpow_ofNat, lJ]
  have h1ne := lJ_ne 1 (by decide); have h2ne := lJ_ne 2 (by decide); have h3ne := lJ_ne 3 (by decide)
  dsimp only [lJ] at h1ne h2ne h3ne
  field_simp

/-- Catalog ID: LN_p009_mt10_04 -/
theorem LN_p009_mt10_04 (R : Type*) [CommRing R] : LN_p009_mt10_04_statement R := by
  refine LN_p009_mt10_04_of_lsDissect3 R ?_
  set A_X : LSQ := -(qPow 1 * lJ 5 * lJ 10 * lj210) / lj410 ^ 2
  set G_X : LSQ := jTheta 1 1 10 (by omega) / jTheta (-1) 0 5 (by omega)
  have hAX : jTheta 1 4 10 (by omega) ^ 2 * A_X =
      -(qPow 1 * toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10) * jTheta 1 2 10 (by omega)) := by
    have h2 : jTheta 1 2 10 (by omega) = lj210 := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
    have h4 : jTheta 1 4 10 (by omega) = lj410 := jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
    rw [h2, h4]; exact mul_div_cancel₀ _ (pow_ne_zero 2 lj410_ne)
  have hGX : jTheta (-1) 0 5 (by omega) * G_X = jTheta 1 1 10 (by omega) :=
    mul_div_cancel₀ _ (jTheta_ne_zero (by norm_num) 0 (by omega) (by omega))
  have hdis := lsDissect3_X10_eq_theta A_X G_X hAX hGX
  have hψ15 : jTheta (-1) 0 15 (by omega) = 2 * lJ 30 ^ 2 / lJ 15 := by
    have h15' : jTheta (-1) 0 15 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 15 (by decide)) := by
      simpa only [Nat.cast_ofNat] using jTheta_psi (k := 15) (by decide)
    rw [h15']
    have hp := congrArg (PowerSeries.expand 15 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    simp only [map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (k := 15) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 15) (by decide) (by decide)] at hp
    have hpl := congrArg toLSQ hp
    simp only [map_mul, map_pow] at hpl
    have h15ne := lJ_ne 15 (by decide); dsimp only [lJ] at h15ne ⊢
    field_simp; linear_combination 2 * hpl
  have hj25_eq : jTheta 1 2 5 (by omega) = lj25 := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
  have hj210_eq : jTheta 1 2 10 (by omega) = lj210 := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
  have hFE_eq : -(4 * qPow (-1) * lJ 5 ^ 2 * lJ 10 * lsDissect3 2 G_X) / (lj25 * jTheta (-1) 0 15 (by omega) * lj210) =
      lFE_X := by
    have hG2 := (lsDissect3_GX_Gchi G_X (jTheta 1 3 10 (by omega) / jTheta (-1) 0 5 (by omega)) hGX
      (mul_div_cancel₀ _ (jTheta_ne_zero (by norm_num) 0 (by omega) (by omega)))).1
    have hpreE := preE_fac_both.1
    have hFE_alt : lFE_X = -(lpreE_J * (1 + lv2) * lF2_X) * lT1_X := by rw [lFE_X]; ring
    rw [hψ15, hFE_alt, ← hpreE, lT1_X, la1, lqb]
    have hq_inv : qPow (-1) * qPow 1 = 1 := by rw [qPow_mul_qPow]; simp [qPow_zero]
    have h15 := lJ_ne 15 (by decide); have h30 := lJ_ne 30 (by decide)
    have hu := lu0_ne; have hv2 := lv2t_2_ne
    have hj4 := lj410_ne; have hj2 := lj210_ne; have hj25 := lj25_ne
    have h2ne : (2 : LSQ) ≠ 0 := by simpa only [Nat.cast_ofNat] using lsq_nat_ne 2 (by decide)
    have hdn : (lj25 * (2 * lJ 30 ^ 2) * lj210) * (lj410 * lj210 ^ 3 * lu0 * lv2t_2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hj25 (mul_ne_zero h2ne (pow_ne_zero 2 h30))) hj2)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hj4 (pow_ne_zero 3 hj2)) hu) hv2)
    apply mul_left_cancel₀ hdn
    have hL : (lj25 * (2 * lJ 30 ^ 2) * lj210) * (lj410 * lj210 ^ 3 * lu0 * lv2t_2) *
        (-(4 * qPow (-1) * lJ 5 ^ 2 * lJ 10 * lsDissect3 2 G_X) / (lj25 * (2 * lJ 30 ^ 2 / lJ 15) * lj210)) =
        -(4 * qPow (-1) * lJ 5 ^ 2 * lJ 10 * lJ 15 * lsDissect3 2 G_X * lj410 * lj210 ^ 3 * lu0 * lv2t_2) := by
      field_simp
    have hR : (lj25 * (2 * lJ 30 ^ 2) * lj210) * (lj410 * lj210 ^ 3 * lu0 * lv2t_2) *
        (-(lJ 5 ^ 2 * lJ 10 * lJ 15 / lJ 30 ^ 2 * (lu0 * lv2t_2 ^ 3) / (lj25 * lj410 * lj210 ^ 4)) *
          (qPow 1 - lu1 / lu0 * (lv0_2 / lv2t_2))) =
        -(2 * lJ 5 ^ 2 * lJ 10 * lJ 15 * lu0 * lv2t_2 ^ 3 * (qPow 1 * lu0 * lv2t_2 - lu1 * lv0_2)) := by
      field_simp
    rw [hL, hR]
    calc -(4 * qPow (-1) * lJ 5 ^ 2 * lJ 10 * lJ 15 * lsDissect3 2 G_X * lj410 * lj210 ^ 3 * lu0 * lv2t_2)
        = -(2 * qPow (-1) * lJ 5 ^ 2 * lJ 10 * lJ 15 * lu0 * lv2t_2 *
            (2 * lsDissect3 2 G_X * lj410 * lj210 ^ 3)) := by ring
      _ = -(2 * (qPow (-1) * qPow 1) * lJ 5 ^ 2 * lJ 10 * lJ 15 * lu0 * lv2t_2 ^ 3 *
            (qPow 1 * lu0 * lv2t_2 - lu1 * lv0_2)) := by rw [hG2]; ring
      _ = _ := by rw [hq_inv]; ring
  have hFA_eq : lsDissect3 2 A_X / lj210 = lpreA_0 * lt2 * (1 + lv2) * lctVal lqb (qPow 2 * lal) :=
    (lsDissect3_AX_Achi A_X (-(lJ 5 * lJ 10 * lj410) / lj210 ^ 2) hAX
      (by have h2 : jTheta 1 2 10 (by omega) = lj210 := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
          have h4 : jTheta 1 4 10 (by omega) = lj410 := jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
          rw [h2, h4]; exact mul_div_cancel₀ _ (pow_ne_zero 2 lj210_ne))).1
  have hsum_E4 : lsDissect3 2 A_X / lj210 + lFE_X = lP p8_E4 := by
    rw [hFA_eq]
    have hne : 450 * lP p8_M4 * lxi2 ≠ 0 := mul_ne_zero (mul_ne_zero (lsq_nat_ne 450 (by decide)) lM4_ne) lxi2_ne
    apply mul_left_cancel₀ hne
    linear_combination step6_FA.1 + step5_FE.1
  have hdis_X : lsDissect3 2 (toLSQ (X10 ℤ)) = lP p8_E4 * lj210 := by
    have h1 : lsDissect3 2 (toLSQ (X10 ℤ)) / lj210 = lsDissect3 2 A_X / lj210 + lFE_X := by
      rw [← hFE_eq]
      rw [hj25_eq] at hdis
      have hj2 := lj210_ne; have hj25 := lj25_ne
      have hψ : jTheta (-1) 0 15 (by omega) ≠ 0 := jTheta_ne_zero (by norm_num) 0 (by omega) (by omega)
      field_simp; dsimp only [lJ]; linear_combination hdis
    rw [hsum_E4] at h1
    have hj2 := lj210_ne
    field_simp at h1; linear_combination h1
  rw [hj210_eq, hdis_X]
  have hE4 := lE4_eq_psi_ratio
  dsimp only [lJ] at hE4 ⊢
  linear_combination lj210 * hE4

/-- Corrected 10th-order mock theta identity (3) (`LN_p009_mt10_03_corrected`) over any commutative ring `R`. -/
theorem LN_p009_mt10_03_corrected (R : Type*) [CommRing R] : LN_p009_mt10_03_corrected_statement R := by
  refine LN_p009_mt10_03_corrected_of_lsDissect3 R ?_
  set A_chi : LSQ := -(lJ 5 * lJ 10 * lj410) / lj210 ^ 2
  set G_chi : LSQ := jTheta 1 3 10 (by omega) / jTheta (-1) 0 5 (by omega)
  have hAchi : jTheta 1 2 10 (by omega) ^ 2 * A_chi =
      -(toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10) * jTheta 1 4 10 (by omega)) := by
    have h2 : jTheta 1 2 10 (by omega) = lj210 := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
    have h4 : jTheta 1 4 10 (by omega) = lj410 := jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
    rw [h2, h4]; exact mul_div_cancel₀ _ (pow_ne_zero 2 lj210_ne)
  have hGchi : jTheta (-1) 0 5 (by omega) * G_chi = jTheta 1 3 10 (by omega) :=
    mul_div_cancel₀ _ (jTheta_ne_zero (by norm_num) 0 (by omega) (by omega))
  have hdis := lsDissect3_chi10_eq_theta A_chi G_chi hAchi hGchi
  have hψ15 : jTheta (-1) 0 15 (by omega) = 2 * lJ 30 ^ 2 / lJ 15 := by
    have h15' : jTheta (-1) 0 15 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 15 (by decide)) := by
      simpa only [Nat.cast_ofNat] using jTheta_psi (k := 15) (by decide)
    rw [h15']
    have hp := congrArg (PowerSeries.expand 15 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    simp only [map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (k := 15) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 15) (by decide) (by decide)] at hp
    have hpl := congrArg toLSQ hp
    simp only [map_mul, map_pow] at hpl
    have h15ne := lJ_ne 15 (by decide); dsimp only [lJ] at h15ne ⊢
    field_simp; linear_combination 2 * hpl
  have hj15_eq : jTheta 1 1 5 (by omega) = lj15 := by
    rw [lj15, show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp]
    exact jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
  have hj410_eq : jTheta 1 4 10 (by omega) = lj410 := jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
  have hFE_eq : -(4 * qPow (-1) * lJ 5 ^ 2 * lJ 10 * lsDissect3 2 G_chi) / (lj15 * jTheta (-1) 0 15 (by omega) * lj410) =
      lFE_chi := by
    have hG2 := (lsDissect3_GX_Gchi (jTheta 1 1 10 (by omega) / jTheta (-1) 0 5 (by omega)) G_chi
      (mul_div_cancel₀ _ (jTheta_ne_zero (by norm_num) 0 (by omega) (by omega))) hGchi).2
    have hpreE := preE_fac_both.2
    rw [hψ15]
    have hq_inv : qPow (-1) * qPow 2 = qPow 1 := by rw [qPow_mul_qPow]; norm_num
    have h15 := lJ_ne 15 (by decide); have h30 := lJ_ne 30 (by decide)
    have hv := lv2t_ne; have hu2 := lu0_2_ne
    have hj4 := lj410_ne; have hj2 := lj210_ne; have hj15 := lj15_ne
    have hq2 := qPow_ne_zero 2
    have hFE_alt : qPow 2 * lFE_chi =
        ((lJ 5 ^ 2 * lJ 10 * lJ 15 / lJ 30 ^ 2) * (lv2t * lu0_2 ^ 3) / (lj15 * lj210 * lj410 ^ 4)) * lT1_chi := by
      rw [hpreE, lFE_chi]; ring
    apply mul_left_cancel₀ hq2
    rw [hFE_alt, lT1_chi, lb1, lal]
    have h2ne : (2 : LSQ) ≠ 0 := by simpa only [Nat.cast_ofNat] using lsq_nat_ne 2 (by decide)
    have hdn : (lj15 * (2 * lJ 30 ^ 2) * lj410) * (lj210 * lj410 ^ 3 * lv2t * lu0_2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hj15 (mul_ne_zero h2ne (pow_ne_zero 2 h30))) hj4)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hj2 (pow_ne_zero 3 hj4)) hv) hu2)
    apply mul_left_cancel₀ hdn
    have hL : (lj15 * (2 * lJ 30 ^ 2) * lj410) * (lj210 * lj410 ^ 3 * lv2t * lu0_2) *
        (qPow 2 * (-(4 * qPow (-1) * lJ 5 ^ 2 * lJ 10 * lsDissect3 2 G_chi) / (lj15 * (2 * lJ 30 ^ 2 / lJ 15) * lj410))) =
        -(4 * qPow 2 * qPow (-1) * lJ 5 ^ 2 * lJ 10 * lJ 15 * lsDissect3 2 G_chi * lj210 * lj410 ^ 3 * lv2t * lu0_2) := by
      field_simp
    have hR : (lj15 * (2 * lJ 30 ^ 2) * lj410) * (lj210 * lj410 ^ 3 * lv2t * lu0_2) *
        (lJ 5 ^ 2 * lJ 10 * lJ 15 / lJ 30 ^ 2 * (lv2t * lu0_2 ^ 3) / (lj15 * lj210 * lj410 ^ 4) *
          (qPow 1 - qPow 1 * (lv0 / lv2t) * (lu1_2 / lu0_2))) =
        2 * qPow 1 * lJ 5 ^ 2 * lJ 10 * lJ 15 * lv2t * lu0_2 ^ 3 * (lv2t * lu0_2 - lv0 * lu1_2) := by
      field_simp
    rw [hL, hR]
    calc -(4 * qPow 2 * qPow (-1) * lJ 5 ^ 2 * lJ 10 * lJ 15 * lsDissect3 2 G_chi * lj210 * lj410 ^ 3 * lv2t * lu0_2)
        = -(2 * (qPow (-1) * qPow 2) * lJ 5 ^ 2 * lJ 10 * lJ 15 * lv2t * lu0_2 *
            (2 * lsDissect3 2 G_chi * lj210 * lj410 ^ 3)) := by ring
      _ = _ := by rw [hq_inv, hG2]; ring
  have hFA_eq : lsDissect3 1 A_chi / lj410 =
      -(lpreA_0 * ((1 + lv2) / (lv2 * lt2)) * lctVal (qPow 2 * lal) lqb) :=
    (lsDissect3_AX_Achi (-(qPow 1 * lJ 5 * lJ 10 * lj210) / lj410 ^ 2) A_chi
      (by have h2 : jTheta 1 2 10 (by omega) = lj210 := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
          have h4 : jTheta 1 4 10 (by omega) = lj410 := jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
          rw [h2, h4]; exact mul_div_cancel₀ _ (pow_ne_zero 2 lj410_ne)) hAchi).2
  have hsum_E4 : lsDissect3 1 A_chi / lj410 + lFE_chi = lP p8_E4 := by
    rw [hFA_eq]
    have hne : 450 * lP p8_M4 * lxi2 ≠ 0 := mul_ne_zero (mul_ne_zero (lsq_nat_ne 450 (by decide)) lM4_ne) lxi2_ne
    apply mul_left_cancel₀ hne
    linear_combination step6_FA.2 + step5_FE.2
  have hdis_chi : lsDissect3 1 (toLSQ (chi10 ℤ)) = lP p8_E4 * lj410 := by
    have h1 : lsDissect3 1 (toLSQ (chi10 ℤ)) / lj410 = lsDissect3 1 A_chi / lj410 + lFE_chi := by
      rw [← hFE_eq]
      rw [hj15_eq] at hdis
      have hj4 := lj410_ne; have hj15 := lj15_ne
      have hψ : jTheta (-1) 0 15 (by omega) ≠ 0 := jTheta_ne_zero (by norm_num) 0 (by omega) (by omega)
      field_simp; dsimp only [lJ]; linear_combination hdis
    rw [hsum_E4] at h1
    have hj4 := lj410_ne
    field_simp at h1; linear_combination h1
  rw [hj410_eq, hdis_chi]
  have hE4 := lE4_eq_psi_ratio
  dsimp only [lJ] at hE4 ⊢
  linear_combination lj410 * hE4

end LostNotebook.MockTheta.TenthOrder
