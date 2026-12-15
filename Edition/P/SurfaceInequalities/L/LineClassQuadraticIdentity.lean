/- Reading edition
Computes the form on a line class minus half a plane class in terms of plane invariants,
and uses this to reduce the finite base cover statement.
-/

import P.SurfaceInequalities.I.InequalityParameterPropositions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2

open Module

namespace bounded_fibers_of_index

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]
  (Z : IntersectionData K W N)

lemma pairing_smul_left3 (r : ℚ) (D D' : N) : Z.B (r • D) D' = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma pairing_smul_right3 (r : ℚ) (D D' : N) : Z.B D (r • D') = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma line_class_square_identity (hDataZ : Z.BoxEstimates) (Q l : Submodule K W) (hQ : finrank K Q = 2) (hl : l ≤ Q)
    (hRankOne : finrank K l = 1) :
    2 * Z.B (Z.c l - (1 / 2 : ℚ) • Z.c Q) (Z.c l - (1 / 2 : ℚ) • Z.c Q) =
      Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2 := by
  have h1 := hDataZ.step ⊥ l bot_le (by simp [rankDifference, hRankOne])
  have h2 := hDataZ.step l Q hl (by simp [rankDifference, hRankOne, hQ]; norm_num)
  rw [hDataZ.bot.1, hDataZ.bot.2, sub_zero, sub_zero] at h1
  have hs := hDataZ.symm (Z.c l) (Z.c Q)
  simp only [map_sub, LinearMap.sub_apply, pairing_smul_left3, pairing_smul_right3] at h2 ⊢
  push_cast
  linarith

lemma average_sub_half_eq_sum (Q : Submodule K W) (m : ℕ) (hm : 0 < m) (l : Fin m → Submodule K W) :
    (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q =
      ∑ i, (m : ℚ)⁻¹ • (Z.c (l i) - (1 / 2 : ℚ) • Z.c Q) := by
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hm.ne')]
  simp

end bounded_fibers_of_index

theorem bounded_fibers_of_index : FiberBoundReduction := by
  intro hI K W N _ _ _ _ _ Z hDataZ Q a hQ
  obtain ⟨_, _, _, hsum⟩ := hI K W N Z hDataZ
  have hh : 0 < Z.B Z.H Z.H := hDataZ.coordinateForm.1
  set h := Z.B Z.H Z.H with hDef2
  set T := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c Q) / 2 with hT
  set y := (Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2) / 2 with hy
  set s := Real.sqrt |h * y| with hs
  set R := 2 * |a| + 2 * max T 0 + s with hR
  clear_value R s y T h
  refine ⟨R ^ 2 / h + |T| + |a| + 1, by positivity, ?_⟩
  intro X hX hBXBound m hm l hl E hE hEqual
  set Y : Fin m → N := fun i => Z.c (l i) - (1 / 2 : ℚ) • Z.c Q with hYDef
  clear_value Y
  have hYSelf : ∀ i, Z.B (Y i) (Y i) = y := fun i => by
    have := bounded_fibers_of_index.line_class_square_identity Z hDataZ Q (l i) hQ (hl i).1 (hl i).2
    simp only [hYDef, hy]; linarith
  have hYBound : ∀ i, Z.B Z.H (Y i) ≤ T := fun i => by
    have := hDataZ.pos (l i)
    simp only [hYDef, hT, map_sub, bounded_fibers_of_index.pairing_smul_right3]; push_cast; linarith
  set D : Fin (m + 1) → N := Fin.cons X (fun i => (m : ℚ)⁻¹ • Y i) with hD
  clear_value D
  have hSumEq : E = ∑ j, D j := by
    rw [Fin.sum_univ_succ, hE, add_comm _ X, bounded_fibers_of_index.average_sub_half_eq_sum Z Q m hm l]
    simp [hD, hYDef]
  obtain ⟨t, htEq⟩ : ∃ t : ℝ, t = (((m : ℚ)⁻¹ : ℚ) : ℝ) := ⟨_, rfl⟩
  have htNonneg : 0 ≤ t := by rw [htEq]; positivity
  have htm : t * m = 1 := by
    rw [htEq]; push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hm.ne')
  set S := ∑ i, Z.B Z.H (Y i) with hS4
  clear_value S
  have hPairEq : Z.B Z.H E = Z.B Z.H X + t * S := by
    rw [hSumEq, map_sum, Fin.sum_univ_succ]
    simp only [hD, Fin.cons_zero, Fin.cons_succ, bounded_fibers_of_index.pairing_smul_right3, hS4, Finset.mul_sum, htEq]
  have hBNonneg3 : 0 ≤ Z.B Z.H E := (hDataZ.hNonneg61 E hEqual).2
  have hAbsLe : |Z.B Z.H X| ≤ |a| := hBXBound.trans (le_abs_self a)
  have hST : S ≤ m * T := by
    calc S ≤ ∑ _i : Fin m, T := hS4 ▸ Finset.sum_le_sum fun i _ => hYBound i
      _ = m * T := by simp
  set b : Fin (m + 1) → ℝ := Fin.cons |a| (fun i => t * (|Z.B Z.H (Y i)| + s)) with hb
  clear_value b
  have hSqEq : s ^ 2 = |h * y| := hs ▸ Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hBSpec : ∀ j, 0 ≤ b j ∧ q Z (D j) ≤ b j ^ 2 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hb, hD, Fin.cons_zero, q]
      refine ⟨abs_nonneg _, ?_⟩
      have : Z.B Z.H X ^ 2 ≤ |a| ^ 2 := by
        rw [← sq_abs (Z.B Z.H X)]; exact pow_le_pow_left₀ (abs_nonneg _) hAbsLe 2
      nlinarith
    · simp only [hb, hD, Fin.cons_succ, q, bounded_fibers_of_index.pairing_smul_left3, bounded_fibers_of_index.pairing_smul_right3, hYSelf]
      rw [← htEq]
      refine ⟨by positivity, ?_⟩
      have h1 := neg_abs_le (h * y)
      have h2 : Z.B Z.H (Y i) ^ 2 = |Z.B Z.H (Y i)| ^ 2 := (sq_abs _).symm
      have h3 : 0 ≤ |Z.B Z.H (Y i)| * s := mul_nonneg (abs_nonneg _) hs0
      have h4 : t ^ 2 * (Z.B Z.H (Y i) ^ 2 - h * y) ≤ t ^ 2 * (|Z.B Z.H (Y i)| + s) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
      nlinarith
  have hq := hsum (m + 1) D b hBSpec
  rw [← hSumEq] at hq
  have hSumB : ∑ j, b j = |a| + t * (∑ i, |Z.B Z.H (Y i)|) + t * m * s := by
    rw [Fin.sum_univ_succ]
    simp [hb, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  have habs : ∑ i, |Z.B Z.H (Y i)| ≤ 2 * max T 0 * m - S := by
    calc ∑ i, |Z.B Z.H (Y i)| ≤ ∑ i, (2 * max T 0 - Z.B Z.H (Y i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := hYBound i
          rcases abs_cases (Z.B Z.H (Y i)) with ⟨h5, hAbsLe15⟩ | ⟨h5, hAbsLe15⟩
          · rw [h5]; have := le_max_left T 0; linarith
          · rw [h5]; have := le_max_right T 0; linarith
      _ = 2 * max T 0 * m - S := by
          rw [Finset.sum_sub_distrib, hS4]; simp; ring
  have htS : -|a| ≤ t * S := by
    have := neg_abs_le (Z.B Z.H X)
    have := le_abs_self (Z.B Z.H X)
    linarith
  have hSumNonneg : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => (hBSpec j).1
  have hSumLeR : ∑ j, b j ≤ R := by
    rw [hSumB, htm, one_mul, hR]
    have := mul_le_mul_of_nonneg_left habs htNonneg
    have h7 : t * (2 * max T 0 * m - S) = 2 * max T 0 * (t * m) - t * S := by ring
    rw [htm] at h7
    linarith
  have hqLe : q Z E ≤ R ^ 2 := hq.trans (pow_le_pow_left₀ hSumNonneg hSumLeR 2)
  have hLower : -(R ^ 2 / h) ≤ Z.B E E := by
    have key : -R ^ 2 ≤ h * Z.B E E := by
      simp only [q] at hqLe
      nlinarith [sq_nonneg (Z.B Z.H E)]
    rw [← neg_div, div_le_iff₀ hh]
    linarith
  have hDivNonneg : 0 ≤ R ^ 2 / h := div_nonneg (sq_nonneg R) hh.le
  have hPosSum : 0 ≤ |T| + |a| + 1 := by positivity
  refine ⟨by linarith only [hLower, hPosSum], ?_⟩
  have htSLeT : t * S ≤ T := by
    have := mul_le_mul_of_nonneg_left hST htNonneg
    have hAssoc : t * (m * T) = (t * m) * T := by ring
    rw [hAssoc, htm, one_mul] at this; exact this
  rw [hPairEq]
  linarith only [le_abs_self T, hAbsLe, le_abs_self (Z.B Z.H X), htSLeT, hDivNonneg]

end ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2
