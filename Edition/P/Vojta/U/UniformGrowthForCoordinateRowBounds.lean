/- Reading edition
For a Good growth function G, proves that diagonalIteratedJump G, whose value at
b is the (4b + 8)-fold jump iterate applied at b, is Good and dominates G
pointwise. It also bounds the triple iterate of the (4s + 4)-fold jump iterate
at b by diagonalIteratedJump G b when s ≤ b, and uses these bounds to prove the
CoordinateRowTransformBoundOfIteratedJump statement from its potential and
growth hypotheses, absorbing the frame-size-dependent iteration count into the
diagonal jump.
-/

module
public import P.Vojta.S.SpecializationAndVolumeBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticCore.V.Main7
open ArithmeticCore.V.Vojta

namespace CoordinateRowTransformBoundOfIteratedJump

private theorem le_variation_potential {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : G b ≤ diagonalIteratedJump G b := by
  simpa [diagonalIteratedJump] using hG.jump_iterate_mono 0 (4 * b + 8) b

private theorem variation_potential_monotone {G : ℕ → ℕ} (hG : Good G) : Monotone (diagonalIteratedJump G) := by
  intro b b' hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  calc jump2^[4 * b + 8] G b ≤ jump2^[4 * b + 8] G (b + k) := (hG.jump_iterate_step_bounded _).1 hb
    _ ≤ jump2^[4 * b + 8 + 4 * k] G (b + k) := hG.jump_iterate_mono _ _ _
    _ = diagonalIteratedJump G (b + k) := by rw [diagonalIteratedJump, show 4 * b + 8 + 4 * k = 4 * (b + k) + 8 by ring]

private theorem variation_potential_is_growth {G : ℕ → ℕ} (hG : Good G) : Good (diagonalIteratedJump G) :=
  ⟨variation_potential_monotone hG, fun b => (hG.2 b).trans (le_variation_potential hG b)⟩

private theorem triple_iterate_le_variation_potential {G : ℕ → ℕ} (hG : Good G) {s b : ℕ} (hs_le_b : s ≤ b) :
    (jump2^[4 * s + 4] G)^[3] b ≤ diagonalIteratedJump G b := by
  have hH := hG.jump_iterate_step_bounded (4 * s + 4)
  calc (jump2^[4 * s + 4] G)^[3] b ≤ jump2 (jump2^[4 * s + 4] G) b :=
        hH.iterate_le_jump (le_trans (by omega) (hH.add_le_iterate 99 b))
    _ = jump2^[4 * s + 5] G b := by rw [← Function.iterate_succ_apply' jump2]
    _ ≤ jump2^[4 * s + 5 + (4 * (b - s) + 3)] G b := hG.jump_iterate_mono _ _ _
    _ = diagonalIteratedJump G b := by rw [diagonalIteratedJump, show 4 * s + 5 + (4 * (b - s) + 3) = 4 * b + 8 by omega]

end CoordinateRowTransformBoundOfIteratedJump

open CoordinateRowTransformBoundOfIteratedJump in
theorem uniform_row_transform_growth : CoordinateRowTransformBoundOfIteratedJump := by
  intro hPotential G hG
  refine ⟨variation_potential_is_growth hG, le_variation_potential hG, fun hGrowth G' hG' => ?_⟩
  intro X E Φ g J _ hReduction hLevel
  have hs : X.s ≤ g := by have := hReduction.1.card_le; omega
  refine hGrowth X.s X E Φ g J le_rfl ?_ hLevel
  refine hPotential (jump2^[4 * X.s + 4] G) G' X g g 0 J (hG.jump_iterate_step_bounded _) le_rfl (by simp) (fun b hb => ?_) hReduction
  exact (triple_iterate_le_variation_potential hG (hs.trans hb)).trans (hG' b)

end ArithmeticCore.V.Main7
