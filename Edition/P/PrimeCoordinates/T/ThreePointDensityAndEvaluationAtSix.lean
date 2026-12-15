/- Reading edition
Computes uniform limit densities in selected weight ranges and restricts positive-density
square interpolation at six for the points zero, two, and three.
-/

module

public import P.PrimeCoordinates.D.DiagonalPairLimitDensity
public import P.PrimeCoordinates.P.ProjectivePairScoreTransformations
import P.PrimeCoordinates.R.RoundedWeightLimitingDensity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates

section R
variable {p : ℕ} [Fact p.Prime]
theorem projective_pair_eval_six_eq_six_or_two (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hpos : 0 < diagonalPairScore (fun _ => a) (zeroTwoThreePoints p) f g) :
    projectivePairEval f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      projectivePairEval f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) :=
  Congruence3.projectivePairEval_six_eq_six_or_two hp ha h hpos
variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
theorem constant_weight_formula_le_one (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (uniformLimitDensity N ω : ℝ) = N.card * ω - 2 ∧ (0 < uniformLimitDensity N ω → squareInterp N ω = id) := by
  have hd := Congruence3.asymptoticScore_eq_of_weight_le_one N ω h₁ h₂
  refine ⟨hd, fun h0 => (Congruence3.score_and_eval_of_positive_formula N ω ?_).2⟩
  have hω : (ω : ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith)]
  linarith [NNReal.coe_pos.2 h0]

theorem three_point_weight_formula_ge_one (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) :
    (uniformLimitDensity N ω : ℝ) = 4 - 3 * ω ∧ (0 < uniformLimitDensity N ω → squareInterp N ω = id) := by
  have hd := Congruence3.asymptoticScore_card_three_upper N ω h3 h₁ h₂
  refine ⟨hd, fun h0 => (Congruence3.score_and_eval_of_positive_formula N ω ?_).2⟩
  have hω : (1 : ℝ) ≤ ω := h₁
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith [NNReal.coe_pos.2 h0]

theorem three_point_weight_bound_outside_gaps (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * uniformLimitDensity N ω ≤ 3 * ω := by
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith [Congruence3.asymptoticScore_le_of_no_pow_window N ω h3 h]

theorem three_point_map_six_eq_six_or_two (hp : 7 ≤ p) (h : 0 < uniformLimitDensity (zeroTwoThreePoints p) ω) :
    squareInterp (zeroTwoThreePoints p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      squareInterp (zeroTwoThreePoints p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨a, f, g, ha, hc, hg, hSpec⟩ := Congruence3.exists_positive_pair_of_score_pos (zeroTwoThreePoints p) ω h
  exact hSpec ▸ projective_pair_eval_six_eq_six_or_two hp ha hc hg

end R

end AuxiliaryTheory.PrimeCoordinates
