/- Reading edition
Shows that iterated forward differences preserve agreement on a tail and uses induction on
dimension to derive the stated counting implication.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

theorem iterated_fwdDiff_eq_on_tail (n : ℕ) :
    ∀ (f g : ℕ → ℤ) (m₀ : ℕ), (∀ k, m₀ ≤ k → f k = g k) →
      ∀ k, m₀ ≤ k → (fwdDiff 1)^[n] f k = (fwdDiff 1)^[n] g k := by
  induction n with
  | zero => intro f g m₀ h k hk; exact h k hk
  | succ n ih =>
    intro f g m₀ h k hk
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine ih _ _ m₀ (fun j hj => ?_) k hk
    simp only [fwdDiff]
    rw [h j hj, h (j + 1) (by omega)]

theorem count_estimate_by_dimension_induction : PointConsequenceImplication := by
  intro l sc n
  induction n with
  | zero =>
    intro X _ U B _ _
    simp only [genericFlagFilter, Filter.eventually_pure]
    intro m _
    rw [(l.line 0).2.2.2.1 X U]
    rfl
  | succ n ih =>
    intro X _ U B hU hB
    have hDeltaNeZeroAe : ∀ᵐ a : ComplexVec (n + 1 + 1), (U.slice a).Δ ≠ 0 := (l.slice _ X U hU).1
    have hSliceBound : ∀ᵐ a : ComplexVec (n + 1 + 1), ∀ m : ℕ, 1 ≤ m →
        dim (U.bergmanSpaceWithPotential (B + ((m + 1 : ℕ) : ℝ) • U.α)) =
          dim (U.bergmanSpaceWithPotential (B + (m : ℝ) • U.α)) +
            dim ((U.slice a).bergmanSpaceWithPotential (B + (m : ℝ) • (U.slice a).α)) := by
      rw [ae_all_iff]
      intro m
      by_cases hm : 1 ≤ m
      · filter_upwards [sc (n + 1) X U B m hU hB hm] with a ha _ using ha
      · exact Filter.Eventually.of_forall fun a h => absurd h hm
    rw [genericFlagFilter, Filter.eventually_bind]
    filter_upwards [hDeltaNeZeroAe, hSliceBound] with a ha hc
    obtain ⟨hSliceSmooth, -, -, -, hSliceAux, -, -⟩ := (l.slice _ X U hU).2 a ha
    rw [Filter.eventually_map]
    filter_upwards [ih X (U.slice a) B hSliceSmooth (hSliceAux B hB)] with L hL
    intro m hm
    rw [← (l.line n).2.2.2.2.1 X U a L, ← hL m hm, Function.iterate_succ_apply]
    refine iterated_fwdDiff_eq_on_tail n _ _ 1 (fun k hk => ?_) m hm
    simp only [fwdDiff]
    rw [hc k hk]
    push_cast
    ring

end ArithmeticCore.MilnorWood2.Count2
