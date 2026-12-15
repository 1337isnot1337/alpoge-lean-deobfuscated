/- Reading edition
Combines line genericity facts to show that for generic lines the restricted cover remains
finite with the same degree and inherits holomorphy, regularity, bounded derivations and
comparable weights.
-/

import P.GeometricBounds.G.GenericLineFilterProperties
import P.GeometricBounds.L.LineRestrictionOfCovers

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace LineRestriction

theorem eventually_line_restriction_properties (sl : GenericSliceProperties) (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1))
    (hU : U.IsFiniteCover) : ∀ᶠ L in genericFlagFilter n,
    (U.joinedRays L).IsFiniteCover ∧ (U.joinedRays L).indexWeight = U.indexWeight ∧ (∀ f, U.IsRegularAlong f → (U.joinedRays L).IsRegularAlong f) ∧
    (∀ f, U.IsRegularFunction f → (U.joinedRays L).IsRegularFunction f) ∧ (∀ B, U.IsLogSumOfSquares B → (U.joinedRays L).IsLogSumOfSquares B) ∧
    (∀ φ, U.IsAdmissibleFunction φ → (U.joinedRays L).IsAdmissibleFunction φ) ∧ (U.joinedRays L).Le U.α (U.joinedRays L).α ∧ (U.joinedRays L).Le (U.joinedRays L).α U.α := by
  induction n with
  | zero =>
    have h0 : U.Le U.α U.α := ⟨0, fun _ _ => (add_zero _).ge⟩
    simp only [genericFlagFilter, eventually_pure, joinedRays_zero_one]
    exact ⟨hU, trivial, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, h0, h0⟩
  | succ n ih =>
    obtain ⟨hae, hs⟩ := sl (n + 1) X U hU
    simp only [genericFlagFilter, eventually_bind, eventually_map]
    filter_upwards [hae] with a ha
    obtain ⟨s1, s2, hSFirst, hSSecond, hSThird, ⟨C, hC⟩, ⟨C', hCPrime⟩⟩ := hs a ha
    filter_upwards [ih (U.slice a) s1] with L ⟨l1, hLevelLe4, hIterates, hCurveVanish, hScaleBound45, _, ⟨D, hDBound24⟩, ⟨D', hDPrimeBound3⟩⟩
    rw [← slice_joinedRays X U a L]
    refine ⟨l1, hLevelLe4.trans s2, fun f h => hIterates f (hSFirst f h), fun f h => hCurveVanish f (hSSecond f h), fun B h => hScaleBound45 B (hSThird B h),
      fun φ h => Submodule.span_mono (fun B hB => hScaleBound45 B (hSThird B hB)) h, ⟨C + D, fun x hx => ?_⟩,
      ⟨C' + D', fun x hx => ?_⟩⟩
    · linarith [hC x hx.1, hDBound24 x hx]
    · linarith [hCPrime x hx.1, hDPrimeBound3 x hx]

end LineRestriction

open LineRestriction in
theorem line_restriction_facts : ReductionFromFrameRigidity := fun sl n =>
  ⟨lineFilter_neBot n, eventually_last_coords_normalized n, frequently_line_meets_open n, joinedRays_zero_one, slice_joinedRays, eventually_line_restriction_properties sl n⟩

end ArithmeticCore.MilnorWood2.ChartCover2
