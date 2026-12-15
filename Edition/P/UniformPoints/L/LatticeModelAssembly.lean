/- Reading edition
Combines auxiliary model data, a base supplement, algebraic complexity bounds and a
descent hypothesis to establish the lattice model statement.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.UniformPoints.E.EffectiveIrreducibleComponentCovers
import P.UniformPoints.R.RationalModelsAndExceptionalLoci
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformPoints2.ArithmeticModels.Y
open ImportedFramework UniformPoints2.W
theorem shearedGrading (selectedCoordinates : UniformPoints2.Y.ExceptionalOrBoundedHeight) (right_base_of_compatible_forms : ImportedFramework.polynomialClosureProperties) (hTupleBounds : ImportedFramework.tupleAndIdealClosureBounds) (ids : ImportedFramework.coordinateSizeAndIdealBounds) (down2 : UniformBounds2.GeneralTypeDescends) : UniformPoints2.Y.LatticeModel := by
  obtain ⟨C, hC, selectedCoordinates⟩ := selectedCoordinates
  refine ⟨fun g => U 4 (C (U 40 (g + g)) + U 40 (g + g)), fun g => ?_, fun g K σ _ _ _ w s gt nb => ?_⟩
  · have a := Control.map_mem2 (k := 19) (UniformPoints2.EffectiveAlgebraicCharts.W.uniform_bound_le_ack_iterate 40 (g + g)) (.add (j := 0) (x := g) .pairSub .pairSub)
    exact (Control.map_mem2 (UniformPoints2.EffectiveAlgebraicCharts.W.uniform_bound_le_ack_iterate 4 _) (.add (.map_mem2 (hC _) a) (a.mono (Nat.le_add_left _ _)))).mono
  · have l : g ≤ U 40 (g + g) := le_self_add.trans (le_U _ _)
    have l1 : U 1 g ≤ U 40 (g + g) := uniform_mono
    let e := (Fintype.equivFin σ).symm
    obtain ⟨E, _, _, n, x, T, a1, a2, a3, hMulLeftLe, i, h⟩ := transportModel ids down2 s gt nb e
    obtain ⟨P, p1, p2, hStep16⟩ := one2 right_base_of_compatible_forms hTupleBounds (f := e ∘ T) (g := C (U 40 (g + g)) + U 40 (g + g)) i (s.1.trans (l.trans le_add_self))
    refine ⟨P, p1, p2, fun y m le => hStep16 y ?_⟩
    obtain ⟨F, _, _, φ, f1, f2, hCombined3, hConstraint⟩ := binaryEquiv g
    choose y' hy using fun i => hCombined3 _ (m (e i))
    refine (selectedCoordinates _ E _ (s.1.trans l) _ x T a1 a2 a3 hMulLeftLe F y' (f1.trans l1) (f2.trans l1) (h y le F φ y' (funext hy))).imp (fun a => ?_) fun a => ?_
    · have := BoundConditions.exceptional_mono7 (le_self_add (b := U 40 (g + g))) (BoundConditions.HasBoundedAlgebraicRelation.exceptional_comp_ring_hom φ a)
      rwa [show φ ∘ y' ∘ T = y ∘ e ∘ T from funext fun i => hy (T i)] at this
    · have := hConstraint (y' (T 0)) (C (U 40 (g + g)) + U 40 (g + g)) (l.trans le_add_self) ((a _).trans (Nat.cast_le.2 le_self_add))
      rwa [hy] at this
end UniformPoints2.ArithmeticModels.Y
