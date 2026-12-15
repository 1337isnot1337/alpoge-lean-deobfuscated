/- Reading edition
Combines an embedding domain correspondence with algebraic number embedding hypotheses and
auxiliary arithmetic conditions to derive the stated uniform points criterion.
-/

import P.UniformPoints.A.AutomorphicZilberPinkAssembly
import P.AdditionalResults.C.ComputableBoundsForZeroSetApproximation
import P.AdditionalResults.C.ClosedSetsHaveBoundedPresentations

set_option autoImplicit false
namespace UniformPoints2.CoordinateBoundAssembly
open MvPolynomial
theorem criterion_of_embedding_correspondence (dom : Bound2.A.GenericFilterMapOfRationalEvaluation) (K : Complexes.FirstOrder3.GaloisBasis) (size2 : Complexes.FirstOrder3.JacobianOrPowerRatioBasis) (exs : Complexes.ClosureComparison.BoundedQuantifierDefinability) (bounded_presentation_irreducible : Complexes.BoundedPresentationIrreducible) (genericSet_eventually_bounded : Complexes.GenericSetEventuallyBounded) : UniformPoints2.CoeffTailComplementSum := by
  obtain ⟨L⟩ := size2
  refine (HeightBounds15.CoordinateBoundAssembly.exists_computable_approach_bound K exs L dom bounded_presentation_irreducible genericSet_eventually_bounded fun _ _ _ _ => Complexes.BoundedPresentations.eventually_boundedPresentation_of_closed).imp fun g h => ⟨h.1, fun σ ι κ _ _ α π q w l hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact Nat.zero_le _) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  exact HeightBounds15.CoordinateBoundAssembly.reduce2 f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ _ le_rfl α _ _ _ (fun a => (totalDegree_rename_le _ _).trans (hq a))
    ((totalDegree_rename_le _ _).trans hw))
end UniformPoints2.CoordinateBoundAssembly
