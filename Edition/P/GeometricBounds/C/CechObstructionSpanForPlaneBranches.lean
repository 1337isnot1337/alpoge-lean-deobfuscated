/- Reading edition
Combines Laurent branch properties and branch-vanishing divisibility to show that the
adjoint-index obstruction vectors span the genus-dimensional dual space over any field,
constructing the universal obstruction map over base rings.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.R.RelationVectorConstruction
import P.GeometricBounds.R.RegularVanishingCriterion
import P.GeometricBounds.C.CechRelationCharacterization
import P.GeometricBounds.R.RelationVectorsSpanTop

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights

open Descent10.RegularFunctionBasisExists.RelationVectorConstruction

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private lemma span_obstruction_vectors_eq_top (hB : LaurentBranchProperties) (hK : DivisibilityOfBranchVanishing) {δ : ℕ} {G : CoordDual D} {X : Fin 3 → D⸨X⸩}
    (hP : IsNormalizedPlaneBranch δ G X) {E : ℕ → CoordDual D} (hE : IsIdempotentFamily δ X E) (hD : IsField D) :
    Submodule.span D (Set.range (relationVector δ E)) = ⊤ := by
  let := hD.toField
  exact Descent10.RegularFunctionBasisExists.RelationVectorsSpanTop.span_relation_vectors_eq_top hB hK hP hE fun c =>
    (Descent10.RegularFunctionBasisExists.CechRelationCharacterization.relation_zero_iff_exists_regular hB hK hP hE c).mp

end Domain

theorem cech_obstruction_of_normalized_branch : CechQuotientFromBranchDivisibility := by
  intro hB hK δ R _ G X hP
  refine ⟨relationVector δ (fun n => reducedIdempotentPoly hP (n + 1)), fun R' _ _ φ => ?_⟩
  have hP' := map_param_property hB hP φ
  have hE := map_reduced_idempotent_family hB hP φ
  simp only [← relation_vector_map hP φ]
  exact ⟨Descent10.RegularFunctionBasisExists.CechRelationCharacterization.relation_zero_iff_exists_regular hB hK hP' hE,
    Descent10.RegularFunctionBasisExists.RegularVanishingCriterion.regular_eq_zero_of_nonpos_coeff_zero hB hK hP' hE, span_obstruction_vectors_eq_top hB hK hP' hE⟩

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
