/- Reading edition
Collects results on formal series uniqueness at j = 0 and 1728, analytic descent through
power maps, and polynomial relations for prime determinant modular transformations.
-/

module
public import P.Consequences.S.SpecialJAdaptedLiftUniqueness
public import P.Consequences.T.TaylorSeriesAlgebraAtZero
public import P.Consequences.P.PrimeDeterminantJRelationRigidity
public import P.Consequences.A.AnalyticDescentThroughCyclicQuotient
public import P.Consequences.P.PrimeDeterminantJLocalCoordinates

namespace ArithmeticResults

public theorem special_j_series_unique : specialJAdaptedLiftUniqueness :=
  fun _ hj _ _ _ hu h₁ h₂ ↦ adapted_lift_unique_of_special_j hj hu h₁ h₂

public theorem series_condition_of_analytic_solution : analyticSolutionGivesAdaptedLift :=
  fun _ _ _ hψ h0 h1 hEventuallyZero7 ↦ taylor_series_solves_local_relation hψ h0 h1 hEventuallyZero7

public theorem analytic_relation_of_series_relation : formalRelationGivesLocalRelation :=
  fun _ _ _ hψ h ↦ eventually_eval_zero_of_aeval_taylor hψ h

public theorem modular_relation_eq_zero_of_degree_le : primeMobiusJLowDegreeNonvanishing :=
  fun _ _ _ _ _ _ _ hp hDet40 hA hTauImPos2 h ↦ j_relation_eq_zero_of_degree_le_prime hp hDet40 hA hTauImPos2 h

public theorem analytic_descent_through_power : commutingGermPowerDescent :=
  fun _ _ _ _ _ _ he hζ hg hg0 hg1 hR hRBound hM hMBound hgAux hSqrtBound ↦
    analytic_descent_of_commuting_rotation he hζ hg hg0 hg1 hR hRBound hM hMBound hgAux hSqrtBound

public theorem exists_local_modular_coordinates : specialJSlopeLocalRealization :=
  fun _ _ _ hp hu ↦ exists_prime_det_j_coordinate hp hu

end ArithmeticResults
