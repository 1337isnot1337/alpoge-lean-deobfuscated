/- Reading edition
Uses the inclusion of number fields and local automorphism conditions away from a positive
integer to bound the difference of normalized logarithmic discriminants.
-/

import P.Heights.P.PeriodRepresentationsAndHeightTransfer
import P.Heights.R.RelativeDiscriminantBound
import P.AdditionalResults.R.RootDiscriminantGrowthBound
import P.AdditionalResults.D.DiscriminantPrimeExponentBound
set_option autoImplicit false

theorem CanonicalHeights2.P.normalized_log_discr_diff_bound : CanonicalHeights2.DiscriminantBoundOfInertia := by
  intro K L _ _ N le hNProp h
  letI : Algebra K L := (IntermediateField.inclusion le).toAlgebra
  refine CanonicalHeights2.P.RelativeDiscriminantBound.reduction_main K L hNProp CyclicIsogenyBounds.F.DiscriminantEstimates.discr_factorization_le_degree_sq fun v c => FieldOfDefinitionBounds.ramificationIdx_eq_one_of_inertia_trivial (fun _ => rfl) v ?_
  rintro g ⟨E, a⟩
  refine h _ (AlgEquiv.ofRingEquiv (f := g.1) fun q => map_ratCast g.1 q) (fun m => c ?_) (fun x => g.2 x x.2) ⟨E.p, E.prime, E.e, E.above, fun z l => ?_⟩
  · have k : algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) N ∈ v.asIdeal := m
    rwa [map_natCast] at k
  · have k := a z l
    rw [pow_one] at k
    exact k
