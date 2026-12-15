/- Reading edition
Proves that the degree of the projective reduction of a saturated filtration plus any
finite sum of integrated local defects is bounded by the original degree, deducing degree
monotonicity by specialization.
-/

module
public import P.ZeroEstimates.P.ProjectiveFiltrationReduction
public import P.ZeroEstimates.R.ReducedDegreeJetDefectInequalities

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem degree_projectiveReduction_add_sum_le (c : SaturatedFiltration M) (V : Finset (OnePoint (algClosureZMod P))) (q : ℕ) :
    (Z.projectiveReduction c).degree4 + ∑ x ∈ V, Z.filtrationDefect c x q ≤ c.degree4 := by
  have h1 := Z.degree_add_sum_filtration_defect_le c V q
  have h2 := (Z.projectiveReduction_finite_degree_le c).2
  linarith

theorem degree_projectiveReduction_le (c : SaturatedFiltration M) : (Z.projectiveReduction c).degree4 ≤ c.degree4 := by
  simpa using Z.degree_projectiveReduction_add_sum_le c ∅ 0

end ReductionData6
end ZeroEstimates.Field
