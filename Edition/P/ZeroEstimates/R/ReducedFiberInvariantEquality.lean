/- Reading edition
Proves that the reduced filtration fiber at any nonzero algebraic-closure point has the
same induced invariant value as the generic fiber of a saturated filtration at any nonzero
residue-field point.
-/

module
public import P.ZeroEstimates.R.ReducedSaturatedFiltrationInvariants
public import P.Auxiliary.S.SaturatedFiltrationStepIntegrals
public import P.Auxiliary.F.FiltrationStepLimitsAndTranslation
public import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem reducedFiltration_groupLaw_eq (c : SaturatedFiltration M) {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) {p' : 𝔽 × 𝔽} (hp' : p' ≠ 0) :
    (Z.filtrationFiber c p).extendedGroupLaw = (c.eval2 p').extendedGroupLaw := by
  refine Filtration2.extendedGroupLaw_eq_of_tendsto (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => ?_
  show val (((Z.reduceSaturatedFiltration c).eval_steps_form_filtration p).toFiltration3.step a) = val ((c.eval_steps_form_filtration p').toFiltration3.step a)
  rw [IsFiltration.toFiltration_step, IsFiltration.toFiltration_step, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, SaturatedFamily.dim_eval_eq_growthRate _ hp, SaturatedFamily.dim_eval_eq_growthRate _ hp']
  exact (Z.reduced_saturated_family_spec (c.deg a)).2.1

end ReductionData6

end ZeroEstimates.Field
