/- Reading edition
Shows that the support-reduction construction applied to expansion data is generated and
that the negated normalized degree score of this subobject is bounded above by the sum of
component heights.
-/

module
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.ZeroEstimates.N.NormalizedDegreeInequalities
public import P.ZeroEstimates.I.IntegerStepGenericFiberAndHeight
public import P.Auxiliary.G.GradedProductCompatibility
public import P.Auxiliary.I.IntegralLatticeJetMatrices

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace ExpansionEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem generated_and_neg_le_sum_heights {k : ℕ} (E : h.ExpansionData k) :
    h.W.Generated (SupportReduction.lam E.z E.R) ∧ -h.normalizedDegreeScore (SupportReduction.lam E.z E.R) ≤ ∑ v, h.integratedScore (E.z v) := by
  have hw : ∀ i : SupportReduction.JetIndex E.R, h.W.Generated ((E.z i.1).step (E.R i.1 - i.2)) :=
    fun i => (E.fin i.1).2 _
  refine ⟨LocalModels.FiltrationTheory2.generated_sigma_tensor2 hw, le_of_eq ?_⟩
  unfold SupportReduction.lam
  rw [h.score_sigmaTensor_eq_sum _ hw, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [CellComplex.height_eq_neg_sum_scores (E.fin v) (E.int v), SupportReduction.sum_Ioc_eq_sum_fin (E.R v)
    (fun a => h.normalizedDegreeScore ((E.z v).step a)), Fin.sum_univ_eq_sum_range
    (fun j => h.normalizedDegreeScore ((E.z v).step ((E.R v : ℝ) - (j : ℝ)))) (2 * E.R v)]

end ExpansionEstimates

end ZeroEstimates.Field
