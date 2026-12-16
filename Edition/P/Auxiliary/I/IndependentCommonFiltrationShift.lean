/- Reading edition
For unit mass, standard basis columns and closed independent families, adding a common filtration
z to all columns adds the row count times its first moment to integratedStepDimension.
-/

module

public import P.Auxiliary.I.IndependentFamiliesAndDistanceAddition
public import P.AdditionalResults.S.SingleModuleReexportA
import P.Auxiliary.C.ColumnSpanDimensionUnderGrading
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.TransportEntropy
open MetricCone ColumnSpanTheory
universe u

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem integral_box_independent_common (hm : M.mass2 = 1) (hBasisCols : HasStandardBasisColumns v) (h : M.Indep 𝒲 otherFamily) (c : SubmoduleModel.Closed2 𝒲)
    (c' : SubmoduleModel.Closed2 otherFamily) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ otherFamily Unit)
    (β : κ → ℝ) : integratedStepDimension v (fun i => y i ⊞₂ z) β = integratedStepDimension v y β + Fintype.card ρ * z.firstMoment := by
  refine le_antisymm (by simpa only [box_comm z] using profileIntegral_add_left_le hm hBasisCols z y β) ?_
  rw [integratedStepDimension_eq_columnSpanFiltration_firstMoment hm hBasisCols, integratedStepDimension_eq_columnSpanFiltration_firstMoment hm hBasisCols, ← ColumnSpanTheory2.firstMoment_powFiltration, ← Filtration2.firstMoment_box]
  refine Filtration2.firstMoment_mono (Filtration2.sum_step_le fun a b => ?_)
  rw [columnSpanFiltration_step, columnSpanFiltration_step, FiniteRankModel.powFiltration_step, columnSpan_eq_span_cast, ← h.matrixImage_inf_const c c' _ (fun i => hy i _) (hz b),
    ← columnSpan_eq_span_cast]
  refine columnSpan_mono v fun i => ?_
  rw [add_sub_right_comm]
  exact Filtration2.inf_step_le_box_step_add _ _ _ _

end AuxiliaryTheory.TransportEntropy
