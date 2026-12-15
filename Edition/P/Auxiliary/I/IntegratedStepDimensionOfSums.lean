/- Reading edition
Shows that under independence, boxing a common independent filtration onto each family
member raises the integrated step dimension by the row count times its first moment.
-/

module

public import P.Auxiliary.C.ClosedSystemsAndDimensionIndependence
public import P.Analytic.S.SingleModuleReexportA
import P.Auxiliary.C.ColumnSpanFlagDimensionBounds
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.BoxCover
open MetricCone ColumnSpan
universe u

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem integral_box_independent_common (hm : M.mass2 = 1) (hWitness : HasStandardBasisColumns v) (h : M.Indep 𝒲 otherFamily) (c : SubmoduleModel.Closed2 𝒲)
    (c' : SubmoduleModel.Closed2 otherFamily) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit)
    (hz : ∀ a, z.step a ∈ otherFamily Unit)
    (β : κ → ℝ) : integratedStepDimension v (fun i => y i ⊞₂ z) β = integratedStepDimension v y β + Fintype.card ρ * z.mean2 := by
  refine le_antisymm (by simpa [box_comm] using profileIntegral_add_left_le hm hWitness z y β) ?_
  rw [firstMoment_eq_columnSpanFiltration hm hWitness, firstMoment_eq_columnSpanFiltration hm hWitness, ← LimitTheory.firstMoment_powFiltration, ← Filtration2.degree_box]
  refine Filtration2.firstMoment_mono (Filtration2.sum_step_le fun a b => ?_)
  rw [columnSpanFiltration_step, FiniteRankModel.powFiltration_step, columnSpan_eq_span_cast,
    ← FiniteRankModel.Indep.matrixImage_inf_const h c c' _ (hy · _) (hz b), ← columnSpan_eq_span_cast]
  exact columnSpan_mono v fun i => (Filtration2.inf_step_le_box_step_add _ _ _ _).trans_eq (by rw [add_sub_right_comm])

end AuxiliaryTheory.BoxCover
