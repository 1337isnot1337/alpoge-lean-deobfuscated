/- Reading edition
Defines LimitConstruction with a partition model, a finite-rank representation, density,
products and sums on disjoint supports, and distance-preserving lifts. For standard schemes
supported on I, tendstoFunctional asks for lifted column dimensions to converge to J.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportC

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

structure LimitConstruction where
  J : Functional CoordSlot
  Δ : ℕ → Functional CoordSlot
  M : FiniteRankModel.{0} ℚ
  F : PartitionPath CoordSlot → M.F
  model : IsPartitionModel PartitionPath.IsFinitelyAdapted J Δ
  rep : FunctionalRep PartitionPath.IsFinitelyAdapted J M F
  gen : ∀ (ι : Type) [Fintype ι], M.approxClosure (stepSet PartitionPath.IsFinitelyAdapted F) ι = Set.univ
  prod : DisjointDimensionProduct PartitionPath.IsFinitelyAdapted F
  add : ∀ I I' (x x' : PartitionPath CoordSlot), x.AdaptedTo I → x'.AdaptedTo I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : PartitionPath CoordSlot), x.AdaptedTo I → F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (agreeOn I))) ⊞₂ F x
  dist_lift : ∀ (ϱ : ℝ≥0) I (x x' : PartitionPath CoordSlot), x.AdaptedTo I → x'.AdaptedTo I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')

def PointModel.tendstoFunctional (m : PointModel CoordSlot) (J : Functional CoordSlot) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme CoordSlot ρ κ) (I : Finset CoordSlot),
    s.IsStandard PartitionPath.IsFinitelyAdapted → s.AllPathsAdaptedTo I →
      Tendsto (fun ϱ : ℝ => integratedColumnDimension m.F (s.mapPaths (PartitionPath.lift ϱ I))) atTop (𝓝 (J s))

end AuxiliaryTheory
