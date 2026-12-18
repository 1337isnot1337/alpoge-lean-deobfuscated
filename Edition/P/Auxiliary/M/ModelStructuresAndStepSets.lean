/- Reading edition
A PointModel records renaming invariance, Gaussian step intersections, disjoint sums
and products, and prime defects. A FunctionalRep requires mass one, sends the zero
path to zero and realizes J by integrated column dimensions on standard schemes.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportH
public import P.Auxiliary.I.IndependentFamiliesAndDistanceAddition
public import P.AdditionalResults.S.SingleModuleReexportA

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N]

structure PointModel (N : Type) [SizedIndex N] [DecidableEq N] where
  M : FiniteRankModel.{0} ℚ
  mass : M.mass2 = 1
  F : PartitionPath N → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionPath N) (a : κ → ℝ)
    (g : Equiv.Perm (Config N)), (∀ i, (x i).IsPosAdapted) → IsLocalRenaming g →
    FiniteRankModel.relativeDimension (columnSpan v fun i => (F ((x i).move g)).step (a i)) =
      FiniteRankModel.relativeDimension (columnSpan v fun i => (F (x i)).step (a i))
  normal : GaussianStepIntersections PartitionPath.IsPosAdapted F
  add : ∀ (I I' : Finset N) (x x' : PartitionPath N), x.IsPosAdapted → x'.IsPosAdapted → x.AdaptedTo I → x'.AdaptedTo I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : DisjointDimensionProduct PartitionPath.IsPosAdapted F
  Δ : ℕ → Functional N
  primeDefects : PrimeDefects PartitionPath.IsPosAdapted (integratedColumnDimension F) Δ

def ImportedModel.toPointModel2 (m : ImportedModel) : PointModel BinaryIndex :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.primeDefects⟩

structure FunctionalRep (Q : PartitionPath N → Prop) (J : Functional N) (M : FiniteRankModel.{0} ℚ) (F : PartitionPath N → M.F) : Prop where
  mass : M.mass2 = 1
  zero : F PartitionPath.zeroPath = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ), s.IsStandard Q → integratedColumnDimension F s = J s

def stepSet {K : Type} [Field K] {M : FiniteRankModel.{u} K} (Q : PartitionPath N → Prop) (F : PartitionPath N → M.F) : Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
def stepAt {K : Type} [Field K] {M : FiniteRankModel.{u} K} (Q : PartitionPath N → Prop) (F : PartitionPath N → M.F)
    (p : {x // Q x} × ℝ) : M.Sub Unit := (F p.1.1).step p.2

end AuxiliaryTheory
