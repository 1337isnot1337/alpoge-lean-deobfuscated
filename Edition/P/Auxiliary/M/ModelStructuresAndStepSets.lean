/- Reading edition
Packages a rational measured system with filtrations attached to points, satisfying
movement invariance, normalization, additivity and degree compatibility, and defines the
sets of filtration steps reachable from admissible points.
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
    (g : Equiv.Perm (Config N)), (∀ i, (x i).ImportedChain) → IsLocalRenaming g →
    FiniteRankModel.size2 (columnSpan v fun i => (F ((x i).move g)).step (a i)) =
      FiniteRankModel.size2 (columnSpan v fun i => (F (x i)).step (a i))
  normal : GaussianStepIntersections PartitionPath.ImportedChain F
  add : ∀ (I I' : Finset N) (x x' : PartitionPath N), x.ImportedChain → x'.ImportedChain → x.Adapted2 I → x'.Adapted2 I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : DisjointDimensionProduct PartitionPath.ImportedChain F
  Δ : ℕ → Functional N
  transfer_prime_family_laws : PrimeDefects PartitionPath.ImportedChain (integratedColumnDimension F) Δ

def ImportedModel.toPointModel2 (m : ImportedModel) : PointModel BinaryIndex :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.transfer_prime_family_laws⟩

structure DegreeCompatible (Q : PartitionPath N → Prop) (J : Functional N) (M : FiniteRankModel.{0} ℚ) (F : PartitionPath N → M.F) : Prop where
  mass : M.mass2 = 1
  zero : F PartitionPath.topPath = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Scheme2 N ρ κ), s.IsStandard Q → integratedColumnDimension F s = J s

def stepSet {K : Type} [Field K] {M : FiniteRankModel.{u} K} (Q : PartitionPath N → Prop) (F : PartitionPath N → M.F) : Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
def stepAt {K : Type} [Field K] {M : FiniteRankModel.{u} K} (Q : PartitionPath N → Prop) (F : PartitionPath N → M.F)
    (p : {x // Q x} × ℝ) : M.Sub Unit := (F p.1.1).step p.2

end AuxiliaryTheory
