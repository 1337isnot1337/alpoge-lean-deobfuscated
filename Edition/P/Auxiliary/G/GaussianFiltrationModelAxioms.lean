/- Reading edition
Defines submodule constructions and an integral dimension functional, then specifies a
rational filtration model with Gaussian intersection dimensions, renaming invariance and
multiplicativity on disjoint supports.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator
public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

open Classical in
def SubmoduleModel.Sub.vectorTimesRow {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (SubmoduleModel.Sub.stack fun _ : κ => S) ⊓
    (SubmoduleModel.Sub.stack fun _ : ι => T).comap2 fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0

variable {N : Type} [SizedIndex N] [DecidableEq N] {K : Type} [Field K]

def columnSpan {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, SubmoduleModel.Sub.mapVector (fun j => (v j i : K)) (U i)

open Classical in
def integratedColumnDimension {M : FiniteRankModel.{u} K} (F : PartitionPath N → M.F) : Functional N := fun {ρ _} s =>
  if h : Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (FiniteRankModel.size2 (columnSpan s.v fun i => (F (s.x i)).step (b - s.β i)) -
      if b < 0 then (Fintype.card ρ : ℝ) else 0)
  else 0

def supportedSteps {M : FiniteRankModel.{u} K} (Q : PartitionPath N → Prop) (F : PartitionPath N → M.F) (I : Finset N) :
    Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.Adapted2 I ∧ U = (F x).step a}

def DisjointDimensionProduct {M : FiniteRankModel.{u} K} (Q : PartitionPath N → Prop) (F : PartitionPath N → M.F) : Prop :=
  ∀ (I I' : Finset N), Disjoint I I' → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ), SubmoduleModel.Generated (supportedSteps Q F I) ι S → SubmoduleModel.Generated (supportedSteps Q F I') κ T →
    FiniteRankModel.size2 (M := M) (S.vectorTimesRow T) = FiniteRankModel.size2 S * FiniteRankModel.size2 T

def GaussianStepIntersections {M : FiniteRankModel.{u} K} (Q : PartitionPath N → Prop) (F : PartitionPath N → M.F) : Prop :=
  ∀ (I : Finset N) (x x' : PartitionPath N), Q x → Q x' → PartitionPath.Comparable3 I x x' → ∀ p q r : ℝ,
    p ^ 2 = PartitionPath.quantileInner I x x → p * q = PartitionPath.quantileInner I x x' →
    q ^ 2 + r ^ 2 = PartitionPath.quantileInner I x' x' →
    ∀ a b, FiniteRankModel.size2 (M := M) ((F x).step a ⊓ (F x').step b) = gaussianQuadrant p q r a b

open MetricCone in
structure ImportedModel where
  M : FiniteRankModel.{0} ℚ
  mass : M.mass2 = 1
  F : PartitionPath BinaryIndex → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionPath BinaryIndex) (a : κ → ℝ)
    (g : Equiv.Perm (Config BinaryIndex)), (∀ i, (x i).ImportedChain) → IsLocalRenaming g →
    FiniteRankModel.size2 (columnSpan v fun i => (F ((x i).move g)).step (a i)) =
      FiniteRankModel.size2 (columnSpan v fun i => (F (x i)).step (a i))
  normal : GaussianStepIntersections PartitionPath.ImportedChain F
  add : ∀ (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex), x.ImportedChain → x'.ImportedChain → x.Adapted2 I → x'.Adapted2 I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : DisjointDimensionProduct PartitionPath.ImportedChain F
  Δ : ℕ → Functional BinaryIndex
  transfer_prime_family_laws : PrimeDefects PartitionPath.ImportedChain (integratedColumnDimension F) Δ

def HasGaussianFiltrationModel : Prop := Nonempty ImportedModel

end AuxiliaryTheory
