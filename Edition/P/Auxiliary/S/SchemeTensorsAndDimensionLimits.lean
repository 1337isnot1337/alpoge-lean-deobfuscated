/- Reading edition
Defines scheme tensors, planar labels, weights and normalized values. A scheme dimension model has
mass one and matches integrated column dimensions to the flat’s normalized values in the limit
along scaleLevelFilter, with scale tending to infinity and level varying along the hyperfilter.
-/

module

public import P.Auxiliary.W.WeightedTensorValuationLaws
public import P.Auxiliary.B.BalancedBinaryWordsAndPartitionEntropy
public import P.Auxiliary.G.GaussianFiltrationModelAxioms

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open MetricCone

abbrev SchemeVertex (E : Finset ℝ) : Type := Bool ⊕ E

abbrev SchemeAlphabet (ρ κ : Type) (I : Finset BinaryIndex) (j : ℕ) : Type := (κ ⊕ ρ) × ClassWord I j

variable {ρ κ : Type}

def schemeAssignment (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) (r : ρ) (i : κ) (ω : BalancedWord I j) :
    SchemeVertex E → SchemeAlphabet ρ κ I j
  | .inl false => (.inl i, ω.classWord ⊥)
  | .inl true => (.inr r, ω.classWord ⊥)
  | .inr e => (.inl i, ω.classWord (s.x i e))

def schemeTensor [Fintype ρ] [Fintype κ] (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ)
    (z : SchemeVertex E → SchemeAlphabet ρ κ I j) : ℚ :=
  open Classical in
  ∑ r, ∑ i, ∑ ω : BalancedWord I j, if z = schemeAssignment s I E j r i ω then (s.v r i : ℚ) else 0

def schemeLabels (E : Finset ℝ) (j : ℕ) (L : ℝ) : SchemeVertex E → EuclideanPlane
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[e * dyadicScale j, 0]

def schemeWeights (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : SchemeVertex E → SchemeAlphabet ρ κ I j → ℝ
  | .inl false, (.inl i, _) => s.β i - scaledPathLogCount (s.x i) I j
  | _, _ => 0

def normalizedSchemeValue [Fintype ρ] [Fintype κ] {E : Finset ℝ} (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex)
    (j : ℕ) (L : ℝ) : ℝ :=
  Fintype.card ρ * (φ.weightedValue (schemeTensor s I E j) (schemeWeights s I E j) - L * (Real.log (Fintype.card ρ) + logBalancedWordCount I j))

def scaleLevelFilter : Filter (ℕ × ℕ) := atTop.curry (hyperfilter ℕ : Filter ℕ)

def Local2 (I : Finset BinaryIndex) (E : Finset ℝ) (x : PartitionPath BinaryIndex) : Prop := x.IsPosAdapted ∧ x.AdaptedTo I ∧ IsBreakpointSet x E

structure SchemeDimensionModel (flat : Flat) where
  M : FiniteRankModel.{0} ℚ
  mass : M.mass2 = 1
  F : PartitionPath BinaryIndex → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionPath BinaryIndex) (a : κ → ℝ)
    (g : Equiv.Perm (Config BinaryIndex)), (∀ i, (x i).IsPosAdapted) → IsLocalRenaming g →
    FiniteRankModel.relativeDimension (columnSpan v fun i => (F ((x i).move g)).step (a i)) =
      FiniteRankModel.relativeDimension (columnSpan v fun i => (F (x i)).step (a i))
  normal : GaussianStepIntersections PartitionPath.IsPosAdapted F
  add : ∀ (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex), x.IsPosAdapted → x'.IsPosAdapted → x.AdaptedTo I → x'.AdaptedTo I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : DisjointDimensionProduct PartitionPath.IsPosAdapted F
  link : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ),
    s.IsStandard (Local2 I E) →
    Tendsto (fun p : ℕ × ℕ => normalizedSchemeValue (ofFlat flat.toTensorValuation (schemeLabels E p.2 p.1)) s I p.2 p.1) scaleLevelFilter
      (𝓝 (integratedColumnDimension F s))

end AuxiliaryTheory.PlanarValuation
