/- Reading edition
Defines a relation between rectangle profiles differing at one automorphism, weighted
residue mixtures in two models, and coordinate updates by transvections at selected
positions.
-/

module
public import P.AuxiliaryBounds.R.ResidueLiftPointMap
public import P.AuxiliaryBounds.G.GaloisRectangleDecrementChains
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def singleRectangleChange {g : ExtendedGridPoint} {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (x y : ν) (τ : L ≃ₐ[ℚ] L)
    (lo hi : ℝ) : Prop :=
  ∃ A B : (L ≃ₐ[ℚ] L) → RectangleRepresentation g, (∀ τ', a (x, τ') = (A τ').toBoundedStep) ∧ (∀ τ', a (y, τ') = (B τ').toBoundedStep) ∧
    (∀ τ', τ' ≠ τ → B τ' = A τ') ∧ (∀ i, (A τ).φ i = 1) ∧ IsUnitDecrementOnBand (A τ) (B τ) lo hi

def stageResidueMixture (w : Setup2 L) (p : Place2 L) {κ ν : Type} [Fintype κ] {AlgNumbers : ν → ℕ} (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ))
    (pos : κ → ν) (s : κ → ℝ≥0) : (w.stageFactor p).T.toMeasuredLattice.X :=
  (w.stageFactor p).nu2 (mixRows w.W (fun α => residueLiftMap p (X (pos α))) s)

def reducedResidueMixture (w : Setup2 L) (p : Place2 L) {κ ν : Type} [Fintype κ] {AlgNumbers : ν → ℕ} (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ))
    (pos : κ → ν) (t : κ → ℝ≥0) : (w.A.res p.1.P).M.F :=
  mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (X (pos α))) t

open Classical in
def transvectSelectedRows (w : Setup2 L) {κ ν : Type} {AlgNumbers : ν → ℕ} (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → SampleDomain → ResidueVector w.D ω) : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ) :=
  fun γ => if h : ∃ α, pos α = γ then w.shiftByIntegralVector 1 (X γ) (w.galoisIntegerLift 1 (W h.choose)) else X γ

end ZeroEstimates.Field.Quantitative2.LowerBound
