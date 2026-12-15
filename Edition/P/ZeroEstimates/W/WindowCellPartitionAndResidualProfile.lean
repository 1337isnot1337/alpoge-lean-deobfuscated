/- Reading edition
Defines δ-fine measurable cell partitions of the admissible window with bounded
multiplicative width and function oscillation, proves their finite existence for bounded
measurable families, and defines piecewise lower-slope coefficients and residual profiles.
-/

module
public import P.ZeroEstimates.P.ProjectiveProfilePairDistanceIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.ProjectiveApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι]

def isFineWindowPartition (p : ℕ) (δ : ℝ) {κ : Type} (f : κ → ℝ → ℝ) (U : ι → Set ℝ) : Prop :=
  (∀ i, MeasurableSet (U i)) ∧ Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = admissibleWindow p ∧
    (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) ∧
    ∀ k i, ∀ μ ∈ U i, ∀ μ' ∈ U i, |f k μ - f k μ'| ≤ δ

theorem exists_fine_window_partition (hW : StandardWindowConventions) {δ : ℝ} (hδ : 0 < δ) {κ : Type} [Fintype κ] (f : κ → ℝ → ℝ)
    (hf : ∀ k, Measurable (f k) ∧ ∃ B : ℝ, ∀ μ, |f k μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ), isFineWindowPartition p δ f U := by
  have h0 : IsDecreasingProfile 0 (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  obtain ⟨ι, hι, U, -, -, hMeasSet, hUAux, hUc, hlo, -, -, -, -, -, hUFinal⟩ :=
    exists_piecewise_linear_profile_refinement (p := p) hW (n := 0) (a := fun _ => 0) (c := fun _ => 0) (fun _ => h0) (fun _ => h0)
      (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) hδ f hf
  exact ⟨ι, hι, U, hMeasSet, hUAux, hUc, hlo, hUFinal⟩

def cellSlope (n : ℕ) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0) (m : ℕ) (i : ι) : ℝ≥0 :=
  if m < n then ⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal else 0

def correctedLowerProfile (n : ℕ) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ => C j μ - ∑ m ∈ (Finset.range n).filter (j < ·), weightedIndicatorSum2 U (cellSlope n U A C) m μ

end ZeroEstimates.Cone.ProjectiveApproximation
