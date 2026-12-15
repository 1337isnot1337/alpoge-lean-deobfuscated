/- Reading edition
Realizes compatible opposite pairs of filtrations by a measure lattice and an isometric
additive map from L² functions, sending coordinate functions and their negatives to the
given filtrations.
-/

module

public import P.Auxiliary.M.MeasureLatticeLevelSetFiltrations
import P.Auxiliary.L.LevelSetSquareIntegrability
import P.Auxiliary.O.OppositeFiltrationMeasureModels

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]
open MetricCone
theorem CompatibleOppositePairs.exists_cellDecomposition {J : Type} [Countable J] {x x' : J → Filtration2 L} (h : CompatibleOppositePairs x x') :
    ∃ C : MeasureLattice (J → ℝ) L,
      (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, IsCellSplit (x j) (x' j) S) → C.IsCellSplit S :=
  Realization3.exists_cellDecomposition h
theorem CompatibleOppositePairs.exists_lp_isometry_of_opposite_pairs {J : Type} [Fintype J] {x x' : J → Filtration2 L} (h : CompatibleOppositePairs x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (level2 : Lp ℝ 2 ν → Filtration2 L), Isometry level2 ∧
      (∀ f g, level2 (f + g) = level2 f ⊞₂ level2 g) ∧ (∀ (c : ℝ≥0) f, level2 ((c : ℝ) • f) = c • level2 f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ level2 f = x j ∧ level2 (-f) = x' j) ∧
      (∀ f, (level2 f).extendedGroupLaw = ν.map f) ∧
      ∀ S, (∀ j, IsCellSplit (x j) (x' j) S) → ∀ f, IsCellSplit (level2 f) (level2 (-f)) S := by
  obtain ⟨C, hc, hk⟩ := Realization3.exists_cellDecomposition h
  refine ⟨C.ν, inferInstance, C.level2, C.isometry_filtration, C.filtration_add, fun c f => C.filtration_smul c f,
    fun j => MeasureFiltrations.exists_lp_of_opposite_level_sets C (measurable_pi_apply j) (hc j), C.law_eq_map,
    fun S hS f => (C.isCellSplit_iff S).1 (hk S hS) f⟩
theorem exists_witness2 {J : Type} {x x' : J → Filtration2 L} (C : MeasureLattice (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a)
    (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.level2 f = x j ∧ C.level2 (-f) = x' j :=
  MeasureFiltrations.exists_lp_of_opposite_level_sets C (measurable_pi_apply j) (h j)
end Filtration2

end AuxiliaryTheory
