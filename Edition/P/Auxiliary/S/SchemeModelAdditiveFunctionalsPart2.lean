/- Reading edition
Shows integrated column dimensions of a scheme dimension model are sum additive and
diagonally normalized, and assembles local prime functionals with entropy bounds into a
global chain functional.
-/

module

public import P.Auxiliary.S.SchemeFunctionalAxiomsPart2
import P.Auxiliary.I.IntegratedColumnDimension
import P.Auxiliary.P.PartitionEntropyNonnegativity
import P.Auxiliary.E.ExhaustiveUltralimitFunctionalsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

theorem SchemeDimensionModel.integrated_column_dimension_sum {F : Flat} (Z : SchemeDimensionModel F) (I : Finset BinaryIndex) (E : Finset ℝ) :
    IsSumAdditive I E (integratedColumnDimension Z.F) := by
  intro _ _ _ _ _ _ _ _ _ _
  exact AuxiliaryTheory.integrated_column_dimension_sum Z.mass _ Z.F

theorem SchemeDimensionModel.integrated_dimension_diagonal {F : Flat} (Z : SchemeDimensionModel F) (I : Finset BinaryIndex) (E : Finset ℝ) :
    IsDiagonalNormalized I E (integratedColumnDimension Z.F) := by
  intro ρ _ _ x β hx
  beta_reduce
  rw [integrated_column_dimension_eq_integral]
  refine (identity_column_integral_eq_sum Z.mass (fun j => Z.F (x j)) β).trans ?_
  simp [FunctionalUltralimits.firstMoment_eq_zero_of_adapted Z.normal (hx _).1 (hx _).2.1]

theorem exists_prime_defects_of_local (J : Functional BinaryIndex)
    (h : ∀ (I : Finset BinaryIndex) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) →
      ∃ Δ : ℕ → Functional BinaryIndex,
      (∀ ℓ ∈ P, LocalPrimeAxioms I E (Δ ℓ) J ℓ ∧ IsSumAdditive I E (Δ ℓ) ∧ IsDiagonalNormalized I E (Δ ℓ)) ∧ HasDefectEntropyBound I E J P Δ) :
    ∃ Δ, PrimeDefects PartitionPath.ImportedChain J Δ := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter (Finset BinaryIndex × Finset ℝ × Finset ℕ),
      ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a :=
    ⟨.of atTop, fun a₀ => Ultrafilter.of_le atTop (eventually_ge_atTop a₀)⟩
  choose Δ hΔ using fun a : Finset BinaryIndex × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, FunctionalUltralimits.ultralimit_primeDefects (U := U) (I := fun a => a.1)
    ⟨fun I₀ => (hU (I₀, ∅, ∅)).mono fun a ha => ha.1,
      fun E₀ hE => (hU (∅, E₀, ∅)).mono fun a ha e he => mem_filter.2 ⟨ha.2.1 he, hE e he⟩,
      fun a e he => (mem_filter.1 he).2⟩
    (fun ℓ hℓ => (hU (∅, ∅, {ℓ})).mono fun a ha => mem_filter.2 ⟨ha.2.2 (mem_singleton_self ℓ), hℓ⟩)
    (fun a => (hΔ a).1) fun a => (hΔ a).2⟩

end AuxiliaryTheory.PlanarValuation
