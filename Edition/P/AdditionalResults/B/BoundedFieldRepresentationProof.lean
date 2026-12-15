/- Reading edition
Assembles a bounded field representation result from frame coordinates, derivation spaces,
degree bounds and uniform denominator clearing, choosing a common multiplier and weight
from the supplied bounds.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
import P.AdditionalResults.R.RestrictedValuationsAndAlgebraicity
import P.AdditionalResults.B.BoundedDegreeFieldGenerators
set_option autoImplicit false

noncomputable section
namespace UniformBounds2.BoundedFieldRepresentations
open GT
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval restrictTotalDegree)

theorem bounded_field_representation_proof : UniformBounds2.IntegralityFromBoundedness := by
  intro frames _ deg uniform_denominator_clearing_proof bdd k _ _ _ N δ
  obtain ⟨B, hB⟩ := deg k N δ
  choose m₀ hm using bdd
  obtain ⟨m, mm⟩ : ∃ m, ∀ n ≤ N, m₀ n ≤ m := ⟨∑ n ∈ Finset.range (N + 1), m₀ n, fun n h =>
    Finset.single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨c, hc⟩ := uniform_denominator_clearing_proof N B m
  refine ⟨max c (Module.finrank k (restrictTotalDegree (Fin N) k c)), ?_⟩
  rintro X cut e ⟨L, _, _, ξ, a, b, W, gp, -, -, hW, ne, gt⟩
  obtain ⟨K, combined, hVanishIff, ev⟩ := exists_intermediateField_lift (k := k) ξ
  have mem : ∀ P : MvPolynomial (Fin N) k, aeval ξ P ∈ K := fun P => by rw [← ev]; exact Subtype.property _
  have le : W ≤ K := hW.le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => div_mem (mem _) (mem _)))
  letI : Algebra W K := (IntermediateField.inclusion le).toRingHom.toAlgebra
  haveI : IsScalarTower k W K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨-, n, z, D, _, _, tb, hTb, -⟩ := id gt
  obtain ⟨nN, σ, _, _, y, E, φ, coordForm, symplecticForm, fiberComparison, h⟩ := pull frames (fun O o => UniformBounds2.TowerTransitivityReduction.integral_or_comap_isDVR O o _) combined hVanishIff tb hTb
  have hVanishingIff : ∀ P, aeval combined P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨d, d0, hd⟩ := hc k K coordForm.fg σ y E coordForm combined symplecticForm hVanishIff fun θ hθ => opt coordForm.tb θ fun n e => hB X cut K combined hVanishingIff n _ fun i => by
    show Option.elim (e i) θ y ∈ _
    rcases e i with _ | s
    · exact hθ
    · exact Submodule.subset_span (symplecticForm ⟨s, rfl⟩)
  obtain ⟨a', b', h1, h2, h3⟩ := exists_bounded_degree_generators ξ W (Regular2 D m) (hm n m (mm n nN) k W z D interp gt tb hTb) ne (d := ((d * φ ^ m : K) : L))
    (fun e => mul_ne_zero d0 (pow_ne_zero _ fiberComparison) (Subtype.ext e)) (fun g r => by
      obtain ⟨P, p, q⟩ := point_bound_of_tuples_and_lattice combined c _ (hd _ (h m g r))
      exact ⟨P, p, by rw [← ev, q, ← mul_assoc]; rfl⟩) (le_max_right c _)
  exact ⟨L, _, _, ξ, a', b', W, gp, fun i => (h1 i).trans (le_max_left _ _), h2.trans (le_max_left _ _), h3, ne, gt⟩
end UniformBounds2.BoundedFieldRepresentations
