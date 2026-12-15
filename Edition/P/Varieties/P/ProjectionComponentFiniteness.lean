/- Reading edition
Shows that ideals sharing a common projection polynomial fall into finitely many classes
up to birational equivalence over the algebraic closure, using minimal primes of the
projected hypersurface.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.G.GenericPointReductionMain
set_option autoImplicit false

namespace ProjectiveVarieties2.D
open MvPolynomial IntermediateField ProjectiveVarieties2.B.GenericPointReduction in
theorem birational_finiteness_of_hypotheses : GeometricHypotheses → BirationalFiniteness := by
  intro _ N n K _ χ 𝓘 h
  classical
  let Ω := AlgebraicClosure K
  let Q := fun (P : Ideal (MvPolynomial (Fin (n + 1)) Ω)) (I : Ideal (Poly2 N K)) => I ∈ 𝓘 ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (x : Fin N → R) (t : Fin (n + 1) → R),
    BirationalCase2.IsHomogeneousGenericPoint (I.map (MvPolynomial.map (algebraMap K Ω))) x ∧ adjoin Ω (Set.range t) = ⊤ ∧ RingHom.ker (aeval t : _ →ₐ[Ω] R) = P
  have F := (Ideal.span {MvPolynomial.map (algebraMap K Ω) χ}).finite_minimalPrimes_of_isNoetherianRing.image fun P => Classical.epsilon (Q P)
  refine ⟨F.toFinset, fun I m => ?_⟩
  obtain ⟨c0, R, _, _, x, t, f, r, g, z⟩ := h I m
  obtain ⟨m₁, R₁, _, _, x₁, t₁, f₁, g₁, k₁⟩ := Classical.epsilon_spec (p := Q _) ⟨I, m, R, _, _, _, _, f, g, rfl⟩
  obtain ⟨η, w⟩ := exists_surjective_algHom_of_ker_eq t₁ _ g₁ g k₁
  exact ⟨_, F.mem_toFinset.2 ⟨_, ker_aeval_mem_minimalPrimes_of_trdeg t g r ((map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap K Ω).injective)).2 c0) z, rfl⟩, m₁, R, _, _, _, _, f, ProjectiveVarieties2.B.GenericPointReduction.substitutedCoordinate f₁ η w⟩
end ProjectiveVarieties2.D
