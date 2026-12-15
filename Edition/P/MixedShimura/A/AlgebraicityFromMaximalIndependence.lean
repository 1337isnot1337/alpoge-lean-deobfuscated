/- Reading edition
Shows that if no coordinate can be added to an algebraically independent tuple a, then
every coordinate satisfies a nonzero polynomial over the rational function field evaluated
at a.
-/

import P.MixedShimura.G.GermEvaluationOfRationalFunctions
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.BinaryPolynomial2.ProjectiveVarieties2
open Filter Topology MvPolynomial
variable {n : ℕ} {K : Subfield ℂ} {a : Fin n → ℂ}

theorem algebraic_of_maximal_independent (hind : AlgebraicIndependent K a) {κ : Type} (x : κ → ℂ)
    (hmax : ∀ k, ¬ AlgebraicIndependent K fun o : Option (Fin n) => o.elim (x k) a) :
    ∀ k, ∃ P : Polynomial (Frame2 n K), P ≠ 0 ∧ P.eval₂ (specializationHom hind) (x k) = 0 := by
  intro k
  have h1 : ¬ Transcendental (Algebra.adjoin K (Set.range a)) (x k) := fun ht =>
    hmax k (AlgebraicIndependent.option_iff.2 ⟨hind, ht⟩)
  obtain ⟨P, hP, hPe⟩ := not_not.1 h1
  let adjoinToFrac : Algebra.adjoin K (Set.range a) →+* Frame2 n K :=
    (algebraMap (MvPolynomial (Fin n) K) (Frame2 n K)).comp hind.aevalEquiv.symm.toRingEquiv.toRingHom
  have hAdjoinToFracInj : Function.Injective adjoinToFrac :=
    (IsFractionRing.injective (MvPolynomial (Fin n) K) (Frame2 n K)).comp hind.aevalEquiv.symm.injective
  have hcomp : (specializationHom hind).comp adjoinToFrac = (Algebra.adjoin K (Set.range a)).val.toRingHom := by
    refine RingHom.ext fun s => ?_
    show specializationHom hind (algebraMap _ _ (hind.aevalEquiv.symm s)) = (s : ℂ)
    rw [fieldEval_algebraMap, ← hind.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨P.map adjoinToFrac, (Polynomial.map_ne_zero_iff hAdjoinToFracInj).2 hP, ?_⟩
  rw [Polynomial.eval₂_map, hcomp]
  rw [Polynomial.aeval_def] at hPe
  exact hPe

end MixedShimura2.BinaryPolynomial2.ProjectiveVarieties2
