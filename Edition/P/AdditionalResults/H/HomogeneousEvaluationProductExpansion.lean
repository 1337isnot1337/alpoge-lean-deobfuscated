/- Reading edition
Characterizes functions represented by degree k homogeneous polynomials as linear
combinations of ordered products of k coordinate functions.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace Model4.H

open NumberField AbelianVarietyArithmetic Hypotheses Matrix Complex

theorem exists_homogeneous_eval_iff_exists_sum_prod {ι : Type} [Fintype ι] {α : Type} (g : α → ι → ℂ) (F : α → ℂ) (k : ℕ) :
    (∃ P : MvPolynomial ι ℂ, P.IsHomogeneous k ∧ ∀ u, F u = MvPolynomial.eval (g u) P) ↔
      ∃ x : (Fin k → ι) → ℂ, ∀ u, F u = ∑ i, x i * ∏ j, g u (i j) := by
  constructor
  · rintro ⟨P, h, e⟩
    rw [← MvPolynomial.mem_homogeneousSubmodule, ← MvPolynomial.homogeneousSubmodule_one_pow,
      MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.span_pow] at h
    have : P ∈ Submodule.span ℂ (Set.range fun i : Fin k → ι =>
        ∏ j, (MvPolynomial.X (i j) : MvPolynomial ι ℂ)) := by
      refine Submodule.span_mono (fun a ha => ?_) h
      obtain ⟨f, f1, rfl⟩ := Set.mem_pow_iff_prod.1 ha
      choose i hi using f1
      exact ⟨i, Finset.prod_congr rfl fun j _ => hi j⟩
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨x, fun u => by simp [e]⟩
  · rintro ⟨x, e⟩
    refine ⟨∑ i, MvPolynomial.C (x i) * ∏ j, MvPolynomial.X (i j),
      .sum _ _ _ fun i _ => .C_mul ?_ _, fun u => by simp [e]⟩
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun j => (MvPolynomial.X (i j) : MvPolynomial ι ℂ)) (fun _ => 1)
      fun j _ => MvPolynomial.isHomogeneous_X _ _

end Model4.H
