/- Reading edition
Combines the supplied estimates and a transcendence basis criterion, separating the cases
of zero and positive basis size.
-/

import P.Arithmetic.D.DependencyChainOfStatements
import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module
open scoped NNReal

theorem finite_generation_bound_of_basis_cases : EffectiveDifferenceReduction := by
  intro hA hP hD hH hR hW hB F M _ _ _ _ _ fg P N H Z ε hε hBound h
  obtain ⟨_ | r, x, hx⟩ := (hR F M).1 fg
  · refine ⟨0, 1, one_ne_zero, fun v hv => ?_⟩
    have := hx.fin
    rw [Set.range_eq_empty, adjoin_empty] at this
    have : FiniteDimensional F M := .trans F (⊥ : IntermediateField F M) M
    have e : size (fun i => v (id i)) Z = 1 := le_antisymm (size_le_iff.2 ⟨le_rfl, fun z _ => by
      rcases eq_or_ne z 0 with rfl | z0
      exacts [by simp, ((hA F M v hv).2 z z0 (Algebra.IsAlgebraic.isAlgebraic z)).le]⟩) (one_le_size _ _)
    simp only [zero_smul, zero_sub, Pi.neg_apply, logSize, e]
    simp
  obtain ⟨l, X, W, c⟩ := hB F M r x hx
  obtain ⟨P', -, p, hPEq⟩ := hP M P H
  obtain ⟨N', -, q, hNEq⟩ := hP M N H
  obtain ⟨n, hn⟩ := hW _ _ _ r l X W _ ⟨P', hBound.mono p, rfl⟩ _ ⟨N', hBound.mono q, rfl⟩ _ ⟨H, hBound, rfl⟩ ε hε fun A a => by
    obtain ⟨η, γ, e, g, c⟩ := c A a
    rw [c _ hBound, c _ (hBound.mono p), c _ (hBound.mono q), (hH F M η e).1 _ _ _ hPEq, (hH F M η e).1 _ _ _ hNEq]
    nlinarith [mul_le_mul_of_nonneg_left (h η e) g.le]
  obtain ⟨a, ha⟩ := hD F M H Z hBound
  refine ⟨a * n, ?_⟩
  have := Vojta.add (Vojta.nsmul_mem2 hn a) ha
  rwa [hPEq, hNEq, add_sub_add_right_eq_sub, smul_sub, sub_add_sub_cancel, smul_smul] at this

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
