/- Reading edition
Describes valuation rings satisfying growth conditions through finitely many finite sets,
transfers algebraicity between algebra structures, and combines inputs to obtain
coefficient control at weight zero.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2.D

theorem Algebraic3.exists_finite_family_iff_isGrowthFunction {E ι : Type} [Field E] [CharZero E] {t : ℕ} (x : ι → E) (ψ : Fin t → MvPolynomial ι ℚ) :
    ∃ 𝒯 : Set (Set E), 𝒯.Finite ∧ ∀ O : ValuationSubring E, Over ℚ O → ((∃ T ∈ 𝒯, T ⊆ O) ↔ Good ψ O x) := by
  refine ⟨(fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, (Set.toFinite _).image _,
    fun O hOValid => ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨l, fun z => ?_, rfl⟩, Set.insert_subset ?_ (Set.range_subset_iff.2 h)⟩⟩⟩
  · rintro ⟨_, ⟨l, n, rfl⟩, h⟩
    have m : ∀ i, x i ∈ O := fun i => h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have a : ∀ P : MvPolynomial ι ℚ, aeval x P ∈ O := fun P => by
      induction P using MvPolynomial.induction_on with
      | C c => rw [aeval_C]; exact hOValid c
      | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (m i)
    have b := (O.valuation_le_one_iff _).2 (h (Set.mem_insert _ _))
    rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 n)] at b
    exact ⟨m, l, le_antisymm ((O.valuation_le_one_iff _).2 (a _)) b⟩
  · rw [z, map_zero] at e
    exact zero_ne_one e
  · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])

theorem Algebraic3.mem_adjoin_algebra_instance_irrel {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2

theorem coefficient_control_of_inputs : CoreHypotheses → (∀ a, 0 < a → ExistsInvariantFormMetric a 0) → SmoothCanonicalClassExists → ProjectiveVarieties2.UniformFrameExistence → GenericHeightBoundHolds → ∀ a, 0 < a → coefficientControl a 0 := by
  intro o hm cl fib hInterpAux a ha s N n d t E _ _ x ψ top interp hInterpSpec
  obtain ⟨𝒯, fin, hT⟩ := Algebraic3.exists_finite_family_iff_isGrowthFunction x ψ
  obtain ⟨c', θ, hcTheta, tor⟩ := hm a ha N n d (multiDegreeIndex s N d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, hFibA, hFibB, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 hcTheta ℚ E (ofCoeffs2 x) 𝒯 ((hC E _).2 interp) fin
    fun T q O hOValid l => ⟨_, 1, hInterpSpec O ((hT O hOValid).1 ⟨T, q, l⟩), (o.linearSubst4 _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, hInterpAux E _ t p m x ψ τ f top hFibA hFibB fun O hOValid => by simpa only [hT O hOValid] using fr O hOValid,
    fun α => Algebraic3.mem_adjoin_algebra_instance_irrel _ _ _ _ (ga α)⟩

end ProjectiveVarieties2.D
