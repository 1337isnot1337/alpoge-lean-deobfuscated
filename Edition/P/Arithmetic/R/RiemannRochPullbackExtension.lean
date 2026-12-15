/- Reading edition
For a finite extension of function fields, finds a place above each base place and shows a
base element lies in L(D) exactly when its image lies in the ramification-weighted
pullback divisor space.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

section

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]

private theorem exists_place_above3 (hS : fundamentalIdentity) (P : Place5 k F) :
    ∃ Q : Place5 k E, Q.le_ack_five_factorial_add F = P ∧ 0 < Q.ramificationIndex F := by
  obtain ⟨S, hmem, hsum⟩ := hS k F E P
  have hSumNeZero : ∑ Q ∈ S, Q.ramificationIndex F ≠ 0 := by
    rw [hsum]
    exact Module.finrank_pos.ne'
  obtain ⟨Q, hQ, hQNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSumNeZero
  exact ⟨Q, (hmem Q).mpr hQ, Nat.pos_of_ne_zero hQNeZero⟩

private theorem algebra_map_mem_pullback_iff (hR : orderPullbackRamification) (hS : fundamentalIdentity) (hI : memRRSpaceIff) (D : Divisor2 k F)
    (D' : Divisor2 k E) (hD : ∀ Q : Place5 k E, D' Q = (Q.ramificationIndex F : ℤ) * D (Q.le_ack_five_factorial_add F)) (f : F) :
    algebraMap F E f ∈ riemannRochSpace2 k D' ↔ f ∈ riemannRochSpace2 k D := by
  rw [hI k E, hI k F]
  by_cases hf : f = 0
  · subst hf
    simp [Place5.OrderAtLeast3]
  have hf' : algebraMap F E f ≠ 0 := (map_ne_zero _).mpr hf
  simp only [Place5.OrderAtLeast3, hf, hf', false_or, hD]
  constructor
  · intro h P
    obtain ⟨Q, rfl, hpos⟩ := exists_place_above3 (E := E) hS P
    have h1 := h Q
    rw [hR k F E Q f hf] at h1
    have hQPos : (0 : ℤ) < Q.ramificationIndex F := by exact_mod_cast hpos
    nlinarith
  · intro h Q
    rw [hR k F E Q f hf]
    have h1 := h (Q.le_ack_five_factorial_add F)
    have hnn : (0 : ℤ) ≤ Q.ramificationIndex F := by positivity
    nlinarith

end

theorem pullback_mem_riemannRoch_iff : PullbackDivisorStep := by
  intro hR hS hI _ _ _ _ _ k F E _ _ _ _ _ _ _ _ _ _ D D' hD f
  exact algebra_map_mem_pullback_iff hR hS hI D D' hD f

end ArithmeticCore.ValuedFunctionFields
