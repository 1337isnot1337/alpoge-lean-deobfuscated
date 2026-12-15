/- Reading edition
Uses equality of valuation rings to identify places and the degree of single-point
divisors to transfer a Riemann–Roch type statement through constant field extensions under
fibre and pairing hypotheses.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace ConstantExtensionTransfer

private theorem place_ext_of_ring_eq2 {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : Place5 k F}
    (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

private theorem degree_single9 {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place5 k F)
    (n : ℤ) : Divisor2.indexWeight (Finsupp.single P n : Divisor2 k F) = n := by
  simp [Divisor2.indexWeight, Finsupp.sum_single_index]

end ConstantExtensionTransfer

open ConstantExtensionTransfer in
theorem riemann_roch_constant_extension_transfer : riemannRochLarge → infinitePlaces2 → ProjectiveModelStep := by
  intro hLocalAux hSupportFiber hPairNondeg _ hPl _ _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hC hC' hFiber
  have := hC
  have := hC'
  have : Nonempty (Place5 k F) := by
    have := hSupportFiber k F
    infer_instance
  obtain P := Classical.arbitrary (Place5 k F)
  obtain ⟨P', hP', hU⟩ := (hPl k F k' F' hC hC' hFiber).2 P
  set n : ℤ := ((2 * genus2 k F + 2 * genus2 k' F' : ℕ) : ℤ) with hn
  have h1 : ∀ (Q : Place5 k F) (Q' : Place5 k' F'), Q'.R.comap (algebraMap F F') = Q.R →
      (Finsupp.single P' n : Divisor2 k' F') Q' = (Finsupp.single P n : Divisor2 k F) Q := by
    intro Q Q' hQ
    by_cases hq : P = Q
    · subst hq
      simp [hU Q' hQ]
    · have hq' : P' ≠ Q' := by
        rintro rfl
        exact hq (place_ext_of_ring_eq2 (hP'.symm.trans hQ))
      simp [hq, hq']
  have h2 : ∀ Q' : Place5 k' F', (∀ Q : Place5 k F, Q'.R.comap (algebraMap F F') ≠ Q.R) →
      (Finsupp.single P' n : Divisor2 k' F') Q' = 0 := by
    intro Q' hQ
    have hq : P' ≠ Q' := by
      rintro rfl
      exact hQ P hP'
    simp [hq]
  have hPair := hPairNondeg k F k' F' hC hC' hFiber _ _ h1 h2
  have hF := hLocalAux k F (Finsupp.single P n) (by rw [degree_single9]; omega)
  have hF' := hLocalAux k' F' (Finsupp.single P' n) (by rw [degree_single9]; omega)
  rw [degree_single9] at hF hF'
  rw [hPair] at hF'
  omega

end ArithmeticCore.ValuedFunctionFields
