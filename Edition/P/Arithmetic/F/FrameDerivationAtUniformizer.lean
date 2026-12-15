/- Reading edition
Shows that a frame derivation does not vanish on a uniformizer at a place, and that the
canonical order of the frame at that place equals minus the order of this derivative.
-/

import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

namespace ArithmeticCore.ValuedFunctionFields

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem Place5.valuation_order_zero (P : Place5 k F) : P.order3 0 = 0 := by
  unfold Place5.order3
  simp only [ZeroMemClass.zero_mem, if_true]
  unfold Place5.idealOrder2
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem Frame.derivation_ne_zero_of_order_one3 (hC : orderConstZero) (hE : ExistsDerivationOfNonconstant) (hO : derivationUnique) (Φ : Frame k F)
    (P : Place5 k F) {z : F} (hz : P.order3 z = 1) : Φ.D z ≠ 0 := by
  have hnc : ∀ c : k, z ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.valuation_order_zero] at hz
      exact absurd hz (by norm_num)
    · rw [hc, hC k F P c h0] at hz
      exact absurd hz (by norm_num)
  obtain ⟨derivIndex, hDz⟩ := hE k F z hnc
  intro h
  have hD := hO k F derivIndex Φ.D z hDz
  rw [h, zero_smul] at hD
  have := Φ.hD
  rw [hD] at this
  simp at this

theorem Frame.canonical_order_eq_neg_order_deriv (hC : orderConstZero) (hE : ExistsDerivationOfNonconstant) (hO : derivationUnique) (hK : canonicalOrderUniformizer) (Φ : Frame k F)
    (P : Place5 k F) {z : F} (hz : P.order3 z = 1) : Φ.D z ≠ 0 ∧ Φ.K P = -(P.order3 (Φ.D z)) :=
  ⟨Φ.derivation_ne_zero_of_order_one3 hC hE hO P hz, hK k F Φ P z hz⟩

end ArithmeticCore.ValuedFunctionFields
