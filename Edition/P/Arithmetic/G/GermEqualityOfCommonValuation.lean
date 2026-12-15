/- Reading edition
Uses a linear map on constant vectors and weight normalization to show every valuation
lies over matching nodes in two pole approximate models
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem germ_equality_of_common_valuation2 : GermEqualityOfInputs := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' e he x
  have hC := G.saturated_of_lift_base
  let φ : (S.ι → L) →ₗ[L] ∀ i, S.K i := .pi fun i => Algebra.linearMap L (S.K i) ∘ₗ .proj i
  let D : Divisor2 Ω F := Finsupp.single x (S.n + genus2 Ω F : ℤ)
  have hD : D.indexWeight = S.n + genus2 Ω F := Finsupp.sum_single_index rfl
  have h1 := hC.degreeMul Ω F X D
  have h2 := φ.finrank_range_le
  rw [finrank_fintype_fun_eq_card] at h2
  obtain ⟨q, hq, hvLeOne, hNotRange⟩ : ∃ q ∈ riemannRochSpace2 Ω D, (∀ i, M.v i q ≤ 1) ∧ (fun i => M.red i q) ∉ LinearMap.range φ := by
    by_contra h
    have := (W.reduce L Ω F t hB X b S M hM 1 (riemannRochSpace2 Ω D) (LinearMap.range φ)
      (fun h => one_ne_zero (congrFun h S.pos.some)) (hC.finiteDim _ _ _) inferInstance fun q hq h1 => by
        simp only [Pi.one_apply, mul_one] at h1 ⊢
        exact not_not.mp fun h2 => h ⟨q, hq, h1, h2⟩).1
    change _ ≤ S.n at h2
    omega
  obtain ⟨γ, hγ⟩ : ∃ γ : S.ComponentPlace, ¬γ.2.OrderAtLeast3 0 (M.red γ.1 q) := by
    by_contra h
    choose c hc using fun i => hC.liftBound2 L (S.K i) (M.red i q) fun P => not_not.mp fun h' => h ⟨⟨i, P⟩, h'⟩
    exact hNotRange ⟨c, funext fun i => (hc i).symm⟩
  have reg : ∀ y, y ≠ x → y.OrderAtLeast3 0 q := fun y hy => by
    simpa [D, Finsupp.single_eq_of_ne hy] using (hC.spaceMono _ _ _ q).mp hq y
  refine ⟨γ, not_not.mp fun h => hγ ((K.fill L Ω F t hB X b S M hM).value γ q
    ⟨fun y hy => reg y fun e => h (e ▸ hy), hvLeOne _, hvLeOne _⟩).1, not_not.mp fun h => hγ (.inr ?_)⟩
  obtain ⟨δ, hδ⟩ := e.surjective (S'.other4 (e γ))
  rw [← ((he γ).2 q (hvLeOne _)).1]
  rcases ((K.fill L Ω F t hB X b S' M' hM').value (e γ) q ⟨fun y hy => reg y fun e => h (e ▸ hy), (he γ).1 ▸ hvLeOne _, by
    rw [← hδ, (he δ).1]
    exact hvLeOne _⟩).1 with h | h
  · rw [h, Place5.valuation_order_zero]
  · exact h

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
