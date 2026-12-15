/- Reading edition
States that an isomorphism of subfields of ℂ extends to an automorphism of ℂ sending one
transcendence basis to another along a chosen bijection.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace ComplexAutExtension

def ExtendsAlongTranscendence : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (A A' : IntermediateField AlgebraicNumbers3 ℂ) (φ : A ≃ₐ[AlgebraicNumbers3] A') (ι κ : Type)
  (v : ι → ℂ) (w : κ → ℂ), IsTranscendenceBasis A v → IsTranscendenceBasis A' w → ∀ e : ι ≃ κ,
    ∃ σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ, (∀ x : A, σ x = φ x) ∧ ∀ l, σ (v l) = w (e l)

end ComplexAutExtension
end ArithmeticCore.AbelianHeights2.Dual
