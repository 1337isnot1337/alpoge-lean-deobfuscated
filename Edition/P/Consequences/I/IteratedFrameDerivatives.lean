/- Reading edition
Defines iterated frame derivations by composing linear maps along a list and evaluates
polynomial families after normalizing coordinates at a chosen chart.
-/

module
public import P.Consequences.G.GenericFramesAndHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace ValuationWitnessHeightReduction
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def iteratedDeriv3 (Φ : ω.GenericFrame o ξ) (w : List (Fin Φ.n)) : K →ₗ[k] K :=
  w.foldr (fun j f => (Φ.D j).toLinearMap ∘ₗ f) LinearMap.id

@[simp] theorem iterated_deriv_nil (Φ : ω.GenericFrame o ξ) (g : K) : iteratedDeriv3 Φ [] g = g := rfl

theorem iterated_deriv_cons (Φ : ω.GenericFrame o ξ) (j : Fin Φ.n) (w : List (Fin Φ.n)) (g : K) :
    iteratedDeriv3 Φ (j :: w) g = Φ.D j (iteratedDeriv3 Φ w g) := rfl

def chartEval3 {ι' : Type} (ξ : Fin (r + 1) → K) (σ : ι' → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1))
    (i : ι') : K :=
  aeval (fun l => ξ l / ξ b) (σ i)

end ValuationWitnessHeightReduction
end ArithmeticResults.LogCotangent2
