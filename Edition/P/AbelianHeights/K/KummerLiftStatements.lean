/- Reading edition
Defines statements asserting Kummer generators for prime cyclic extensions, valuation
lifts through degree p Kummer extensions with controlled form norms, and rescaling of
frames that moves an element closer to one.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.Lift
open Module Polynomial IntermediateField
open scoped NNReal

def KummerGeneratorExists : Prop := forallTowers fun E F _ _ _ _ _ _ => ∀ (l : ℕ) (σ : F ≃ₐ[E] F), l.Prime →
  finrank E F = l → σ ≠ 1 → ∃ (ζ : AlgebraicNumbers3) (z : F), IsPrimitiveRoot ζ l ∧ z ≠ 0 ∧
    σ z = algebraMap AlgebraicNumbers3 F ζ * z ∧ z ^ l ∈ Set.range (algebraMap E F) ∧ E⟮z⟯ = ⊤

def KummerValuationLift : Prop := TopFormCoordinates → TopFormBaseChange → ScaledPointProperties → RealValuationExtension → sharpWitnessExists → DifferentialFrameExchange → FrameLifting →
  forallTowers fun E F _ _ _ _ _ _ => ∀ (s : FinitePlace5) (g : ℕ) (v : Valuation E ℝ≥0) (T x : Fin g → E) (φ ψ f u : E)
    (σ : F ≃ₐ[E] F) (z : F) (ζ c : AlgebraicNumbers3), finrank E F = s.p → IsSharpFrame s v T →
    tripleForm AlgebraicNumbers3 φ x = tripleForm AlgebraicNumbers3 ψ T → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v u ≤ 1 →
    (∀ t, 1 ≤ v (u - t ^ s.p)) → v f = 1 → f = 1 + algebraMap AlgebraicNumbers3 E c ^ s.p * u → z ^ s.p = algebraMap E F f →
    σ z = algebraMap AlgebraicNumbers3 F ζ * z → ∃ w : Valuation F ℝ≥0,
      isFormNormAt s w (tripleForm AlgebraicNumbers3 (algebraMap E F φ) (algebraMap E F ∘ x)) (v ψ * (s.v (ζ - 1) / s.v c) ^ (s.p - 1)) ∧
        ∀ y, w (σ y - y) * s.v c ≤ s.v (ζ - 1) * w y

def FrameRescaling : Prop := TopFormCoordinates → ScaledPointProperties → IntegralSpecialization → forallFieldPlaces fun E _ _ s v =>
  ∀ (g : ℕ) (T : Fin g → E) (ψ f : E) (c : AlgebraicNumbers3) (r : ℝ≥0), IsSharpFrame s v T → ψ ≠ 0 → v (f - 1) ≤ r →
    r < 1 → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation E ℝ≥0) (T' : Fin g → E) (k : AlgebraicNumbers3), IsLocallyDiscreteExtension s v' ∧
      IsBoundedDifferentialFrame v' T' ∧ tripleForm AlgebraicNumbers3 ψ T = tripleForm AlgebraicNumbers3 (ψ * algebraMap AlgebraicNumbers3 E c ^ g) T' ∧ v' ψ = v ψ ∧ k ≠ 0 ∧
        v' (f / algebraMap AlgebraicNumbers3 E k ^ s.p - 1) ≤ r * s.v c

def KummerSimpleRoots : Prop := ScaledPointProperties → forallTowers fun E F _ _ _ _ _ _ => ∀ (s : FinitePlace5)
  (v : Valuation F ℝ≥0) (ζ : AlgebraicNumbers3) (z : F) (f : E), finrank E F = s.p →
    (∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c) → IsPrimitiveRoot ζ s.p → E⟮z⟯ = ⊤ → z ^ s.p = algebraMap E F f →
    v (algebraMap E F f - 1) ≤ s.v (ζ - 1) ^ s.p → IsUnramifiedPrimitiveElement E v ((z - 1) / algebraMap AlgebraicNumbers3 F (ζ - 1))

end ArithmeticCore.AbelianHeights2.Dual.Lift
