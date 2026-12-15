/- Reading edition
Defines explicit bounds for theta cones, regular functions and frame realizations,
formulates computability requirements and derives the corresponding existence statements
by forgetting the bounds.
-/

module
public import P.AbelianHeights.C.ComputableThetaHeightBounds
public import P.AbelianHeights.T.ThetaConeRegularityStatementPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace Cone

variable (𝒞 : Cone)

def HasComplexityAtMost (s : ℕ) : Prop :=
  ∃ (polys4 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (q : 𝒞.η → Polynomial (MvPolynomial 𝒞.θ ℤ)),
    Ideal.span (polys4 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I ∧ polys4.card ≤ s ∧
    (∀ G ∈ polys4, G.totalDegree ≤ s ∧ ∀ a, |G.coeff a| ≤ s) ∧
    (∀ y, (q y).Monic ∧ (q y).eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I ∧
      (q y).natDegree ≤ s ∧
      ∀ k, ((q y).coeff k).totalDegree ≤ s ∧ ∀ a, |((q y).coeff k).coeff a| ≤ s) ∧
    Fintype.card 𝒞.θ ≤ s ∧ Fintype.card 𝒞.η ≤ s ∧ Fintype.card 𝒞.Φ ≤ s ∧ Fintype.card 𝒞.A ≤ s ∧
    (∀ y, 𝒞.wt y ≤ s) ∧ 𝒞.k₁ ≤ s ∧
    (∀ f, (𝒞.W f).totalDegree ≤ s ∧ ∀ a, |(𝒞.W f).coeff a| ≤ s) ∧
    (∀ α, (𝒞.Δ α).totalDegree ≤ s ∧ ∀ a, |(𝒞.Δ α).coeff a| ≤ s) ∧
    (∀ α i, (𝒞.eqn α i).totalDegree ≤ s ∧ ∀ a, |(𝒞.eqn α i).coeff a| ≤ s)

def RegularFunctionsWithPrimeBound (g e b : ℕ) (p₀ : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ d < p →
    ∀ x : Fin d → CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) (PrimeCoordinates.PrimeFieldClosure p), (∀ j, 𝒞.IsPoint2 (x j)) →
      ∃ P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.lossWeight v.1.1 * p ^ v.1.2) (p * e + b) ∧
          (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev (PrimeCoordinates.PrimeFieldClosure p) _ (x j) (P f) ≠ 0) ∧
        ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S),
          𝒞.IsPoint2 y →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (PrimeCoordinates.PrimeFieldClosure p) _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (PrimeCoordinates.PrimeFieldClosure p) _ y (P f')) ∧
          ∀ f (t : WittVector p S), t.coeff 0 = 1 →
            ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t ^ 𝒞.lossWeight l * y l) (P f) =
              ev (PrimeCoordinates.PrimeFieldClosure p) _ y (P f)

theorem regular_functions_of_prime_bound {g e b : ℕ} {p₀ : ℕ → ℕ} (h : 𝒞.RegularFunctionsWithPrimeBound g e b p₀) :
    𝒞.WittLiftProperty g e b := fun d => ⟨p₀ d, fun p _ hp => h d p hp⟩

end Cone

def ThetaConeWithBounds (M₀ : ℕ → ℕ) (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M →
    ∃ 𝒞 : Cone, 𝒞.HasThetaFrameRealization g M ∧ 𝒞.HasComplexityAtMost (s g M) ∧
      𝒞.RegularFunctionsWithPrimeBound g (g * thetaFrameExponent g - 2) (b g M) (p₀ g M)

def ComputableThetaConeBounds : Prop :=
  ∃ (M₀ : ℕ → ℕ) (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ),
    Computable M₀ ∧ Computable₂ s ∧ Computable₂ b ∧
      Computable (fun x : ℕ × ℕ × ℕ => p₀ x.1 x.2.1 x.2.2) ∧ ThetaConeWithBounds M₀ s b p₀

theorem theta_cone_existence_of_bounds {M₀ : ℕ → ℕ} {s b : ℕ → ℕ → ℕ} {p₀ : ℕ → ℕ → ℕ → ℕ}
    (h : ThetaConeWithBounds M₀ s b p₀) : thetaConeExistenceStatement := by
  intro g hg
  obtain ⟨hpos, h'⟩ := h g hg
  refine ⟨M₀ g, hpos, fun M hM hdvd => ?_⟩
  obtain ⟨𝒞, hθ, -, hS⟩ := h' M hM hdvd
  exact ⟨𝒞, b g M, hθ, 𝒞.regular_functions_of_prime_bound hS⟩


def FrameRealizabilityWithLevelBound (M₀ : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M → frameRealizableOverExtension g M

theorem eventual_frame_of_level_bound {M₀ : ℕ → ℕ} (h : FrameRealizabilityWithLevelBound M₀) : eventualFrameRealizability :=
  fun g hg => ⟨M₀ g, (h g hg).1, (h g hg).2⟩

end ArithmeticCore.AbelianHeights2
