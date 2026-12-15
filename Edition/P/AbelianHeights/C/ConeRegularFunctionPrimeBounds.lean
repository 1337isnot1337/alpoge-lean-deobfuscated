/- Reading edition
Defines degree bounds for weight-zero variables, residue field atlas hypotheses, and
explicit prime thresholds for constructing weighted regular functions on cones.
-/

module
public import P.AbelianHeights.C.ConeWittPresentationReductions
public import P.AbelianHeights.E.EffectiveThetaConeAndFrameBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial SlotRelation

namespace Cone

variable (𝒞 : Cone)

def hasWeightZeroDegreeBound (c : ℕ) : Prop :=
  ∃ q : 𝒞.η → Polynomial (MvPolynomial 𝒞.θ ℤ),
    (∀ y, 𝒞.wt y = 0 →
      (q y).Monic ∧ (q y).eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) ∧
    ∑ y with 𝒞.wt y = 0, (q y).natDegree ≤ c

def hasSeparableRootAtlases (g e b p₁ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ),
    root.IsWeightedHomogeneous 𝒞.lossWeight 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₁ < p → (q.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p))).Separable ∧
      ∀ ω : PrimeCoordinates.PrimeFieldClosure p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : ProductCompatibility (PrimeCoordinates.PrimeFieldClosure p)) (𝒜 : LiftingAtlas 𝒮),
          Nonempty (𝒞.ReducedPresentation (𝒞.rootIdeal root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.lossWeight p = (p * e + b : ℕ)

structure RegularWittPolynomialFamily {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ) (P : 𝒞.Φ → CoordPolynomial k 𝒞.depth) : Prop where
  homogeneous : ∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.lossWeight v.1.1 * p ^ v.1.2) w
  weightedDeg_le : ∀ f, weightedTotalDegree (fun v => v.1.2) (P f) ≤ g
  exists_ne_zero : ∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0
  cross : ∀ (S : Type) [CommRing S] [Algebra k S] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.IsPoint2 y →
    ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')
  scale : ∀ (S : Type) [CommRing S] [Algebra k S] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.IsPoint2 y →
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev k _ (fun l => t ^ 𝒞.lossWeight l * y l) (P f) = ev k _ y (P f)

end Cone

namespace WittVectors2

def maxWithSum (p₁ b c : ℕ) : ℕ := max p₁ (b + c)

def boundedConePrimeThreshold (p₁ b s : ℕ) : ℕ := maxWithSum p₁ b (s * s)

def regularFunctionsFromDegreeBound (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ c : ℕ), 0 < g → 𝒞.hasSeparableRootAtlases g e b p₁ →
    𝒞.hasWeightZeroDegreeBound c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.RegularFunctionsWithPrimeBound g e b' fun _ => p₀ p₁ b' c

def regularFunctionsFromConeBound (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ s : ℕ), 0 < g → 𝒞.hasSeparableRootAtlases g e b p₁ →
    𝒞.HasComplexityAtMost s → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.RegularFunctionsWithPrimeBound g e b' fun _ => p₀ p₁ b' s

def regularFunctionsWeightIncrease (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' c : ℕ) (p₁ : ℕ → ℕ), 𝒞.RegularFunctionsWithPrimeBound g e b p₁ →
    𝒞.hasWeightZeroDegreeBound c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.RegularFunctionsWithPrimeBound g e b' fun d => p₀ (p₁ d) b' c

end WittVectors2

end ArithmeticCore.AbelianHeights2
