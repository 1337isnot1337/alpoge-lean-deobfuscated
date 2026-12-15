/- Reading edition
Defines a localized Nullstellensatz, a uniform saturation exponent in large
characteristic, and degree-bounded ideal membership, and states that together they yield
uniform vanishing.
-/

module
public import P.AbelianHeights.W.WittChartCertificatesAndHeightBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

def localizedNullstellensatz : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (K : Type) [Field K]
    (f : MvPolynomial ι K),
    (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
      aeval x V.Δ ≠ 0 → aeval x f = 0) →
    ∃ s : ℕ, map (Int.castRingHom K) V.Δ ^ s * f ∈
      Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i))

def uniformSaturationExponent : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (G : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ),
    ∃ T p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p]
      (f : MvPolynomial ι K),
      (∃ s : ℕ, map (Int.castRingHom K) Δ ^ s * f ∈
        Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i))) →
      map (Int.castRingHom K) Δ ^ T * f ∈
        Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i))

def effectiveIdealMembership : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (G : κ → MvPolynomial ι ℤ), ∃ C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      f ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) →
      ∃ c : κ → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        f = ∑ i, c i * map (Int.castRingHom K) (G i)

def uniformVanishingOfInputs : Prop :=
  localizedNullstellensatz → uniformSaturationExponent → effectiveIdealMembership →
    UniformChartIdealMembership

end ArithmeticCore.AbelianHeights2
