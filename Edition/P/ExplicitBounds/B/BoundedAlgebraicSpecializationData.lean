/- Reading edition
Defines `BoundedSpecializationData`, `SmallElementPresentation`, and
`partialSpecialization`. States `factorizationStatement`,
`CharpolyEqProdEmbeddings`, `ConditionalHeightBound`, and
`HeightBoundFromAuxiliaryStatements` as propositions. It proves none of them.
`factorizationStatement` states existence of `BoundedSpecializationData`
under finrank, size, and coordinate hypotheses. It contains no factorization.
-/

import P.ExplicitBounds.I.IntegralClosureSizeFramework

section

noncomputable section
namespace ArithBounds.Construction6
open MvPolynomial IntermediateField
structure BoundedSpecializationData (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : IntegralClosureRing s
  hΘ : HasEvaluationBound X b Θ ∧ (minpoly (IntPoly s) Θ).natDegree ≤ b
  χ : IntegralClosureRing s →+* ℂ
  hχ : ∀ i, χ (intPolyEmbed (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → IntegralClosureRing s
  hy : ∀ i, (y i : FracClosure s) ∈ (IntPolyFrac s)⟮(Θ : FracClosure s)⟯ ∧ HasEvaluationBound X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : IntegralClosureRing s
  hζ : (ζ : FracClosure s) ∈ (IntPolyFrac s)⟮(Θ : FracClosure s)⟯ ∧ ζ ^ d.factorial = 1 ∧
    IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : FracClosure s) / g₀) P = ((intPolyEmbed (MvPolynomial.X j) : IntegralClosureRing s) : FracClosure s)

def factorizationStatement (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : SumProductState X b s r (charpolyCoefficients d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (BoundedSpecializationData X (G b) s d S.leftCoordinates fun i => σ i x₀)

structure SmallElementPresentation (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : IntegralClosureRing s)
    (f : Φ → (IntPolyFrac s)⟮(Θ : FracClosure s)⟯) where
  dl : IntPoly s
  δ : IntPoly s
  el : Φ → Polynomial (IntPoly s)
  small : Small2 X b dl ∧ Small2 X b δ ∧ HasSmallCoefficientsAndDegree X b (minpoly (IntPoly s) Θ) ∧
    ∀ φ, HasSmallCoefficientsAndDegree X b (el φ) ∧ HasSmallCoefficientsAndDegree X b (minpoly (IntPoly s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((intPolyEmbed dl : IntegralClosureRing s) : FracClosure s) * (f φ : FracClosure s) =
    (Polynomial.aeval Θ (el φ) : IntegralClosureRing s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (IntPolyFrac s)⟮(Θ : FracClosure s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = coordVar2 _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (theta4 : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (IntPoly s) Θ).eval₂ (aeval T').toRingHom theta4 = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom theta4) →
    IsUnit ((minpoly (IntPoly s) Θ).derivative.eval₂ (aeval T').toRingHom theta4) ∧
    (∀ φ, (minpoly (IntPoly s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom theta4) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : IntegralClosureRing s →+* ℂ, χ (intPolyEmbed δ) ≠ 0 → ∀ φ,
    ((minpoly (IntPoly s) (Polynomial.aeval Θ (el φ))).map (χ.comp intPolyEmbed)).Separable ∧
    ∀ c, ((minpoly (IntPoly s) (Polynomial.aeval Θ (el φ))).map (χ.comp intPolyEmbed)).IsRoot c →
      ∃ ϑ, ((minpoly (IntPoly s) Θ).map (χ.comp intPolyEmbed)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp intPolyEmbed) ϑ

def partialSpecialization {s : ℕ} {K : FiniteSubfield s} {Idx : Type} (v : Idx → K) (β : Fin s → Option Idx)
    (i : Fin s) : K :=
  (β i).elim (coordVar2 K i) v

def CharpolyEqProdEmbeddings : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ))
      (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C
    (σ i x))

def ConditionalHeightBound : Prop := CharpolyEqProdEmbeddings → ForAllSufficientlyLargeMonotoneBounds LeftCoordinateHeightBound

def HeightBoundFromAuxiliaryStatements : Prop :=
  SmallPolyClosure → IntegralSizeClosure → SpecializationExists → RootSizeBound → FactorizationLifts → RootLifts → SizeImpliesSmallPoly →
      MinpolyTraceNormBounds →
    ForAllSufficientlyLargeMonotoneBounds SumProductStateReduction2

end ArithBounds.Construction6
