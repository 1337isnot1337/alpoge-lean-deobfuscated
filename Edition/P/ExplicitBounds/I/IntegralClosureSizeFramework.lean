/- Reading edition
Defines integer multivariate polynomials, their fraction field, algebraic closure
and integral closure, a size predicate via complex specializations, and coordinate
derivations. The remaining definitions state closure and bound properties. Nothing
is proved here. The name `FiniteSubfield` is a general intermediate field, with no
finiteness hypothesis. The name `MinpolyTraceNormBounds` states minimal polynomial,
trace and product bounds, with no norm bound as such.
-/

import P.ExplicitBounds.H.HeightBoundAssemblyFramework

section

noncomputable section
namespace ArithBounds.Construction6
open MvPolynomial IntermediateField

abbrev IntPoly (s : ℕ) := MvPolynomial (Fin s) ℤ

abbrev IntPolyFrac (s : ℕ) := FractionRing (IntPoly s)

abbrev FracClosure (s : ℕ) := AlgebraicClosure (IntPolyFrac s)

abbrev IntegralClosureRing (s : ℕ) := integralClosure (IntPoly s) (FracClosure s)

abbrev FiniteSubfield (s : ℕ) := IntermediateField (IntPolyFrac s) (FracClosure s)

abbrev intPolyEmbed {s : ℕ} : IntPoly s →+* IntegralClosureRing s := algebraMap (IntPoly s) (IntegralClosureRing s)

def coordVar2 {s : ℕ} (K : FiniteSubfield s) (i : Fin s) : K :=
  algebraMap (IntPolyFrac s) K (algebraMap (IntPoly s) (IntPolyFrac s) (MvPolynomial.X i))

def HasEvaluationBound (X b : ℕ) {s : ℕ} (y : IntegralClosureRing s) : Prop :=
  ∀ (χ : IntegralClosureRing s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (intPolyEmbed (MvPolynomial.X i))‖ ≤ r) →
    ‖χ y‖ ≤ (X * r) ^ b

def HasSmallQuotient (X b : ℕ) {s : ℕ} {K : FiniteSubfield s} (f : K) : Prop :=
  ∃ y z : IntegralClosureRing s, (y : FracClosure s) ∈ K ∧ (z : FracClosure s) ∈ K ∧ HasEvaluationBound X b y ∧ HasEvaluationBound X b z ∧
    z ≠ 0 ∧ (f : FracClosure s) * z = y

structure CoordinateDerivations {s : ℕ} (K : FiniteSubfield s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (coordVar2 K j) = if i = j then 1 else 0

def CoordinateDerivations.jacobian2 {s : ℕ} {K : FiniteSubfield s} (𝒟 : CoordinateDerivations K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

def SmallPolyClosure : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (Small2 X a P → a ≤ b → Small2 X b P) ∧ (Small2 X b P → Small2 X b (-P)) ∧
    (Small2 X a P → Small2 X b P' → Small2 X (max a b + 1) (P + P')) ∧
    (Small2 X a P → Small2 X b P' → Small2 X (a + b) (P * P')) ∧
    (∀ i, Small2 X b P → Small2 X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), Small2 X a P → (∀ i, Small2 X b (Q i)) →
      Small2 X (a + a * b) (aeval Q P)

def IntegralSizeClosure : Prop :=
  ∀ (s X a b : ℕ) (y y' : IntegralClosureRing s), 2 ≤ X →
    (HasEvaluationBound X a y → a ≤ b → HasEvaluationBound X b y) ∧ (HasEvaluationBound X b y → HasEvaluationBound X b (-y)) ∧
    (HasEvaluationBound X a y → HasEvaluationBound X b y' → HasEvaluationBound X (max a b + 1) (y + y')) ∧
    (HasEvaluationBound X a y → HasEvaluationBound X b y' → HasEvaluationBound X (a + b) (y * y')) ∧
    (∀ P : IntPoly s, Small2 X b P → HasEvaluationBound X b (intPolyEmbed P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → IntegralClosureRing s), Small2 X a P →
      (∀ i, HasEvaluationBound X b (v i)) → HasEvaluationBound X (a + a * b) (aeval v P)) ∧
    ∀ (φ : FracClosure s ≃ₐ[IntPolyFrac s] FracClosure s) (hφ : IsIntegral (IntPoly s) (φ y)), HasEvaluationBound X b y →
      HasEvaluationBound X b (⟨φ y, hφ⟩ : IntegralClosureRing s)

def SpecializationExists : Prop :=
  ∀ (s : ℕ) (t : Fin s → ℂ), ∃ χ : IntegralClosureRing s →+* ℂ, ∀ i, χ (intPolyEmbed (MvPolynomial.X i)) = t i

def RootSizeBound : Prop :=
  ∀ (X b s : ℕ) (q : Polynomial (IntegralClosureRing s)) (y : IntegralClosureRing s), 2 ≤ X → q.Monic →
    (∀ k, HasEvaluationBound X b (q.coeff k)) → q.IsRoot y → HasEvaluationBound X (b + 1) y

def FactorizationLifts : Prop :=
  ∀ (s n : ℕ) (q : Polynomial (IntegralClosureRing s)) (χ : IntegralClosureRing s →+* ℂ) (c : Fin n → ℂ), q.Monic →
    q.map χ = ∏ i, (Polynomial.X - Polynomial.C (c i)) →
    ∃ y : Fin n → IntegralClosureRing s, q = ∏ i, (Polynomial.X - Polynomial.C (y i)) ∧ ∀ i, χ (y i) = c i

def RootLifts : Prop :=
  ∀ (s : ℕ) (q : Polynomial (IntegralClosureRing s)) (χ : IntegralClosureRing s →+* ℂ) (c : ℂ), q.Monic → (q.map χ).IsRoot c →
    ∃ y, q.IsRoot y ∧ χ y = c

def SizeImpliesSmallPoly : Prop :=
  ∀ (X b s : ℕ) (P : IntPoly s), 2 ≤ X → HasEvaluationBound X b (intPolyEmbed P) →
    P.totalDegree ≤ b ∧ (∀ a, (P.coeff a).natAbs ≤ X ^ b) ∧ Small2 X (b + s * b) P

def SpecializationImpliesSmallPoly : Prop := SpecializationExists → SizeImpliesSmallPoly

def MinpolyTraceNormBounds : Prop :=
  ∀ (X b N s : ℕ) (K : FiniteSubfield s) [FiniteDimensional (IntPolyFrac s) K] (y : IntegralClosureRing s)
    (hy : (y : FracClosure s) ∈ K),
    2 ≤ X → Module.finrank (IntPolyFrac s) K ≤ N → HasEvaluationBound X b y →
    HasSmallCoefficientsAndDegree X ((s + 1) * (N * b + N)) (minpoly (IntPoly s) y) ∧
    (minpoly (IntPoly s) y).natDegree ≤ N ∧
    (∃ P : IntPoly s, algebraMap (IntPoly s) (IntPolyFrac s) P = Algebra.trace (IntPolyFrac s) K ⟨y, hy⟩ ∧
      HasEvaluationBound X (b + N) (intPolyEmbed P)) ∧
    ∃ (P : IntPoly s) (y' : IntegralClosureRing s), (y' : FracClosure s) ∈ K ∧ intPolyEmbed P = y * y' ∧ (y ≠ 0 → P ≠ 0) ∧
      HasEvaluationBound X (2 * (N * b + N)) (intPolyEmbed P) ∧ HasEvaluationBound X (2 * (N * b + N)) y'

def PrimitiveElementRepresentation (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : IntegralClosureRing s), 2 ≤ X → s ≤ b → HasEvaluationBound X b Θ → (minpoly (IntPoly s) Θ).natDegree ≤ b →
    ∃ ν : IntPoly s, ν ≠ 0 ∧ Small2 X (G b) ν ∧
      (∃ e : Polynomial (IntPoly s),
        Polynomial.aeval Θ (minpoly (IntPoly s) Θ).derivative * Polynomial.aeval Θ e =
          intPolyEmbed (ν ^ 2)) ∧
      ∀ y : IntegralClosureRing s, (y : FracClosure s) ∈ (IntPolyFrac s)⟮(Θ : FracClosure s)⟯ → HasEvaluationBound X b y →
        ∃ e : Polynomial (IntPoly s), HasSmallCoefficientsAndDegree X (G b) e ∧ intPolyEmbed ν * y = Polynomial.aeval Θ e

def CoordinateDerivationsExist : Prop :=
  ∀ (s : ℕ) (K : FiniteSubfield s) [FiniteDimensional (IntPolyFrac s) K], Nonempty (CoordinateDerivations K)

def DerivationChainRule : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R)
    (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

def FieldOperationSizeBounds (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (K : FiniteSubfield s) [FiniteDimensional (IntPolyFrac s) K] (𝒟 : CoordinateDerivations K), 2 ≤ X → s ≤ b →
    Module.finrank (IntPolyFrac s) K ≤ b →
    (∀ f : K, HasSmallQuotient X b f → HasSmallQuotient X b f⁻¹ ∧ ∀ i, HasSmallQuotient X (G b) (𝒟.D i f)) ∧
    (∀ v : Fin s → K, (∀ a, HasSmallQuotient X b (v a)) → HasSmallQuotient X (G b) (𝒟.jacobian2 v)) ∧
    ∀ (ι : Type) [Fintype ι] (v : ι → K) (P : MvPolynomial ι ℤ), Fintype.card ι ≤ b →
      (∀ i, HasSmallQuotient X b (v i)) → Small2 X b P → HasSmallQuotient X (G b) (aeval v P)

def SmallRelationNonzeroPartials (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : IntegralClosureRing s) (𝒟 : CoordinateDerivations (IntPolyFrac s)⟮(Θ : FracClosure s)⟯)
    (v : Option (Fin s) → (IntPolyFrac s)⟮(Θ : FracClosure s)⟯) (j : Fin s),
    2 ≤ X → s ≤ b → HasEvaluationBound X b Θ → (minpoly (IntPoly s) Θ).natDegree ≤ b →
    (∀ o, HasSmallQuotient X b (v o)) → 𝒟.jacobian2 (fun i => v (some i)) ≠ 0 →
    𝒟.jacobian2 (Function.update (fun i => v (some i)) j (v none)) ≠ 0 →
    ∃ P, Small2 X (G b) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0

def MinpolyBoundsFromClosure : Prop := IntegralSizeClosure → SizeImpliesSmallPoly → MinpolyTraceNormBounds

end ArithBounds.Construction6
