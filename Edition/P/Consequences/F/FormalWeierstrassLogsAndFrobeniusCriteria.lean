/- Reading edition
Defines formal Weierstrass points, logarithms and chord relations, then formulates degree,
Frobenius and coefficient conditions for reconstructing integral formal points.
-/

module
public import P.Consequences.E.EichlerPeriodsAndModularDegreeBounds

@[expose] public section

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve

section AuxiliaryWittPolynomial2

variable {A : Type} [CommRing A]

def IsFormalWeierstrassPoint (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) : Prop :=
  constantCoeff P.1 = 0 ∧ constantCoeff P.2 = 0 ∧
    P.2 = P.1 ^ 3 + C W.a₁ * P.1 * P.2 + C W.a₂ * P.1 ^ 2 * P.2 + C W.a₃ * P.2 ^ 2 +
      C W.a₄ * P.1 * P.2 ^ 2 + C W.a₆ * P.2 ^ 3

noncomputable def formalDifferentialDenominator (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) : A⟦X⟧ :=
  1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - 2 * C W.a₃ * P.2 - 2 * C W.a₄ * P.1 * P.2 - 3 * C W.a₆ * P.2 ^ 2

def IsFormalPointLog (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) (φ : A⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ PowerSeries.derivative φ * formalDifferentialDenominator W P = PowerSeries.derivative P.1

def IsFormalChordTriple (W : WeierstrassCurve A) (P Q S : A⟦X⟧ × A⟦X⟧) : Prop :=
  ∃ l n : A⟦X⟧, constantCoeff l = 0 ∧ P.2 = l * P.1 + n ∧ Q.2 = l * Q.1 + n ∧ S.2 = l * S.1 + n ∧
    C W.a₁ * l + C W.a₂ * n + C W.a₃ * l ^ 2 + 2 * C W.a₄ * l * n + 3 * C W.a₆ * l ^ 2 * n =
      -(1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 + Q.1 + S.1) ∧
    C W.a₁ * n + 2 * C W.a₃ * l * n + C W.a₄ * n ^ 2 + 3 * C W.a₆ * l * n ^ 2 - l =
      (1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) ∧
    C W.a₃ * n ^ 2 + C W.a₆ * n ^ 3 - n =
      -(1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 * Q.1 * S.1)

end AuxiliaryWittPolynomial2

def FormalSecondCoordinateUnique : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (t : A⟦X⟧), constantCoeff t = 0 →
    ∃! w : A⟦X⟧, IsFormalWeierstrassPoint W (t, w)

def FormalThirdIntersectionExists : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (P Q : A⟦X⟧ × A⟦X⟧), IsFormalWeierstrassPoint W P →
    IsFormalWeierstrassPoint W Q → ∃ S, IsFormalWeierstrassPoint W S ∧ IsFormalChordTriple W P Q S

def FormalChordLogRelation : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (P Q S : A⟦X⟧ × A⟦X⟧) (φ ψ : A⟦X⟧),
    IsFormalWeierstrassPoint W P → IsFormalWeierstrassPoint W Q → IsFormalWeierstrassPoint W S → IsFormalChordTriple W P Q S →
    IsFormalPointLog W P φ → IsFormalPointLog W Q ψ → IsFormalPointLog W S (-φ - ψ)

def FormalLogUniquenessAndCoefficients : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K),
    (∀ P, IsFormalWeierstrassPoint W P → ∃! φ, IsFormalPointLog W P φ) ∧
    ∀ P Q φ ψ, IsFormalWeierstrassPoint W P → IsFormalWeierstrassPoint W Q → IsFormalPointLog W P φ → IsFormalPointLog W Q ψ →
      ∀ n : ℕ, ((∀ j < n, coeff j P.1 = coeff j Q.1) ↔ ∀ j < n, coeff j φ = coeff j ψ) ∧
        ((∀ j < n, coeff j P.1 = coeff j Q.1) → coeff n P.1 - coeff n Q.1 = coeff n φ - coeff n ψ)

def RepresentsAffinePoint {k K : Type} [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k)
    (ι : k⟦X⟧ →ₐ[k] K) (P : k⟦X⟧ × k⟦X⟧) (Q : (W.baseChange K).toAffine.Point) : Prop :=
  (P.1 = 0 ∧ Q = 0) ∨ ∃ x y h, Q = .some x y h ∧ x * ι P.2 = ι P.1 ∧ y * ι P.2 = -1

def FormalPointEvaluationAndTranscendence : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K),
    Function.Injective ι → ∀ P, IsFormalWeierstrassPoint W P → (∃! Q, RepresentsAffinePoint W ι P Q) ∧
      ∀ x y h, RepresentsAffinePoint W ι P (.some x y h) → Transcendental k x

open scoped Classical in
def EvaluatedChordTripleSumZero : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K),
    Function.Injective ι → ∀ P Q S P' Q' S', IsFormalWeierstrassPoint W P → IsFormalWeierstrassPoint W Q →
      IsFormalWeierstrassPoint W S → IsFormalChordTriple W P Q S → RepresentsAffinePoint W ι P P' → RepresentsAffinePoint W ι Q Q' →
      RepresentsAffinePoint W ι S S' → P' + Q' + S' = 0

def IsReducedRationalXRep {k K : Type} [Field k] [Field K] [Algebra k K] {W : WeierstrassCurve k} (ξ : K)
    (Q : (W.baseChange K).toAffine.Point) (N D : Polynomial k) : Prop :=
  IsCoprime N D ∧ Q.xRep 0 * Polynomial.aeval ξ D = Q.xRep 1 * Polynomial.aeval ξ N

open scoped Classical in
def RationalXDegreeParallelogram : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k), W.Δ ≠ 0 → ∀ ξ : K,
    Transcendental k ξ → ∀ (Q R : (W.baseChange K).toAffine.Point) (N D : Fin 4 → Polynomial k),
      IsReducedRationalXRep ξ Q (N 0) (D 0) → IsReducedRationalXRep ξ R (N 1) (D 1) → IsReducedRationalXRep ξ (Q + R) (N 2) (D 2) →
      IsReducedRationalXRep ξ (Q - R) (N 3) (D 3) →
        max (N 2).natDegree (D 2).natDegree + max (N 3).natDegree (D 3).natDegree =
          2 * max (N 0).natDegree (D 0).natDegree + 2 * max (N 1).natDegree (D 1).natDegree

def RationalMapDegreeComposition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ξ η u v : K) (N D N₁ D₁ N₂ D₂ : Polynomial k),
    Transcendental k ξ → IsCoprime N D → IsCoprime N₁ D₁ → IsCoprime N₂ D₂ → (u ≠ 0 ∨ v ≠ 0) →
    η * Polynomial.aeval ξ D = Polynomial.aeval ξ N →
    u * Polynomial.aeval η D₁ = v * Polynomial.aeval η N₁ →
    u * Polynomial.aeval ξ D₂ = v * Polynomial.aeval ξ N₂ →
      max N₂.natDegree D₂.natDegree = max N₁.natDegree D₁.natDegree * max N.natDegree D.natDegree

open scoped Classical in
noncomputable def frobeniusQuadraticAction {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) : (W.baseChange K).toAffine.Point :=
  i • P + j • Affine.Point.map (W' := W) φ P +
    l • Affine.Point.map (W' := W) φ (Affine.Point.map (W' := W) φ P)

def FrobeniusActionRationalXRep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)), W.Δ ≠ 0 → ∀ i j l : ℤ,
    ∃ N D : Polynomial (ZMod p), ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K),
      (∀ z, φ z = z ^ p) → ∀ x y h, Transcendental (ZMod p) x →
        IsReducedRationalXRep x (frobeniusQuadraticAction W φ i j l (.some x y h)) N D

def SignedFrobeniusKernelCard : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ W.Δ →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K),
      (∀ z, φ z = z ^ p) → ∀ s : ℤˣ,
        (Nat.card {T // frobeniusQuadraticAction (W.map (Int.castRingHom (ZMod p))) φ s 1 0 T = 0} : ℤ) =
          p + 1 + s * primeTrace W p

def GoodReductionTraceAndFrobenius : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ W.Δ → primeTrace W p ^ 2 ≤ 4 * p ∧
    ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) →
      ∀ x y h, Transcendental (ZMod p) x → IsAlgebraic (ZMod p)
        ((frobeniusQuadraticAction (W.map (Int.castRingHom (ZMod p))) φ p (-primeTrace W p) 1
          (.some x y h)).xRep 0)

def DegreeCriteriaImplyGoodReduction : Prop :=
  RationalXDegreeParallelogram → RationalMapDegreeComposition → FrobeniusActionRationalXRep → SignedFrobeniusKernelCard → GoodReductionTraceAndFrobenius

def BadReductionTraceAndFrobenius : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ →
    (primeTrace W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1) ∧
    ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) → ∀ P,
      frobeniusQuadraticAction (W.map (Int.castRingHom (ZMod p))) φ p (-primeTrace W p) 0 P = 0

def ReductionCasesImplyTraceBounds : Prop := GoodReductionTraceAndFrobenius → BadReductionTraceAndFrobenius → primeTraceReductionBounds

def IsIntegralPointWithRationalLog (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧) : Prop :=
  IsFormalWeierstrassPoint W P ∧ IsFormalPointLog (W.map (Int.castRingHom ℚ))
    (P.1.map (Int.castRingHom ℚ), P.2.map (Int.castRingHom ℚ)) φ

def SatisfiesLogCoefficientCongruences (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧) : Prop :=
  ∀ p n : ℕ, p.Prime → ¬ p ∣ ((p * coeff n φ - (if p ∣ n then primeTrace W p * coeff (n / p) φ else 0) +
    (if p ^ 2 ∣ n then goodReductionIndicator W p * coeff (n / p ^ 2) φ else 0)) / p : ℚ).den

def FormalLogPrimeDivisibility : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧) (p : ℕ), p.Prime → IsIntegralPointWithRationalLog W P φ →
    (∀ n, (p : ℤ) ∣ coeff n P.1) → ∀ n, ¬ p ∣ (coeff n φ / p : ℚ).den

def CoordinateUniquenessImpliesLogDiv : Prop := FormalSecondCoordinateUnique → FormalLogPrimeDivisibility

def IntegralPointLogCongruences : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧), IsIntegralPointWithRationalLog W P φ → SatisfiesLogCoefficientCongruences W φ

def FrobeniusImpliesLogCongruences : Prop :=
  FormalThirdIntersectionExists → FormalChordLogRelation → FormalPointEvaluationAndTranscendence → EvaluatedChordTripleSumZero → GoodReductionTraceAndFrobenius → BadReductionTraceAndFrobenius →
    FormalLogPrimeDivisibility → IntegralPointLogCongruences

def LogCongruencesGiveIntegralPoint : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧), constantCoeff φ = 0 → SatisfiesLogCoefficientCongruences W φ →
    ∃ P, IsIntegralPointWithRationalLog W P φ

def FormalLogReconstructionCriterion : Prop := FormalSecondCoordinateUnique → FormalLogUniquenessAndCoefficients → IntegralPointLogCongruences → LogCongruencesGiveIntegralPoint

def RecurrenceImpliesLogCongruences : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), satisfiesWeierstrassRecurrence W a →
    SatisfiesLogCoefficientCongruences W (PowerSeries.mk fun n => (a n : ℚ) / n)

def AnalyticFormalPointRealization : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsCompatiblePeriodPair W L → ∀ (φ : ℂ⟦X⟧) (g : ℂ → ℂ),
    constantCoeff φ = 0 → (∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => coeff n φ * q ^ n) (g q)) →
      ∃ P, IsFormalWeierstrassPoint W P ∧ IsFormalPointLog W P φ ∧
        ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => coeff n P.2 * q ^ n) (uniformizedNegInverseY W L (g q))

def FormalLogAndAnalyticAssembly : Prop :=
  LogCongruencesGiveIntegralPoint → RecurrenceImpliesLogCongruences → AnalyticFormalPointRealization → FormalLogUniquenessAndCoefficients → FormalSecondCoordinateUnique →
    WeierstrassCoefficientBound → eichlerNegInverseYIntegralExpansion

end ArithmeticResults
