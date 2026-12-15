/- Reading edition
Defines repartitions, bounded repartitions, the first cohomology quotient and Tate traces
of finite-potent maps for curve function fields, then lists Riemann–Roch, duality and
residue statements as chained implications.
-/

import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

noncomputable def poleDivisor2 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    Divisor2 k F :=
  Divisor2.ofFunctionOrZero fun P : Place5 k F => max 0 (-(P.order3 x))

noncomputable def repartitionSpace (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Place5 k F → F) :=
  Submodule.span k {α | {P : Place5 k F | ¬ P.OrderAtLeast3 0 (α P)}.Finite}

noncomputable def boundedRepartitions {k F : Type} [Field k] [Field F] [Algebra k F] (E : Divisor2 k F) :
    Submodule k (Place5 k F → F) :=
  Submodule.span k {α | ∀ P : Place5 k F, P.OrderAtLeast3 (-(E P)) (α P)}

noncomputable def diagonalSubmodule (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Place5 k F → F) :=
  LinearMap.range (LinearMap.pi fun _ : Place5 k F => (LinearMap.id : F →ₗ[k] F))

abbrev closureRing (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : Divisor2 k F) : Type :=
  ↥(repartitionSpace k F) ⧸ Submodule.comap (repartitionSpace k F).subtype (boundedRepartitions E ⊔ diagonalSubmodule k F)

noncomputable def cohomologyDim (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : Divisor2 k F) : ℕ :=
  Module.finrank k (closureRing k E)

def IsFinitePotent {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : Prop :=
  ∃ n : ℕ, FiniteDimensional k (LinearMap.range (φ ^ n))

noncomputable def potentTrace {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : k :=
  if h : IsFinitePotent φ then
    LinearMap.trace k _ (φ.restrict (p := LinearMap.range (φ ^ Nat.find h))
      (q := LinearMap.range (φ ^ Nat.find h)) (fun x hx => by
        obtain ⟨y, rfl⟩ := hx
        exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩))
  else 0

noncomputable def tateCommutatorTrace {k V : Type} [Field k] [AddCommGroup V] [Module k V] (π f g : V →ₗ[k] V) : k :=
  potentTrace (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f)

def NonconstantFiniteExtension : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) →
    Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

def PlaceRingIsDVR : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place5 k F),
  IsDiscreteValuationRing P.R

def NonconstantHasZero : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ P : Place5 k F, 0 < P.order3 x

def PlacesSeparated : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P Q : Place5 k F),
  P ≠ Q → ∃ z : F, z ≠ 0 ∧ 0 < P.order3 z ∧ Q.order3 z ≤ 0

def IsolatingFunctionExists : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (S : Finset (Place5 k F)) (P : Place5 k F), P ∈ S →
    ∃ u : F, u ≠ 0 ∧ 0 < P.order3 u ∧ ∀ Q ∈ S, Q ≠ P → Q.order3 u < 0

def ZeroDegreeBound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (x : F)
  (S : Finset (Place5 k F)), (∀ c : k, x ≠ algebraMap k F c) →
    ∑ P ∈ S, max 0 (P.order3 x) ≤ (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def SectionsGrowthBound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (A B : Divisor2 k F), A ≤ B →
    (Module.finrank k (riemannRochSpace2 k B) : ℤ) ≤ Module.finrank k (riemannRochSpace2 k A) + (B - A).indexWeight

def PolePowerSectionsLowerBound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ c : ℤ, ∀ r : ℕ,
    (r : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F - c ≤
      Module.finrank k (riemannRochSpace2 k ((r : ℤ) • poleDivisor2 k x))

def RiemannInequality : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F],
  ∃ γ : ℤ, ∀ E : Divisor2 k F, E.indexWeight + 1 - γ ≤ Module.finrank k (riemannRochSpace2 k E)

def CohomologyDimDifference : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (A B : Divisor2 k F), A ≤ B → FiniteDimensional k (closureRing k A) →
    FiniteDimensional k (closureRing k B) ∧ (cohomologyDim k A : ℤ) - cohomologyDim k B =
      (B - A).indexWeight - ((Module.finrank k (riemannRochSpace2 k B) : ℤ) - Module.finrank k (riemannRochSpace2 k A))

def AdelicRiemannRoch : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F],
  ∃ γ : ℤ, ∀ E : Divisor2 k F, FiniteDimensional k (closureRing k E) ∧
    (Module.finrank k (riemannRochSpace2 k E) : ℤ) - cohomologyDim k E = E.indexWeight + 1 - γ

def WeilDifferentialsProportional : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (lam mu : (Place5 k F → F) →ₗ[k] k) (E E' : Divisor2 k F),
    (∀ α ∈ boundedRepartitions E ⊔ diagonalSubmodule k F, lam α = 0) → (∀ α ∈ boundedRepartitions E' ⊔ diagonalSubmodule k F, mu α = 0) →
    (∃ α ∈ repartitionSpace k F, lam α ≠ 0) → ∃ f : F, ∀ α ∈ repartitionSpace k F, mu α = lam (fun P => f * α P)

def ResidueFunctionalExists : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (Φ : Frame k F),
  ∃ lam : (Place5 k F → F) →ₗ[k] k,
    (∀ α ∈ repartitionSpace k F, ∀ S : Finset (Place5 k F), (∀ P ∉ S, P.OrderAtLeast3 (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.residue4 P (α P)) ∧ ∀ α ∈ diagonalSubmodule k F, lam α = 0

def SerreDualityDim : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (E : Divisor2 k F), cohomologyDim k E = Module.finrank k (riemannRochSpace2 k (Φ.K - E))

def DifferentialsDimEqCanonical : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F), Module.finrank k (regularDifferentials4 k F) = Module.finrank k (riemannRochSpace2 k Φ.K)

def DifferentialFiniteSupport : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (Φ : Frame k F),
  (Function.support fun P : Place5 k F => -(P.order3 (Φ.D P.uniformizer5))).Finite

def DerivationPoleBound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place5 k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ∃ c : ℤ, ∀ f : F, P.OrderAtLeast3 0 f → P.OrderAtLeast3 (-c) (a f)

def RationalFunctionFieldIsCurve : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], IsCurveFunctionField k (RatFunc k)

def PotentTraceRestriction : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V)
  (W : Submodule k V) (n : ℕ) (h : ∀ v ∈ W, φ v ∈ W), FiniteDimensional k W →
    (∀ v, (φ ^ n) v ∈ W) → IsFinitePotent φ ∧ potentTrace φ = LinearMap.trace k W (φ.restrict h)

def TateCommutatorVanishes : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
  (A B : Submodule k V) (π f g : V →ₗ[k] V), (∀ v, π v ∈ A) → (∀ v ∈ A, π v = v) →
    FiniteDimensional k ↥(A ⊓ B) → FiniteDimensional k (V ⧸ (A ⊔ B)) →
    (∀ v ∈ B, f v ∈ B) → (∀ v ∈ B, g v ∈ B) → f ∘ₗ g = g ∘ₗ f →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, f a ∈ A ⊔ W) →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, g a ∈ A ⊔ W) →
    IsFinitePotent (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f) ∧ tateCommutatorTrace π f g = 0

def TateResidueFormula : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place5 k F) (f g : F) (π : F →ₗ[k] F), (∀ v, π v ∈ P.R) → (∀ v ∈ P.R, π v = v) →
    IsFinitePotent (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) ∧
    tateCommutatorTrace π (LinearMap.mulLeft k f) (LinearMap.mulLeft k g) = Φ.residue4 P (f * Φ.D g)

def ImportedFiniteExtension : Prop := NonconstantFiniteExtension

def ImportedDerivationExtension : Prop := derivationExtendsAlgebraic

def ImportedDerivationFact : Prop := derivationExtendsTranscendental

def ImportedRationalCurve : Prop := RationalFunctionFieldIsCurve

def DVRFromFiniteExtensionStep : Prop := NonconstantFiniteExtension → PlaceRingIsDVR

def ValuationAxiomsStep : Prop := PlaceRingIsDVR → OrderMul ∧ upperTailAdd ∧ orderConstZero ∧ memRingIffUpperTail ∧ existsUniformizer

def ResidueApproximationStep : Prop := PlaceRingIsDVR → NonconstantFiniteExtension → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → subValUpperTailOne

def NonconstantZeroStep : Prop := PlaceRingIsDVR → NonconstantFiniteExtension → OrderMul → memRingIffUpperTail → NonconstantHasZero

def NonconstantPoleStep : Prop := NonconstantHasZero → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → infinitePlaces2

def UniformizerOrderCriterion : Prop := PlaceRingIsDVR → OrderMul → memRingIffUpperTail → PlacesSeparated

def IsolatingFunctionStep : Prop := PlacesSeparated → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → IsolatingFunctionExists

def WeakApproximationStep : Prop := IsolatingFunctionExists → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → existsUniformizer → weakApproximation

def ZeroDegreeBoundStep : Prop := weakApproximation → NonconstantFiniteExtension → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → existsUniformizer → subValUpperTailOne →
  ZeroDegreeBound

def FiniteSupportStep : Prop := ZeroDegreeBound → OrderMul → orderConstZero → orderFiniteSupport

def IntegralConstantsStep : Prop := NonconstantHasZero → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → regularEverywhereConst

def SectionsMembershipStep : Prop := OrderMul → upperTailAdd → orderConstZero → memRRSpaceIff

def SectionsFiniteGrowthStep : Prop := memRRSpaceIff → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → existsUniformizer → subValUpperTailOne → regularEverywhereConst →
  rrSpaceFiniteDim ∧ SectionsGrowthBound

def PolePowerSectionsStep : Prop := NonconstantFiniteExtension → memRRSpaceIff → rrSpaceFiniteDim → SectionsGrowthBound → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → orderFiniteSupport →
  weakApproximation → PolePowerSectionsLowerBound

def PoleDegreeStep : Prop := PolePowerSectionsLowerBound → ZeroDegreeBound → rrSpaceFiniteDim → SectionsGrowthBound → NonconstantFiniteExtension → orderFiniteSupport → OrderMul → poleDegreeEqFinrank

def PrincipalDegreeZeroStep : Prop := poleDegreeEqFinrank → orderFiniteSupport → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → principalDegreeZero

def RiemannInequalityStep : Prop := PolePowerSectionsLowerBound → poleDegreeEqFinrank → principalDegreeZero → rrSpaceFiniteDim → SectionsGrowthBound → memRRSpaceIff → orderFiniteSupport → OrderMul → upperTailAdd →
  orderConstZero → memRingIffUpperTail → weakApproximation → RiemannInequality

def CohomologyDimDiffStep : Prop := weakApproximation → rrSpaceFiniteDim → SectionsGrowthBound → memRRSpaceIff → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail →
  existsUniformizer → subValUpperTailOne → CohomologyDimDifference

def AdelicRiemannRochStep : Prop := CohomologyDimDifference → RiemannInequality → rrSpaceFiniteDim → SectionsGrowthBound → principalDegreeZero → memRRSpaceIff → weakApproximation → OrderMul → upperTailAdd →
  orderConstZero → memRingIffUpperTail → subValUpperTailOne → existsUniformizer → AdelicRiemannRoch

def WeilDifferentialsStep : Prop := AdelicRiemannRoch → rrSpaceFiniteDim → SectionsGrowthBound → memRRSpaceIff → principalDegreeZero → orderFiniteSupport → OrderMul → upperTailAdd → orderConstZero →
  memRingIffUpperTail → WeilDifferentialsProportional

def ExpansionCoeffStep : Prop := OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → subValUpperTailOne → existsUniformizer → laurentLeadingCoeff ∧ laurentCoeffsOfExpansion

def LaurentEmbeddingStep : Prop := laurentLeadingCoeff → laurentCoeffsOfExpansion → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → subValUpperTailOne → laurentEmbedding

def IntegralClosureStep2 : Prop := PlaceRingIsDVR → PlacesSeparated → NonconstantHasZero → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → NonconstantFiniteExtension → integralClosureIff

def FrameExistenceStep3 : Prop := NonconstantFiniteExtension → derivationExtendsAlgebraic → derivationExtendsTranscendental → ExistsDerivationOfNonconstant

def DerivationUniquenessStep2 : Prop := NonconstantFiniteExtension → derivationExtendsAlgebraic → derivationUnique

def DerivationPoleBoundStep : Prop := integralClosureIff → NonconstantFiniteExtension → ExistsDerivationOfNonconstant → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → subValUpperTailOne →
  PlacesSeparated → DerivationPoleBound

def DerivationExpansionStep : Prop := DerivationPoleBound → laurentLeadingCoeff → laurentCoeffsOfExpansion → laurentEmbedding → ExistsDerivationOfNonconstant → derivationUnique → OrderMul →
  upperTailAdd → orderConstZero → memRingIffUpperTail → subValUpperTailOne → derivationLaurentCoeffs

def DifferentialSupportStep : Prop := orderFiniteSupport → poleDegreeEqFinrank → derivationLaurentCoeffs → laurentEmbedding → derivationUnique → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail →
  existsUniformizer → DifferentialFiniteSupport

def CanonicalOrderStep : Prop := derivationLaurentCoeffs → laurentEmbedding → derivationUnique → OrderMul → existsUniformizer → DifferentialFiniteSupport → ExistsDerivationOfNonconstant → upperTailAdd →
  orderConstZero → memRingIffUpperTail → canonicalOrderUniformizer

def ResidueWellDefinedStep : Prop := laurentEmbedding → laurentCoeffsOfExpansion → laurentLeadingCoeff → derivationLaurentCoeffs → derivationUnique → ExistsDerivationOfNonconstant → OrderMul →
  upperTailAdd → orderConstZero → memRingIffUpperTail → subValUpperTailOne → residueIndepUniformizer

def DerivationRankStep : Prop := derivationUnique → residueFrameChange

def ResidueBasicPropertiesStep : Prop := laurentEmbedding → laurentLeadingCoeff → laurentCoeffsOfExpansion → residueIndepUniformizer → canonicalOrderUniformizer → OrderMul → upperTailAdd → orderConstZero →
  memRingIffUpperTail → subValUpperTailOne → existsUniformizer → residueLinear ∧ residueZeroOfRegular ∧ residueSimplePole

def ResidueExactStep : Prop := laurentEmbedding → laurentLeadingCoeff → derivationLaurentCoeffs → residueIndepUniformizer → derivationUnique → OrderMul → existsUniformizer → upperTailAdd →
  orderConstZero → memRingIffUpperTail → residueLogDeriv

def PlaceStructureHypothesis : Prop := PotentTraceRestriction

def TateCommutatorStep : Prop := PotentTraceRestriction → TateCommutatorVanishes

def TateResidueFormulaStep : Prop := PotentTraceRestriction → laurentEmbedding → laurentLeadingCoeff → laurentCoeffsOfExpansion → derivationLaurentCoeffs → derivationUnique → OrderMul →
  upperTailAdd → orderConstZero → memRingIffUpperTail → subValUpperTailOne → existsUniformizer → TateResidueFormula

def ResidueTheoremStep : Prop := TateCommutatorVanishes → TateResidueFormula → PotentTraceRestriction → AdelicRiemannRoch → regularEverywhereConst → memRRSpaceIff → rrSpaceFiniteDim → OrderMul →
  upperTailAdd → orderConstZero → memRingIffUpperTail → existsUniformizer → weakApproximation → residueFrameChange → residueTheorem

def ResidueFunctionalStep : Prop := residueTheorem → residueLinear → residueZeroOfRegular → DifferentialFiniteSupport → canonicalOrderUniformizer → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail →
  ResidueFunctionalExists

def DualityPairingStep : Prop := WeilDifferentialsProportional → ResidueFunctionalExists → AdelicRiemannRoch → residueLinear → residueZeroOfRegular → residueSimplePole → canonicalOrderUniformizer → memRRSpaceIff →
  weakApproximation → laurentLeadingCoeff → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → existsUniformizer → subValUpperTailOne → ResidueCriterionForApproximation

def SerreDualityStep : Prop := ResidueCriterionForApproximation → AdelicRiemannRoch → ResidueFunctionalExists → memRRSpaceIff → rrSpaceFiniteDim → residueLinear → residueZeroOfRegular → residueSimplePole → canonicalOrderUniformizer →
  weakApproximation → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → existsUniformizer → SerreDualityDim

def GenusCanonicalStep : Prop := ExistsDerivationOfNonconstant → derivationUnique → canonicalOrderUniformizer → memRRSpaceIff → DifferentialFiniteSupport → derivationLaurentCoeffs → OrderMul → upperTailAdd →
  orderConstZero → memRingIffUpperTail → existsUniformizer → DifferentialsDimEqCanonical

def RiemannRochStep2 : Prop := AdelicRiemannRoch → SerreDualityDim → DifferentialsDimEqCanonical → regularEverywhereConst → memRRSpaceIff → rrSpaceFiniteDim → orderConstZero →
  RiemannRochFormula

def CanonicalDegreeStep : Prop := RiemannRochFormula → regularEverywhereConst → memRRSpaceIff → rrSpaceFiniteDim → orderConstZero → canonicalDegree

def NegativeDegreeVanishingStep : Prop := principalDegreeZero → orderFiniteSupport → memRRSpaceIff → OrderMul → rrSpaceNegDegree

def LargeDegreeStep : Prop := RiemannRochFormula → canonicalDegree → rrSpaceNegDegree → rrSpaceFiniteDim → SectionsGrowthBound → memRRSpaceIff → principalDegreeZero → orderFiniteSupport → OrderMul →
  ExistsDerivationOfNonconstant → infinitePlaces2 → riemannRochLarge ∧ rrDimDropPoint ∧ rrDimLeDegree

def HighDegreeSectionsStep : Prop := RiemannRochFormula → riemannRochLarge → weakApproximation → memRRSpaceIff → rrSpaceNegDegree → OrderMul → upperTailAdd → orderConstZero →
  memRingIffUpperTail → ExistsDerivationOfNonconstant → strongApproximation

def CanonicalSectionsStep : Prop := RiemannRochFormula → canonicalDegree → riemannRochLarge → poleDegreeEqFinrank → memRRSpaceIff → principalDegreeZero → orderFiniteSupport → OrderMul → ExistsDerivationOfNonconstant →
  upperTailAdd → orderConstZero → memRingIffUpperTail → genusZeroCoordinate

def PrimitiveDifferentialModelStep : Prop := memRRSpaceIff → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → BasePointFreePencilTrick

def DifferentialModelConsequenceStep : Prop := BasePointFreePencilTrick → RiemannRochFormula → riemannRochLarge → rrSpaceNegDegree → memRRSpaceIff → rrSpaceFiniteDim → OrderMul → ExistsDerivationOfNonconstant →
  basePointFreeSurjective

def RationalFieldPlacesStep : Prop := RationalFunctionFieldIsCurve → PlaceRingIsDVR → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → rationalPlacesClassified

def RationalGenusStep : Prop := RationalFunctionFieldIsCurve → rationalPlacesClassified → canonicalDegree → canonicalOrderUniformizer → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → existsUniformizer →
  ExistsDerivationOfNonconstant → rationalGenusZero

def TranscendenceDegreeStep2 : Prop := NonconstantFiniteExtension → finiteExtCurve

def FiniteGenerationStep2 : Prop := NonconstantFiniteExtension → subfieldCurve

def RamificationIndexStep : Prop := OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → existsUniformizer → orderPullbackRamification

def FundamentalIdentityStep : Prop := orderPullbackRamification → poleDegreeEqFinrank → strongApproximation → orderFiniteSupport → regularEverywhereConst → NonconstantHasZero → OrderMul → upperTailAdd →
  orderConstZero → memRingIffUpperTail → fundamentalIdentity

def PullbackDivisorStep : Prop := orderPullbackRamification → fundamentalIdentity → memRRSpaceIff → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → existsUniformizer → pullbackRRSpaceIff

def IntegralClosureExtensionStep : Prop := fundamentalIdentity → orderPullbackRamification → integralClosureIff → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → existsUniformizer → subValUpperTailOne →
  weakApproximation → normOrderSum

def ExtensionSplittingStep : Prop := fundamentalIdentity → orderPullbackRamification → normOrderSum → integralClosureIff → subValUpperTailOne → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail →
  weakApproximation → charpolyReduction

def HurwitzFormulaStep : Prop := fundamentalIdentity → orderPullbackRamification → canonicalDegree → canonicalOrderUniformizer → ExistsDerivationOfNonconstant → derivationExtendsAlgebraic → DifferentialFiniteSupport → derivationLaurentCoeffs →
  laurentEmbedding → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → existsUniformizer → orderFiniteSupport → RiemannHurwitzFormula2

def GaloisTransitivityStep : Prop := fundamentalIdentity → orderPullbackRamification → weakApproximation → orderTransport → normOrderSum → OrderMul → upperTailAdd → orderConstZero →
  memRingIffUpperTail → galoisTransitive

def InertiaResidueStep : Prop := galoisTransitive → fundamentalIdentity → orderPullbackRamification → orderTransport → laurentEmbedding → laurentCoeffsOfExpansion → laurentLeadingCoeff →
  OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → subValUpperTailOne → InertiaCardAndCharacterInjectivity

def GenusComparisonStep : Prop := RiemannRochFormula → canonicalDegree → riemannRochLarge → rrDimDropPoint → subfieldCurve → fundamentalIdentity → orderPullbackRamification → RiemannHurwitzFormula2 →
  poleDegreeEqFinrank → memRRSpaceIff → orderFiniteSupport → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → pluricanonicalGenerates

def TensorProductDomainStep : Prop := NonconstantFiniteExtension → TensorSquareIsDomain

def BaseChangeStep2 : Prop := NonconstantFiniteExtension → existsBaseExtension

def ConstantExtensionStep : Prop := PlaceRingIsDVR → OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → existsUniformizer → integralClosureIff → NonconstantHasZero →
  orderPullbackRamification → placesBaseExtension

def DerivationLiftStep2 : Prop := derivationExtendsAlgebraic → derivationExtendsTranscendental → derivationsExtendBase

def CanonicalEmbeddingStep : Prop := placesBaseExtension → memRRSpaceIff → rrSpaceFiniteDim → RiemannRochFormula → canonicalDegree → riemannRochLarge → SectionsGrowthBound →
  ExistsDerivationOfNonconstant → rrDimBaseInvariant

def ProjectiveModelStep : Prop := rrDimBaseInvariant → derivationsExtendBase → placesBaseExtension → canonicalOrderUniformizer → RiemannRochFormula → DifferentialFiniteSupport →
  ExistsDerivationOfNonconstant → genusBaseInvariant

def PlaceTransportStep : Prop := OrderMul → upperTailAdd → orderConstZero → memRingIffUpperTail → orderTransport

def PlaceTransportConsequenceStep : Prop := orderTransport → NonconstantFiniteExtension → transportCurveGenus

end ArithmeticCore.ValuedFunctionFields
