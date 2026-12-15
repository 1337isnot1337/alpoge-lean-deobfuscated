/- Reading edition
Defines the propositions organizing scalar extension of curve function fields, derivation
descent, rigid constants, Chebyshev plane curves and genericity, and the implication steps
linking them toward existence of generic curves.
-/

import P.Arithmetic.D.DegenerationBoundsForCurveFamilies
import P.Arithmetic.C.CurveFunctionFieldStatementCatalog

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2

open Module IntermediateField
open scoped Classical

set_option linter.unusedVariables false

section
variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F]

def Flat (d : Derivation ℤ Ω Ω) : Prop := ∃ a : Derivation ℤ F F, ExtendsDerivation d a ∧ ∀ P : Place5 Ω F, P.OrderAtLeast3 0 (a P.uniformizer5)

def LiftsToFunctionField (σ : Ω → Ω) : Prop := ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)

def VanishesOnComplex [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) : Prop := ∀ c : ℂ, d (algebraMap ℂ Ω c) = 0

def le_ack_five_factorial_add (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (b + 1) ×ˢ Finset.range a).filter fun p => a * p.1 + b * p.2 ≤ a * b

def planeCurvePolynomial (a b : ℕ) (c : ℕ × ℕ → Ω) : MvPolynomial (Fin 2) Ω :=
  .X 1 ^ a + ∑ p ∈ le_ack_five_factorial_add a b, .C (c p) * .X 0 ^ p.1 * .X 1 ^ p.2

def IsSingularPoint3 (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) : Prop :=
  MvPolynomial.eval p f = 0 ∧ ∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0

structure OnePlacePlaneModel (a b : ℕ) (c : ℕ × ℕ → Ω) (x y : F) (P : Place5 Ω F) : Prop where
  eq : MvPolynomial.aeval ![x, y] (planeCurvePolynomial a b c) = 0
  gen : adjoin Ω {x, y} = ⊤
  pole : P.order3 x = -a ∧ P.order3 y = -b
  reg : ∀ Q : Place5 Ω F, Q ≠ P → Q.OrderAtLeast3 0 x ∧ Q.OrderAtLeast3 0 y

end

def ChartDerivationReduction : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K],
  (∀ (ι : Type) (y : ι → Ω), IsTranscendenceBasis K y → ∀ (d : Derivation ℤ K Ω) (v : ι → Ω),
    ∃! d' : Derivation ℤ Ω Ω, (∀ c, d' (algebraMap K Ω c) = d c) ∧ ∀ i, d' (y i) = v i) ∧
  ∀ x : Ω, IsAlgebraic K x ↔ ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω c) = 0) → d x = 0

def CurveBaseChangeExists : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (k' : Type) [Field k']
  [IsAlgClosed k'] (i : k →+* k'), ∃ (F' : Type) (_ : Field F') (_ : Algebra k' F') (j : F →+* F'), IsFunctionFieldBaseChange i j

def ScalarExtensionBasics : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), IsFunctionFieldBaseChange i j →
  IsCurveFunctionField k' F' ∧ genus2 k' F' = genus2 k F ∧ (∀ x, Transcendental k x → Transcendental k' (j x)) ∧
  (∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)) ∧
  (∀ P' : Place5 k' F', (∃ P : Place5 k F, ∀ f, P'.order3 (j f) = P.order3 f) ∨ ∀ f, P'.OrderAtLeast3 0 (j f)) ∧
  (∀ P : Place5 k F, ∃! P' : Place5 k' F', ∀ f, P'.order3 (j f) = P.order3 f) ∧
  (∀ (E : Divisor2 k F) (E' : Divisor2 k' F'), (∀ P P', (∀ f, P'.order3 (j f) = P.order3 f) → E' P' = E P) →
    (∀ P', (∀ f, P'.OrderAtLeast3 0 (j f)) → E' P' = 0) → riemannRochSpace2 k' E' = .span k' (j '' riemannRochSpace2 k E)) ∧
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k'), ExtendsDerivation d a →
    (∀ c, d' (i c) = i (d c)) → ∃ a' : Derivation ℤ F' F', ExtendsDerivation d' a' ∧ ∀ f, a' (j f) = j (a f)

def FrameExtensionExists : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), IsFunctionFieldBaseChange i j →
  ∀ X : Frame k F, ∃ X' : Frame k' F', X'.x = j X.x ∧ (∀ f, X'.D (j f) = j (X.D f)) ∧
    ∀ n, X'.R n 0 = .span k' (j '' X.R n 0)

def FlatnessPairingTransport : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), IsFunctionFieldBaseChange i j →
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), ExtendsDerivation d a →
    ExtendsDerivation d' a' → (∀ f, a' (j f) = j (a f)) →
      ((∀ P : Place5 k F, P.OrderAtLeast3 0 (a P.uniformizer5)) ↔ ∀ P : Place5 k' F', P.OrderAtLeast3 0 (a' P.uniformizer5)) ∧
      ∀ (X : Frame k F) (X' : Frame k' F'), X'.x = j X.x → ∀ q ∈ X.R 2 0, derivationResidueSum X' a' (j q) = i (derivationResidueSum X a q)

def DerivationDescent : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), IsFunctionFieldBaseChange i j →
  ∀ f : F', (∀ (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), ExtendsDerivation d' a' →
    (∀ f₀, a' (j f₀) = 0) → a' f = 0) → f ∈ Set.range j

def ScalarExtensionPackage : Prop := ScalarExtensionBasics ∧ FrameExtensionExists ∧ FlatnessPairingTransport ∧ DerivationDescent

def TransferabilityExtends : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), IsFunctionFieldBaseChange i j →
  ∀ (σ : k ≃+* k) (τ : k' ≃+* k'), (∀ c, τ (i c) = i (σ c)) → LiftsToFunctionField F σ → LiftsToFunctionField F' τ

def ConjugateLiftExists : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), IsFunctionFieldBaseChange i j →
  2 ≤ genus2 k F → ∀ (σ : k ≃+* k) (j' : F →+* F'), IsFunctionFieldBaseChange (i.comp σ.toRingHom) j' → LiftsToFunctionField F σ

def FiniteSupportForElementLifts : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (f : F), ∃ s : Finset k,
  ∀ σ : k ≃+* k, (∀ c ∈ s, σ c = c) →
    ∃ j : F ≃+* F, (∀ c, j (algebraMap k F c) = algebraMap k F (σ c)) ∧ j f = f

def RigidConstantsTransport : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (Ω' F' : Type) [Field Ω']
  [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω') (j : F →+* F'),
  IsFunctionFieldBaseChange i.toRingHom j → ∀ μ ∈ fieldOfModuli Ω F, ∀ σ : Ω' ≃ₐ[ℂ] Ω', i μ ∈ fieldOfModuli Ω' F' ∧ (LiftsToFunctionField F' σ → σ (i μ) = i μ)

def ExponentialSeriesExists : Prop := ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Derivation ℤ A A), ∃ E : A →+* PowerSeries A,
  ∀ f n, PowerSeries.coeff n (E f) = ((n.factorial : ℚ)⁻¹) • a^[n] f

def IsPullbackBy : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F], 2 ≤ genus2 Ω F →
  ∀ d, VanishesOnComplex d → Flat F d → ∀ μ ∈ fieldOfModuli Ω F, d μ = 0

def IndependentDerivationsExist : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra ℂ L] [Algebra L Ω] [Algebra ℂ Ω]
  [IsScalarTower ℂ L Ω] (t : Ω), FunctionFieldBase L t → ∀ (K : IntermediateField ℂ Ω) (r : ℕ),
  Algebra.trdeg ℂ K = (r + 1 : ℕ) → (∃ x ∈ K, Transcendental L x) →
    ∃ (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω), (d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0) ∧
      (∀ i, VanishesOnComplex (d i) ∧ d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c') ∧
      ∀ (c₀ : Ω) (c : Fin r → Ω), (∀ x ∈ K, c₀ * d₀ x + ∑ i, c i * d i x = 0) → c₀ = 0 ∧ c = 0

def BaseChangeData : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F) (ι : Type) [Fintype ι]
  (d : ι → Derivation ℤ k k) (a : ι → Derivation ℤ F F), 2 ≤ genus2 k F → Fintype.card ι + 3 = 3 * genus2 k F →
  (∀ i, ExtendsDerivation (d i) (a i)) →
    ((∀ c : ι → k, Flat F (∑ i, c i • d i) → c = 0) ↔ ∀ q ∈ X.R 2 0, (∀ i, derivationResidueSum X (a i) q = 0) → q = 0)

def AutomorphismsTrivialHighGenus : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F),
  3 ≤ genus2 k F → IsPairingNondegenerate X → ∀ j : F ≃ₐ[k] F, j = 1

def TransferOfFixingModuliField : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], IsGenericCurve Ω F g → 2 ≤ g →
  ∀ σ : Ω ≃+* Ω, (∀ μ ∈ fieldOfModuli Ω F, σ μ = μ) → LiftsToFunctionField F σ

def ModelTransportUnique : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
  FunctionFieldBase L t → ∀ N : FiniteIntermediateField L t, (∀ j : F ≃ₐ[Ω] F, j = 1) → (∀ γ : Ω ≃ₐ[N.1] Ω, LiftsToFunctionField F γ) →
    ∃ C : WeightedCopyFamily L F t, C.N = N

def IntermediateFieldFGAndFixed : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] (M E : IntermediateField K Ω),
  (M ≤ E → E.FG → M.FG) ∧ (IsAlgClosed Ω → ∀ x : Ω, (∀ σ : Ω ≃ₐ[E] Ω, σ x = x) → x ∈ E)

def Applications : Prop := ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b →
  2 * (le_ack_five_factorial_add a b).card = (a - 1) * (b - 1) + 2 * (a + b) ∧ ∃ (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)),
    c (b, 0) ≠ 0 ∧ (a - 1) * (b - 1) ≤ 2 * Z.card ∧ ∀ p ∈ Z, IsSingularPoint3 (planeCurvePolynomial a b c) p

def GenericZeroWithTrdegBound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℂ) (p : ι → ℂ),
  (∀ l, MvPolynomial.eval p (f l) = 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (_ : IsAlgClosed Ω) (x : ι → Ω)
    (s : ℕ), (∀ l, MvPolynomial.aeval x (f l) = 0) ∧
    (∀ h : MvPolynomial ι ℂ, MvPolynomial.aeval x h = 0 → MvPolynomial.eval p h = 0) ∧
    Algebra.IsAlgebraic (adjoin ℂ (Set.range x)) Ω ∧ Algebra.trdeg ℂ Ω = s ∧ Fintype.card ι ≤ s + Fintype.card κ

def OnePlacePlaneModelExists : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (a b : ℕ) (c : ℕ × ℕ → k),
  2 ≤ a → 2 ≤ b → a.Coprime b → c (b, 0) ≠ 0 →
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : IsCurveFunctionField k F) (x y : F) (P : Place5 k F), OnePlacePlaneModel F a b c x y P

def GenusSingularPointBound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (a b : ℕ) (c : ℕ × ℕ → k)
  (x y : F) (P : Place5 k F), 2 ≤ a → 2 ≤ b → a.Coprime b → OnePlacePlaneModel F a b c x y P →
    ∀ Z : Finset (Fin 2 → k), (∀ p ∈ Z, IsSingularPoint3 (planeCurvePolynomial a b c) p) → 2 * (genus2 k F + Z.card) ≤ (a - 1) * (b - 1)

def PlaneModelWithLargeTrdeg : Prop := ∀ g a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b → 2 * g ≤ (a - 1) * (b - 1) →
  ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F) (_ : IsCurveFunctionField Ω F) (c : ℕ × ℕ → Ω)
    (x y : F) (P : Place5 Ω F) (s : ℕ), OnePlacePlaneModel F a b c x y P ∧ genus2 Ω F ≤ g ∧ Algebra.trdeg ℂ Ω = s ∧
      g + a + b ≤ s ∧ Algebra.IsAlgebraic (adjoin ℂ (c '' le_ack_five_factorial_add a b)) Ω

def NondegenerateFrameExists : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : IsCurveFunctionField Ω F) (X : Frame Ω F) (s : ℕ), genus2 Ω F = g ∧ Algebra.trdeg ℂ Ω = s ∧
    ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, VanishesOnComplex d → ExtendsDerivation d a → derivationResidueSum X a q = 0) → q = 0

def RigidCurvesExist : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : IsCurveFunctionField Ω F), genus2 Ω F = g ∧ Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ) ∧
    ∀ d : Derivation ℤ Ω Ω, VanishesOnComplex d → Flat F d → d = 0

def RigidConstantsEmbeddingUnique : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F], 2 ≤ genus2 Ω F →
  Algebra.trdeg ℂ Ω = (3 * genus2 Ω F - 3 : ℕ) → (∀ d : Derivation ℤ Ω Ω, VanishesOnComplex d → Flat F d → d = 0) →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[ℂ] Ω')
    (j j' : F →+* F'), IsFunctionFieldBaseChange i.toRingHom j → IsFunctionFieldBaseChange e.toRingHom j' → Set.range i = Set.range e

def InfiniteRecurrence : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F], 2 ≤ genus2 Ω F →
  ∀ σ : ℕ → Ω ≃ₐ[ℂ] Ω, (∀ n, LiftsToFunctionField F (σ n)) →
    ∃ (Ω' F' : Type) (_ : Field Ω') (_ : Field F') (_ : Algebra ℂ Ω') (_ : Algebra Ω' F') (_ : IsAlgClosed Ω')
      (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), IsFunctionFieldBaseChange i.toRingHom j ∧ IsFunctionFieldBaseChange e.toRingHom j' ∧
        ∀ μ μ', e μ = i μ' → {n | σ n μ = μ'}.Infinite

def ChartDerivationReduction2 : Prop := ChartDerivationReduction
def CurveBaseChangeReduction : Prop := FunctionFieldInputs → CurveBaseChangeExists
def ScalarExtensionBasicsStep : Prop := FunctionFieldInputs → ScalarExtensionBasics
def FrameExtensionStep : Prop := FunctionFieldInputs → ScalarExtensionBasics → FrameExtensionExists
def FlatnessTransportStep : Prop := FunctionFieldInputs → ScalarExtensionBasics → FrameExtensionExists → FlatnessPairingTransport
def DerivationDescentStep : Prop := FunctionFieldInputs → ChartDerivationReduction → ScalarExtensionBasics → DerivationDescent
def TransferabilityStep : Prop := FunctionFieldInputs → ScalarExtensionPackage → TransferabilityExtends
def ConstantsRigidityStep : Prop := FunctionFieldInputs → ChartDerivationReduction → ScalarExtensionPackage → ConjugateLiftExists
def FiniteFieldModelImplication : Prop := FunctionFieldInputs → FiniteSupportForElementLifts
def RigidConstantsTransportStep : Prop := ScalarExtensionPackage → RigidConstantsTransport
def ExponentialSeriesStep : Prop := ExponentialSeriesExists
def FlatAnnihilatorImplication : Prop := FunctionFieldInputs → ExponentialSeriesExists → IsPullbackBy
def IndependentDerivationsStep : Prop := ChartDerivationReduction → IndependentDerivationsExist
def FiberSquareSumStep : Prop := FunctionFieldInputs → DerivationLiftProperty → BaseChangeData
def TrivialAutomorphismStep : Prop := FunctionFieldInputs → DerivationLiftProperty → AutomorphismsTrivialHighGenus
def ValuationDominationStep : Prop := ConjugateLiftExists → FiniteSupportForElementLifts → TransferOfFixingModuliField
def AutomorphismActionReduction : Prop := FunctionFieldInputs → FiniteSupportForElementLifts → ModelTransportUnique
def UniformCoordinateBoundsReduction : Prop := FunctionFieldInputs → DerivationLiftProperty → Core → CurveBaseChangeExists → ScalarExtensionPackage → TransferabilityExtends → RigidConstantsTransport → IsPullbackBy → IndependentDerivationsExist →
  BaseChangeData → AutomorphismsTrivialHighGenus → TransferOfFixingModuliField → ModelTransportUnique → IntegralityCriterion
def IntermediateFieldStep : Prop := IntermediateFieldFGAndFixed
def ModuliFieldBoundStep : Prop := FunctionFieldInputs → DerivationLiftProperty → ChartDerivationReduction → FiniteSupportForElementLifts → RigidConstantsTransport → IsPullbackBy → IntermediateFieldFGAndFixed → ModuliFieldBound
def ChebyshevCurveStep : Prop := Applications
def SpecializationLiftStep : Prop := GenericZeroWithTrdegBound
def PlaneModelExistenceReduction : Prop := FunctionFieldInputs → OnePlacePlaneModelExists
def PlaneGenusStep : Prop := FunctionFieldInputs → GenusSingularPointBound
def GenusDegenerationStep : Prop := Applications → GenericZeroWithTrdegBound → OnePlacePlaneModelExists → GenusSingularPointBound → IntermediateFieldFGAndFixed → PlaneModelWithLargeTrdeg
def NondegenerateFrameStep : Prop := FunctionFieldInputs → DerivationLiftProperty → ChartDerivationReduction → PlaneModelWithLargeTrdeg → NondegenerateFrameExists
def RigidCurvesStep : Prop := FunctionFieldInputs → DerivationLiftProperty → ChartDerivationReduction → BaseChangeData → NondegenerateFrameExists → RigidCurvesExist
def RigidConstantsUniqueStep : Prop := FunctionFieldInputs → DerivationLiftProperty → ChartDerivationReduction → ScalarExtensionPackage → BaseChangeData → RigidConstantsEmbeddingUnique
def InfiniteOrbitStep : Prop := FunctionFieldInputs → InfiniteRecurrence
def GenericCurvesStep : Prop := ConjugateLiftExists → RigidCurvesExist → RigidConstantsEmbeddingUnique → InfiniteRecurrence → GenericCurvesExist

end ArithmeticCore.ValuedFunctionFields.curve2
