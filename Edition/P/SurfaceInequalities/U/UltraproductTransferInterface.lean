/- Reading edition
Defines ultraproduct limit data for curve function fields and the transfer statements for
places, frames, divisors, genus, dimensions and residue sums, plus the implication steps
chaining them into one bundled package.
-/

import P.SurfaceInequalities.E.EventualFieldHomomorphisms
import P.SurfaceInequalities.V.ValuationBoxStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

open Module ValuedFunctionFields IntermediateField Filter
open scoped Classical

set_option linter.unusedVariables false

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ} (b : Fin s → k)

def fiberSum (c : k) (ψ : Place5 k K → k) : k := ∑ᶠ (y : Place5 k K) (_ : y.OrderAtLeast3 1 (X.x - algebraMap k K c)), ψ y

def progressionPlaces (L : ℕ) : Set (Place5 k K) := {P | P.OrderAtLeast3 0 X.x ∧ P.val X.x ∉ Set.range b ∧
  ∃ (i j : Fin s) (l : ℕ), l ≤ L ∧ P.val X.x = b i + l * (b j - b i)}

def IsAdmissibleZeta : Prop := ∀ i, (∃ n : ℕ, b i = n) ∨ ∃ y : Place5 k K, y.OrderAtLeast3 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

def IsSectionBasis (w : ℕ) {r : ℕ} (f : Fin r → K) : Prop :=
  LinearIndependent k f ∧ Submodule.span k (.range f) = X.R w 0

def weightedFiberMoment (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (φ : K) : k :=
  fiberSum X J.1 fun y => y.val φ * y.val (z 0) ^ J.2.1 * y.val (z 1) ^ J.2.2

end One

section Auxiliary36

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i)

structure EventuallyGeneratingHom : Prop where
  const : EventuallyRingHom2 (U : Filter I) (B := fun _ => k) φ
  hom : EventuallyRingHom2 (U : Filter I) Φ
  comm : ∀ c, ∀ᶠ i in U, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)
  gen : ∃ z : Finset F₀, ∀ᶠ i in U, adjoin k (Φ i '' z) = ⊤

def IsLimitPlace (Q : ∀ i, Place5 k (F i)) (P : Place5 k₀ F₀) : Prop := ∀ f, f ∈ P.R ↔ ∀ᶠ i in U, Φ i f ∈ (Q i).R

def IsEventuallyRegular (Q : ∀ i, Place5 k (F i)) : Prop := ∀ f, ∀ᶠ i in U, Φ i f ∈ (Q i).R

structure PlaceSpecialization2 (sp : ∀ i, Place5 k₀ F₀ → Place5 k (F i)) : Prop where
  ord : ∀ P f, ∀ᶠ i in U, (sp i P).order3 (Φ i f) = P.order3 f
  ge : ∀ P n f, ∀ᶠ i in U, (sp i P).OrderAtLeast3 n (Φ i f) ↔ P.OrderAtLeast3 n f
  val : ∀ P f, ∀ᶠ i in U, (sp i P).val (Φ i f) = φ i (P.val f)
  inj : ∀ P P', P ≠ P' → ∀ᶠ i in U, sp i P ≠ sp i P'
  all : ∀ Q : ∀ i, Place5 k (F i), IsEventuallyRegular U Φ Q ∨ ∃ P, ∀ᶠ i in U, Q i = sp i P
  map_inl3 : ∀ f, ∀ᶠ i in U, ∀ Q : Place5 k (F i), Q.order3 (Φ i f) ≠ 0 → ∃ P, P.order3 f ≠ 0 ∧ Q = sp i P

end Auxiliary36

def forAllLimits (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k), (∀ i, F₀ → F i) → Prop) : Prop :=
  ∀ (I : Type) (U : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k]
    [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IsCurveFunctionField k₀ F₀] [∀ i, IsCurveFunctionField k (F i)] (φ : I → k₀ → k)
    (Φ : ∀ i, F₀ → F i), EventuallyGeneratingHom U φ Φ → p I U k₀ F₀ k F φ Φ

def forAllFramedSpecializations (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k) (_ : ∀ i, F₀ → F i) (_ : Frame k₀ F₀)
    (_ : ∀ i, Frame k (F i)), (∀ i, Place5 k₀ F₀ → Place5 k (F i)) → Prop) : Prop :=
  forAllLimits fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀) (X : ∀ i, Frame k (F i))
    (sp : ∀ i, Place5 k₀ F₀ → Place5 k (F i)), (∀ᶠ i in U, (X i).x = Φ i X₀.x) → PlaceSpecialization2 U φ Φ sp →
      p I U k₀ F₀ k F φ Φ X₀ X sp

def EventualChainRule : Prop := forAllLimits fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀)
  (D : ∀ i, Derivation k (F i) (F i)) (f : F₀), ∀ᶠ i in U, D i (Φ i f) = Φ i (X₀.D f) * D i (Φ i X₀.x)

def EventualFrameLifting : Prop := forAllLimits fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ X₀ : Frame k₀ F₀,
  ∃ X : ∀ i, Frame k (F i), ∀ᶠ i in U, (X i).x = Φ i X₀.x

def Indep : Prop := forAllLimits fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (r : ℕ) (f : Fin r → F₀), LinearIndependent k₀ f →
  ∀ᶠ i in U, LinearIndependent k fun j => Φ i (f j)

def PlaceLimitDichotomy : Prop := forAllLimits fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ Q : ∀ i, Place5 k (F i),
  (IsEventuallyRegular U Φ Q ∨ ∃ P : Place5 k₀ F₀, IsLimitPlace U Φ Q P) ∧ ∀ P : Place5 k₀ F₀, IsLimitPlace U Φ Q P → ∀ f, ∀ᶠ i in U,
    0 < (Q i).order3 (Φ i P.uniformizer5) ∧ (Q i).order3 (Φ i f) = P.order3 f * (Q i).order3 (Φ i P.uniformizer5) ∧
      (Q i).val (Φ i f) = φ i (P.val f)

def EventualSpanOverAdjoin : Prop := forAllLimits fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (x : F₀) (n : ℕ) (e : Fin n → F₀),
  Submodule.span k₀⟮x⟯ (.range e) = ⊤ → ∀ᶠ i in U, Submodule.span k⟮Φ i x⟯ (.range fun j => Φ i (e j)) = ⊤

def SumComponentDegrees : Prop := forAllLimits fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ x : F₀, (∀ c, x ≠ algebraMap k₀ F₀ c) →
  ∀ᶠ i in U, (∀ c, Φ i x ≠ algebraMap k (F i) c) ∧ finrank k⟮Φ i x⟯ (F i) = finrank k₀⟮x⟯ F₀

def UniqueUnramifiedPlaceAbove : Prop := forAllLimits fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ P : Place5 k₀ F₀, ∃ Q : ∀ i, Place5 k (F i),
  IsLimitPlace U Φ Q P ∧ (∀ᶠ i in U, (Q i).order3 (Φ i P.uniformizer5) = 1) ∧ ∀ Q', IsLimitPlace U Φ Q' P → ∀ᶠ i in U, Q' i = Q i

def PlaceSpecializationExistence : Prop := forAllLimits fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∃ sp, PlaceSpecialization2 U φ Φ sp

def CanonicalOrderZeroCriterion : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K) (Q : Place5 k K)
  (n : ℕ) (e : Fin n → K) (a : Fin n → Fin n → k⟮X.x⟯), Q.OrderAtLeast3 0 X.x → Submodule.span k⟮X.x⟯ (.range e) = ⊤ →
  (∀ j, Q.OrderAtLeast3 0 (e j) ∧ X.D (e j) = ∑ l, a j l • e l ∧ ∀ l, Q.OrderAtLeast3 0 (a j l : K)) → X.K Q = 0

def IsCanonicalDivisor : Prop := forAllFramedSpecializations fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ P, ∀ᶠ i in U, (X i).K (sp i P) = X₀.K P) ∧
  (∀ᶠ i in U, ∀ Q, (X i).K Q ≠ 0 → ∃ P, X₀.K P ≠ 0 ∧ Q = sp i P) ∧ ∀ᶠ i in U, genus2 k (F i) = genus2 k₀ F₀

def SectionSpaceDimensionBounds : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K) (w : ℕ),
  2 ≤ genus2 k K → Module.Finite k (X.R w 0) ∧ (w = 1 → finrank k (X.R w 0) = genus2 k K) ∧
    (2 ≤ w → finrank k (X.R w 0) = dim (genus2 k K) w)

def Approximation3 : Prop := forAllFramedSpecializations fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ w : ℕ,
  (∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0) ∧ (2 ≤ genus2 k₀ F₀ → 0 < w → ∀ (r : ℕ) (f : Fin r → F₀),
    IsSectionBasis X₀ w f → ∀ᶠ i in U, IsSectionBasis (X i) w fun j => Φ i (f j))

def CoverAndZetaTransfer : Prop := forAllFramedSpecializations fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b : Fin s → k₀),
  (∀ᶠ i in U, GoodReductionData (X i) (fun j => φ i (b j)) ↔ GoodReductionData X₀ b) ∧
    (IsAdmissibleZeta X₀ b → ∀ᶠ i in U, IsAdmissibleZeta (X i) fun j => φ i (b j))

def Bounds6 : Prop := forAllFramedSpecializations fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ (c : k₀) (valueMap4 : Place5 k₀ F₀ → k₀) (ψ : ∀ i, Place5 k (F i) → k), (∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (valueMap4 P)) →
    ∀ᶠ i in U, fiberSum (X i) (φ i c) (ψ i) = φ i (fiberSum X₀ c valueMap4)) ∧
  (∀ z J f, ∀ᶠ i in U, weightedFiberMoment (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (weightedFiberMoment X₀ z J f)) ∧
  ∀ (s : ℕ) (b : Fin s → k₀) (L : ℕ), (progressionPlaces X₀ b L).Finite ∧
    ∀ᶠ i in U, progressionPlaces (X i) (fun j => φ i (b j)) L = sp i '' progressionPlaces X₀ b L

def EventualPairingCompatibility : Prop := forAllFramedSpecializations fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b u : Fin s → k₀), GoodReductionData X₀ b →
  ∀ η ∈ X₀.R 2 0, ∀ᶠ i in U, pair2 (X i) (fun j => φ i (b j)) (fun j => φ i (u j)) (Φ i η) = φ i (pair2 X₀ b u η)

def UltraproductFieldExistence : Prop := ∀ (I : Type) (U : Ultrafilter I) (B : I → Type) [∀ i, Field (B i)],
  ∃ (A : Type) (_ : Field A) (π : (∀ i, B i) →+* A), Function.Surjective π ∧ (∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) ∧
    ((∀ i, IsAlgClosed (B i)) → IsAlgClosed A) ∧ ((∀ i, CharZero (B i)) → CharZero A)

def Exists : Prop := ∀ (I : Type) (U : Ultrafilter I) (k : Type) (F : I → Type) [Field k] [∀ i, Field (F i)]
  [∀ i, Algebra k (F i)] [∀ i, IsCurveFunctionField k (F i)] (z : ∀ i, Fin 2 → F i) (G : I → MvPolynomial (Fin 2) k) (n : ℕ)
  (κ : Type) [Finite κ] (a : κ → I → k),
  (∀ i, adjoin k (Set.range (z i)) = ⊤ ∧ G i ≠ 0 ∧ MvPolynomial.aeval (z i) (G i) = 0 ∧ (G i).totalDegree ≤ n) →
  (∀ m : Fin 2 →₀ ℕ, m 0 ≤ n → m 1 ≤ n → ∃ t, ∀ i, (G i).coeff m = a t i) →
  ∃ (k₀ F₀ : Type) (_ : Field k₀) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : IsCurveFunctionField k₀ F₀) (_ : CharZero k₀)
    (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i) (z₀ : Fin 2 → F₀) (a₀ : κ → k₀), EventuallyGeneratingHom U φ Φ ∧
    adjoin k₀ (Set.range z₀) = ⊤ ∧ (∀ᶠ i in U, (∀ j, Φ i (z₀ j) = z i j) ∧ ∀ t, φ i (a₀ t) = a t i) ∧
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a₀)) k₀

def FunctionFieldBaseChange2 : Prop := ∀ (k₀ F₀ : Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [IsCurveFunctionField k₀ F₀],
  (∀ (k : Type) [Field k] [IsAlgClosed k] (i : k₀ →+* k), ∃ (F : Type) (_ : Field F) (_ : Algebra k F)
    (_ : IsCurveFunctionField k F) (j : F₀ →+* F), EventuallyGeneratingHom (pure () : Ultrafilter Unit) (F := fun _ => F) (fun _ => i) fun _ => j) ∧
  ∀ (i : k₀ →+* k₀) (j : F₀ ≃+* F₀), (∀ c, j (algebraMap k₀ F₀ c) = algebraMap k₀ F₀ (i c)) →
    EventuallyGeneratingHom (pure () : Ultrafilter Unit) (F := fun _ => F₀) (fun _ => i) fun _ => j

def ChainRuleReduction : Prop := FunctionFieldInputs → EventualChainRule
def FrameLiftingOfChainRule : Prop := FunctionFieldInputs → EventualChainRule → EventualFrameLifting
def IndependenceReduction : Prop := FunctionFieldInputs → EventualChainRule → EventualFrameLifting → Indep
def PlaceLimitStep : Prop := FunctionFieldInputs → PlaceLimitDichotomy
def SpanTransferStep : Prop := EventualSpanOverAdjoin
def DegreeTheoryOfInputs : Prop := FunctionFieldInputs → EventualFrameLifting → Indep → PlaceLimitDichotomy → EventualSpanOverAdjoin → SumComponentDegrees
def UnramifiedLiftStep : Prop := FunctionFieldInputs → PlaceLimitDichotomy → SumComponentDegrees → UniqueUnramifiedPlaceAbove
def PlaceSpecializationReduction : Prop := FunctionFieldInputs → PlaceLimitDichotomy → UniqueUnramifiedPlaceAbove → PlaceSpecializationExistence
def CanonicalVanishingStep : Prop := FunctionFieldInputs → GluingAndGenusBound.FrameDifferentOrder → CanonicalOrderZeroCriterion
def CanonicalTransferStep : Prop := FunctionFieldInputs → EventualChainRule → EventualSpanOverAdjoin → CanonicalOrderZeroCriterion → IsCanonicalDivisor
def DimensionStep : Prop := FunctionFieldInputs → SectionSpaceDimensionBounds
def PrimalityReduction : Prop := FunctionFieldInputs → Indep → IsCanonicalDivisor → SectionSpaceDimensionBounds → Approximation3
def CoverTransferOfCanonicalDivisor : Prop := FunctionFieldInputs → IsCanonicalDivisor → CoverAndZetaTransfer
def PlaceSumStep : Prop := FunctionFieldInputs → Bounds6
def PairingTransferReduction : Prop := Val.ResidueSumRelations → Val.TracePolynomialAndPairingIdentities → Approximation3 → CoverAndZetaTransfer → Bounds6 → EventualPairingCompatibility
def UltraproductFieldInput : Prop := UltraproductFieldExistence
def ExistsDescentStep : Prop := FunctionFieldInputs → UltraproductFieldExistence → Exists
def BaseChangeReduction : Prop := FunctionFieldInputs → FunctionFieldBaseChange2

structure BoxEstimates : Prop where
  deriv : EventualChainRule
  frames : EventualFrameLifting
  degree : SumComponentDegrees
  slot_optional_label_card_le : PlaceSpecializationExistence
  canon : IsCanonicalDivisor
  dim : SectionSpaceDimensionBounds
  forms2 : Approximation3
  selection4 : CoverAndZetaTransfer
  bounds10 : Bounds6
  input_bound_double_exp : EventualPairingCompatibility
  construct2 : Exists
  extend : FunctionFieldBaseChange2

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
