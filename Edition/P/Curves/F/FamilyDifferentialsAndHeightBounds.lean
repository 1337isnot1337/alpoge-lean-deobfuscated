/- Reading edition
Defines families equipped with local Jacobian derivations and differential frames,
together with uniform coordinate height bounds and a proposed reduction to bounded plane
equations.
-/

import P.Curves.P.PluricanonicalSectionHeightDefinitions

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def jacobianDet2 {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1)) A := (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i)).det

def IsDualising2 (δ : Derivation A B B) : Prop := ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
  ∀ p, δ (aeval P.val p) = aeval P.val (jacobianDet2 P.relation p)

def IsNodal2 (δ : Derivation A B B) : Prop := Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ))

end

section
variable {X T : Scheme.{0}} [IsIntegral X]

def IsUnitAt2 (y : X) (f : X.functionField) : Prop := f ≠ 0 ∧ f ∈ localRing2 y ∧ f⁻¹ ∈ localRing2 y

def HasValueAt {L : Type} [Field L] (p : Spec (.of L) ⟶ X) (f : X.functionField) (z : L) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

def IsFrame2 {n : ℕ} (y : X) (s : Fin n → X.functionField) (u : X.functionField) : Prop :=
  (∀ i, u * s i ∈ localRing2 y) ∧ ∃ i, IsUnitAt2 y (u * s i)

def IsImage2 {L : Type} [Field L] {n : ℕ} (p : Spec (.of L) ⟶ X) (s : Fin n → X.functionField) (a : Fin n → L) : Prop :=
  a ≠ 0 ∧ ∃ u, ∀ i, HasValueAt p (u * s i) (a i)

def IsRelativelySemiample (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ y, ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField),
  π y ∈ V ∧ (∀ z, π z ∈ V → s / c z ^ m ∈ localRing2 z) ∧ IsUnitAt2 y (s / c y ^ m)

def IsPresentation2 {n n' : ℕ} (c : X → X.functionField) (s : Fin n → X.functionField) (r : Fin n' → X.functionField)
    (k : ℕ) : Prop := ∀ y, ∃ u, IsFrame2 y s u ∧ IsFrame2 y r (u * c y ^ k)

def Base (π : X ⟶ T) : Type := T.presheaf.stalk (π (genericPoint X))

instance (π : X ⟶ T) : CommRing (Base π) := inferInstanceAs (CommRing (T.presheaf.stalk _))

instance (π : X ⟶ T) : Algebra (Base π) X.functionField := (π.stalkMap (genericPoint X)).hom.toAlgebra

def IsNodalChart2 (π : X ⟶ T) (U : X.Opens) (θ : Ω[X.functionField⁄Base π]) : Prop := ∃ (V : T.Opens)
  (h : U ≤ π ⁻¹ᵁ V) (g : genericPoint X ∈ U), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (π.appLE V U h).hom.toAlgebra
    ∃ δ : Derivation Γ(T, V) Γ(X, U) Γ(X, U), IsDualising2 δ ∧ IsNodal2 δ ∧ ∀ a, D (Base π) X.functionField
      (X.presheaf.germ U _ g a) = (X.presheaf.germ U _ g (δ a) : X.functionField) • θ

end

structure NodalFamily2 : Type 1 where
  X : Scheme.{0}
  T : Scheme.{0}
  π : X ⟶ T
  b : T ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper π]
  [properBase2 : IsProper b]
  [connected : GeometricallyConnected π]
  θ : Ω[X.functionField⁄Base π]
  ne : θ ≠ 0
  c : X → X.functionField
  chart2 : ∀ y, ∃ U e, y ∈ U ∧ IsNodalChart2 π U (e • θ) ∧ ∀ z ∈ U, IsUnitAt2 z (e / c z)

def FiniteModuli2 {X T : Scheme.{0}} (π : X ⟶ T) : Prop := ∀ (K : Type) [Field K] (C : SmoothCurveData K),
  {t : Spec (.of K) ⟶ T | ∃ i : C.X ⟶ X, IsPullback i C.hom π t}.Finite

namespace NodalFamily2
attribute [instance] integral proper properBase2 connected
variable (Φ : NodalFamily2) {n n' : ℕ} (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField) (k : ℕ)

def HeightAt2 (g d : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : SmoothCurveData F) (x : C.RationalPoint2) (C' : SmoothCurveData E) (p : C'.X ⟶ C.X) (x' : C'.RationalPoint2) S
  (t : Spec (.of E) ⟶ Φ.T) (i : C'.X ⟶ Φ.X) a b, finrank ℚ F ≤ d → C.genus2 = g → C.IsGoodOutside2 S → IsBaseChange2 p →
  p x'.centre2 = x.centre2 → IsPullback i C'.hom Φ.π t → IsImage2 (x'.1 ≫ i) s a → IsImage2 (x'.1 ≫ i) r b →
    logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end NodalFamily2

def UniformFamilyHeightBound (g : ℕ) : Prop := ∀ (Φ : NodalFamily2) (n n' : ℕ) (s : Fin n → Φ.X.functionField)
  (r : Fin n' → Φ.X.functionField) (k : ℕ), IsRelativelySemiample Φ.π Φ.c → FiniteModuli2 Φ.π → 0 < k →
    IsPresentation2 Φ.c s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.HeightAt2 s r k g d ε B

def ProjectiveEvaluationCriterion : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (n : ℕ) (p : Spec (.of L) ⟶ X)
  (s : Fin n → X.functionField), ((∃ a, IsImage2 p s a) ↔ ∃ u, IsFrame2 (p (IsLocalRing.closedPoint L)) s u) ∧
    ∀ a a', IsImage2 p s a → IsImage2 p s a' → ∃ l : Lˣ, a' = l • a

def JacobianDerivationExistenceAndSpan : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
  (∀ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)), ∃ δ : Derivation A B B,
    ∀ p, δ (aeval P.val p) = aeval P.val (jacobianDet2 P.relation p)) ∧
  ∀ δ δ' : Derivation A B B, IsDualising2 δ → IsDualising2 δ' → ∃ a : B, δ' = a • δ

abbrev PlaneCurveRing {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A) : Type := MvPolynomial (Fin 2) A ⧸ Ideal.span {f}

def NodeIdentities2 : Prop := (∀ (A : Type) [CommRing A] (a : A) (f : MvPolynomial (Fin 2) A), f = .X 0 * .X 1 - C a →
  ∃ δ : Derivation A (PlaneCurveRing f) (PlaneCurveRing f), IsDualising2 δ ∧ IsNodal2 δ ∧
    (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a)) ∧ ∀ f : MvPolynomial (Fin 2) ℚ, f = .X 0 ^ 2 - .X 1 ^ 3 →
      ∃ δ : Derivation ℚ (PlaneCurveRing f) (PlaneCurveRing f), IsDualising2 δ ∧ ¬ IsNodal2 δ

def PositiveGenusFamilyRealization : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F), 0 < C.genus2 →
  ∃ (Φ : NodalFamily2) (t : Spec (.of F) ⟶ Φ.T) (i : C.X ⟶ Φ.X) (n : ℕ) (s : Fin n → Φ.X.functionField) (k : ℕ),
    IsRelativelySemiample Φ.π Φ.c ∧ FiniteModuli2 Φ.π ∧ IsPullback i C.hom Φ.π t ∧ 0 < k ∧ IsPresentation2 Φ.c s ![1] k

def IsBoundedPlanePresentation {E L : Type} [Field E] [Field L] [Algebra E L] (n : ℕ) (z : Fin 2 → L)
    (G : MvPolynomial (Fin 2) E) : Prop :=
  IntermediateField.adjoin E (Set.range z) = ⊤ ∧ G ≠ 0 ∧ aeval z G = 0 ∧ G.totalDegree ≤ n

def coefficientHeightSum3 {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) : ℝ :=
  ∑ m ∈ G.support, logHeight₁ (G.coeff m)

def UniformPlanePresentationBound (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F)
  S, finrank ℚ F ≤ d → C.genus2 = g → C.IsGoodOutside2 S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
    IsBoundedPlanePresentation n z G ∧ coefficientHeightSum3 G ≤ bound S A A A

def FamilyHeightOfCanonicalAndPlaneBounds : Prop := ∀ g : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, CanonicalHeightWith2 g 0 d (1 + ε) (1 + ε) B) →
  UniformPlanePresentationBound g → UniformFamilyHeightBound g

end ArithmeticCore.SmoothCurveData
