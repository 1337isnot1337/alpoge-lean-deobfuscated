/- Reading edition
Defines nodal models with pluricanonical generators, lattice volumes and Arakelov-type
degrees of section frames, the node ring A[x,y]/(xy − b), étale-local nodes of given
thickness, and weighted node counts over primes.
-/

import P.Curves.F.FamilyDifferentialsAndHeightBounds

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurveData
open scoped ENNReal NNReal TensorProduct

def IsAffineChart {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U), (∀ a, d a = δ a) ∧ IsDualising2 d ∧ IsNodal2 d

section
variable {E : Type} [Field E] (C : SmoothCurveData E)

def genericPointMap2 {𝒳 : Scheme.{0}} (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) : Γ(𝒳, U) →+* C.field :=
  (i.app U ≫ C.X.presheaf.germ _ _ h).hom

structure IsAdaptedModel {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) :
    Prop where
  fibre : IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap R E)))
  proper : IsProper f
  flat : Flat f
  reduced : GeometricallyReduced f
  nodes : ∀ y, ∃ U δ, y ∈ U ∧ IsAffineChart f U δ

def IsLocalDifferentialGenerator2 {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
    (ϑ : Ω[C.field⁄E]) : Prop :=
  ∃ δ, IsAffineChart f U δ ∧ ∀ a, D E C.field (genericPointMap2 C i U h a) = genericPointMap2 C i U h (δ a) • ϑ

def IsStable2 {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) : Prop :=
  IsAdaptedModel C f i ∧ ∀ y, ∃ n > 0, ∃ (ω : ⨂[C.field]^n Ω[C.field⁄E]) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧
    ∀ U h ϑ, IsLocalDifferentialGenerator2 C f i U h ϑ → ∃ a, ω = genericPointMap2 C i U h a • power2 E n ϑ ∧ U ⊓ W = 𝒳.basicOpen a

def curve_coordinates_integral_over_x (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
    HasComplexValue q.1 t T ∧ ∀ j, HasComplexValue q.1 (s j) (q.2 j)}, ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)

def wedgeNorm2 (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, curve_coordinates_integral_over_x C a σ m s t (γ k) ^ (m / 2 : ℝ)

variable [NumberField E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)

def integralDifferentialLattice : Submodule (𝓞 E) (⨂[C.field]^m Ω[C.field⁄E]) := ⨅ (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
  (ϑ : Ω[C.field⁄E]) (_ : IsLocalDifferentialGenerator2 C f i U h ϑ), .span (𝓞 E) (.range fun a => genericPointMap2 C i U h a • power2 E m ϑ)

structure IsFrame2 {n : ℕ} (ξ : Fin n → integralDifferentialLattice C f i m) (s : Fin n → C.field) (t : C.field) : Prop where
  rank : finrank (𝓞 E) (integralDifferentialLattice C f i m) = n
  independent : LinearIndependent (𝓞 E) ξ
  coordinate : Transcendental E t
  eq : ∀ j, (ξ j).1 = s j • power2 E m (D E _ t)

end

def wedgeIndex2 (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (ξ : Fin n → M) : ℕ :=
  Nat.card (⋀[R]^n M ⧸ Submodule.span R {exteriorPower.ιMulti R n ξ})

def detDegree2 {E : Type} [Field E] [NumberField E] (C : SmoothCurveData E) {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C.X ⟶ 𝒳} {m n : ℕ} (a : ℝ≥0) (ξ : Fin n → integralDifferentialLattice C f i m) (s : Fin n → C.field) (t : C.field) : ℝ :=
  Real.log (wedgeIndex2 (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (wedgeNorm2 C a σ m s t).toReal

def ForModels2 (P : ∀ {E : Type} [Field E] [NumberField E] (C : SmoothCurveData E) {𝒳 : Scheme.{0}}
    (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C.X ⟶ 𝒳) (_ : ℕ), Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurveData E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ), IsAdaptedModel C f i → 0 < m →
    P C f i m

def SectionIdentities2 : Prop := ForModels2 fun {E} _ _ C {𝒳} f i m =>
  (∀ U δ, IsAffineChart f U δ → U ≠ ⊥ → ∃ h, Function.Injective (genericPointMap2 C i U h) ∧ ∃! ϑ : Ω[C.field⁄E],
    ∀ a, D E C.field (genericPointMap2 C i U h a) = genericPointMap2 C i U h (δ a) • ϑ) ∧
  (∀ ω, ω ∈ integralDifferentialLattice C f i m ↔ ∀ U h ϑ, IsLocalDifferentialGenerator2 C f i U h ϑ → ∃ a, ω = genericPointMap2 C i U h a • power2 E m ϑ) ∧
  (∀ ω, ω ∈ integralDifferentialLattice C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ IsLocalDifferentialGenerator2 C f i U h ϑ ∧ ω = genericPointMap2 C i U h a • power2 E m ϑ) ∧
  Module.Finite (𝓞 E) (integralDifferentialLattice C f i m) ∧ Submodule.span E (integralDifferentialLattice C f i m : Set _) = C.pluriforms2 ∅ m

def FrameDegreeProperties : Prop := ForModels2 fun {E} _ _ C _ f i m =>
  (∀ t, Transcendental E t → ∃ (n : ℕ) (ξ : Fin n → integralDifferentialLattice C f i m) (s : Fin n → C.field), IsFrame2 C f i m ξ s t) ∧
  ∀ (n : ℕ) (ξ : Fin n → integralDifferentialLattice C f i m) s t (a : ℝ≥0), IsFrame2 C f i m ξ s t → 0 < a →
    wedgeIndex2 (𝓞 E) ξ ≠ 0 ∧ wedgeIndex2 (𝓞 E) ξ = Nat.card (integralDifferentialLattice C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) ∧
    (∀ σ, 0 < wedgeNorm2 C a σ m s t ∧ wedgeNorm2 C a σ m s t < ⊤ ∧
      ∀ c ≠ 0, 0 < curve_coordinates_integral_over_x C a σ m s t c ∧ curve_coordinates_integral_over_x C a σ m s t c < ⊤) ∧
    (∀ σ (c : Fin n → E), curve_coordinates_integral_over_x C a σ m s t (fun j => σ (c j)) = a * C.mass2 σ m (∑ j, c j • s j) t) ∧
    ∀ (newSections : Fin n → integralDifferentialLattice C f i m) s' t', IsFrame2 C f i m newSections s' t' →
      detDegree2 C 1 newSections s' t' = detDegree2 C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)

abbrev nodeRing {A : Type} [CommRing A] (b : A) : Type := PlaneCurveRing (.X 0 * .X 1 - .C b)

def IsNode2 {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) (b : A) : Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ 𝒳) (v : Y ⟶ Spec (.of (nodeRing b))) (z : Y), Etale u ∧ Etale v ∧
    u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ u z = y ∧
      ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal

section
variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A)

def IsThick2 (y : 𝒳) (m : ℕ) : Prop := ∃ π ∈ P, π ∉ P ^ 2 ∧ IsNode2 f y (π ^ m)

def Node2 [P.IsPrime] : Type := {q : (Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳) × ℕ //
  q.1 ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ IsThick2 f P (q.1 (IsLocalRing.closedPoint _)) q.2}

end

def NodeIdentities2 : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : SmoothCurveData E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), IsAdaptedModel C f i →
    (∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, IsThick2 f (f y).asIdeal y m) ∧
      ∀ m, IsThick2 f (f y).asIdeal y m → 0 < m ∧ (∀ m', IsThick2 f (f y).asIdeal y m' → m' = m) ∧
        ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → IsNode2 f y (π ^ m)) ∧
    Finite (Σ P : PrimeSpectrum A, Node2 f P.asIdeal)

section
variable {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

abbrev LocalData : Type := (l.valuation F).valuationSubring

def minNodeCount : ℕ∞ := ⨅ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (LocalData l))) (i : C.X ⟶ 𝒳) (_ : IsAdaptedModel C f i),
  ENat.card (Node2 f (IsLocalRing.maximalIdeal _))

def genusBound3 (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)

def localNodeContribution : ℝ := sInf (insert (2 * C.genus2 - 2 : ℝ) {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (LocalData l)))
  (i : C.X ⟶ 𝒳), IsAdaptedModel C f i ∧ r = genusBound3 C.genus2 (∑ᶠ q : Node2 f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))})

def HasModelWithThickNodes (m : ℕ) : Prop := ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (LocalData l))) (i : C.X ⟶ 𝒳),
  IsStable2 C f i ∧ ∀ q : Node2 f (IsLocalRing.maximalIdeal _), m ≤ q.1.2

def nodeSum2 {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 F))) : ℝ := ∑ᶠ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
  ∑ᶠ q : Node2 f P.asIdeal, q.1.2 * Real.log (Ideal.absNorm P.asIdeal)

end

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
