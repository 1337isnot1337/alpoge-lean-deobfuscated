/- Reading edition
Defines point predicates for multiplication endomorphisms, theta uniformization data and
group-law data on abelian varieties, then states the bridging Props that link periodic
valuations, regular top forms and height bounds for semistable models.
-/

module
public import P.AbelianHeights.S.SemistableValuationStatements
public import P.AbelianHeights.M.ModelMultiplierDegreeCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Neron2 Dual Matrix
open scoped NNReal ENNReal

def RepresentsGenericPoint {K Ω : Type} [Field K] [Field Ω] {A : AbelianVariety2 K} {i : K →+* Ω} (P : A.points2 i)
    (χ : A.functionField2 →+* Ω) : Prop := (Additive.toMul P).left =
  Spec.map (CommRingCat.ofHom χ) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)

def IsMulEndomorphism {K : Type} [Field K] (A : AbelianVariety2 K) (n : ℕ) (φ : A.functionField2 →ₐ[K] A.functionField2) : Prop :=
  ∃ P : A.points2 (algebraMap K A.functionField2), RepresentsGenericPoint P (RingHom.id _) ∧ RepresentsGenericPoint (n • P) (φ : _ →+* _)

def HasGroupLawData {K F : Type} [Field K] [Field F] [Algebra AlgebraicNumbers3 F] (A : AbelianVariety2 K) (a : K →+* AlgebraicNumbers3)
    (ψ : A.functionField2 →+* F) (g : ℕ) : Prop :=
  (∃ (Φ : Type) (_ : Field Φ) (_ : Algebra AlgebraicNumbers3 Φ) (i₁ i₂ μ : F →ₐ[AlgebraicNumbers3] Φ)
    (P Q : A.points2 ((algebraMap AlgebraicNumbers3 Φ).comp a)) (φ : Φ) (x : Fin (g + g) → Φ), isCompositumPair i₁ i₂ ∧ isLinearlyDisjoint μ i₂ ∧
    RepresentsGenericPoint P ((i₁ : F →+* Φ).comp ψ) ∧ RepresentsGenericPoint Q ((i₂ : F →+* Φ).comp ψ) ∧
    RepresentsGenericPoint (P + Q) ((μ : F →+* Φ).comp ψ) ∧ isOptimalTopForm φ x) ∧
  ∃ (ι : F →ₐ[AlgebraicNumbers3] F) (P : A.points2 ((algebraMap AlgebraicNumbers3 F).comp a)), RepresentsGenericPoint P ψ ∧
    RepresentsGenericPoint (-P) ((ι : F →+* F).comp ψ)

def GenericPointGroup.RespectsMultiplicationByNat {K F : Type} [Field K] [Field F] [Algebra AlgebraicNumbers3 F] (G : GenericPointGroup F) (A : AbelianVariety2 K)
    (ψ : A.functionField2 →+* F) : Prop := ∀ (n : ℕ) φ (ν : F →ₐ[AlgebraicNumbers3] F), IsMulEndomorphism A n φ → (∀ y, ν (ψ y) = ψ (φ y)) →
  G.pt ν = n • G.pt (AlgHom.id AlgebraicNumbers3 F)

structure ThetaUniformizationData [Algebra AlgebraicNumbers3 ℂ] {K E F : Type} [Field K] [Field E] [Field F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 F]
    {g M : ℕ} {A : AbelianVariety2 K} {a : K →+* AlgebraicNumbers3} (u : (Fin g → ℂ) →+ A.points2 ((algebraMap AlgebraicNumbers3 ℂ).comp a))
    (τ : Matrix (Fin g) (Fin g) ℂ) (x : ThetaCharacteristic g M → E) (ψ : A.functionField2 →+* F) (j : F →ₐ[AlgebraicNumbers3] E) :
    Prop where
  closure : IsScalarExtensionCompositum a ψ
  back : Nonempty (E →ₐ[AlgebraicNumbers3] F)
  point : ∀ z ev, IsScaledThetaEvaluation τ x z ev → RepresentsGenericPoint (u z) (((ev.comp j : F →ₐ[AlgebraicNumbers3] ℂ) : F →+* ℂ).comp ψ)

def GenericPointCorrespondence : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] (A : AbelianVariety2 K) (i : K →+* Ω),
  (∀ χ : A.functionField2 →+* Ω, χ.comp (algebraMap K _) = i → ∃! P : A.points2 i, RepresentsGenericPoint P χ) ∧
  (∀ (P : A.points2 i) χ, RepresentsGenericPoint P χ → χ.comp (algebraMap K _) = i ∧ ∀ χ', RepresentsGenericPoint P χ' → χ' = χ) ∧
  (∀ P : A.points2 i, (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ χ, RepresentsGenericPoint P χ) ∧
  ∀ (Ω' : Type) [Field Ω'] (l : Ω →+* Ω') (i' : K →+* Ω') (h : l.comp i = i'), Function.Injective (A.pointsMap2 l h) ∧
    ∀ (P : A.points2 i) χ, RepresentsGenericPoint P χ → RepresentsGenericPoint (A.pointsMap2 l h P) (l.comp χ)

def ExistsPeriodicGenericPoint : Prop := ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X]
  [T0Space X] [Nonempty X] (f : X → X), Continuous f → topologicalKrullDim X < ⊤ → (∀ x y, x ⤳ y → f x = f y → x = y) →
    ∃ (x : X) (m : ℕ), 0 < m ∧ f^[m] x = x ∧ ∀ y, y ⤳ x → y = x

def GenericFiberSpecialization : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety2 K) (𝒩 : ImportedSmoothModel A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (z : 𝒩.left), (𝒩.hom z).asIdeal = w.asIdeal →
  (∀ y, y ⤳ z → 𝒩.hom y = 𝒩.hom z → y = z) → ∃ O : Subalgebra (𝓞 K) A.functionField2, 𝒩.localSectionsAt z = O ∧
    IsSmoothPlace2 K O ∧ ∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1

def MultiplicationPeriodicPoints : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety2 K) (𝒩 : ImportedSmoothModel A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (n : ℕ), 0 < n → IsSemistable2 𝒩 → ∃ (z : 𝒩.left) (O : Subalgebra (𝓞 K) A.functionField2)
    (m : ℕ) (φ : A.functionField2 →ₐ[K] A.functionField2), 0 < m ∧ 𝒩.localSectionsAt z = O ∧ IsSmoothPlace2 K O ∧
      (∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1) ∧ IsMulEndomorphism A (n ^ m) φ ∧ ∀ x, φ x ∈ O ↔ x ∈ O

def ValuationFrameOfSmoothPlace : Prop := forallNumberFieldModels fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : FinitePlace5) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (v : Valuation F ℝ≥0), s.RationalPairAbove a w → IsSmoothFrameAbove w O T → IsFiniteTranscendenceBasis2 L T →
    (∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c) → (∀ x, x ∈ O ↔ v (ψ x) ≤ 1) → IsLocallyDiscreteExtension s v ∧ IsBoundedDifferentialFrame v (ψ ∘ T)

def ExistsPeriodicFrameValuation : Prop := forallNumberFieldModels fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : FinitePlace5) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (φ : K →ₐ[L] K), s.RationalPairAbove a w → IsSmoothFrameAbove w O T → IsFiniteTranscendenceBasis2 L T → (∀ x, φ x ∈ O ↔ x ∈ O) →
    ∃ (ν : F →ₐ[AlgebraicNumbers3] F) (v : Valuation F ℝ≥0) (j : ℕ), (∀ y, ν (ψ y) = ψ (φ y)) ∧ 0 < j ∧ segmentPoint v (ν ^ j) = v ∧
      IsLocallyDiscreteExtension s v ∧ IsBoundedDifferentialFrame v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def isConvexCombo : Prop := forGenericThetaPoints fun g M _ τ E _ _ x => ∀ (K : Type) [Field K] [NumberField K]
  (A : AbelianVariety2 K) (a : K →+* AlgebraicNumbers3) (m : ℕ) u, IsThetaUniformization A a τ m u → m ∣ M →
    ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicNumbers3 F) (ψ : A.functionField2 →+* F) (j : F →ₐ[AlgebraicNumbers3] E),
      ThetaUniformizationData (g := g) u τ x ψ j

def ThetaBlockDoubling : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), IsAlgebraicPeriod τ →
  IsAlgebraicPeriod (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ 0 0 τ))

def ExistsDoubledOptimalForm : Prop := forGenericThetaPoints fun g _ _ _ E _ _ _ => 0 < g → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra AlgebraicNumbers3 Φ)
  (i₁ i₂ : E →ₐ[AlgebraicNumbers3] Φ) (φ : Φ) (x : Fin (g + g) → Φ), isCompositumPair i₁ i₂ ∧ isOptimalTopForm φ x

def UniformizationGivesGroupLaw : Prop := forGenericThetaPoints fun g _ _ τ E _ _ x => ∀ (K F : Type) [Field K] [NumberField K] [Field F]
  [Algebra AlgebraicNumbers3 F] (A : AbelianVariety2 K) (a : K →+* AlgebraicNumbers3) u (ψ : A.functionField2 →+* F) (j : F →ₐ[AlgebraicNumbers3] E), 0 < g →
    ThetaUniformizationData (a := a) u τ x ψ j → HasGroupLawData A a ψ g

def GroupLawGivesPointBounds : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra AlgebraicNumbers3 F] (A : AbelianVariety2 K) (a : K →+* AlgebraicNumbers3)
  (ψ : A.functionField2 →+* F) (g : ℕ), IsScalarExtensionCompositum a ψ → HasGroupLawData A a ψ g → ∃ G : GenericPointGroup F, G.RespectsMultiplicationByNat A ψ

def BaseChangeCompatibility3 : Prop := forallGroupLevels fun F _ _ G _ g => ∀ (φ : F) (x : Fin g → F) (Φ : Type) [Field Φ] [Algebra AlgebraicNumbers3 Φ]
  (i₁ i₂ : F →ₐ[AlgebraicNumbers3] Φ) (φ' : Φ) (x' : Fin (g + g) → Φ), HasPositiveFiniteArchNorms φ x → isCompositumPair i₁ i₂ → isOptimalTopForm φ' x' →
    G.IsTranslationInvariantUpToSign φ x

def ForallRegularTopForms (P : ∀ (K : IntermediateField ℚ AlgebraicNumbers3) [NumberField K] (A : AbelianVariety2 K),
    ImportedTopFormModel K A.functionField2 A.dim → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ AlgebraicNumbers3) [NumberField K] (A : AbelianVariety2 K) m, m.Regular2 → P K A m

def TailControlledPoint : Prop := ForallRegularTopForms fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicNumbers3 F)
  (ψ : A.functionField2 →+* F) (G : GenericPointGroup F), IsScalarExtensionCompositum (algebraMap K AlgebraicNumbers3) ψ ∧
    isEverywhereRegular (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.IsTranslationInvariantUpToSign (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.RespectsMultiplicationByNat A ψ

def LocalFormNormBounds : Prop := ∀ (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] (s : FinitePlace5) (g : ℕ) (φ : F) (x : Fin g → F),
  (∀ v t, isFormNormAt s v (tripleForm AlgebraicNumbers3 φ x) t → RegularOn2 AlgebraicNumbers3 {y | v y ≤ 1} (tripleForm AlgebraicNumbers3 φ x) → t ≤ 1) ∧
  (isEverywhereRegular φ x → ∃ n : ℕ, 0 < n ∧ ∀ s' : FinitePlace5, s'.v n * localFormNorm s' φ x ≤ 1)

def IsIntegralTripleFormOn {K F : Type} [Field K] [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ} (a : K →+* AlgebraicNumbers3) (𝔞 : Set K) (φ : F)
    (x : Fin g → F) : Prop := ∀ c ∈ 𝔞, ∀ s : FinitePlace5, s.v (a c) * localFormNorm s φ x ≤ 1

def RegularFormAdmissibleBounds : Prop := ForallRegularTopForms fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicNumbers3 F)
  (ψ : A.functionField2 →+* F), IsScalarExtensionCompositum (algebraMap K AlgebraicNumbers3) ψ ∧ isEverywhereRegular (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ 𝒩 : ImportedSmoothModel A (𝓞 K), IsSemistable2 𝒩 ∨ IsProper 𝒩.hom → IsIntegralTripleFormOn (algebraMap K AlgebraicNumbers3)
      (𝒩.multiplierSet (m.formIn2 K A.functionField2)) (ψ m.coeff) fun j => ψ (m.coord j)

def RegularFormAtPlaces : Prop := forallNumberFieldModels fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : ImportedTopFormModel L K g),
  isEverywhereRegular (ψ m.coeff) (fun j => ψ (m.coord j)) → ∃ c ∈ smoothMultipliers2 L (𝓞 L) (m.formIn2 L K), c ≠ 0

def IdealNormBound : Prop := forallNumberFieldModels fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : ImportedTopFormModel L K g)
  (𝔞 : Submodule (𝓞 L) L) (H : ℝ), 𝔞 ≠ ⊥ → IsIntegralTripleFormOn a 𝔞 (ψ m.coeff) (fun j => ψ (m.coord j)) → formIdealHeightBound m H →
    DegreeBelow2 m (𝔞 : Set L) H

def FormIdealHeightFromDegree : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g)
  (𝔞 : Set L) (H : ℝ), formIdealNonzero m → (∃ c ∈ smoothMultipliers2 L (𝓞 L) (m.formIn2 L K), c ≠ 0) →
    smoothMultipliers2 L (𝓞 L) (m.formIn2 L K) ⊆ 𝔞 → DegreeBelow2 m 𝔞 H → formIdealHeightBound m H

end ArithmeticCore.AbelianHeights2.Semistable2
