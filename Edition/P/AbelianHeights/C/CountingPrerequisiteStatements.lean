/- Reading edition
States the many auxiliary propositions behind the counting argument. These cover valuation
extension, Gauss valuations, derivation extension, inertia decomposition, trace duals and
tangent bounds. A structure packages them and combines them into the final counting bound.
-/

module
public import P.AbelianHeights.P.ProjectiveDescentDataDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open Neron2 Dual Semistable2 NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

def CountableSubfieldGaloisProperty : Prop := ∀ B : Subfield ℂ, Countable B → (∀ j : B →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : B, σ y = j y) ∧
  ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → σ z = z) → z ∈ B

def ValuationExtendsToComplex : Prop := ∀ (E : Type) [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0),
  ∃ w : Valuation ℂ ℝ≥0, ∀ x, w (j x) = u x

def GaussValuationTheory : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (s : FinitePlace5) (J : Type) [Finite J], (∃ (w : _) (T : J → ℂ), IsGaussValuationAt2 s w T) ∧
  ∀ (w : _) (T : J → ℂ), IsGaussValuationAt2 s w T → AlgebraicIndependent AlgebraicNumbers3 T ∧ (∀ c, w (algebraMap AlgebraicNumbers3 ℂ c) = s.v c) ∧
    (∀ c, IsIntegral ℤ c → s.v c ≤ 1) ∧ ∀ y, IsAlgebraicOver T y → ∃ c, w y = s.v c

def DerivationExtension2 : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (J : Type) (t : J → ℂ),
  (∀ (B : IntermediateField AlgebraicNumbers3 ℂ) (c : J → ℂ), AlgebraicIndependent B t →
    ∃ D : Derivation AlgebraicNumbers3 ℂ ℂ, (∀ y ∈ B, D y = 0) ∧ ∀ j, D (t j) = c j) ∧ ∀ (D : Derivation AlgebraicNumbers3 ℂ ℂ) y,
  IsAlgebraicOver t y → ((∀ j, D (t j) = 0) → D y = 0) ∧
    ∀ B : IntermediateField AlgebraicNumbers3 ℂ, (∀ j, t j ∈ B ∧ D (t j) ∈ B) → y ∈ B → D y ∈ B

def ExchangeData : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (I J : Type) [Fintype I] [Fintype J] (u : I → ℂ) (t : J → ℂ)
  (B : IntermediateField AlgebraicNumbers3 ℂ), AlgebraicIndependent AlgebraicNumbers3 (Sum.elim u t) →
  ((∀ y ∈ B, IsAlgebraicOver u y) → ∀ (J' : Type) (x : J' → ℂ), AlgebraicIndependent AlgebraicNumbers3 x →
    (∀ j, IsAlgebraicOver t (x j)) → AlgebraicIndependent B x) ∧
  ((∀ z : Option I → B, ¬AlgebraicIndependent AlgebraicNumbers3 z) → (∀ i, IsAlgebraic (adjoin B (Set.range t)) (u i)) →
    AlgebraicIndependent B t)

def HasHenselWitness {N : Type} [Field N] (w : Valuation N ℝ≥0) (E : Subfield N) (y : N) : Prop := (∃ c ∈ E, w y = w c) ∧
  (w y ≤ 1 → ∃ q : N[X], (∀ i, q.coeff i ∈ E ∧ w (q.coeff i) ≤ 1) ∧ w (q.eval y) < 1 ∧ w (q.derivative.eval y) = 1)

def ForallGaloisExtensions (P : ∀ (E N : Type) [Field E] [Field N] [Algebra E N], Valuation N ℝ≥0 → N → Prop) : Prop :=
  ∀ (E N : Type) [Field E] [Field N] [Algebra E N] [FiniteDimensional E N] [IsGalois E N] w y, P E N w y

def InvariantApproximation : Prop := ForallGaloisExtensions fun E N _ _ _ w y => (∀ τ : N ≃ₐ[E] N, (∀ z, w (τ z) = w z) → τ y = y) →
  ∀ ε > 0, ∃ c, w (y - algebraMap E N c) < ε

def InertiaFixedResidue : Prop := ForallGaloisExtensions fun E N _ _ _ w y =>
  (∀ τ : N ≃ₐ[E] N, (∀ z, w z ≤ 1 → w (τ z - z) < 1) → τ y = y) → HasHenselWitness w (algebraMap E N).fieldRange y

def InertiaDecomposition : Prop := ∀ (w : Valuation ℂ ℝ≥0) (E : Subfield ℂ) (Y : Finset ℂ), Countable E →
  (∀ y ∈ Y, IsAlgebraic E y) → ∃ (N M : Subfield ℂ) (I : Subgroup (ℂ ≃+* ℂ)), E ≤ N ∧ (∀ y ∈ Y, y ∈ N) ∧
    (∀ τ ∈ I, ∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) ∧ E ≤ M ∧ (∀ y, y ∈ M ↔ ∀ τ ∈ I, τ y = y) ∧
    ∀ y ∈ M, IsAlgebraic E y ∧ HasHenselWitness w E y

def ForallGaussSettings (P : ∀ [Algebra AlgebraicNumbers3 ℂ] (K : Ground2) [NumberField K] (J : Type), Valuation ℂ ℝ≥0 → (J → ℂ) →
    Subfield ℂ → Prop) : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (K : Ground2) [NumberField K] (J : Type) [Finite J] s w (T : J → ℂ)
  (E M : Subfield ℂ), IsGaussValuationAt2 s w T → E = Subfield.closure (Set.range (base_proof K) ∪ Set.range T) → E ≤ M →
    (∀ y ∈ M, IsAlgebraic E y ∧ HasHenselWitness w E y) → P K J w T M

def DerivationBoundOnAlgebraic : Prop := ForallGaussSettings fun _ _ _ w T M => ∀ (D : Derivation AlgebraicNumbers3 ℂ ℂ) (β : ℝ≥0),
  (∀ j, w (D (T j)) ≤ β) → ∀ y ∈ M, w y ≤ 1 → w (D y) ≤ β

def ForallFieldEmbeddings (P : ∀ (K : Ground2) [NumberField K] (F : Type) [Field F] [Algebra K F], ℕ → Valuation F ℝ≥0 → Prop) :
    Prop := ForallGaussSettings fun K _ _ w _ M => ∀ (F : Type) [Field F] [Algebra K F] (g : ℕ) (x : Fin g → F)
  (ζ : F →+* ℂ), IsFiniteTranscendenceBasis2 K x → ζ.comp (algebraMap K F) = base_proof K → (∀ y, ζ y ∈ M) → P K F g (w.comap ζ)

def GaussFrameExists : Prop := ForallFieldEmbeddings fun K _ F _ _ g v => (∀ y, ∃ c, v y = v (algebraMap K F c)) ∧
  ∃ T : Fin g → F, IsFiniteTranscendenceBasis2 K T ∧ IsGaussValuation (v.comap (algebraMap K F)) v T

def ResidualFrameExists : Prop := ForallFieldEmbeddings fun K _ F _ _ g v => ∃ T : Fin g → F, IsFiniteTranscendenceBasis2 K T ∧
  IsGaussValuation (v.comap (algebraMap K F)) v T ∧ ∀ y, HasHenselWitness v (adjoin K (Set.range T)).toSubfield y

def IntegralSmoothModelExists : Prop := ForallFieldEmbeddings fun K _ F _ _ _ v => ∃ O : Subalgebra (𝓞 K) F, IsSmoothPlace2 K O ∧
  ∀ y ∈ O, v y ≤ 1

def PlaceResidueProperties : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ) (φ : F) (x : Fin g → F)
  (χ : F →+* ℂ) (D : Fin g → Derivation AlgebraicNumbers3 ℂ ℂ) (w : Valuation ℂ ℝ≥0) (β : ℝ≥0),
  ((∀ k c, D k (χ (algebraMap L F c)) = 0) → (∀ φ' x', tripleForm L φ x = tripleForm L φ' x' → value2 φ x χ D = value2 φ' x' χ D) ∧
    ∀ O : Set F, (∀ y ∈ O, w (χ y) ≤ 1 ∧ ∀ k, w (D k (χ y)) ≤ β) → RegularOn2 L O (tripleForm L φ x) →
      w (value2 φ x χ D) ≤ β ^ g) ∧
  ∀ (G : ℕ) (E : Fin G → Derivation AlgebraicNumbers3 ℂ ℂ) (c : Fin g → Fin G → ℂ), (∀ k i, w (c k i) ≤ β) →
    (∀ k j, D k (χ (x j)) = ∑ i, c k i * E i (χ (x j))) →
      w (value2 φ x χ D) ≤ β ^ g * Finset.univ.sup fun I : Fin g → Fin G => w (value2 φ x χ (E ∘ I))

def EmbeddingExtension : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ], forallNumberFieldModels fun K E F _ _ _ _ _ _ a ψ => ∀ χ : E →+* ℂ,
  χ.comp (algebraMap K E) = (algebraMap AlgebraicNumbers3 ℂ).comp a → ∃ b : F →ₐ[AlgebraicNumbers3] ℂ, (b : F →+* ℂ).comp ψ = χ ∧
    ∀ y, b y ∈ adjoin AlgebraicNumbers3 (Set.range χ)

def ExistsRegularSpecialization : Prop := ForallRegularTopForms fun K _ A m => A.dim ≠ 0 → ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicNumbers3 F)
  (ψ : A.functionField2 →+* F), IsScalarExtensionCompositum (algebraMap K AlgebraicNumbers3) ψ ∧ isEverywhereRegular (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ [Algebra AlgebraicNumbers3 ℂ], IsAdditiveTheta A m.coeff fun j => m.coord j

def SumPointCompatibility : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (g : ℕ) φ
  (x : Fin g → A.functionField2) (R I : Type) [Fintype R] [Fintype I] (t : Option R → I → ℂ)
  (P : Option R → A.points2 (base_proof K)) (χ : Option R → A.functionField2 →+* ℂ), IsFiniteTranscendenceBasis2 K x → IsAdditiveTheta A φ x →
  AlgebraicIndependent AlgebraicNumbers3 (Function.uncurry t) → (∀ r, RepresentsGenericPoint (P r) (χ r) ∧ ∀ y, IsAlgebraicOver (t r) (χ r y)) →
    ∃ ζ, RepresentsGenericPoint (∑ r, P r) ζ ∧ ∀ D : Fin g → Derivation AlgebraicNumbers3 ℂ ℂ, (∀ k r i, D k (t (some r) i) = 0) →
      value2 φ x ζ D = value2 φ x (χ none) D ∨ value2 φ x ζ D = -value2 φ x (χ none) D

def TraceDualExists : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (L : Ground2) [NumberField L],
  ∃ (J : Type) (_ : Fintype J) (θ θ' : J → AlgebraicNumbers3), TraceDualPair L (discr L).natAbs θ θ'

def SplittingDualExists : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (L : Ground2) [NumberField L] (ι : Type) [Fintype ι] (G δ n : ℕ) u₀
  (l : ι → MvPolynomial (Fin G) AlgebraicNumbers3) (Φ : ι → _), n ≠ 0 → (∀ i, IsGoodEliminationPolynomial L δ n u₀ (l i) (Φ i)) →
    ∃ (L' : Ground2) (_ : NumberField L') (J : Type) (_ : Fintype J) (θ θ' : J → AlgebraicNumbers3), L ≤ L' ∧
      (∀ i α, ((Φ i).map (specializeAt u₀)).IsRoot α → α ∈ L') ∧
      TraceDualPair L' ((discr L).natAbs * n ^ (Fintype.card ι * δ)) θ θ'

def ThetaFormData : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (L : Ground2) (m : ℕ) (J I R : Type) [Fintype J] [Fintype I] [Fintype R]
  (θ θ' : J → AlgebraicNumbers3) (T : I × J → ℂ) (τ : R → ℂ ≃+* ℂ), TraceDualPair L m θ θ' → AlgebraicIndependent AlgebraicNumbers3 T →
  (∀ r r', IsGaloisFixed ((τ r')⁻¹ * τ r) L → r = r') →
    AlgebraicIndependent AlgebraicNumbers3 fun a : R × I => ∑ j, τ a.1 (algebraMap AlgebraicNumbers3 ℂ (θ j)) * T (a.2, j)

def RootReductionProperties : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (L L' : Ground2) (G δ n : ℕ) u₀ l Φ (J : Type) [Fintype J] (θ : J → AlgebraicNumbers3) s w
  (T : Fin G × J → ℂ) (u : Fin G → ℂ) (y : ℂ), IsGoodEliminationPolynomial L δ n u₀ l Φ → n ≠ 0 → L ≤ L' →
  (∀ α, (Φ.map (specializeAt u₀)).IsRoot α → α ∈ L') → (∀ j, IsIntegral ℤ (θ j)) → IsGaussValuationAt2 s w T →
  (∀ i, u i = u₀ i + n ^ 2 * ∑ j, θ j • T (i, j)) → Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0 →
    s.v n ≤ w (MvPolynomial.aeval u l) ∧ w y ≤ 1 ∧ ∀ (N : Subfield ℂ) (τ : ℂ ≃+* ℂ), y ∈ N → (∀ c, base_proof L' c ∈ N) →
      IsGaloisFixed τ L' → (∀ i, τ (u i) = u i) → (∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) → τ y = y

def ForallDescentData (P : ∀ [Algebra AlgebraicNumbers3 ℂ] (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (L : Ground2) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ), ThetaCoverData A L W ι G δ n → Prop) : Prop :=
  ∀ [Algebra AlgebraicNumbers3 ℂ] (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (L : Ground2) [NumberField L] (W ι : Type)
    [AddCommGroup W] [Fintype ι] (G δ n : ℕ) (𝒞 : ThetaCoverData A L W ι G δ n), P K A L W ι G δ n 𝒞

def DescentDataProperties : Prop := ForallDescentData fun _ _ _ L _ _ _ _ _ G _ _ 𝒞 => (∀ B : Subfield ℂ, Countable B →
  (∀ c, base_proof L c ∈ B) → (∀ b χ, RepresentsGenericPoint (𝒞.down b) χ → QuotientClosure 𝒞.p B b → ∀ y, χ y ∈ B) ∧
    (∀ a χ, RepresentsGenericPoint a χ → (∀ y, χ y ∈ B) → QuotientClosure 𝒞.p B (𝒞.up a)) ∧
    ∀ b c, QuotientClosure 𝒞.p B b → QuotientClosure 𝒞.p B c → QuotientClosure 𝒞.p B (b - c)) ∧
  ∀ u : Fin G → ℂ, AlgebraicIndependent AlgebraicNumbers3 u →
    ∃ b χ, 𝒞.p b (𝒞.f none) ≠ 0 ∧ coordinateRatio5 𝒞.p 𝒞.f b = u ∧ RepresentsGenericPoint (𝒞.down b) χ

def CoordinatesAlgebraicallyDependent : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (W ι : Type) (p : W → ι → ℂ) (G : ℕ) (b : W), HasTranscendenceBound p G →
  ∀ z : Option (Fin G) → adjoin AlgebraicNumbers3 (Set.range fun a : ι × ι => p b a.1 / p b a.2), ¬AlgebraicIndependent AlgebraicNumbers3 z

def FrameEmbeddingExists : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ], forallFieldPlaces fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (B : IntermediateField AlgebraicNumbers3 ℂ) (w : Valuation ℂ ℝ≥0), IsSharpFrame s v T → Countable B →
  (∀ c, w (algebraMap AlgebraicNumbers3 ℂ c) = s.v c) → (∀ y ∈ B, ∃ c, w y = s.v c) → ∃ (a : F →ₐ[AlgebraicNumbers3] ℂ) (w' : Valuation ℂ ℝ≥0),
    AlgebraicIndependent B (a ∘ T) ∧ (∀ y, w' (a y) = v y) ∧ ∀ y ∈ B, w' y = w y

def TangentDerivativeBound : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (W ι : Type) [Add W] [Fintype ι] (p : W → ι → ℂ) (n : ℕ) (b c : W) (i₀ : ι)
  (w : Valuation ℂ ℝ≥0) (D : Derivation AlgebraicNumbers3 ℂ ℂ), HasIntegralAdditionLaw p n → n ≠ 0 → p b ≠ 0 → p c ≠ 0 →
  (∀ i j, w (p b i / p b j) ≤ 1 → w (D (p b i / p b j)) ≤ 1) → (∀ i j, D (p c i / p c j) = 0) →
  (∀ i, w n * w (p (b + c) i) ≤ w (p (b + c) i₀)) → ∀ i, w n ^ 4 * w (D (p (b + c) i / p (b + c) i₀)) ≤ 1

def ForallDescentForms (P : ∀ [Algebra AlgebraicNumbers3 ℂ] (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (L : Ground2) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n g : ℕ), ThetaCoverData A L W ι G δ n → A.functionField2 →
      (Fin g → A.functionField2) → FinitePlace5 → ℝ≥0∞ → Prop) : Prop := ForallDescentData fun K _ A L _ W ι _ _ G δ n 𝒞 =>
  ∀ (g : ℕ) φ (x : Fin g → A.functionField2) (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] (ψ : A.functionField2 →+* F) s,
    IsScalarExtensionCompositum (algebraMap K AlgebraicNumbers3) ψ → IsFiniteTranscendenceBasis2 K x → IsAdditiveTheta A φ x →
      P K A L W ι G δ n g 𝒞 φ x s (localFormNorm s (ψ φ) (ψ ∘ x))

def DerivativeValueLowerBound : Prop := ForallDescentForms fun _ _ _ _ _ _ _ _ _ G _ n g 𝒞 φ x s t => ∀ (w : Valuation ℂ ℝ≥0) b χ
  (E : Fin G → Derivation AlgebraicNumbers3 ℂ ℂ), 𝒞.p b (𝒞.f none) ≠ 0 → AlgebraicIndependent AlgebraicNumbers3 (coordinateRatio5 𝒞.p 𝒞.f b) →
  RepresentsGenericPoint (𝒞.down b) χ → (∀ c, w (algebraMap AlgebraicNumbers3 ℂ c) = s.v c) →
  (∀ y, IsAlgebraicOver (coordinateRatio5 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c) → (∀ i, s.v n * w (ratio_const_of_sq_eq 𝒞.p 𝒞.f b i) ≤ 1) →
  (∀ i j, E i (coordinateRatio5 𝒞.p 𝒞.f b j) = if i = j then 1 else 0) →
    s.v n ^ (4 * g) * t ≤ (Finset.univ.sup fun I : Fin g → Fin G => w (value2 φ x χ (E ∘ I)) : ℝ≥0)

def SmoothMultiplierBound : Prop := ForallDescentForms fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t =>
  ∀ c ∈ smoothMultipliers2 K (𝓞 K) (tripleForm K φ x),
    s.v (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

def DimensionZeroModel : Prop := ForallRegularTopForms fun K _ A m => A.dim = 0 → ∃ ψ : A.functionField2 →+* AlgebraicNumbers3,
  IsScalarExtensionCompositum (algebraMap K AlgebraicNumbers3) ψ ∧ isEverywhereRegular (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ IsIntegralTripleFormOn (algebraMap K AlgebraicNumbers3)
    (smoothMultipliers2 K (𝓞 K) (m.formIn2 K A.functionField2)) (ψ m.coeff) fun j => ψ (m.coord j)

def HeightBoundTransfer2 : Prop := forallNumberFieldModels fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : ImportedTopFormModel L K g) (n : ℕ) (H H' : ℝ),
  n ≠ 0 → isEverywhereRegular (ψ m.coeff) (fun j => ψ (m.coord j)) → (∀ c ∈ smoothMultipliers2 L (𝓞 L) (m.formIn2 L K),
    ∀ s : FinitePlace5, s.v (n * a c) * localFormNorm s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1) → formIdealHeightBound m H →
      H + Real.log n ≤ H' → DegreeBelow2 m (smoothMultipliers2 L (𝓞 L) (m.formIn2 L K)) H'

def CountingFromDescent : Prop := ∀ c, DiscriminantBound2 c → descentFromEventualBound fun g d => g * ((c g d + 7) * c g d)

structure CountingPrerequisites : Prop extends DistanceBounds where
  linear_independent_of_base_change : CompositumFractionSpec
  exists_universal_field_compositum : PiMeasureBox
  exists_independent_valuation_extension : valuationExtensionStatement
  model_metric_properties : GenericPointCorrespondence
  between : isConvexCombo
  model_property_of_period_coordinates : UniformizationGivesGroupLaw
  translation_invariance : BaseChangeCompatibility3
  model_comparison_consequence : RegularFormAtPlaces
  normalized_model_counting_input : IdealNormBound
  chart_of_gauss_valuation : chartOfGaussValuation
  equivariant_lift_exists : MultipliersEqSmoothOfNeronOrProper
  projective_level_ack_bound : ∃ R C, ThetaHeightBoundForAbelian R C

structure AllPrerequisites : Prop where
  automorphismBase : CountableSubfieldGaloisProperty
  countingBase : CountingPrerequisites → ValuationExtendsToComplex
  countingSetup : CountingPrerequisites → ValuationExtendsToComplex → GaussValuationTheory
  derivationExtension2 : DerivationExtension2
  exchange : ExchangeData
  decomposition : InvariantApproximation
  inertia : InvariantApproximation → InertiaFixedResidue
  automorphismCount : CountableSubfieldGaloisProperty → InertiaFixedResidue → InertiaDecomposition
  countingConsequence : CountingPrerequisites → GaussValuationTheory → DerivationBoundOnAlgebraic
  countingAux : CountingPrerequisites → GaussValuationTheory → GaussFrameExists
  countingReduction2 : CountingPrerequisites → GaussValuationTheory → GaussFrameExists → ResidualFrameExists
  countingEstimate : CountingPrerequisites → GaussValuationTheory → GaussFrameExists → ResidualFrameExists → IntegralSmoothModelExists
  dual_joint_package : PlaceResidueProperties
  fiberData4 : CountingPrerequisites → EmbeddingExtension
  invariant : CountingPrerequisites → DerivationExtension2 → PlaceResidueProperties → EmbeddingExtension → ExistsRegularSpecialization
  jointCountingStep : CountingPrerequisites → DerivationExtension2 → ExchangeData → SumPointCompatibility
  comparisonInput3 : TraceDualExists
  comparisonStep2 : TraceDualExists → SplittingDualExists
  independentInput3 : ThetaFormData
  setupConsequence : GaussValuationTheory → RootReductionProperties
  automorphismEstimate : CountingPrerequisites → CountableSubfieldGaloisProperty → DescentDataProperties
  tangentInput2 : CoordinatesAlgebraicallyDependent
  tangentSpace2 : CountingPrerequisites → ValuationExtendsToComplex → FrameEmbeddingExists
  tangentAux : TangentDerivativeBound
  tangent : CountingPrerequisites → DerivationExtension2 → ExchangeData → PlaceResidueProperties → DescentDataProperties → CoordinatesAlgebraicallyDependent → FrameEmbeddingExists → TangentDerivativeBound →
    DerivativeValueLowerBound
  mainStep4 : CountingPrerequisites → GaussValuationTheory → DerivationExtension2 → InertiaDecomposition → DerivationBoundOnAlgebraic → IntegralSmoothModelExists → PlaceResidueProperties → SumPointCompatibility →
    SplittingDualExists → ThetaFormData → RootReductionProperties → DescentDataProperties → DerivativeValueLowerBound → SmoothMultiplierBound
  regularForms : CountingPrerequisites → GaussValuationTheory → IntegralSmoothModelExists → DimensionZeroModel
  regularBound : CountingPrerequisites → HeightBoundTransfer2
  finalCountingStep : CountingPrerequisites → ExistsRegularSpecialization → SmoothMultiplierBound → DimensionZeroModel → HeightBoundTransfer2 → CountingFromDescent

theorem AllPrerequisites.controlled_approx_of_same_point (S : AllPrerequisites) (k : CountingPrerequisites) : CountingFromDescent :=
  have extend : ValuationExtendsToComplex := S.countingBase k
  have chartData : GaussValuationTheory := S.countingSetup k extend
  have basis : GaussFrameExists := S.countingAux k chartData
  have smooth : IntegralSmoothModelExists := S.countingEstimate k chartData basis (S.countingReduction2 k chartData basis)
  have fields : DescentDataProperties := S.automorphismEstimate k S.automorphismBase
  S.finalCountingStep k (S.invariant k S.derivationExtension2 S.dual_joint_package (S.fiberData4 k))
    (S.mainStep4 k chartData S.derivationExtension2 (S.automorphismCount S.automorphismBase (S.inertia S.decomposition))
      (S.countingConsequence k chartData) smooth S.dual_joint_package (S.jointCountingStep k S.derivationExtension2 S.exchange)
      (S.comparisonStep2 S.comparisonInput3) S.independentInput3 (S.setupConsequence chartData) fields
      (S.tangent k S.derivationExtension2 S.exchange S.dual_joint_package fields S.tangentInput2 (S.tangentSpace2 k extend) S.tangentAux))
    (S.regularForms k chartData smooth) (S.regularBound k)

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
