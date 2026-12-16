/- Reading edition
Defines derivation-equipped curve systems, size and height comparison predicates,
ultraproduct transfer statements, and a cumulative chain of hypothesis structures
assembling the ingredients for a height inequality.
-/

import P.Arithmetic.H.HypothesisBundleChainSecondHalf

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter Height KaehlerDifferential
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

theorem copy_family_assembly : CopyFamilyHypotheses := MainAssembly.copy_family_assembly WeightedCopyFamily.weighted_copy_steps SmoothCurveData.weighted_copy_family_properties

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n₁ n₂ n₃ n₄ : ℕ}

abbrev ContainsRationals (U : ValuationSubring L) : Prop := ∀ q : ℚ, (q : L) ∈ U

def Le (b : Set L) (k k' : ℕ) (l : L) (A : Fin n₁ → L) (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) : Prop :=
  ∃ j i', ∀ i j', ∃ G ∈ b, l * (A i ^ k' * B' j' ^ k) = G * (B j ^ k' * A' i' ^ k)

def IsMaxValuationRatio (U : ValuationSubring L) (k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) (γ : L) : Prop := γ ≠ 0 ∧ ∃ i j,
  (∀ i', U.valuation (A i') ≤ U.valuation (A i)) ∧ (∀ j', U.valuation (B j') ≤ U.valuation (B j)) ∧
    U.valuation (A i) = U.valuation γ ^ k * U.valuation (B j)

def GoodReductionCriterion2 (O : ValuationSubring L) (A : Fin n₁ → L) (a : Fin n₁ → K) : Prop :=
  a ≠ 0 ∧ ∃ μ, ∀ i, O.valuation (μ * A i - algebraMap K L (a i)) < 1

def ValuationCenteredAt {X : Scheme.{0}} [IsIntegral X] (q : Spec (.of L) ⟶ X) (U : ValuationSubring L) (y : X) : Prop :=
  pointImage q ⤳ y ∧ ∀ f ∈ localRing2 y, ∃ z ∈ U, HasValueAt q f z

structure DifferentialWeilData (Φ : WeilFamily2) (d : Derivation K L L) : Type where
  q : Spec (.of L) ⟶ Φ.X
  p : Spec (.of K) ⟶ Φ.X
  A : Fin Φ.ν → L
  B : Fin Φ.ν' → L
  base : q ≫ Φ.π = spec (algebraMap K L) ≫ p ≫ Φ.π
  smooth : Φ.IsSmoothAt2 (pointImage q)
  off : pointImage q ∉ Set.range Φ.z
  hANe3 : A ≠ 0
  hBNeZero4 : B ≠ 0
  cross : ∀ (u f g : Φ.K) f' a b i j, D (Base Φ.π) Φ.K f = g • Φ.θ → HasValueAt q f f' → HasValueAt q (u * Φ.s i) a →
    HasValueAt q (u * g ^ Φ.k * Φ.r j) b → A i * b = d f' ^ Φ.k * a * B j

variable {Φ Φ' : WeilFamily2} {d : Derivation K L L} (S : DifferentialWeilData Φ d)

abbrev DifferentialWeilData.IsAdmissibleLogWidth (U : ValuationSubring L) (γ : L) : Prop := IsMaxValuationRatio U Φ.k S.A S.B γ

abbrev DifferentialWeilData.Le (S' : DifferentialWeilData Φ' d) (b : Set L) : Prop := Localization5.Le b Φ.k Φ'.k 1 S.A S.B S'.A S'.B

def DifferentialWeilData.HasCompatibleLogValues (γ : Φ.X → L) : Prop := ∀ y, pointImage S.q ⤳ y → γ y ≠ 0 ∧
  (∀ z, pointImage S.q ⤳ z → HasValueAt S.q (Φ.chartRatio y / Φ.chartRatio z) (γ y / γ z)) ∧ (∀ f e f' e', Φ.HasDifferentialCoefficient (Φ.chartRatio y) f e →
    HasValueAt S.q f f' → HasValueAt S.q e e' → d f' ^ Φ.k = (e' * γ y) ^ Φ.k) ∧ ∃ T : Finset Φ.K, (∀ f ∈ T, f ∈ localRing2 y) ∧
      ∀ U, (∀ f ∈ T, ∃ z ∈ U, HasValueAt S.q f z) → S.IsAdmissibleLogWidth U (γ y)

def HasHeightRatio (Φ : WeilFamily2) (p : Spec (.of K) ⟶ Φ.X) (w : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (σ : E →+* K) (a : Fin Φ.ν → E) (b : Fin Φ.ν' → E), IsImage2 p Φ.s (σ ∘ a) ∧ IsImage2 p Φ.r (σ ∘ b) ∧
    w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

end

def ForallDerivationSystems (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : WeilFamily2} {d : Derivation K L L},
    DifferentialWeilData Φ d → Prop) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (Φ : WeilFamily2)
  (d : Derivation K L L) (S : DifferentialWeilData Φ d), P S

def ForallUltraproductFields (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → Prop) : Prop :=
  ∀ (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type) [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K Ω : Type)
    [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω), IsUltraproductMap 𝒰 e →
    IsUltraproductMap 𝒰 ℓ → (∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k)) → P 𝒰 e ℓ

def MaxRatioValuationCharacterization : Prop := ∀ (L : Type) [Field L] (U : ValuationSubring L) (n₁ n₂ k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) γ,
  0 < k → B ≠ 0 → IsMaxValuationRatio U k A B γ → (∀ γ', IsMaxValuationRatio U k A B γ' → U.valuation γ = U.valuation γ') ∧
    ∀ (n₃ n₄ k' : ℕ) (A' : Fin n₃ → L) (B' : Fin n₄ → L) γ', 0 < k' → B' ≠ 0 → IsMaxValuationRatio U k' A' B' γ' →
      (Le U k k' 1 A B A' B' ↔ U.valuation γ ≤ U.valuation γ')

def EffectiveMixedShimuraModelForm : Prop := ∀ (k k' : ℕ) (N : ℕ+), 0 < k → 0 < k' → ∃ c : ℝ, ∀ (K E E' : Type) [Field K] [CharZero K]
  [Algebra.IsAlgebraic ℚ K] [Field E] [NumberField E] [Field E'] [NumberField E'] (σ : E →+* K) (σ' : E' →+* K)
  (n₁ n₂ n₃ n₄ : ℕ) (a : Fin n₁ → E) (b : Fin n₂ → E) (a' : Fin n₃ → E') (b' : Fin n₄ → E') (l : K), a ≠ 0 → b ≠ 0 →
  a' ≠ 0 → b' ≠ 0 → l ≠ 0 → (∀ β, IsHomogeneousGauge β → Le (β N) k k' l (σ ∘ a) (σ ∘ b) (σ' ∘ a') (σ' ∘ b')) →
    (logHeight a - logHeight b) / (k * finrank ℚ E) ≤ (logHeight a' - logHeight b') / (k' * finrank ℚ E') + c

def LeDescendsToResidues : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n₁ n₂ n₃ n₄ k k' : ℕ) (N : ℕ+) (A : Fin n₁ → L)
  (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) (a b a' b' : _ → K), ∀ O ∈ rationalValuationRings K L, GoodReductionCriterion2 O A a →
  GoodReductionCriterion2 O B b → GoodReductionCriterion2 O A' a' → GoodReductionCriterion2 O B' b' → Le O k k' 1 A B A' B' → Le O k' k 1 A' B' A B →
  (∀ β, IsHomogeneousGauge β → Le (β N) k k' 1 A B A' B') → ∃ l ≠ 0, ∀ β, IsHomogeneousGauge β → Le (β N) k k' l a b a' b'

def ValuationMembershipCriterion : Prop := ForallRationalValuation fun {K} L _ _ _ W => ∀ (U : ValuationSubring L) (s : Finset L) (F : L), LiesOver3 W U →
  (∀ x ∈ s, x ∈ U) → (∃ x ∈ s, Transcendental K x) → (∀ O, Over K O → (∀ x ∈ s, x ∈ O) → F ∈ O) →
  (∀ V : ResidualTranscendentalValuation L W, (∀ x ∈ s, x ∈ V.V) → ∀ x ∈ s, HasTranscendentalResidue K V.V x → F ∈ V.V) → F ∈ U

def orthogonalCore : Prop := ForallDerivationSystems fun {K L} _ _ _ {Φ _} S => ∀ W : ValuationSubring K, ContainsRationals W → ∃ τ : Φ.T,
  ∀ U : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ U) → ∃ y, ValuationCenteredAt S.q U y ∧ Φ.π y ⤳ τ ∧ (LiesOver3 W U → Φ.π y = τ)

def ExistenceOfCompatibleLogValues : Prop := ForallDerivationSystems fun S => ∃ γ, S.HasCompatibleLogValues γ

def UniformSizePowerBound : Prop := ForallDerivationSystems fun {K L} _ _ _ {_ _} S => ∀ (W : ValuationSubring K) (U : ValuationSubring L), ContainsRationals W →
  LiesOver3 W U → ∃ j > 0, ∃ η γ, S.IsAdmissibleLogWidth U γ ∧ U.valuation η = U.valuation γ ^ j ∧ ∀ U' : ValuationSubring L,
    (∀ a ∈ W, algebraMap K L a ∈ U') → ∃ γ', S.IsAdmissibleLogWidth U' γ' ∧ U'.valuation η ≤ U'.valuation γ' ^ j

def AdmissibleLogWidthValuationBound : Prop := ForallDerivationSystems fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, ContainsRationals U →
  ∃ γ v, S.IsAdmissibleLogWidth U γ ∧ U.valuation γ ≤ U.valuation (d v / v)

def LocallyBoundedDerivativeSize : Prop := ForallDerivationSystems fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, ContainsRationals U → ∃ (s : Finset L) (γ : L),
  (∀ x ∈ s, x ∈ U) ∧ (∃ x ∈ s, d x ≠ 0) ∧ ∀ U' : ValuationSubring L, ContainsRationals U' → (∀ x ∈ s, x ∈ U') →
    S.IsAdmissibleLogWidth U' γ ∧ ∀ x ∈ s, U'.valuation (d x) ≤ U'.valuation γ

def ExistsGrowthSystem : Prop := ForallCurveFields fun K L _ _ _ => ∀ (Φ Φ' : WeilFamily2) (d : Derivation K L L) (S : DifferentialWeilData Φ d) (S' : DifferentialWeilData Φ' d),
  (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ U : ValuationSubring L, ContainsRationals U → S.Le S' U

def UltraproductAlgClosed : Prop := ∀ (𝒰 : Ultrafilter ℕ) (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K), IsUltraproductMap 𝒰 e → (∀ k, IsAlgClosed (E k)) → IsAlgClosed K

def DerivationUltralimitExists : Prop := ForallUltraproductFields fun _ {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ d : ∀ k, Derivation (E k) (L k) (L k),
  ∃ δ : Derivation K Ω Ω, ∀ w, δ (ℓ w) = ℓ fun k => d k (w k)

def SystemUltralimitExists : Prop := ForallUltraproductFields fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ (Φ : WeilFamily2)
  (d : ∀ k, Derivation (E k) (L k) (L k)) (δ : Derivation K Ω Ω) (S : ∀ k, DifferentialWeilData Φ (d k)),
  (∀ w, δ (ℓ w) = ℓ fun k => d k (w k)) → ∃ S' : DifferentialWeilData Φ δ, IsUltraproductPoint 𝒰 ℓ (fun k => (S k).q) S'.q ∧
    (∀ i, S'.A i = ℓ fun k => (S k).A i) ∧ ∀ j, S'.B j = ℓ fun k => (S k).B j

def LocalFinrankBound : Prop := ∀ (Φ : WeilFamily2) (y : Φ.X), Φ.IsSmoothAt2 y → ∃ (O : Φ.X.Opens) (u : Φ.K) (N : ℕ), y ∈ O ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (d : Derivation K L L) (S : DifferentialWeilData Φ d), pointImage S.q ∈ O →
    ∃ x, HasValueAt S.q u x ∧ d x ≠ 0 ∧ (adjoin K (values6 S.q) = ⊤ → FiniteDimensional K⟮x⟯ L ∧ finrank K⟮x⟯ L ≤ N) ∧
      ∃ s : Finset L, values6 S.q ⊆ adjoin K (s : Set L) ∧ ∀ z ∈ s, IsAlgebraic K⟮x⟯ z

def TranscendentalDerivationDescent : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (δ : Derivation K Ω Ω) (x : Ω),
  δ x ≠ 0 → Transcendental K x ∧ ∀ s : Finset Ω, (∀ z ∈ s, IsAlgebraic K⟮x⟯ z) → ∃ (L : IntermediateField K Ω)
    (d : Derivation K L L), coordinateData.V.hasGraphSizeBound K L ∧ (s : Set Ω) ⊆ L ∧ ∀ z : L, δ z = δ x * d z

def WeilDataDescentUpToScaling : Prop := ForallDerivationSystems fun {K Ω} _ _ _ {Φ δ} S => ∀ (L : IntermediateField K Ω) (d : Derivation K L L) (μ : Ω),
  values6 S.q ⊆ L → (∀ z : L, δ z = μ * d z) → ∃ (S' : DifferentialWeilData Φ d) (ν : Ω), ν ≠ 0 ∧
    (∀ i, S.A i = μ ^ Φ.k * ν * S'.A i) ∧ ∀ j, S.B j = ν * S'.B j

def ValuationLiftsFromFactors : Prop := ForallUltraproductFields fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => (∀ k, IsAlgClosed (E k)) → IsAlgClosed K →
  ∀ M : IntermediateField K Ω, coordinateData.V.hasGraphSizeBound K M → ∀ O : ValuationSubring M, Over K O → ∃ P : ∀ k, ValuationSubring (L k),
    (∀ k, Over (E k) (P k)) ∧ ∀ (z : M) w, z = ℓ w → (∀ᶠ k in 𝒰, w k ∈ P k) → z ∈ O

def Bounded2 : Prop := ∀ Φ Φ' : WeilFamily2, ∃ N : ℕ+, ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L]
  [Algebra K L] (d : Derivation K L L) (S : DifferentialWeilData Φ d) (S' : DifferentialWeilData Φ' d), adjoin K (values6 S.q) = ⊤ →
  adjoin K (values6 S'.q) = ⊤ → (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ β, IsHomogeneousGauge β → S.Le S' (β N)

def HeightRealizationAfterBaseChange : Prop := ∀ (Φ : WeilFamily2) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ) (C : SmoothCurveData K) (p : C.X ⟶ P.C.X) (x : C.RationalPoint2),
  Φ.HasHeight2 Φ.s Φ.r Φ.k m P w → IsBaseChange2 p → p x.centre2 = P.x.centre2 → ∃ (t : _) (i : C.X ⟶ Φ.X),
    IsPullback i C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = p ⁻¹' P.Δ ∧ HasHeightRatio Φ (x.1 ≫ i) w

def CurveSystemExistence : Prop := ∀ (Φ : WeilFamily2) (K : Type) [Field K] [CharZero K] (φ : Φ.RelativeHeightBounds K) (x : φ.C.RationalPoint2)
  (d : Derivation K φ.C.field φ.C.field), d ≠ 0 → φ.i x.centre2 ∉ Set.range Φ.z → ∃ S : DifferentialWeilData Φ d, S.q = φ.q ∧
    ∀ (z : φ.C.X) (O : ValuationSubring φ.C.field), O.toSubring = localRing2 z → ∃ κ, ∃ a ∈ O, S.IsAdmissibleLogWidth O (κ / a) ∧
      (∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) ∧ (∃ f ∈ O, O.valuation (d f) = O.valuation κ) ∧
      (O.valuation a < 1 → O.valuation (d a) = O.valuation κ) ∧ (O.valuation a < 1 ↔ φ.i z ∈ Set.range Φ.z)

def ResidueFiltrationCompatibility : Prop := ∀ (Φ : WeilFamily2) (K : Type) [Field K] [CharZero K] (φ : Φ.RelativeHeightBounds K) (x : φ.C.RationalPoint2)
  (d : Derivation K φ.C.field φ.C.field) (S : DifferentialWeilData Φ d) (O : ValuationSubring φ.C.field) a b, S.q = φ.q →
  O.toSubring = localRing2 x.centre2 → IsImage2 (x.1 ≫ φ.i) Φ.s a → IsImage2 (x.1 ≫ φ.i) Φ.r b →
    GoodReductionCriterion2 O S.A a ∧ GoodReductionCriterion2 O S.B b

def DiscsHypothesis : Prop := SmoothCurveData.Comparable2

structure HypBase2 : Prop extends HypDescent

structure HypWithSizeBound : Prop extends HypBase2 where
  sizeBound8 : Localization5.MaxRatioValuationCharacterization

structure HypWithHeightConstant : Prop extends HypWithSizeBound where
  commonConstant : Localization5.EffectiveMixedShimuraModelForm

structure HypWithResidueLevel : Prop extends HypWithHeightConstant where
  existsLevel : Localization5.LeDescendsToResidues

structure HypWithLocalCriterion : Prop extends HypWithResidueLevel where
  localCriterion : Localization5.ValuationMembershipCriterion

structure HypWithCentreChoice : Prop extends HypWithLocalCriterion where
  existsTau : Localization5.orthogonalCore

structure HypWithGeneralPosition : Prop extends HypWithCentreChoice where
  existsGamma : Localization5.ExistenceOfCompatibleLogValues

structure HypWithUpperEstimate : Prop extends HypWithGeneralPosition where
  upperEstimate : Localization5.UniformSizePowerBound

structure HypWithLogBound : Prop extends HypWithUpperEstimate where
  exists_bound11 : Localization5.AdmissibleLogWidthValuationBound

structure WithSizeCriterion : Prop extends HypWithLogBound where
  lowerEstimate : Localization5.LocallyBoundedDerivativeSize

structure HypWithComparison : Prop extends WithSizeCriterion where
  comparison12 : Localization5.ExistsGrowthSystem

structure HypWithAlgClosedTransfer : Prop extends HypWithComparison where
  fieldTransfer : Localization5.UltraproductAlgClosed

structure HypWithDerivationLimit : Prop extends HypWithAlgClosedTransfer where
  existsDelta : Localization5.DerivationUltralimitExists

structure HypWithSystemLimit : Prop extends HypWithDerivationLimit where
  limitTransfer : Localization5.SystemUltralimitExists

structure HypWithDegreeTheory : Prop extends HypWithSystemLimit where
  smoothNeighborhood : Localization5.LocalFinrankBound

structure HypWithTraceDescent : Prop extends HypWithDegreeTheory where
  traceRestriction : Localization5.TranscendentalDerivationDescent

structure HypWithMatrixDescent : Prop extends HypWithTraceDescent where
  valuationData4 : Localization5.WeilDataDescentUpToScaling

structure WithDerivationTransfer : Prop extends HypWithMatrixDescent where
  existsPoint : Localization5.ValuationLiftsFromFactors

structure HypWithBoundedness : Prop extends WithDerivationTransfer where
  commonBound2 : Localization5.Bounded2

structure HypWithInvariantPair : Prop extends HypWithBoundedness where
  specializationData2 : Localization5.HeightRealizationAfterBaseChange

structure HypWithCurveSystem : Prop extends HypWithInvariantPair where
  exists_support : Localization5.CurveSystemExistence

structure FullHypotheses2 : Prop extends HypWithCurveSystem where
  remainder_split : Localization5.ResidueFiltrationCompatibility

end ArithmeticCore.Pipeline.Localization5
