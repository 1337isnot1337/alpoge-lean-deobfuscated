/- Reading edition
Defines the period map z = (τ | 1)·q, the symplectic pairing, level-M theta generic
points, translation-compatible theta structures, and many propositional interfaces about
Galois actions, height bounds and number-field models used in the abelian height argument.
-/

module
public import P.AbelianHeights.G.GaloisDualityAndArchimedeanNorms
public import P.AbelianHeights.C.ConductorDiscriminantHeightBounds
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open AlgebraicGeometry Module NumberField IsDedekindDomain Height Neron2 Matrix Filter
open scoped NNReal ENNReal

variable {g M : ℕ}

def remaining_condition (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) : Fin g → ℂ := fromCols τ 1 *ᵥ fun j => (q j : ℂ)

def IsComplexStructure (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (z : Fin g → ℂ) : Prop :=
  ∃ n : Fin g ⊕ Fin g → ℤ, z = remaining_condition τ fun j => M * n j

def symplecticPairing4 (a b : Fin g ⊕ Fin g → ℚ) : ℚ := ∑ i, (a (.inl i) * b (.inr i) - a (.inr i) * b (.inl i))

def IsDualLatticeVector (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (z : Fin g → ℂ) : Prop :=
  ∃ q, z = remaining_condition τ q ∧ ∀ l, remaining_condition τ l ∈ Λ → ∃ n : ℤ, symplecticPairing4 l q = n

abbrev LevelSquaredLabel (g M : ℕ) : Type := Fin g ⊕ Fin g → ZMod (M ^ 2)

def LatticeDescription (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (Λ : (Fin g → ℂ) → Prop) (G : AddSubgroup (LevelSquaredLabel g M)) : Prop :=
  ∀ z, Λ z ↔ ∃ n : Fin g ⊕ Fin g → ℤ, z = remaining_condition τ (fun j => n j / M) ∧ (fun j => (n j : ZMod (M ^ 2))) ∈ G

variable [Algebra AlgebraicNumbers3 ℂ]

def IsAlgebraicPeriod (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := sourceSiegel τ ∧ ∀ (M : ℕ) (q : Fin g ⊕ Fin g → ℚ), 0 < M →
  ∃ y, isScaledEmbedding (algebraMap AlgebraicNumbers3 ℂ) (thetaSeries M τ (remaining_condition τ q)) y

def HasLabelSymmetry (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ) (z w : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, (fun c => σ (thetaSeries M τ z c)) = κ • thetaSeries M τ w

variable {E : Type} [Field E] [Algebra AlgebraicNumbers3 E]

def isThetaGenericPoint (τ : Matrix (Fin g) (Fin g) ℂ) (hM : 0 < M) (x : ThetaCharacteristic g M → E) : Prop :=
  IntermediateField.adjoin AlgebraicNumbers3 (Set.range x) = ⊤ ∧ x (zeroCharacteristic hM) = 1 ∧
    ∀ (P : MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3) (d : ℕ), P.IsHomogeneous d →
      (MvPolynomial.aeval x P = 0 ↔ P ∈ thetaRelationIdeal AlgebraicNumbers3 (algebraMap AlgebraicNumbers3 ℂ) τ M)

def IsScaledThetaEvaluation (τ : Matrix (Fin g) (Fin g) ℂ) (x : ThetaCharacteristic g M → E) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ) : Prop :=
  isScaledEmbedding (ev : E →+* ℂ) (thetaSeries M τ z) x

structure HasTwistedApprox (τ : Matrix (Fin g) (Fin g) ℂ) (x : ThetaCharacteristic g M → E) (Θ : ThetaGroup E (LevelSquaredLabel g M)) :
    Prop where
  value : ∀ (n : Fin g ⊕ Fin g → ℤ) z ev, IsScaledThetaEvaluation τ x z ev →
    IsScaledThetaEvaluation τ x (z + remaining_condition τ fun j => n j / M) (ev.comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  periods : LatticeDescription τ M (IsComplexStructure τ 1) Θ.H₀
  pair : ∀ l n : Fin g ⊕ Fin g → ℤ, Θ.t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (Θ.r fun j => (n j : ZMod (M ^ 2))) =
    Θ.r (fun j => (n j : ZMod (M ^ 2))) ↔ ∃ k : ℤ, symplecticPairing4 (fun j => l j) (fun j => n j / M) = k

structure IsThetaUniformization {K : Type} [Field K] (A : AbelianVariety2 K) (a : K →+* AlgebraicNumbers3) (τ : Matrix (Fin g) (Fin g) ℂ) (m : ℕ)
    (u : (Fin g → ℂ) →+ A.points2 ((algebraMap AlgebraicNumbers3 ℂ).comp a)) : Prop where
  low : ∀ z, u z = 0 → IsComplexStructure τ 1 z
  high : ∀ z, IsComplexStructure τ m z → u z = 0
  dense : ∀ O : A.toOver.left.Opens, Nonempty O →
    ∀ᶠ z in residual (Fin g → ℂ), ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O
  exists_uniform_gram_eq : ∀ (σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ) h z, ∃ w, A.pointsMap2 (σ : ℂ →+* ℂ) h (u z) = u w ∧ HasLabelSymmetry τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w)

def isLatticeDualEmbedding (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
    (T : (Bool × Fin 4 → Fin g → ℂ) ≃ₗ[ℂ] (Fin (8 * g) → ℂ)) : Prop :=
  ∀ z, IsComplexStructure W 1 (T z) ↔ ∀ j, z (false, j) ∈ Λ ∧ IsDualLatticeVector τ Λ (z (true, j))

omit [Algebra AlgebraicNumbers3 ℂ]

def ThetaHeightBounded (W : Matrix (Fin g) (Fin g) ℂ) (R : ℕ) (H : ℝ) : Prop := ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : ThetaCharacteristic g R → L), isScaledEmbedding i (thetaConstant R W) y → 2 * logHeight y / finrank ℚ L ≤ H

def forEvenLevelAlgebraic (P : ∀ [Algebra AlgebraicNumbers3 ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → Prop) : Prop :=
  ∀ [Algebra AlgebraicNumbers3 ℂ] (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Even M → IsAlgebraicPeriod τ → P g M hM τ

def forGenericThetaPoints (P : ∀ [Algebra AlgebraicNumbers3 ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → ∀ (E : Type) [Field E]
    [Algebra AlgebraicNumbers3 E], (ThetaCharacteristic g M → E) → Prop) : Prop := forEvenLevelAlgebraic fun g M hM τ =>
  ∀ (E : Type) [Field E] [Algebra AlgebraicNumbers3 E] (x : ThetaCharacteristic g M → E), isThetaGenericPoint τ hM x → P g M hM τ E x

def ComplexAutExtension : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (E : Type) [Field E] [Algebra AlgebraicNumbers3 E] [Countable E]
  (i : E →ₐ[AlgebraicNumbers3] ℂ), (∀ a, (∀ σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ, (∀ y, σ (i y) = i y) → σ a = a) → a ∈ Set.range i) ∧
    ∀ i' : E →ₐ[AlgebraicNumbers3] ℂ, ∃ σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ, ∀ y, σ (i y) = i' y

def ThetaAnalyticFacts : Prop := forEvenLevelAlgebraic fun _ M _ τ => (∀ z, thetaSeries M τ z ≠ 0) ∧
  (∀ z w, (∃ κ : ℂ, thetaSeries M τ z = κ • thetaSeries M τ w) ↔ IsComplexStructure τ M (z - w)) ∧
  (∀ σ z, ∃ w, HasLabelSymmetry τ M σ z w) ∧ DenseRange (remaining_condition τ) ∧ Function.Injective (remaining_condition τ) ∧
  ∀ c, Differentiable ℂ (fun z => thetaSeries M τ z c) ∧ ∃ z, thetaSeries M τ z c ≠ 0

def ThetaLabelFunctoriality : Prop := forEvenLevelAlgebraic fun g M _ τ => ∀ (g' M' : ℕ) (τ' : Matrix (Fin g') (Fin g') ℂ) (J : Type) [Fintype J]
  (T : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)), 0 < M' → Even M' → IsAlgebraicPeriod τ' →
  (∀ z, (∀ j, IsComplexStructure τ M (z j)) → IsComplexStructure τ' M' (T z)) →
    ∀ σ z w, (∀ j, HasLabelSymmetry τ M σ (z j) (w j)) → HasLabelSymmetry τ' M' σ (T z) (T w)

def GenericThetaPointExists : Prop := forEvenLevelAlgebraic fun g M hM τ =>
  ∃ (E : Type) (_ : Field E) (_ : Algebra AlgebraicNumbers3 E) (x : ThetaCharacteristic g M → E), isThetaGenericPoint τ hM x

def ForGenericSequence : Prop := forGenericThetaPoints fun g _ _ τ E _ _ x => Countable E ∧ ∀ (J : Type) [Fintype J],
  ∀ᶠ z in residual (J → Fin g → ℂ), ∃ ev : J → E →ₐ[AlgebraicNumbers3] ℂ, (∀ j, IsScaledThetaEvaluation τ x (z j) (ev j)) ∧
    AreLinearlyDisjointEmbeddings (E := fun _ => E) ev

def PlaceResidueProperties : Prop := forGenericThetaPoints fun _ M _ τ E _ _ x => ∀ z (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev →
  (∀ evalHom15, IsScaledThetaEvaluation τ x z evalHom15 → evalHom15 = ev) ∧
  (∀ σ w, HasLabelSymmetry τ M σ z w ↔ IsScaledThetaEvaluation τ x w ((σ : ℂ →ₐ[AlgebraicNumbers3] ℂ).comp ev)) ∧
  (∀ w, IsScaledThetaEvaluation τ x w ev ↔ IsComplexStructure τ M (z - w)) ∧ ∀ a, a ∈ Set.range ev ↔ ∀ σ, HasLabelSymmetry τ M σ z z → σ a = a

def TranslationAutomorphisms : Prop := forGenericThetaPoints fun _ _ _ τ E _ _ x => ∀ q, ∃ t : E ≃ₐ[AlgebraicNumbers3] E,
  ∀ z ev, IsScaledThetaEvaluation τ x z ev → IsScaledThetaEvaluation τ x (z + remaining_condition τ q) (ev.comp (t : E →ₐ[AlgebraicNumbers3] E))

def labelOfInt (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) : ThetaCharacteristic g M :=
  haveI := NeZero.of_pos hM
  (fun i => Fin.intCast (n (.inl i)), fun i => Fin.intCast (n (.inr i)))

def ThetaShiftCocycle : Prop := ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
  ∀ n n' : Fin g ⊕ Fin g → ℤ, ∃ q : ℚ, (∀ z, thetaSeries M τ (z + remaining_condition τ fun j => n' j / M) (labelOfInt hM n) *
      thetaSeries M τ z (labelOfInt hM n') = Complex.exp (2 * Real.pi * Complex.I * q) *
        thetaSeries M τ z (labelOfInt hM (n + n')) *
          thetaSeries M τ (z + remaining_condition τ fun j => n' j / M) (zeroCharacteristic hM)) ∧
    ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) → ∃ k : ℤ, q = symplecticPairing4 (fun j => n j / M) (fun j => l j) + k

def ThetaLevelStructureExists : Prop := forGenericThetaPoints fun g M _ τ E _ _ x =>
  ∃ Θ : ThetaGroup E (LevelSquaredLabel g M), HasTwistedApprox τ x Θ

def ThetaStructureHasLaw : Prop := forGenericThetaPoints fun g M _ τ E _ _ x =>
  ∀ Θ : ThetaGroup E (LevelSquaredLabel g M), HasTwistedApprox τ x Θ → Θ.hasLaw

def GeometricDivisibilityAndTorsion : Prop := forGenericThetaPoints fun g M _ τ E _ _ x =>
  ∀ Θ : ThetaGroup E (LevelSquaredLabel g M), HasTwistedApprox τ x Θ → ∃ ν : E →ₐ[AlgebraicNumbers3] E, ∀ a y, Θ.t a (ν y) = ν y

def GaloisLatticeCorrespondence : Prop := forGenericThetaPoints fun g M _ τ E _ _ x => ∀ (Θ : ThetaGroup E (LevelSquaredLabel g M)) Λ G z
  (ev : E →ₐ[AlgebraicNumbers3] ℂ) (σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ) w, HasTwistedApprox τ x Θ → LatticeDescription τ M Λ G → IsScaledThetaEvaluation τ x z ev →
    HasLabelSymmetry τ M σ z w → ((∀ y, (∀ a ∈ G, Θ.t a y = y) → σ (ev y) = ev y) ↔ Λ (w - z))

def DualPairForLattice : Prop := forGenericThetaPoints fun g M _ τ E _ _ x => ∀ (Θ : ThetaGroup E (LevelSquaredLabel g M))
  (Λ : AddSubgroup (Fin g → ℂ)), HasTwistedApprox τ x Θ → (∀ z ∈ Λ, IsComplexStructure τ 1 z) → (∀ z, IsComplexStructure τ M z → z ∈ Λ) →
    ∃ G G', Θ.isDualPair G G' ∧ LatticeDescription τ M (· ∈ Λ) G ∧ LatticeDescription τ M (IsDualLatticeVector τ Λ) G'

def FieldOfDefinitionStatement : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety2 K) (i : K →+* ℂ),
  Countable A.toOver.left.Opens ∧ Countable A.functionField2 ∧ ∀ P : A.points2 i,
    (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ ψ : A.functionField2 →+* ℂ,
      ψ.comp (algebraMap K _) = i ∧ ∀ (σ : ℂ →+* ℂ) h, A.pointsMap2 σ h P = P ↔ σ.comp ψ = ψ

def LinearlyDisjointOverQbar : Prop := ∀ (L K F : Type) [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
  [Algebra AlgebraicNumbers3 F] (a : L →+* AlgebraicNumbers3) (ψ : K →+* F), (∀ y : K, IsIntegral L y → y ∈ Set.range (algebraMap L K)) →
  ψ.comp (algebraMap L K) = (algebraMap AlgebraicNumbers3 F).comp a → IntermediateField.adjoin AlgebraicNumbers3 (Set.range ψ) = ⊤ → IsScalarExtensionCompositum a ψ

def AbelianFunctionFieldInFixedField : Prop := forGenericThetaPoints fun g M _ τ E _ _ x => ∀ (Θ : ThetaGroup E (LevelSquaredLabel g M)) (K : Type)
  [Field K] [NumberField K] (A : AbelianVariety2 K) (a : K →+* AlgebraicNumbers3) (m : ℕ) u G (F : Type) [Field F] [Algebra AlgebraicNumbers3 F]
  (j : F →ₐ[AlgebraicNumbers3] E), HasTwistedApprox τ x Θ → IsThetaUniformization A a τ m u → m ∣ M → LatticeDescription τ M (· ∈ u.ker) G →
    Θ.isFixedFieldOf G j → ∃ ψ : A.functionField2 →+* F, IsScalarExtensionCompositum a ψ

def CompositumStatement : Prop := forGenericThetaPoints fun g M _ τ E _ _ x => ∀ (Θ : ThetaGroup E (LevelSquaredLabel g M)) (J : Type)
  [Fintype J] (Λ : J → (Fin g → ℂ) → Prop) (G : J → AddSubgroup (LevelSquaredLabel g M)) (F : J → IntermediateField AlgebraicNumbers3 E)
  (g' R : ℕ) (hR : 0 < R) (W : Matrix (Fin g') (Fin g') ℂ) (T : (J → Fin g → ℂ) ≃ₗ[ℂ] (Fin g' → ℂ)) (Ψ : Type) [Field Ψ]
  [Algebra AlgebraicNumbers3 Ψ] (x' : ThetaCharacteristic g' R → Ψ), HasTwistedApprox τ x Θ → (∀ j, LatticeDescription τ M (Λ j) (G j)) →
  (∀ j, Θ.isFixedFieldOf (G j) (F j).val) → Even R → IsAlgebraicPeriod W → isThetaGenericPoint W hR x' →
  (∀ z, IsComplexStructure W 1 (T z) ↔ ∀ j, Λ j (z j)) → ∃ i : ∀ j, F j →ₐ[AlgebraicNumbers3] Ψ,
    AreLinearlyDisjointEmbeddings (E := fun j => F j) i ∧ IntermediateField.adjoin AlgebraicNumbers3 (⋃ j, Set.range (i j)) = ⊤

def NumberFieldModelExists : Prop := forGenericThetaPoints fun g M hM τ E _ _ x => 0 < g → ∀ S : Finset E,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : L →+* AlgebraicNumbers3) (y : ThetaCharacteristic g M → L) (F : Type) (_ : Field F)
    (_ : Algebra L F) (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (ψ : thetaFunctionField hM ρ →+* E),
    isScaledEmbedding ((algebraMap AlgebraicNumbers3 ℂ).comp a) (thetaConstant M τ) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
    thetaIdealDefinedOver L ((algebraMap AlgebraicNumbers3 ℂ).comp a) τ M ∧ isThetaRealization L ((algebraMap AlgebraicNumbers3 ℂ).comp a) τ M F ρ ∧
    IsScalarExtensionCompositum a ψ ∧ (S : Set E) ⊆ Set.range ψ ∧ ∀ c, ψ (thetaRatio2 hM ρ c) = x c

def isOptimalTopForm {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] (φ₀ : F) (x₀ : Fin g → F) : Prop :=
  HasPositiveFiniteArchNorms φ₀ x₀ ∧ isEverywhereRegular φ₀ x₀ ∧ ∀ φ x, (HasPositiveFiniteArchNorms φ x →
    ∃ c : AlgebraicNumbers3, tripleForm AlgebraicNumbers3 φ x = tripleForm AlgebraicNumbers3 (algebraMap AlgebraicNumbers3 F c * φ₀) x₀) ∧ ∀ c : AlgebraicNumbers3, IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x → φ ≠ 0 →
      tripleForm AlgebraicNumbers3 φ x = tripleForm AlgebraicNumbers3 (algebraMap AlgebraicNumbers3 F c * φ₀) x₀ →
        ∀ σ : AlgebraicNumbers3 →+* ℂ, archimedeanFormNorm σ φ x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * archimedeanFormNorm σ φ₀ x₀

def ExistsFormAtDivisibleLevels : Prop := ∃ M₀ : ℕ → ℕ, (∀ g, 0 < M₀ g) ∧ forGenericThetaPoints fun g M _ _ E _ _ _ => 0 < g → M₀ g ∣ M →
  ∃ (φ₀ : E) (x₀ : Fin g → E), isOptimalTopForm φ₀ x₀

def OptimalFormTransfer : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 F] (a : E →ₐ[AlgebraicNumbers3] F)
  (j : F →ₐ[AlgebraicNumbers3] E) (g : ℕ) (φ₀ : E) (x₀ : Fin g → E), isOptimalTopForm φ₀ x₀ → isOptimalTopForm (a φ₀) (a ∘ x₀)

def OptimalFormRegularModel : Prop := forallNumberFieldModels fun L K F _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (φ₀ : F) (x₀ : Fin g → F),
  isOptimalTopForm φ₀ x₀ → ∃ m : ImportedTopFormModel L K g, m.Regular2 ∧ ∀ m' : ImportedTopFormModel L K g,
    m'.Regular2 ↔ ∃ a : L, m'.formIn2 L K = algebraMap L K a • m.formIn2 L K

def ThetaHeightBoundForAbelian (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ AlgebraicNumbers3) [NumberField K] (A : AbelianVariety2 K),
    ∃ (_ : Algebra AlgebraicNumbers3 ℂ) (τ : Matrix (Fin A.dim) (Fin A.dim) ℂ) (m : ℕ) (u : _) (W : _) (T : _), 0 < m ∧
      IsAlgebraicPeriod τ ∧ IsAlgebraicPeriod W ∧ IsThetaUniformization A (algebraMap K AlgebraicNumbers3) τ m u ∧ isLatticeDualEmbedding τ u.ker W T ∧
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt2 w) → ThetaHeightBounded W (R A.dim n)
        ((4 * A.dim + 1 / (n + 1 : ℝ)) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) +
          Real.log |(discr K : ℝ)|) / finrank ℚ K) + C A.dim n (finrank ℚ K))

def UniformizationEighthPowerNormBounds : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (g m R : ℕ) (hR : 0 < R) (K : Type) [Field K] [NumberField K]
  (A : AbelianVariety2 K) (a : K →+* AlgebraicNumbers3) (τ : Matrix (Fin g) (Fin g) ℂ) u W T, 0 < g → 0 < m → Even R →
  IsAlgebraicPeriod τ → IsAlgebraicPeriod W → IsThetaUniformization A a τ m u → isLatticeDualEmbedding τ u.ker W T →
    ∃ (F Ψ : Type) (_ : Field F) (_ : Field Ψ) (_ : Algebra AlgebraicNumbers3 F) (_ : Algebra AlgebraicNumbers3 Ψ) (ψ : A.functionField2 →+* F)
      (φ₀ : F) (x₀ : Fin g → F) (x' : ThetaCharacteristic (8 * g) R → Ψ) (φ₁ : Ψ) (x₁ : Fin (8 * g) → Ψ) (c : AlgebraicNumbers3),
      IsScalarExtensionCompositum a ψ ∧ isOptimalTopForm φ₀ x₀ ∧ isThetaGenericPoint W hR x' ∧ HasPositiveFiniteArchNorms φ₁ x₁ ∧ isEverywhereRegular φ₁ x₁ ∧ c ≠ 0 ∧
      (∀ s : FinitePlace5, s.v c * localFormNorm s φ₁ x₁ ≤ localFormNorm s φ₀ x₀ ^ 8) ∧
      ∀ σ : AlgebraicNumbers3 →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * archimedeanFormNorm σ φ₁ x₁ ≤ archimedeanFormNorm σ φ₀ x₀ ^ 8

def Small2 : Prop := ∀ (K : IntermediateField ℚ AlgebraicNumbers3) [NumberField K] (A : AbelianVariety2 K),
  (A.dim = 0 → A.hasSiegelPeriodMatrix ∧ Function.Surjective (algebraMap K A.functionField2)) ∧
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.HasGoodReductionAt2 w

end ArithmeticCore.AbelianHeights2.Dual
