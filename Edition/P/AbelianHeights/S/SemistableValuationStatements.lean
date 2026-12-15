/- Reading edition
Defines compositum disjointness, value-compatible valuations, sharp frames and grid
boundary conditions over the algebraic closure of ℚ, then states the valuation-theoretic
hypotheses used for semistable group arguments.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual IntermediateField
open scoped NNReal ENNReal

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 Ω] {g : ℕ}

abbrev segmentPoint (w : Valuation Ω ℝ≥0) (a : F →ₐ[AlgebraicNumbers3] Ω) : Valuation F ℝ≥0 := w.comap (a : F →+* Ω)

def isLinearlyDisjoint (a : F →ₐ[AlgebraicNumbers3] Ω) (b : E →ₐ[AlgebraicNumbers3] Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  ∀ (n : ℕ) (x : Fin n → F), LinearIndependent AlgebraicNumbers3 x → LinearIndependent E (a ∘ x)

def isValueCompatible (s : FinitePlace5) (w : Valuation Ω ℝ≥0) : Prop := (∀ c, w (algebraMap AlgebraicNumbers3 Ω c) = s.v c) ∧ ∀ x, ∃ c, w x = s.v c

def isGaussUnitVia (b : E →ₐ[AlgebraicNumbers3] Ω) (w : Valuation Ω ℝ≥0) (t : Fin g → Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  IsGaussValuation (segmentPoint w b) w t

def PreservesOrthonormality (s : FinitePlace5) (w : Valuation Ω ℝ≥0) (a : F →ₐ[AlgebraicNumbers3] Ω) (b : E →ₐ[AlgebraicNumbers3] Ω) : Prop := ∀ (n : ℕ) (x : Fin n → F),
  (∀ c : Fin n → AlgebraicNumbers3, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) →
    ∀ e : Fin n → E, w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i))

def hasSharpFrame (s : FinitePlace5) (g : ℕ) (v : Valuation F ℝ≥0) : Prop := ∃ T : Fin g → F, IsSharpFrame s v T

def IsDenominatorBounded (w : Valuation Ω ℝ≥0) (K S : Set Ω) : Prop :=
  ∀ x ∈ K, w x ≤ 1 → ∃ a ∈ Subring.closure S, ∃ b ∈ Subring.closure S, w b = 1 ∧ x * b = a

def RepresentsWithOpposite (s : FinitePlace5) (v : Valuation F ℝ≥0) (K : Subfield F) (π : AlgebraicNumbers3) : Prop :=
  algebraMap AlgebraicNumbers3 F π ∈ K ∧ π ≠ 0 ∧ s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

def HasResidueRepresentatives (s : FinitePlace5) (L : Subfield AlgebraicNumbers3) : Prop := ∀ c, s.v c ≤ 1 → ∃ d ∈ L, s.v (c - d) < 1

structure GenericPointGroup (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] where
  P : ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers3 Ω], AddCommGrpCat.{0}
  map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] [Field Ω'] [Algebra AlgebraicNumbers3 Ω'], (Ω →ₐ[AlgebraicNumbers3] Ω') → P Ω →+ P Ω'
  pt : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω], (F →ₐ[AlgebraicNumbers3] Ω) → P Ω
  injective : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] (a b : F →ₐ[AlgebraicNumbers3] Ω), pt a = pt b → a = b
  map_pt : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] [Field Ω'] [Algebra AlgebraicNumbers3 Ω'] (l : Ω →ₐ[AlgebraicNumbers3] Ω')
    (a : F →ₐ[AlgebraicNumbers3] Ω), map l (pt a) = pt (l.comp a)
  add : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] (a b : F →ₐ[AlgebraicNumbers3] Ω), isLinearlyDisjoint a b →
    ∃ c, pt c = pt a + pt b ∧ isLinearlyDisjoint c b
  neg : ∃ ι : F →ₐ[AlgebraicNumbers3] F, pt ι = -pt (AlgHom.id AlgebraicNumbers3 F)

def productTripleForm (a b : F →ₐ[AlgebraicNumbers3] Ω) (φ : F) (x : Fin g → F) : ⋀[Ω]^(g + g) Ω[Ω⁄AlgebraicNumbers3] :=
  tripleForm AlgebraicNumbers3 (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x))

def GenericPointGroup.forallSumTriples (G : GenericPointGroup F) (P : ∀ (Φ : Type) [Field Φ] [Algebra AlgebraicNumbers3 Φ] (_ _ _ : F →ₐ[AlgebraicNumbers3] Φ), Prop) : Prop :=
  ∀ (Φ : Type) [Field Φ] [Algebra AlgebraicNumbers3 Φ] (a b c : F →ₐ[AlgebraicNumbers3] Φ), isCompositumPair a b → G.pt c = G.pt a + G.pt b → P Φ a b c

def GenericPointGroup.IsTranslationInvariantUpToSign (G : GenericPointGroup F) (φ : F) (x : Fin g → F) : Prop := IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x ∧ φ ≠ 0 ∧
  G.forallSumTriples fun _ _ _ a b c => productTripleForm c b φ x = productTripleForm a b φ x ∨ productTripleForm c b φ x = -productTripleForm a b φ x

def forallCompatibleValuations (P : ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 Ω],
    (F →ₐ[AlgebraicNumbers3] Ω) → (E →ₐ[AlgebraicNumbers3] Ω) → FinitePlace5 → Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 Ω] a b s w,
    isValueCompatible s w → P F E Ω a b s w

def CompositumFractionSpec : Prop := ∀ (k F E Ω : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Field Ω]
  [Algebra k F] [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (a : F →ₐ[k] Ω) (g : ℕ) (T : Fin g → F),
  Algebra.IsSeparable (adjoin k (Set.range T)) F → AlgebraicIndependent E (a ∘ T) →
    ∀ (n : ℕ) (x : Fin n → F), LinearIndependent k x → LinearIndependent E (a ∘ x)

def PiMeasureBox : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E],
  (∀ (g : ℕ) (T : Fin g → F), IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra AlgebraicNumbers3 Φ) (i₁ : F →ₐ[AlgebraicNumbers3] Φ)
    (i₂ : E →ₐ[AlgebraicNumbers3] Φ), isCompositumPair i₁ i₂) ∧ ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers3 Ω] (a : F →ₐ[AlgebraicNumbers3] Ω)
  (b : E →ₐ[AlgebraicNumbers3] Ω), (isLinearlyDisjoint a b → isLinearlyDisjoint b a) ∧
    (isCompositumPair a b ↔ isLinearlyDisjoint a b ∧ adjoin AlgebraicNumbers3 (Set.range a ∪ Set.range b) = ⊤) ∧
    ∀ (Φ : Type) [Field Φ] [Algebra AlgebraicNumbers3 Φ] (i₁ : F →ₐ[AlgebraicNumbers3] Φ) (i₂ : E →ₐ[AlgebraicNumbers3] Φ), isCompositumPair i₁ i₂ → isLinearlyDisjoint a b →
      ∃ l : Φ →ₐ[AlgebraicNumbers3] Ω, l.comp i₁ = a ∧ l.comp i₂ = b

def MonogenicIntegrality : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0) (y : F), IsUnramifiedPrimitiveElement E v y →
  ∀ x, v x ≤ 1 → ∃ a ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}),
    ∃ b ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}), v b = 1 ∧ x * b = a

def ValuationExtensionAndFiniteGeneration : Prop := forallFieldPlaces fun F _ _ s v => (IsLocallyDiscreteExtension s v → isValueCompatible s v) ∧ ∀ g, hasSharpFrame s g v →
  ∃ S : Finset F, (∀ x ∈ S, v x ≤ 1) ∧ IsDenominatorBounded v Set.univ (S ∪ algebraMap AlgebraicNumbers3 F '' {c | s.v c ≤ 1})

def SupNormExtension : Prop := forallCompatibleValuations fun F _ _ _ _ _ _ _ _ a b s w => ∀ (g : ℕ) (T : Fin g → F),
  hasSharpFrame s g (segmentPoint w a) → isGaussUnitVia b w (a ∘ T) → PreservesOrthonormality s w a b

def boundaryConsequencesStatement : Prop := forallCompatibleValuations fun F _ _ _ _ _ _ _ _ a b s w => PreservesOrthonormality s w a b → PreservesOrthonormality s w b a ∧
  (∀ (g : ℕ) (T : Fin g → F), IsGaussValuation s.v (segmentPoint w a) T → isGaussUnitVia b w (a ∘ T)) ∧
  ∀ g, hasSharpFrame s g (segmentPoint w a) → isLinearlyDisjoint a b

def FreeRing : Prop := forallCompatibleValuations fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g, isCompositumPair a b → hasSharpFrame s g (segmentPoint w a) →
  PreservesOrthonormality s w a b → IsDenominatorBounded w Set.univ (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ∧
    (IsLocallyDiscreteExtension s (segmentPoint w b) → IsLocallyDiscreteExtension s w)

def valuationUniquenessStatement : Prop := forallCompatibleValuations fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g w', isValueCompatible s w' → isCompositumPair a b →
  hasSharpFrame s g (segmentPoint w a) → PreservesOrthonormality s w a b → PreservesOrthonormality s w' a b → segmentPoint w' a = segmentPoint w a → segmentPoint w' b = segmentPoint w b → w' = w

def valuationExtensionStatement : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E]
  [Algebra AlgebraicNumbers3 Ω] (a : F →ₐ[AlgebraicNumbers3] Ω) (b : E →ₐ[AlgebraicNumbers3] Ω) s g v u, isCompositumPair a b → hasSharpFrame s g v → isValueCompatible s u →
    ∃ w, isValueCompatible s w ∧ segmentPoint w a = v ∧ segmentPoint w b = u ∧ PreservesOrthonormality s w a b

def BoundedDifferentials : Prop := forallCompatibleValuations fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  isCompositumPair a b → IsLocallyDiscreteExtension s w → IsSharpFrame s (segmentPoint w a) T → IsSharpFrame s (segmentPoint w b) T' →
    (PreservesOrthonormality s w a b ↔ IsBoundedDifferentialFrame w (Fin.append (a ∘ T) (b ∘ T')))

def GaussUnitTransfer : Prop := forallCompatibleValuations fun F E Ω _ _ _ _ _ _ b e s w => ∀ (g : ℕ) (Φ : Type) [Field Φ] [Algebra AlgebraicNumbers3 Φ]
  (i₁ i₂ c : F →ₐ[AlgebraicNumbers3] Φ) (l : Φ →ₐ[AlgebraicNumbers3] Ω) (u : F →ₐ[AlgebraicNumbers3] E), isCompositumPair i₁ i₂ → l.comp i₁ = e.comp u →
  l.comp i₂ = b → hasSharpFrame s g (segmentPoint w b) → hasSharpFrame s g (segmentPoint w (l.comp c)) → PreservesOrthonormality s w b e →
    PreservesOrthonormality s (segmentPoint w l) c i₁ → PreservesOrthonormality s w (l.comp c) e

def FrameTransfer : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 Φ] (a b c : F →ₐ[AlgebraicNumbers3] Φ)
  s (w : Valuation Φ ℝ≥0) (g : ℕ) (φ : F) (x : Fin g → F) (t₁ t₂ : ℝ≥0), isCompositumPair a b → isCompositumPair c b → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x →
  φ ≠ 0 → productTripleForm c b φ x = productTripleForm a b φ x ∨ productTripleForm c b φ x = -productTripleForm a b φ x → IsLocallyDiscreteExtension s w → PreservesOrthonormality s w a b →
  isFormNormAt s (segmentPoint w a) (tripleForm AlgebraicNumbers3 φ x) t₁ → isFormNormAt s (segmentPoint w b) (tripleForm AlgebraicNumbers3 φ x) t₂ →
    ∃ t₃, isFormNormAt s (segmentPoint w c) (tripleForm AlgebraicNumbers3 φ x) t₃ ∧ t₁ ≤ t₃ ∧ (PreservesOrthonormality s w c b ↔ t₃ = t₁)

def CompositumDiscreteValuation : Prop := forallCompatibleValuations fun F E _ _ _ _ _ _ _ a b s w => ∀ (L : Subfield AlgebraicNumbers3) (K₁ : Subfield F)
  (K₂ : Subfield E) (π π₂ : AlgebraicNumbers3), PreservesOrthonormality s w a b → HasResidueRepresentatives s L → π ∈ L → (∀ c ∈ L, algebraMap AlgebraicNumbers3 F c ∈ K₁) →
  (∀ c ∈ L, algebraMap AlgebraicNumbers3 E c ∈ K₂) → RepresentsWithOpposite s (segmentPoint w a) K₁ π → RepresentsWithOpposite s (segmentPoint w b) K₂ π₂ →
    RepresentsWithOpposite s w (Subfield.closure (a '' K₁ ∪ b '' K₂)) π₂ ∧ IsDenominatorBounded w (Subfield.closure (a '' K₁ ∪ b '' K₂))
      (a '' {x ∈ K₁ | w (a x) ≤ 1} ∪ b '' {x ∈ K₂ | w (b x) ≤ 1})

def StableUnderInertia : Prop := ∀ s : FinitePlace5, ∃ L : Subfield AlgebraicNumbers3, HasResidueRepresentatives s L ∧ ∀ (F : Type) [Field F] [Algebra AlgebraicNumbers3 F]
  (v : Valuation F ℝ≥0) K π, (∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c) → RepresentsWithOpposite s v K π →
    RepresentsWithOpposite s v (Subfield.closure (K ∪ algebraMap AlgebraicNumbers3 F '' L)) π

def commonUniformizerStatement : Prop := forallFieldPlaces fun F _ _ s v => ∀ v' (S : Finset F) (C : Finset AlgebraicNumbers3), IsLocallyDiscreteExtension s v →
  IsLocallyDiscreteExtension s v' → ∃ (L : Subfield AlgebraicNumbers3) (π : AlgebraicNumbers3), HasResidueRepresentatives s L ∧ π ∈ L ∧ (C : Set AlgebraicNumbers3) ⊆ L ∧
    RepresentsWithOpposite s v (Subfield.closure (S ∪ algebraMap AlgebraicNumbers3 F '' L)) π ∧
    RepresentsWithOpposite s v' (Subfield.closure (S ∪ algebraMap AlgebraicNumbers3 F '' L)) π

def UniformizedFormRescaling : Prop := forallFieldPlaces fun F _ _ s v => ∀ (g : ℕ) (φ : F) (x : Fin g → F) (L : Subfield AlgebraicNumbers3)
  (K : Subfield F) (π : AlgebraicNumbers3) (t : ℝ≥0), HasResidueRepresentatives s L → π ∈ L → (∀ c ∈ L, algebraMap AlgebraicNumbers3 F c ∈ K) → RepresentsWithOpposite s v K π →
  adjoin AlgebraicNumbers3 (K : Set F) = ⊤ → φ ∈ K → (∀ i, x i ∈ K) → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x → φ ≠ 0 → isFormNormAt s v (tripleForm AlgebraicNumbers3 φ x) t →
    ∃ n : ℤ, t = s.v π ^ n

def forallGroupLevels (P : ∀ (F : Type) [Field F] [Algebra AlgebraicNumbers3 F], GenericPointGroup F → FinitePlace5 → ℕ → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] G s g, P F G s g

def translationAutomorphismStatement : Prop := forallGroupLevels fun F _ _ G _ g => ∀ (T : Fin g → F) (E Ψ : Type) [Field E] [Field Ψ]
  [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 Ψ] (c : F →ₐ[AlgebraicNumbers3] Ψ) (e : E →ₐ[AlgebraicNumbers3] Ψ) (a : F →ₐ[AlgebraicNumbers3] E), IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T →
  isCompositumPair c e → ∃ τ : Ψ ≃ₐ[AlgebraicNumbers3] Ψ, (∀ y, τ (e y) = e y) ∧ isCompositumPair ((τ : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp c) e ∧
    G.pt ((τ : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp c) = G.pt c + G.pt (e.comp a)

def formNormMaxClassStatement : Prop := forallGroupLevels fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) v v', G.IsTranslationInvariantUpToSign φ x →
  localFormNorm s φ x < ⊤ → hasSharpFrame s g v → hasSharpFrame s g v' → ∃ (𝒞 : Set (Valuation F ℝ≥0)) (N : Valuation F ℝ≥0 → ℝ≥0),
    v ∈ 𝒞 ∧ v' ∈ 𝒞 ∧ (∀ y ∈ 𝒞, isFormNormAt s y (tripleForm AlgebraicNumbers3 φ x) (N y)) ∧ (∃ z ∈ 𝒞, ∀ y ∈ 𝒞, N y ≤ N z) ∧
    G.forallSumTriples fun _ _ _ a b c => ∀ w, IsLocallyDiscreteExtension s w → PreservesOrthonormality s w a b → segmentPoint w a ∈ 𝒞 → segmentPoint w b ∈ 𝒞 → segmentPoint w c ∈ 𝒞

def ResidueEmbeddingExtension : Prop := forallFieldPlaces fun F _ _ s v => ∀ (g : ℕ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers3 Ω] [IsAlgClosed Ω]
  (w : Valuation Ω ℝ≥0) (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring), hasSharpFrame s g v →
  isValueCompatible s w → (∀ x, ι x = 0 ↔ v x < 1) →
  (∀ c h h', ι ⟨algebraMap AlgebraicNumbers3 F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap AlgebraicNumbers3 Ω c, h'⟩) →
    ∃ a : F →ₐ[AlgebraicNumbers3] Ω, segmentPoint w a = v ∧ ∀ x h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩

def IsShiftInvariant : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 Φ] (a b c : F →ₐ[AlgebraicNumbers3] Φ) s
  (w : Valuation Φ ℝ≥0) (g : ℕ), isCompositumPair a b → isValueCompatible s w → PreservesOrthonormality s w a b → hasSharpFrame s g (segmentPoint w a) →
  hasSharpFrame s g (segmentPoint w c) → ¬PreservesOrthonormality s w c b → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers3 Ω) (w₀ : Valuation Ω ℝ≥0)
    (l l' : Φ →ₐ[AlgebraicNumbers3] Ω), isValueCompatible s w₀ ∧ segmentPoint w₀ l = w ∧ segmentPoint w₀ l' = w ∧ l'.comp b = l.comp b ∧
      (∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1) ∧ ∃ f, isGaussUnitVia (l.comp a) w₀ ![l' (a f)]

def ChangeOfDerivations : Prop := forallFieldPlaces fun Ψ _ _ s W => ∀ (τ : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) (ρ δ : ℝ≥0), isValueCompatible s W → ρ < 1 → 0 < δ →
  (∀ f, W (τ f - f) ≤ ρ * W f) → ∃ n₀, ∀ n ≥ n₀, ∀ f, W ((τ ^ s.p ^ n) f - f) ≤ δ * W f

def GenericPointGroup.AdmitsContractingTranslation (G : GenericPointGroup F) (s : FinitePlace5) (g : ℕ) (w₀ : Valuation Ω ℝ≥0) (h : G.P Ω) : Prop :=
  ∃ (Ψ : Type) (_ : Field Ψ) (_ : Algebra AlgebraicNumbers3 Ψ) (W : Valuation Ψ ℝ≥0) (c : F →ₐ[AlgebraicNumbers3] Ψ) (e : Ω →ₐ[AlgebraicNumbers3] Ψ)
    (τ : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) (ρ : ℝ≥0), isValueCompatible s W ∧ segmentPoint W e = w₀ ∧ PreservesOrthonormality s W c e ∧ hasSharpFrame s g (segmentPoint W c) ∧
    (∀ y, τ (e y) = e y) ∧ G.pt ((τ : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp c) = G.pt c + G.map e h ∧ ρ < 1 ∧ ∀ f, W (τ f - f) ≤ ρ * W f

def PointDifferenceCriterion : Prop := forallGroupLevels fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers3 Ω] (w₀ : Valuation Ω ℝ≥0)
  (u u' : F →ₐ[AlgebraicNumbers3] Ω) (x : Valuation F ℝ≥0), isValueCompatible s w₀ → segmentPoint w₀ u' = segmentPoint w₀ u → hasSharpFrame s g (segmentPoint w₀ u) →
  hasSharpFrame s g x → (∀ f, w₀ (u f) ≤ 1 → w₀ (u' f - u f) < 1) → (G.forallSumTriples fun _ _ _ a b c => ∀ w, IsLocallyDiscreteExtension s w →
    PreservesOrthonormality s w a b → segmentPoint w a = segmentPoint w₀ u → segmentPoint w b = x → PreservesOrthonormality s w c a ∧ hasSharpFrame s g (segmentPoint w c)) →
      G.AdmitsContractingTranslation s g w₀ (G.pt u' - G.pt u)

def ContractingTranslationDependence : Prop := forallGroupLevels fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers3 Ω] (w₀ : Valuation Ω ℝ≥0)
  (a a' : F →ₐ[AlgebraicNumbers3] Ω) (ν : F →ₐ[AlgebraicNumbers3] F) (m : ℕ) (η : Valuation F ℝ≥0), 0 < m →
  G.pt ν = s.p ^ m • G.pt (AlgHom.id AlgebraicNumbers3 F) → segmentPoint η ν = η → hasSharpFrame s g η → segmentPoint w₀ a = η → segmentPoint w₀ a' = η →
    G.AdmitsContractingTranslation s g w₀ (G.pt a' - G.pt a) → ∀ f, ¬isGaussUnitVia a w₀ ![a' f]

def InvariantValuationTripleFormBound : Prop := forallGroupLevels fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) (ν : F →ₐ[AlgebraicNumbers3] F) (m : ℕ) η (t : ℝ≥0),
  G.IsTranslationInvariantUpToSign φ x → localFormNorm s φ x < ⊤ → 0 < m → G.pt ν = s.p ^ m • G.pt (AlgHom.id AlgebraicNumbers3 F) → segmentPoint η ν = η →
    isFormNormAt s η (tripleForm AlgebraicNumbers3 φ x) t → localFormNorm s φ x ≤ t

def finiteExtensionsStatement : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]
  (u : Valuation E ℝ≥0), {v : Valuation F ℝ≥0 | v.comap (algebraMap E F) = u}.Finite

end ArithmeticCore.AbelianHeights2.Semistable2
