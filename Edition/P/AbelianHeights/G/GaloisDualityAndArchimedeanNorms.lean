/- Reading edition
Defines archimedean norms of top forms as infima over integral models, everywhere
regularity after scaling, and finite abelian Galois action data with dual subgroup pairs
and fixed fields. It states the related duality and comparison properties.
-/

module
public import P.AbelianHeights.N.NonArchimedeanTopFormNorms

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Module NumberField IsDedekindDomain Neron2
open scoped NNReal ENNReal nonZeroDivisors

def archimedeanFormNorm {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (σ : L →+* ℂ) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨅ (m : ImportedTopFormModel L F g) (_ : (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j), m.archSqNorm2 σ

section
variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ}

def HasPositiveFiniteArchNorms (φ : F) (x : Fin g → F) : Prop :=
  IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x ∧ φ ≠ 0 ∧ ∀ σ : AlgebraicNumbers3 →+* ℂ, 0 < archimedeanFormNorm σ φ x ∧ archimedeanFormNorm σ φ x < ⊤

def isEverywhereRegular (φ : F) (x : Fin g → F) : Prop := ∃ (c : AlgebraicNumbers3) (𝒮 : Finset (Finset F)), c ≠ 0 ∧
  (∀ O : ValuationSubring F, ∃ S ∈ 𝒮, ∀ a ∈ S, a ∈ O) ∧
    ∀ S ∈ 𝒮, RegularOn2 AlgebraicNumbers3 (S : Set F) (tripleForm AlgebraicNumbers3 (algebraMap AlgebraicNumbers3 F c * φ) x)
end

def IsScalarExtensionCompositum {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicNumbers3 F] (a : L →+* AlgebraicNumbers3)
    (ψ : K →+* F) : Prop := IsCompositum2 a (algebraMap L K) (algebraMap AlgebraicNumbers3 F) ψ

def FinitePlace5.RationalPairAbove (s : FinitePlace5) {L : Type} [Field L] [NumberField L] (a : L →+* AlgebraicNumbers3) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ c, s.v (a c) ≤ 1 ↔ w.valuation L c ≤ 1

structure ThetaGroup (E H : Type) [Field E] [Algebra AlgebraicNumbers3 E] [AddCommGroup H] where
  t : H → E ≃ₐ[AlgebraicNumbers3] E
  H₀ : AddSubgroup H
  r : H → E
  t_add2 : ∀ a b x, t (a + b) x = t a (t b x)
  faithful : ∀ a, (∀ x, t a x = x) → a = 0
  r_ne_zero : ∀ m, r m ≠ 0
  mulRel : ∀ m m', ∃ c : AlgebraicNumbers3, r (m + m') = c • (r m' * t m' (r m))
  const : ∀ l ∈ H₀, r l ∈ Set.range (algebraMap AlgebraicNumbers3 E)
  left : ∀ l ∈ H₀, (∀ m, t l (r m) = r m) → l = 0
  right : ∀ m, (∀ l ∈ H₀, t l (r m) = r m) → m ∈ H₀

namespace ThetaGroup
variable {E H : Type} [Field E] [Algebra AlgebraicNumbers3 E] [AddCommGroup H] (Θ : ThetaGroup E H)

def isDualPair (G G' : AddSubgroup H) : Prop := G ≤ Θ.H₀ ∧ ∀ m, m ∈ G' ↔ ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m

def isFixedFieldOf (G : AddSubgroup H) {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] (j : F →ₐ[AlgebraicNumbers3] E) : Prop :=
  ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x

def IsLaw2 {Φ : Type} [Field Φ] [Algebra AlgebraicNumbers3 Φ] (i₁ i₂ μ : E →ₐ[AlgebraicNumbers3] Φ) : Prop :=
  isCompositumPair i₁ i₂ ∧ ∀ (τ : Φ ≃ₐ[AlgebraicNumbers3] Φ) a b, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
    ∀ x, τ (μ x) = μ (Θ.t (a + b) x)

def hasLaw : Prop := ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra AlgebraicNumbers3 Φ) (i₁ i₂ μ : E →ₐ[AlgebraicNumbers3] Φ), Θ.IsLaw2 i₁ i₂ μ
end ThetaGroup

def forallActionData (P : ∀ (E H : Type) [Field E] [Algebra AlgebraicNumbers3 E] [AddCommGroup H], ThetaGroup E H → Prop) : Prop :=
  ∀ (E H : Type) [Field E] [Algebra AlgebraicNumbers3 E] [AddCommGroup H] [Finite H] (Θ : ThetaGroup E H), P E H Θ

def forallNumberFieldModels (P : ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicNumbers3 F],
    (L →+* AlgebraicNumbers3) → (K →+* F) → Prop) : Prop := ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  [Field F] [Algebra AlgebraicNumbers3 F] (a : L →+* AlgebraicNumbers3) (ψ : K →+* F), IsScalarExtensionCompositum a ψ → P L K F a ψ

def forallIndependentProducts (P : ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra AlgebraicNumbers3 (E j)] (F : Type)
    [Field F] [Algebra AlgebraicNumbers3 F] (g G : ℕ), (∀ j, E j) → (∀ j, Fin g → E j) → F → (Fin G → F) → Prop) : Prop :=
  ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra AlgebraicNumbers3 (E j)] (F : Type) [Field F]
    [Algebra AlgebraicNumbers3 F] (i : ∀ j, E j →ₐ[AlgebraicNumbers3] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (φ : ∀ j, E j) (x : ∀ j, Fin g → E j),
    AreLinearlyDisjointEmbeddings i → IntermediateField.adjoin AlgebraicNumbers3 (⋃ j, Set.range (i j)) = ⊤ → (∀ j, IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (x j)) →
    (∀ j, φ j ≠ 0) → P J E F g G φ x (∏ j, i j (φ j)) fun n => i _ (x (e n).1 (e n).2)

def forallMultiplierPlaces {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : ImportedTopFormModel L K g)
    (Q : ∀ (L' : Type) [Field L'] [NumberField L'], (L →+* L') → HeightOneSpectrum (𝓞 L') → L' → Prop) : Prop :=
  Eventually2 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w',
      ∀ c ∈ smoothMultipliers2 L' (𝓞 L') (m.formIn2 L' K'), Q L' j w' c

def DualSubgroupProperties : Prop := forallActionData fun _ H _ _ _ Θ => (∀ G ≤ Θ.H₀, ∃ G', Θ.isDualPair G G') ∧ Θ.isDualPair Θ.H₀ Θ.H₀ ∧
  (∀ G G', Θ.isDualPair G G' → Θ.H₀ ≤ G' ∧ Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G) ∧
  ∀ (G₀ G₁ G₀' subgroupOne : AddSubgroup H) (l : ℕ), Θ.isDualPair G₀ G₀' → Θ.isDualPair G₁ subgroupOne → G₀ ≤ G₁ → l.Prime →
    G₀.relIndex G₁ = l → subgroupOne ≤ G₀' ∧ subgroupOne.relIndex G₀' = l ∧ ∃ a ∈ G₁, ∃ b ∈ G₀', ∃ ζ : AlgebraicNumbers3, IsPrimitiveRoot ζ l ∧
      Θ.t a (Θ.r b) = ζ • Θ.r b

def GaloisCorrespondence : Prop := forallActionData fun E H _ _ _ Θ =>
  (∀ G, ∃ F : IntermediateField AlgebraicNumbers3 E, Θ.isFixedFieldOf G F.val) ∧ forallTowers fun F' F _ _ _ _ _ _ =>
    ∀ (G G' : AddSubgroup H) (j : F →ₐ[AlgebraicNumbers3] E) (j' : F' →ₐ[AlgebraicNumbers3] E), G ≤ G' → Θ.isFixedFieldOf G j → Θ.isFixedFieldOf G' j' →
      (∀ x, j (algebraMap F' F x) = j' x) → FiniteDimensional F' F ∧ finrank F' F = G.relIndex G' ∧
        ∀ a ∈ G', ∃ σ : F ≃ₐ[F'] F, ∀ x, j (σ x) = Θ.t a (j x)

def CompositumAutomorphisms : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra AlgebraicNumbers3 F₁] [Algebra AlgebraicNumbers3 F₂]
  [Algebra AlgebraicNumbers3 F] (i₁ : F₁ →ₐ[AlgebraicNumbers3] F) (i₂ : F₂ →ₐ[AlgebraicNumbers3] F), isCompositumPair i₁ i₂ →
    ∀ (σ₁ : F₁ ≃ₐ[AlgebraicNumbers3] F₁) (σ₂ : F₂ ≃ₐ[AlgebraicNumbers3] F₂),
      ∃! τ : F ≃ₐ[AlgebraicNumbers3] F, (∀ x, τ (i₁ x) = i₁ (σ₁ x)) ∧ ∀ x, τ (i₂ x) = i₂ (σ₂ x)

def FieldDescentFromHeights : Prop := forallActionData fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra AlgebraicNumbers3 Φ]
  (i₁ i₂ : E →ₐ[AlgebraicNumbers3] Φ) (G G' : AddSubgroup H) (y : Φ), isCompositumPair i₁ i₂ → (∀ (τ : Φ ≃ₐ[AlgebraicNumbers3] Φ), ∀ a ∈ G, ∀ b ∈ G',
    (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y) →
    y ∈ IntermediateField.adjoin AlgebraicNumbers3 (i₁ '' {x | ∀ a ∈ G, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ G', Θ.t b x = x})

def TranslationHeightComparison : Prop := forallActionData fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra AlgebraicNumbers3 Φ]
  (i₁ i₂ μ : E →ₐ[AlgebraicNumbers3] Φ) (G G' : AddSubgroup H), Θ.IsLaw2 i₁ i₂ μ → Θ.isDualPair G G' → ∃ β : Φ, β ≠ 0 ∧
    ∀ (τ : Φ ≃ₐ[AlgebraicNumbers3] Φ), ∀ a ∈ G, ∀ b ∈ G', (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
      τ β * μ (Θ.r b) = β * i₂ (Θ.r b)

def DualPairCompositum : Prop := forallActionData fun E H _ _ _ Θ => Θ.hasLaw → ∀ (F₁ F₂ : Type) [Field F₁] [Field F₂]
  [Algebra AlgebraicNumbers3 F₁] [Algebra AlgebraicNumbers3 F₂] (j₁ : F₁ →ₐ[AlgebraicNumbers3] E) (j₂ : F₂ →ₐ[AlgebraicNumbers3] E) (G₀ G₁ G₀' subgroupOne : AddSubgroup H)
  (a b : H) (ζ : AlgebraicNumbers3) (σ₁ : F₁ ≃ₐ[AlgebraicNumbers3] F₁) (σ₂ : F₂ ≃ₐ[AlgebraicNumbers3] F₂), Θ.isDualPair G₀ G₀' → Θ.isDualPair G₁ subgroupOne → G₀ ≤ G₁ →
  a ∈ G₁ → b ∈ G₀' → Θ.t a (Θ.r b) = ζ • Θ.r b → Θ.isFixedFieldOf G₀ j₁ → Θ.isFixedFieldOf subgroupOne j₂ →
  (∀ x, j₁ (σ₁ x) = Θ.t a (j₁ x)) → (∀ x, j₂ (σ₂ x) = Θ.t b (j₂ x)) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicNumbers3 F) (i₁ : F₁ →ₐ[AlgebraicNumbers3] F) (i₂ : F₂ →ₐ[AlgebraicNumbers3] F) (σ τ : F ≃ₐ[AlgebraicNumbers3] F)
      (y : F), isCompositumPair i₁ i₂ ∧ (∀ x, σ (i₁ x) = i₁ (σ₁ x)) ∧ (∀ x, σ (i₂ x) = i₂ x) ∧ (∀ x, τ (i₁ x) = i₁ x) ∧
      (∀ x, τ (i₂ x) = i₂ (σ₂ x)) ∧ y ≠ 0 ∧ σ (τ y) * y = algebraMap AlgebraicNumbers3 F ζ * (σ y * τ y)

def RelativeIndexNormInequality : Prop := forallActionData fun E H _ _ _ Θ => Θ.hasLaw → forallTowers fun F' F _ _ _ _ _ _ =>
  ∀ (G G' : AddSubgroup H) (j : F →ₐ[AlgebraicNumbers3] E) (j' : F' →ₐ[AlgebraicNumbers3] E) (s : FinitePlace5) (g : ℕ) (φ : F') (x : Fin g → F'),
    Θ.isDualPair G G' → Θ.isFixedFieldOf G j → Θ.isFixedFieldOf G' j' → (∀ y, j (algebraMap F' F y) = j' y) →
      s.v (G.relIndex Θ.H₀) * localFormNorm s φ x ≤ localFormNorm s (algebraMap F' F φ) (algebraMap F' F ∘ x)

def ModelNormCompat : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ),
  (∀ m : ImportedTopFormModel L F g, IsFiniteTranscendenceBasis2 L (fun j => (m.coord j : F)) ∧
    ∀ σ, archimedeanFormNorm σ (m.coeff : F) (fun j => (m.coord j : F)) = m.archSqNorm2 σ) ∧
  ∀ (φ : F) (x : Fin g → F), IsFiniteTranscendenceBasis2 L x → φ ≠ 0 →
    (∃ m : ImportedTopFormModel L F g, (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j) ∧
    ∀ (σ : L →+* ℂ) (c : L), c ≠ 0 → archimedeanFormNorm σ (algebraMap L F c * φ) x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * archimedeanFormNorm σ φ x

def ModelNormBaseChange : Prop := forallTowers fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (φ : E) (x : Fin g → E),
  FiniteDimensional E F → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x → φ ≠ 0 → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (algebraMap E F ∘ x) ∧ ∀ σ : AlgebraicNumbers3 →+* ℂ,
    archimedeanFormNorm σ (algebraMap E F φ) (algebraMap E F ∘ x) = finrank E F * archimedeanFormNorm σ φ x

def ProductIndependence : Prop := forallIndependentProducts fun _ _ _ _ _ _ _ _ _ _ _ _ _ y => IsFiniteTranscendenceBasis2 AlgebraicNumbers3 y

def ProductModel : Prop := forallIndependentProducts fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => ∀ σ : AlgebraicNumbers3 →+* ℂ,
  (∀ j, archimedeanFormNorm σ (φ j) (x j) < ⊤) → archimedeanFormNorm σ ψ y = ∏ j, archimedeanFormNorm σ (φ j) (x j)

def CompositumDescent : Prop := forallNumberFieldModels fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K),
  (IsFiniteTranscendenceBasis2 L x ↔ IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (ψ ∘ x)) ∧ (IsFiniteTranscendenceBasis2 L x → φ ≠ 0 → ∀ σ : AlgebraicNumbers3 →+* ℂ,
    archimedeanFormNorm σ (ψ φ) (ψ ∘ x) = archimedeanFormNorm (σ.comp a) φ x)

def EverywhereRegularClosure : Prop := (∀ (E F : Type) [Field E] [Field F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 F] (i : E →ₐ[AlgebraicNumbers3] F) (g : ℕ)
  (φ : E) (x : Fin g → E) (φ' : F) (x' : Fin g → F) (c : AlgebraicNumbers3), isEverywhereRegular φ x →
    tripleForm AlgebraicNumbers3 φ' x' = tripleForm AlgebraicNumbers3 (algebraMap AlgebraicNumbers3 F c * i φ) (i ∘ x) → isEverywhereRegular φ' x') ∧
  forallIndependentProducts fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => (∀ j, isEverywhereRegular (φ j) (x j)) → isEverywhereRegular ψ y

def AlgebraicValuationBasics : Prop := ∀ (L : Type) [Field L] [NumberField L] (a : L →+* AlgebraicNumbers3),
  (∀ w, ∃ s : FinitePlace5, s.RationalPairAbove a w) ∧ (∀ s : FinitePlace5, ∃ w, s.RationalPairAbove a w) ∧ (∀ σ : L →+* ℂ, ∃ τ : AlgebraicNumbers3 →+* ℂ, τ.comp a = σ) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L'), ∃ a' : L' →+* AlgebraicNumbers3, a'.comp b = a

def BaseChangeCompositum : Prop := forallNumberFieldModels fun L K F _ _ _ _ _ _ a ψ =>
  (∀ (S : Finset F) (C : Finset AlgebraicNumbers3), ∃ L₁ : IntermediateField ℚ AlgebraicNumbers3, FiniteDimensional ℚ L₁ ∧ (C : Set AlgebraicNumbers3) ⊆ L₁ ∧
    Set.range a ⊆ L₁ ∧ (S : Set F) ⊆ Subfield.closure (Set.range ψ ∪ algebraMap AlgebraicNumbers3 F '' L₁)) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L') (a' : L' →+* AlgebraicNumbers3), a'.comp b = a →
    (∃ (K' : Type) (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K'),
      IsCompositum2 b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) ∧
    ∀ (K' : Type) [Field K'] [Algebra L' K'] [Algebra K K'],
      IsCompositum2 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') → ∃ ψ' : K' →+* F, IsScalarExtensionCompositum a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧
        ψ'.fieldRange = Subfield.closure (Set.range ψ ∪ algebraMap AlgebraicNumbers3 F '' Set.range a')

def ExistsAbovePlace : Prop := forallNumberFieldModels fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : FinitePlace5) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K), s.RationalPairAbove a w → IsSmoothFrameAbove w O T → IsFiniteTranscendenceBasis2 L T →
    ∃ v : Valuation F ℝ≥0, IsLocallyDiscreteExtension s v ∧ IsBoundedDifferentialFrame v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def ExistsBelowPlace : Prop := forallNumberFieldModels fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : FinitePlace5) (v : Valuation F ℝ≥0)
  (T : Fin g → F) (φ : F), IsSharpFrame s v T → ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K')
    (_ : Algebra L' K') (_ : Algebra K K') (b : L →+* L') (a' : L' →+* AlgebraicNumbers3) (ψ' : K' →+* F) (w' : _)
    (O : Subalgebra (𝓞 L') K') (T' : Fin g → K') (φ' : K'),
    IsCompositum2 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ IsScalarExtensionCompositum a' ψ' ∧
      ψ'.comp (algebraMap K K') = ψ ∧ s.RationalPairAbove a' w' ∧ IsSmoothFrameAbove w' O T' ∧ ψ' ∘ T' = T ∧ ψ' φ' = φ ∧
      ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1

def FormIdealOrderBound : Prop := forallNumberFieldModels fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K)
  (I : FractionalIdeal (𝓞 L)⁰ L), IsFiniteTranscendenceBasis2 L x → I ≠ 0 → (I : Set L) = smoothMultipliers2 L (𝓞 L) (tripleForm L φ x) →
    ∀ s : FinitePlace5, ∃ c ∈ I, 1 ≤ s.v (a c) * localFormNorm s (ψ φ) (ψ ∘ x)

def IntegralModelDescent : Prop := forallNumberFieldModels fun L K _ _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (m : ImportedTopFormModel L K g),
  ∃ S : Finset (HeightOneSpectrum (𝓞 L)), forallMultiplierPlaces m fun L' _ _ j w' c =>
    (∀ w ∈ S, ¬@IsAbovePlace2 L L' _ _ _ _ j.toAlgebra w w') → w'.valuation L' c ≤ 1

def LocalChartIntegrality : Prop := forallNumberFieldModels fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : ImportedTopFormModel L K g) (s : FinitePlace5) w
  (n : ℕ) (d : L), s.RationalPairAbove a w → 1 < s.v (a d) * localFormNorm s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ n → 0 < n →
    forallMultiplierPlaces m fun L' _ _ j w' c =>
      @IsAbovePlace2 L L' _ _ _ _ j.toAlgebra w w' → w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)

def FractionalIdealPowerBound : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : ImportedTopFormModel L K g) (J : FractionalIdeal (𝓞 L)⁰ L) (n : ℕ), J ≠ 0 → 0 < n → formIdealNonzero m →
  (forallMultiplierPlaces m fun L' _ _ j w' c => ∃ d ∈ J, w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)) →
    formIdealHeightBound m (-(Real.log (FractionalIdeal.absNorm J) / n +
      ∑ σ : L →+* ℂ, Real.log (m.archSqNorm2 σ).toReal / 2) / finrank ℚ L)

def LocalPowerBound : Prop := forallNumberFieldModels fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : ImportedTopFormModel L K g)
  (J : FractionalIdeal (𝓞 L)⁰ L) (r : ℕ), J ≠ 0 → 0 < r → formIdealNonzero m →
  (∀ s : FinitePlace5, ∃ d ∈ J, 1 ≤ s.v (a d) * localFormNorm s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    formIdealHeightBound m (-(Real.log (FractionalIdeal.absNorm J) / r +
      ∑ σ : L →+* ℂ, Real.log (m.archSqNorm2 σ).toReal / 2) / finrank ℚ L + 1)

def HeightComparison3 : Prop := forallNumberFieldModels fun K E _ _ _ _ _ _ _ a ψ => forallNumberFieldModels fun L E' _ _ _ _ _ _ _ b ψ' =>
  ∀ (g g' r : ℕ) (m : ImportedTopFormModel K E g) (m' : ImportedTopFormModel L E' g') (c : AlgebraicNumbers3) (H : ℝ), 0 < r → c ≠ 0 → m.Regular2 →
    m'.Regular2 → formIdealNonzero m → (∀ s : FinitePlace5, s.v c * localFormNorm s (ψ' m'.coeff) (fun j => ψ' (m'.coord j)) ≤
      localFormNorm s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    (∀ σ : AlgebraicNumbers3 →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * m'.archSqNorm2 (σ.comp b) ≤ m.archSqNorm2 (σ.comp a) ^ r) →
      formIdealHeightBound m' H → formIdealHeightBound m (H / r + 1)

def RegularBaseChange : Prop := forallNumberFieldModels fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : ImportedTopFormModel L K g),
  isEverywhereRegular (ψ m.coeff) (fun j => ψ (m.coord j)) → formIdealNonzero m

end ArithmeticCore.AbelianHeights2.Dual
