/- Reading edition
Defines places over the algebraic closure of ℚ, integral frames and sharp frames for top
differential forms, and the local norm of φ·dx1∧…∧dx_g as a supremum. It also states
scaling, product and prime-extension properties.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

abbrev AlgebraicNumbers3 : Type := AlgebraicClosure ℚ

structure FinitePlace5 where
  v : Valuation AlgebraicNumbers3 ℝ≥0
  p : ℕ
  prime : p.Prime
  lt : v p < 1

section Base
variable (L : Type) {F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

def tripleForm (φ : F) (x : Fin g → F) : ⋀[F]^g Ω[F⁄L] :=
  φ • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D L F (x i)

def IsFiniteTranscendenceBasis2 (x : Fin g → F) : Prop := AlgebraicIndependent L x ∧ FiniteDimensional (adjoin L (Set.range x)) F

def IsUnramifiedPrimitiveElement (v : Valuation F ℝ≥0) (y : F) : Prop := IsIntegral L y ∧ L⟮y⟯ = ⊤ ∧
  (∀ i, v (algebraMap L F ((minpoly L y).coeff i)) ≤ 1) ∧ v (aeval y (derivative (minpoly L y))) = 1

variable {L}
def IsGaussValuation (u : Valuation L ℝ≥0) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop :=
  ∀ P : MvPolynomial (Fin g) L, v (MvPolynomial.aeval T P) = P.support.sup fun d => u (P.coeff d)

def HasSeparableResidueRelations (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop := ∀ x, v x ≤ 1 → ∃ q : F[X],
  (∀ i, q.coeff i ∈ Subfield.closure (Set.range T) ∧ v (q.coeff i) ≤ 1) ∧ v (q.eval x) < 1 ∧
    v (q.derivative.eval x) = 1
end Base

variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ}

structure IsLocallyDiscreteExtension (s : FinitePlace5) (v : Valuation F ℝ≥0) : Prop where
  const : ∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c
  level : ∀ S : Finset F, ∃ (K : Subfield F) (π : AlgebraicNumbers3), (S : Set F) ⊆ K ∧ algebraMap AlgebraicNumbers3 F π ∈ K ∧ π ≠ 0 ∧
    s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

structure IsBoundedDifferentialFrame (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  basis : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T
  mem : ∀ i, v (T i) ≤ 1
  span : ∀ f, v f ≤ 1 → ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D AlgebraicNumbers3 F f = ∑ i, a i • KaehlerDifferential.D AlgebraicNumbers3 F (T i)

structure IsSharpFrame (s : FinitePlace5) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  place : IsLocallyDiscreteExtension s v
  frame : IsBoundedDifferentialFrame v T
  auxiliaryValue2 : IsGaussValuation s.v v T
  unitLift : HasSeparableResidueRelations v T
  etale : ∃ y, IsUnramifiedPrimitiveElement (adjoin AlgebraicNumbers3 (Set.range T)) v y

def isFormNormAt (s : FinitePlace5) (v : Valuation F ℝ≥0) (ω : ⋀[F]^g Ω[F⁄AlgebraicNumbers3]) (t : ℝ≥0) : Prop :=
  IsLocallyDiscreteExtension s v ∧ ∃ T ψ, IsBoundedDifferentialFrame v T ∧ ω = tripleForm AlgebraicNumbers3 ψ T ∧ v ψ = t

def localFormNorm (s : FinitePlace5) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨆ (v : Valuation F ℝ≥0) (t : ℝ≥0) (_ : isFormNormAt s v (tripleForm AlgebraicNumbers3 φ x) t), t

def isCompositumPair {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra AlgebraicNumbers3 F₁] [Algebra AlgebraicNumbers3 F₂] (i₁ : F₁ →ₐ[AlgebraicNumbers3] F)
    (i₂ : F₂ →ₐ[AlgebraicNumbers3] F) : Prop := IsCompositum2 (algebraMap AlgebraicNumbers3 F₂) (algebraMap AlgebraicNumbers3 F₁) (i₂ : F₂ →+* F) (i₁ : F₁ →+* F)

def AreLinearlyDisjointEmbeddings {J : Type} {E : J → Type} [∀ j, Field (E j)] [∀ j, Algebra AlgebraicNumbers3 (E j)] (i : ∀ j, E j →ₐ[AlgebraicNumbers3] F) :
    Prop := ∀ j (n : ℕ) (x : Fin n → E j), LinearIndependent AlgebraicNumbers3 x →
      LinearIndependent (adjoin AlgebraicNumbers3 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))) (i j ∘ x)

def forallFieldPlaces (P : ∀ (F : Type) [Field F] [Algebra AlgebraicNumbers3 F], FinitePlace5 → Valuation F ℝ≥0 → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] s v, P F s v

def forallTowers (P : ∀ (E F : Type) [Field E] [Field F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 F] [Algebra E F]
    [IsScalarTower AlgebraicNumbers3 E F], Prop) : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 F] [Algebra E F] [IsScalarTower AlgebraicNumbers3 E F], P E F

def TopFormBaseChange : Prop := ∀ (L F L' F' : Type) [Field L] [Field F] [Algebra L F] [Field L'] [Field F'] [Algebra L' F']
  [CharZero L] (a : L →+* L') (ψ : F →+* F') (g n : ℕ) (φ : Fin n → F) (x : Fin n → Fin g → F),
  ψ.comp (algebraMap L F) = (algebraMap L' F').comp a →
    (∑ j, tripleForm L (φ j) (x j) = 0 → ∑ j, tripleForm L' (ψ (φ j)) (ψ ∘ x j) = 0) ∧
    ((letI := a.toAlgebra; Algebra.IsAlgebraic L L') → (∃ T : Fin g → F, IsFiniteTranscendenceBasis2 L T) →
      ∑ j, tripleForm L' (ψ (φ j)) (ψ ∘ x j) = 0 → ∑ j, tripleForm L (φ j) (x j) = 0)

def TopFormCoordinates : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [CharZero L] (g : ℕ) (T : Fin g → F),
  (∀ (φ : F) (f : Fin g → F) (a : Matrix (Fin g) (Fin g) F), (∀ i, KaehlerDifferential.D L F (f i) =
    ∑ j, a i j • KaehlerDifferential.D L F (T j)) → tripleForm L φ f = tripleForm L (φ * a.det) T) ∧
  (AlgebraicIndependent L T ↔ tripleForm L 1 T ≠ 0) ∧
  (IsFiniteTranscendenceBasis2 L T → (∀ ω : ⋀[F]^g Ω[F⁄L], ∃! ψ, ω = tripleForm L ψ T) ∧
    (∀ T' : Fin g → F, AlgebraicIndependent L T' → IsFiniteTranscendenceBasis2 L T') ∧
    ∃ D : Fin g → Derivation L F F, ∀ f, KaehlerDifferential.D L F f = ∑ j, D j f • KaehlerDifferential.D L F (T j))

def DifferentialTransfer : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra AlgebraicNumbers3 (E j)]
  (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] (i : ∀ j, E j →ₐ[AlgebraicNumbers3] F) (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (φ ψ : ∀ j, E j) (x f : ∀ j, Fin g → E j), (∀ j, IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (x j)) →
  (∀ j, tripleForm AlgebraicNumbers3 (φ j) (x j) = tripleForm AlgebraicNumbers3 (ψ j) (f j)) →
    tripleForm AlgebraicNumbers3 (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) =
      tripleForm AlgebraicNumbers3 (∏ j, i j (ψ j)) fun n => i _ (f (e n).1 (e n).2)

def RealValuationExtension : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [Algebra.IsAlgebraic E F]
  (u : Valuation E ℝ≥0), ∃ v : Valuation F ℝ≥0, ∀ x, v (algebraMap E F x) = u x

def ValuationExtension9 : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L) (b : K →+* E)
  (c : L →+* F) (ψ : E →+* F) (u : Valuation L ℝ≥0) (w : Valuation E ℝ≥0), IsCompositum2 a b c ψ →
  (letI := a.toAlgebra; Algebra.IsAlgebraic K L) → (∀ x, u (a x) = w (b x)) →
    ∃ v : Valuation F ℝ≥0, (∀ x, v (c x) = u x) ∧ ∀ x, v (ψ x) = w x

def GaussValuationExtension : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (g : ℕ) (T : Fin g → F)
  (u : Valuation E ℝ≥0), AlgebraicIndependent E T → adjoin E (Set.range T) = ⊤ → ∃ v, IsGaussValuation u v T

def ScaledPointProperties : Prop := ∀ s : FinitePlace5, IsLocallyDiscreteExtension s s.v ∧
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) ∧
  (∀ t : ℝ≥0, t < 1 → ∃ c, t < s.v c ∧ s.v c < 1) ∧
  ∀ (l : ℕ) (ζ : AlgebraicNumbers3), l.Prime → IsPrimitiveRoot ζ l → s.v (ζ - 1) ^ (l - 1) = s.v l ∧ (l ≠ s.p → s.v l = 1)

def GaussValuationPlace : Prop := forallTowers fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (T : Fin g → F) s (u : Valuation E ℝ≥0)
  (v : Valuation F ℝ≥0), IsLocallyDiscreteExtension s u → adjoin E (Set.range T) = ⊤ → IsGaussValuation u v T → IsLocallyDiscreteExtension s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) E, (∀ d, u (a.coeff d) ≤ 1 ∧ u (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a

def SmoothPointUnitFactorization : Prop := forallTowers fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F),
  IsLocallyDiscreteExtension s (v.comap (algebraMap E F)) → IsUnramifiedPrimitiveElement E v y → IsLocallyDiscreteExtension s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧ v (algebraMap E F (b.coeff i)) ≤ 1) ∧
      v (aeval y b) = 1 ∧ x * aeval y b = aeval y a

def FrameCriteria : Prop := (forallTowers fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F) (g : ℕ) (T : Fin g → E),
  IsLocallyDiscreteExtension s (v.comap (algebraMap E F)) → IsUnramifiedPrimitiveElement E v y → IsBoundedDifferentialFrame (v.comap (algebraMap E F)) T →
    IsBoundedDifferentialFrame v (algebraMap E F ∘ T)) ∧ forallFieldPlaces fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
      adjoin AlgebraicNumbers3 (Set.range T) = ⊤ → IsGaussValuation s.v v T → IsBoundedDifferentialFrame v T

def GaussValuationFrame : Prop := forallFieldPlaces fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  IsLocallyDiscreteExtension s v → IsBoundedDifferentialFrame v T → IsGaussValuation s.v v T

def ResidueFieldReduction : Prop := forallFieldPlaces fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T → IsGaussValuation s.v v T → ∃ T' : Fin g → F, IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T' ∧ IsGaussValuation s.v v T' ∧ HasSeparableResidueRelations v T'

def EmbeddingSeparation : Prop := forallFieldPlaces fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  IsLocallyDiscreteExtension s v → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T → HasSeparableResidueRelations v T → ∃ y, IsUnramifiedPrimitiveElement (adjoin AlgebraicNumbers3 (Set.range T)) v y

def sharpWitnessExists : Prop := forallFieldPlaces fun F _ _ s v => ∀ g : ℕ,
  (∀ T : Fin g → F, IsLocallyDiscreteExtension s v → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T → IsGaussValuation s.v v T → ∃ T' : Fin g → F, IsSharpFrame s v T') ∧
  ∀ (ω : ⋀[F]^g Ω[F⁄AlgebraicNumbers3]) t, isFormNormAt s v ω t → (∃ T ψ, IsSharpFrame s v T ∧ ω = tripleForm AlgebraicNumbers3 ψ T ∧ v ψ = t) ∧
    ∀ (f : Fin g → F) φ, (∀ i, v (f i) ≤ 1) → ω = tripleForm AlgebraicNumbers3 φ f → t ≤ v φ

def IntegralSpecialization : Prop := forallFieldPlaces fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (S : Finset F) (c : AlgebraicNumbers3),
  IsSharpFrame s v T → (∀ r ∈ S, v r ≤ 1) → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation F ℝ≥0) (t : Fin g → AlgebraicNumbers3),
    IsLocallyDiscreteExtension s v' ∧ IsBoundedDifferentialFrame v' (fun i => (T i - algebraMap AlgebraicNumbers3 F (t i)) / algebraMap AlgebraicNumbers3 F c) ∧
      ∀ r ∈ S, ∃ a, s.v a ≤ 1 ∧ v' (r - algebraMap AlgebraicNumbers3 F a) ≤ s.v c

def WeightedSupportSystem : Prop := forallFieldPlaces fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (f : F) (ζ : AlgebraicNumbers3) (R : ℝ≥0),
  IsLocallyDiscreteExtension s v → HasSeparableResidueRelations v T → v f = 1 → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) ^ s.p < R → ∃ h, v h = 1 ∧
    (v (f / h ^ s.p - 1) ≤ R ∨ ∃ (c : AlgebraicNumbers3) (u : F), s.v (ζ - 1) < s.v c ∧ s.v c ≤ 1 ∧ v u ≤ 1 ∧
      f / h ^ s.p = 1 + algebraMap AlgebraicNumbers3 F c ^ s.p * u ∧ ∀ t, 1 ≤ v (u - t ^ s.p))

def DifferentialFrameExchange : Prop := forallFieldPlaces fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (u : F), IsSharpFrame s v T →
  v u ≤ 1 → (∀ t, 1 ≤ v (u - t ^ s.p)) → ∃ i, IsBoundedDifferentialFrame v (Function.update T i u)

def FrameLifting : Prop := forallTowers fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (g : ℕ) (T : Fin g → E) (i : Fin g)
  (z : F) (ζ c : AlgebraicNumbers3) (σ : F ≃ₐ[E] F), finrank E F = s.p → IsLocallyDiscreteExtension s (v.comap (algebraMap E F)) →
  IsBoundedDifferentialFrame (v.comap (algebraMap E F)) T → (∀ t : E, 1 ≤ v (algebraMap E F (T i - t ^ s.p))) → IsPrimitiveRoot ζ s.p →
  s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v z = 1 → z ^ s.p = 1 + algebraMap AlgebraicNumbers3 F c ^ s.p * algebraMap E F (T i) →
  σ z = algebraMap AlgebraicNumbers3 F ζ * z → IsLocallyDiscreteExtension s v ∧
    IsBoundedDifferentialFrame v (Function.update (algebraMap E F ∘ T) i ((z - 1) / algebraMap AlgebraicNumbers3 F c)) ∧
    ∀ x, v (σ x - x) * s.v c ≤ s.v (ζ - 1) * v x

def Lift : Prop := forallTowers fun E F _ _ _ _ _ _ => ∀ s (l g : ℕ) (φ : E) (x : Fin g → E) (σ : F ≃ₐ[E] F) (t : ℝ≥0),
  l.Prime → finrank E F = l → σ ≠ 1 → t < localFormNorm s φ x → ∃ (v : Valuation F ℝ≥0) (t' ρ : ℝ≥0),
    isFormNormAt s v (tripleForm AlgebraicNumbers3 (algebraMap E F φ) (algebraMap E F ∘ x)) t' ∧ t * ρ ^ (l - 1) ≤ t' ∧
      s.v l ≤ ρ ^ (l - 1) ∧ (ρ = 1 ∨ ρ < 1 ∧ ∀ y, v (σ y - y) ≤ ρ * v y)

def Compositum2 : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra AlgebraicNumbers3 F₁] [Algebra AlgebraicNumbers3 F₂]
  [Algebra AlgebraicNumbers3 F] (i₁ : F₁ →ₐ[AlgebraicNumbers3] F) (i₂ : F₂ →ₐ[AlgebraicNumbers3] F) s (v₁ : Valuation F₁ ℝ≥0) (v₂ : Valuation F₂ ℝ≥0) (g : ℕ)
  (T : Fin g → F₂), isCompositumPair i₁ i₂ → IsLocallyDiscreteExtension s v₁ → IsSharpFrame s v₂ T → ∃ v : Valuation F ℝ≥0, IsLocallyDiscreteExtension s v ∧
    (∀ x, v (i₁ x) = v₁ x) ∧ (∀ x, v (i₂ x) = v₂ x) ∧ ∀ x, v x ≤ 1 →
      ∃ a ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}),
      ∃ b ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}), v b = 1 ∧ x * b = a

def PrimeExtensionNormBound : Prop := forallTowers fun E F _ _ _ _ _ _ => ∀ (s : FinitePlace5) (l g : ℕ) (φ : E) (x : Fin g → E)
  (σ : F ≃ₐ[E] F), l.Prime → finrank E F = l → σ ≠ 1 →
    s.v l * localFormNorm s φ x ≤ localFormNorm s (algebraMap E F φ) (algebraMap E F ∘ x)

def CompositumLocalNorm : Prop := forallTowers fun E₁ F₁ _ _ _ _ _ _ => forallTowers fun E₂ F₂ _ _ _ _ _ _ =>
  ∀ (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] (i₁ : F₁ →ₐ[AlgebraicNumbers3] F) (i₂ : F₂ →ₐ[AlgebraicNumbers3] F) (s : FinitePlace5) (l g : ℕ) (φ₁ : E₁)
  (x₁ : Fin g → E₁) (φ₂ : E₂) (x₂ : Fin g → E₂) (σ₁ : F₁ ≃ₐ[E₁] F₁) (σ₂ : F₂ ≃ₐ[E₂] F₂) (σ τ : F ≃ₐ[AlgebraicNumbers3] F) (y : F)
  (ζ : AlgebraicNumbers3), l.Prime → finrank E₁ F₁ = l → finrank E₂ F₂ = l → isCompositumPair i₁ i₂ → (∀ a, σ (i₁ a) = i₁ (σ₁ a)) →
  (∀ a, σ (i₂ a) = i₂ a) → (∀ a, τ (i₁ a) = i₁ a) → (∀ a, τ (i₂ a) = i₂ (σ₂ a)) → y ≠ 0 → IsPrimitiveRoot ζ l →
  σ (τ y) * y = algebraMap AlgebraicNumbers3 F ζ * (σ y * τ y) → s.v l * (localFormNorm s φ₁ x₁ * localFormNorm s φ₂ x₂) ≤
    localFormNorm s (algebraMap E₁ F₁ φ₁) (algebraMap E₁ F₁ ∘ x₁) * localFormNorm s (algebraMap E₂ F₂ φ₂) (algebraMap E₂ F₂ ∘ x₂)

def GaussResidueTranscendence : Prop := forallTowers fun E F _ _ _ _ _ _ => ∀ (s : FinitePlace5) (v : Valuation F ℝ≥0) (g G : ℕ) (x : Fin g → E)
  (T : Fin G → F), IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T → IsGaussValuation s.v v T →
    ∃ T' : Fin g → E, IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T' ∧ IsGaussValuation s.v (v.comap (algebraMap E F)) T'

def ProductNormSubmultiplicative : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra AlgebraicNumbers3 (E j)]
  (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] (i : ∀ j, E j →ₐ[AlgebraicNumbers3] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (s : FinitePlace5)
  (φ : ∀ j, E j) (x : ∀ j, Fin g → E j), (∀ j, IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (x j)) →
    localFormNorm s (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) ≤ ∏ j, localFormNorm s (φ j) (x j)

def NormScalingInvariance : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 F] (s : FinitePlace5) (g : ℕ) (φ : E)
  (x : Fin g → E), (∀ c : AlgebraicNumbers3, c ≠ 0 → localFormNorm s (algebraMap AlgebraicNumbers3 E c * φ) x = s.v c * localFormNorm s φ x) ∧
    ∀ j : E ≃ₐ[AlgebraicNumbers3] F, localFormNorm s (j φ) (j ∘ x) = localFormNorm s φ x

end ArithmeticCore.AbelianHeights2.Dual
