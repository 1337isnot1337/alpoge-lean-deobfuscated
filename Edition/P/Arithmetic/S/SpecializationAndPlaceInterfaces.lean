/- Reading edition
Defines regular point presentations, places compatible with points over smaller fields,
and Prop interfaces for extending points to places, finite fields of definition,
integrality transfer and a dense weighted example.
-/

import P.Arithmetic.W.WeightedFormsProofInterfaces

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 NumberField Module Height IntermediateField

namespace ArithmeticCore.PluriformRegularity

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def IsRegularPointPresentation (X : ImportedModel L K) (n : ℕ) (y : Fin (X.M + 1) → L) : Prop := ∃ (b : _) (σ : Fin n → Fin (X.M + 1)), y b ≠ 0 ∧
  ∀ i, ∃ (s : MvPolynomial (Fin (X.M + 1)) L) (r : Fin n → MvPolynomial (Fin (X.M + 1)) L),
    aeval (fun a => y a / y b) s ≠ 0 ∧
      aeval (fun a => X.x a / X.x b) (s * (.X i - C (y i / y b)) - ∑ j, r j * (.X (σ j) - C (y (σ j) / y b))) = 0

def coordinateSubfield (X : ImportedModel L K) (F : Type) [Field F] [Algebra F L] : Subfield K :=
  Subfield.closure (Set.range (algebraMap L K ∘ algebraMap F L) ∪ Set.range X.x)

def IsPlaceOverPoint (X : ImportedModel L K) {F : Type} [Field F] [Algebra F L] (A : Subring K) (φ : A →+* F)
    (y : Fin (X.M + 1) → F) : Prop := (∀ a ∈ coordinateSubfield X F, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0) ∧
  ∀ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e → H.IsHomogeneous e →
    aeval (algebraMap F L ∘ y) H ≠ 0 → aeval X.x G / aeval X.x H ∈ coordinateSubfield X F → ∃ h : aeval X.x G / aeval X.x H ∈ A,
      algebraMap F L (φ ⟨_, h⟩) = aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H

def RegularLocalPlaceExists : Prop := ∀ (n : ℕ) (F R : Type) [Field F] [CharZero F] [CommRing R] [IsNoetherianRing R] [Algebra F R]
  (ev : R →ₐ[F] F) (t : Fin n → R) (D : Fin n → Derivation F R R), (∀ a, ev a ≠ 0 → IsUnit a) →
  (∀ a, ev a = 0 ↔ a ∈ Ideal.span (Set.range t)) → (∀ a i, D a (t i) = if a = i then 1 else 0) → IsDomain R ∧
    ∀ (K : Type) [Field K] [Algebra R K] [IsFractionRing R K], ∃ (A : Subring K) (φ : A →+* F),
      (∀ a, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0) ∧ ∀ a, ∃ h : algebraMap R K a ∈ A, φ ⟨_, h⟩ = ev a

def AffineRelationSpecialization : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ImportedModel L K) (y : Fin (X.M + 1) → L) b
  (P : MvPolynomial (Fin (X.M + 1)) L), IsProjectivePoint X y → y b ≠ 0 → aeval (fun a => X.x a / X.x b) P = 0 →
    aeval (fun a => y a / y b) P = 0

def ModelPointLocalParameters : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (n : ℕ)
  (y : Fin (X.M + 1) → L), HasTrdeg2 L K n → IsSmoothModel X → IsProjectivePoint X y → IsRegularPointPresentation X n y

def PointExtendsToPlace : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (n : ℕ)
  (y : Fin (X.M + 1) → L), HasTrdeg2 L K n → IsProjectivePoint X y → IsRegularPointPresentation X n y → ∃ (A : Subring K) (φ : A →+* L),
    (∀ a, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0) ∧ ∀ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e →
      H.IsHomogeneous e → aeval y H ≠ 0 → ∃ h : aeval X.x G / aeval X.x H ∈ A, φ ⟨_, h⟩ = aeval y G / aeval y H

def RelationsDefinedOverFinite : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (N : ℕ) (x : Fin N → K), ∃ A : Finset L,
  ∀ (F : Type) [Field F] [Algebra F L], (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) → ∀ (φ : L →ₗ[F] F)
    (G : MvPolynomial (Fin N) L) (G' : MvPolynomial (Fin N) F), (∀ d, G'.coeff d = φ (G.coeff d)) → aeval x G = 0 →
      aeval x (MvPolynomial.map (algebraMap F L) G') = 0

def PlacesOverDefinedPoints : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K), IsSmoothModel X →
  ∃ A : Finset L, ∀ (F : Type) [Field F] [Algebra F L], (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) →
    ∀ y : Fin (X.M + 1) → F, IsProjectivePoint X (algebraMap F L ∘ y) → ∃ (B : Subring K) (φ : B →+* F), IsPlaceOverPoint X B φ y

def FiniteDescentOfAdjoinAndAlgebraicity : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (s : Set K) (T : Finset K), ∃ A : Finset L,
  ∀ (k : Type) [Field k] [Algebra k L] [Algebra k K] [IsScalarTower k L K], (∀ a ∈ A, a ∈ Set.range (algebraMap k L)) →
    ∀ a ∈ T, (a ∈ adjoin L s → a ∈ adjoin k s) ∧ (IsAlgebraic (adjoin L s) a → IsAlgebraic (adjoin k s) a)

def ImageCoordinatesSpecialize : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ImportedModel L K) (E : IntermediateField L K)
  (Y : ImportedModel L E) (G₀ : Finset E), ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [Algebra F L] (A : Subring K) (φ : A →+* F) (y : Fin (X.M + 1) → F) (Q : Fin (Y.M + 1) → L),
      IsProjectivePoint X (algebraMap F L ∘ y) → IsPlaceOverPoint X A φ y → HasHomogeneousImage X Y y Q → aeval Q G ≠ 0 → Q 0 ≠ 0 ∧
        (∀ a ∈ G₀, (a : K) ∈ coordinateSubfield X F → (a : K) ∈ A) ∧
          ∀ i, (Y.x i : K) ∈ coordinateSubfield X F → ∃ h : (Y.x i : K) ∈ A, Q i = Q 0 * algebraMap F L (φ ⟨_, h⟩)

def SIntegralImpliesTIntegral : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F)), ∃ T : Finset F,
  ∑ c ∈ T, logHeight₁ c ≤ finrank ℚ F * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ∧
    ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [Algebra F L] (X : ImportedModel L K) (Δ : WeightedEquationSystem X) y,
      IsSIntegralWeightedPoint Δ S y → IsTIntegralWeightedPoint Δ T y

def BoundedFormsImageFinite : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K)
  (Δ : WeightedEquationSystem X) (p m : ℕ) (E : IntermediateField L K) (Y : ImportedModel L E) (τ : Fin p → E) (f : Fin (p + 1) → E),
  IsSmoothModel X → HasTrdeg2 L E p → Δ.HasIndependentRegularPowers m (fun a => (τ a : K)) (fun i => (f i : K)) →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      FinitelyManyImagePoints X Y G {y | IsTIntegralWeightedPoint Δ T y}

def NonDensityOfConstrainedPoints : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ImportedModel L K) (E : IntermediateField L K)
  (Y : ImportedModel L E) (p g : ℕ) (G : MvPolynomial (Fin (Y.M + 1)) L) (F : Type) [Field F] [Algebra F L]
  (P : Set (Fin (X.M + 1) → F)), 0 < p → HasTrdeg2 L E p → G.IsHomogeneous g → aeval Y.x G ≠ 0 → FinitelyManyImagePoints X Y G P →
    ¬ IsDense X P

def DensePointsTransfer : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X X' : ImportedModel L K) (F : Type)
  [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
  IsDense X {y : Fin (X.M + 1) → F | IsProjectivePoint X (algebraMap F L ∘ y)} → ∃ F' : IntermediateField ℚ L,
    (⊤ : IntermediateField ℚ F').FG ∧ IsDense X' {y : Fin (X'.M + 1) → F' | IsProjectivePoint X' (algebraMap F' L ∘ y)}

def DenseWeightedExample : Prop := ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (X : ImportedModel ℚ K) (Δ : WeightedEquationSystem X),
  Δ.level = 2 ∧ (∀ j, Δ.weight j = 1) ∧ IsAdmissibleSystem Δ 1 ∧ ¬ NoWeightedBigSubfields Δ ∧
    IsDense X {y : Fin (X.M + 1) → ℚ | IsProjectivePoint X (algebraMap ℚ ℚ ∘ y)}

end ArithmeticCore.PluriformRegularity
