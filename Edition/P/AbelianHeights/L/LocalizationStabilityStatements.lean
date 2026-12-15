/- Reading edition
States that principal opens are localizations and that charts, smoothness, frames,
relation ideals, graded forms, graded ranks and Jacobian coordinates behave well under
localization.
-/

module
public import P.AbelianHeights.T.TorusChartsAndBaseChange

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

def principalOpenLocalizes : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K], Function.Injective (algebraMap R K) →
    ∀ h : R, h ≠ 0 → IsLocalization.Away h (adjoinInverse K h) ∧ ∀ h', h' ∣ h → adjoinInverse K h' ≤ adjoinInverse K h

def chartLocalizationEquiv : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι),
    ∃ e : B ⊗[A] chart2 A y c ≃ₐ[B] chart2 B y c, ∀ t : chart2 A y c, (e ((1 : B) ⊗ₜ[A] t) : K) = t

def chartLocalizationProperties : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    (∀ c, Algebra.Smooth A (chart2 A y c) → Algebra.Smooth B (chart2 B y c)) ∧
    (∀ (L : Type) [CommRing L] [Algebra A L] [Algebra B L] [IsScalarTower A B L],
      oneIsNonzeroDivisor A L y → oneIsNonzeroDivisor B L y) ∧
    ∀ (L : Type) [CommRing L] (c : ι) (x : B →+* L) (e : chart2 A y c →+* L),
      (∀ a, e (algebraMap A _ a) = x (algebraMap A B a)) →
        ∃ e' : chart2 B y c →+* L, ∀ b, e' (algebraMap B _ b) = x b

def chartPropertiesFromEquiv : Prop := chartLocalizationEquiv → chartLocalizationProperties

def frameLocalizes : Prop :=
  ∀ (A B K ι ν : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (g : ℕ) (y : ι → K)
    (P : ChartDerivationData A ν g y), ∃ P' : ChartDerivationData B ν g y,
      (∀ j f, P'.deriv j f = P.deriv j f) ∧ P'.coordinates2 = P.coordinates2 ∧ P'.volume = P.volume ∧
      (∀ E, P'.minor E = algebraMap A B (P.minor E)) ∧ ∀ c, P.DerivationsDetectDifferentials c → P'.DerivationsDetectDifferentials c

def relationIdealLocalizes : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    coordinateRelationIdeal2 B y = baseChangeRelationIdeal A B y ∧ (HasHomogeneousRelations A y → HasHomogeneousRelations B y)

def gradedFormsLocalize : Prop :=
  ∀ (A B K ι J : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [Fintype J] (M : Submonoid A) [IsLocalization M B]
    (y : ι → K) (m : ℕ) (l : J → gradedPiece A y m →ₗ[A] A),
    (∃ s : J → gradedPiece A y m, ∀ t, t = ∑ j, l j t • s j) →
      ∃ l' : J → gradedPiece B y m →ₗ[B] B,
        (∀ j (t : K) (ht : t ∈ gradedPiece A y m), ∃ ht' : t ∈ gradedPiece B y m,
          l' j ⟨t, ht'⟩ = algebraMap A B (l j ⟨t, ht⟩)) ∧
        ∃ s : J → gradedPiece B y m, ∀ t, t = ∑ j, l' j t • s j

def gradedRankLocalizes : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [Finite ι] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (m r : ℕ),
    Function.Injective (algebraMap A K) → Function.Injective (algebraMap B K) →
    Module.finrank A (gradedPiece A y m) = r → Module.rank B (gradedPiece B y m) ≤ r

def jacobianCoordsLocalize : Prop :=
  ∀ (A B σ : Type) [CommRing A] [CommRing B] [Algebra A B] [Fintype σ] [DecidableEq σ]
    (M : Submonoid A) [IsLocalization M B] (f : σ → A) (W : A), JacobianCoordinates ℤ f W →
      Nonempty (JacobianCoordinates ℤ (fun i => algebraMap A B (f i)) (algebraMap A B W))

end ArithmeticCore.AbelianHeights2.LogChartPatching
