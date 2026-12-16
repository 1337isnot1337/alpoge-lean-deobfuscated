/- Reading edition
States the propositions reducing degeneracy of rational points on varieties of general
type to valuative regularity of pluricanonical forms, model existence, height one
localization, and absence of specialization homomorphisms.
-/

module
public import P.Vojta.P.ProjectiveModelsAndGeneralType

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open MvPolynomial Module StatementData

def ImportedBombieriLang : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ImportedProjVariety k) (n : ℕ), 0 < n →
    IsGeneralType2 k V.functionField2 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.PointsNotDense2 F

def ModelFormsNotDense : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ImportedProjVariety k) (n : ℕ), 0 < n →
    ∀ Y : ImportedModel k V.functionField2, Y.IsGeneralType3 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.PointsNotDense2 F

def HasValuativeForms (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop :=
  HasTrdeg2 k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm2 k K n m), IndependentRatios2 k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      IsRegularOn2 k n m (O : Set K) (ω i)

def ValuativeFormsNotDense : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ImportedProjVariety k) (n : ℕ), 0 < n →
    HasValuativeForms k V.functionField2 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.PointsNotDense2 F

def ValuationCoverByAlgebras : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ), HasTrdeg2 k K n →
    Nonempty (ImportedModel k K) → ∃ (J : ℕ) (A : Fin J → Subalgebra k K), (∀ j, IsRegularAffineChart n (A j)) ∧
      ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, ∀ a ∈ A j, (a : K) ∈ O

def TrdegOverRational : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    HasTrdeg2 k K n → HasTrdeg2 ℚ K n

def RationalDerivationBasis : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), HasTrdeg2 ℚ K n →
    Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def PluriFormEvaluation : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n m : ℕ)
    (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)), ∃ ev : PluriForm2 k K n m →ₗ[K] K,
      Function.Injective ev ∧ ∀ z : Fin m → Fin n → K,
        ev (PiTensorProduct.tprod K fun e => wedgeD2 k n (z e)) =
          ∏ e, (Matrix.of fun i j => shiftDerivation j (z e i)).det

def PairLogFormCriterion : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : P.K), (∀ b q, ∃ (t : ℕ) (c : Fin t → P.K)
    (z : Fin t → Fin m → Fin P.n → P.K), (∀ a, P.RegularAt2 b q (c a)) ∧
      (∀ a e i, P.RegularAt2 b q (z a e i)) ∧
        f = ∑ a, c a * ∏ e, (Matrix.of fun i j => P.basisOfQDerivations j (z a e i)).det) →
    P.IsLogForm2 m 0 f

def NoSpecializationHom : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
    (Y : ImportedModel k K), 0 < n → Y.IsGeneralType3 n → ∀ (F : Type) [Field F] [NumberField F],
      ∃ A : Subalgebra ℚ K, A.FG ∧ IsEmpty (A →ₐ[ℚ] F)

def NoSpecializationReduction : Prop :=
  UnboundedSpecializationConductor → TrdegOverRational → RationalDerivationBasis → PluriFormEvaluation → PairLogFormCriterion →
    NoSpecializationHom

def NoHomImpliesNotDense : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ImportedProjVariety k) (F : Type) [Field F]
    [NumberField F] [Algebra k F] (A : Subalgebra ℚ V.functionField2), A.FG →
      IsEmpty (A →ₐ[ℚ] F) → V.PointsNotDense2 F

def ModelExists : Prop :=
  ∀ (k : Type) [Field k] (V : ImportedProjVariety k), Nonempty (ImportedModel k V.functionField2)

def ModelRefinesCover : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Nonempty (ImportedModel k K) → ∀ (J : ℕ)
    (A : Fin J → Subalgebra k K), (∀ j, (A j).FG) →
      (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
        ∃ j, ∀ a ∈ A j, (a : K) ∈ O) →
      ∃ Y : ImportedModel k K, ∀ b (q : PrimeSpectrum (Y.chart2 b)),
        ∃ j, ∃ p : PrimeSpectrum (A j), localizationSet (A j) p ⊆ Y.localRing2 b q

def ModelRegularForms : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m r : ℕ) (ω : Fin r → PluriForm2 k K n m),
    Nonempty (ImportedModel k K) →
      (∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
        IsRegularOn2 k n m (O : Set K) (ω i)) →
      ∃ Y : ImportedModel k K, ∀ i b (q : PrimeSpectrum (Y.chart2 b)),
        IsRegularOn2 k n m (Y.localRing2 b q) (ω i)

def RegularImpliesNormal : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A],
    (∀ P : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime P.asIdeal)) →
      IsIntegrallyClosed A

def HeightOneExtension : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    IsRegularAffineChart n A → ∀ (q : PrimeSpectrum A) (y : K),
      (∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 → y ∈ localizationSet A p) → y ∈ localizationSet A q

def HeightOneReduction : Prop := RegularImpliesNormal → HeightOneExtension

def HeightOneDivisorial : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    IsRegularAffineChart n A → HasTrdeg2 k K n → ∀ p : PrimeSpectrum A, p.asIdeal.height = 1 →
      ∃ O : ValuationSubring K, IsDivisorial2 k n O ∧ (O : Set K) = localizationSet A p

def LocalFormGenerator : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K)
    (q : PrimeSpectrum A) (y : Fin n → K), (∀ i, y i ∈ localizationSet A q) →
      (∀ z ∈ localizationSet A q, ∃ c : Fin n → K, (∀ i, c i ∈ localizationSet A q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)) →
      ∀ p : PrimeSpectrum A, p ≤ q → ∀ ω : PluriForm2 k K n m,
        IsRegularOn2 k n m (localizationSet A p) ω → ∃ h ∈ localizationSet A p,
          ω = h • (PiTensorProduct.tprod K fun _ => wedgeD2 k n y : PluriForm2 k K n m)

def FormsRegularUniv : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (ω : PluriForm2 k K n m),
    IsRegularOn2 k n m Set.univ ω

def DivisorialRegularity : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K),
    IsRegularAffineChart n A → HasTrdeg2 k K n → ∀ ω : PluriForm2 k K n m,
      (∀ O : ValuationSubring K, IsDivisorial2 k n O → IsRegularOn2 k n m (O : Set K) ω) →
        ∀ q : PrimeSpectrum A, IsRegularOn2 k n m (localizationSet A q) ω

def DivisorialRegularityReduction : Prop :=
  HeightOneExtension → HeightOneDivisorial → LocalFormGenerator → FormsRegularUniv →
    DivisorialRegularity

def ModelFormsGeneralType : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (Y : ImportedModel k K),
    Y.IsGeneralType3 n → IsGeneralType2 k K n

def CurveModelExample : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (Y : ImportedModel ℚ K), Y.IsGeneralType3 1

def ProjectiveLineDense : Prop :=
  ∀ V : ImportedProjVariety ℚ, V.M = 1 → V.ideal = ⊥ → ¬ V.PointsNotDense2 ℚ

end ArithmeticCore.V.SchemeSetting2
