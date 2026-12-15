/- Reading edition
States the intermediate propositions of a degree theory, including prescribed valuations,
height additivity, upper and cut dimension bounds, base change, generic sum values, and
Galois index formulas.
-/

import P.Arithmetic.V.ValuativeHeightsConesAndIntersections

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal

def TrivialValuationIndependenceAndAlgebraicity : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), IsTrivialOnConstants F v →
  (∀ (ι : Type) (f : ι → M), (∀ i, f i ≠ 0) → Function.Injective (fun i => v (f i)) → LinearIndependent F f) ∧
    ∀ z, z ≠ 0 → IsAlgebraic F z → v z = 1

def WeightedPolynomialValuationExists : Prop := ∀ (M σ : Type) [Field M] (v : Valuation M ℝ≥0) (q : σ → ℝ≥0), (∀ i, q i ≠ 0) →
  ∃ w : Valuation (MvPolynomial σ M) ℝ≥0, ∀ P, w P = P.support.sup fun α => v (P.coeff α) * α.prod fun i n => q i ^ n

def PrescribedValuesExist : Prop := ∀ (F M σ : Type) [Field F] [Field M] [Algebra F M] (x : σ → M) (q : σ → ℝ≥0),
  AlgebraicIndependent F x → (∀ i, q i ≠ 0) → ∃ v, IsTrivialOnConstants F v ∧ ∀ i, v (x i) = q i

def ValClosureSumRealization : Prop := ∀ (M : Type) [Field M] (A B : Finset M), ∃ S, A ⊆ S ∧ B ⊆ S ∧ logSize id S = logSize id A + logSize id B

def BigValClosureDominates : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (A B : Finset M), IsAlgebraicGeneratingSet F A →
  ∃ c : ℕ, c • logSize id A - logSize id B ∈ Vojta F

def HeightAdditiveMonotone : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (η : Finset M → ℝ), IsSpecializationHeight F η →
  (∀ A B S, logSize id S = logSize id A + logSize id B → η S = η A + η B) ∧ ∀ A B, logSize id B - logSize id A ∈ Vojta F → η A ≤ η B

def LinearRelationPolynomialFactorization : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E),
  AlgebraicIndependent M w → ∀ φ (r : ℕ) (f : Fin r → M) (c : Fin r → MvPolynomial (Option ι) F),
    (∀ l, f l ∈ boundedSections F φ) → ∑ l, MvPolynomial.aeval
      (fun o : Option ι => o.elim (∑ i ∈ s, w i * algebraMap M E (a i)) w) (c l) * algebraMap M E (f l) = 0 →
      ∃ Q : MvPolynomial (Option ι) M, (∀ α, Q.coeff α ∈ boundedSections F (φ - logSize a s)) ∧
        ∑ l, MvPolynomial.map (algebraMap F M) (c l) * .C (f l) = (.X none - ∑ i ∈ s, .X (some i) * .C (a i)) * Q

def InterpolatedDimensionAdditivity : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E) (y : E),
  y = ∑ i ∈ s, w i * algebraMap M E (a i) → AlgebraicIndependent M w →
  AlgebraicIndependent F (fun o : Option ι => o.elim y w) → ∀ φ d e, HasDimAtMost F (boundedSections F (φ - logSize a s)) d →
    HasDimAtMost (adjoin F (insert y (range w))) (algebraMap M E '' boundedSections F φ) e → HasDimAtMost F (boundedSections F φ) (d + e)

def UpperDimBound (m : ℕ) : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι)
  (W : Fin m × ι → E), AlgebraicIndependent M W → IsFiniteTranscendenceBasis F (point2 W a fun _ => s) → ∀ n : ℕ,
    HasDimAtMost F (boundedSections F (n • logSize a s)) (indexWeight F (point2 W a fun _ => s) * (n + m).choose m)

def CutDimBound (m : ℕ) : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s₀ s : Finset ι)
  (W : Fin (m + 1) × ι → E), AlgebraicIndependent M W → IsFiniteTranscendenceBasis F (point2 W a (Fin.cons s₀ fun _ => s)) →
    ∀ (n : ℕ) φ d, φ ≤ n • logSize a s → HasDimAtMost F (boundedSections F (φ - logSize a s₀)) d →
      HasDimAtMost F (boundedSections F φ) (d + indexWeight F (point2 W a (Fin.cons s₀ fun _ => s)) * (n + m).choose m)

def UpperImpliesCut : Prop := ∀ m, UpperDimBound m → CutDimBound m

def UpperInduction : Prop := UpperDimBound 0 ∧ ∀ m, CutDimBound m → UpperDimBound (m + 1)

def Lift : Prop := ∀ (M σ : Type) [Field M], (∃ (E : Type) (_ : Field E) (_ : Algebra M E) (W : σ → E), IsRationalFunctionBasis M W) ∧
  ∀ (E : Type) [Field E] [Algebra M E] (W W' : σ → E), IsRationalFunctionBasis M W → IsRationalFunctionBasis M W' → ∃ τ : E ≃ₐ[M] E, ∀ p, τ (W p) = W' p

def AlgebraicIndependentCardBound : Prop := ∀ (F M σ τ : Type) [Field F] [Field M] [Algebra F M] [Fintype σ] [Fintype τ] (z : σ → M)
  (y : τ → M), AlgebraicIndependent F z → (∀ i, IsAlgebraic (adjoin F (range y)) (z i)) →
    Fintype.card σ ≤ Fintype.card τ

def ComplexSubfieldExistenceAndExchange : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M],
  ((⊤ : IntermediateField F M).FG → ∃ (m : ℕ) (x : Fin m → M), IsFiniteTranscendenceBasis F x) ∧
    ∀ (m : ℕ) (x y : Fin m → M), IsFiniteTranscendenceBasis F x → AlgebraicIndependent F y → IsFiniteTranscendenceBasis F y

def TranscendenceBasisBaseChange : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (σ τ : Type) (x : σ → M) (W : τ → E), IsFiniteTranscendenceBasis F x → IsRationalFunctionBasis M W →
  IsFiniteTranscendenceBasis (adjoin F (range W)) fun i => algebraMap M E (x i)

def AlgebraicCoefficientsOfModelCoordinate : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (j : Fin m), IsRationalFunctionBasis M W → IsAlgebraic (adjoin F (point2 W a A '' {.inr j}ᶜ)) (point2 W a A (.inr j)) →
    ∀ i ∈ A j, IsAlgebraic (adjoin F (point2 W a A '' {.inr j}ᶜ)) (algebraMap M E (a i))

def ModelCoordinatesAlgebraicallyIndependent : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), IsFiniteTranscendenceBasis F x → IsRationalFunctionBasis M W → (∀ j, IsAlgebraicGeneratingSet F (A j)) →
    AlgebraicIndependent (adjoin F (range W)) fun j => point2 W id A (.inr j)

def Indep : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), IsFiniteTranscendenceBasis F x → IsRationalFunctionBasis M W → (∀ j, IsAlgebraicGeneratingSet F (A j)) → IsFiniteTranscendenceBasis F (point2 W id A)

def indexWeightInvariance : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (σ : Equiv.Perm (Fin m)), IsRationalFunctionBasis M W → indexWeight F (point2 W a (A ∘ σ)) = indexWeight F (point2 W a A)

def SpanDimensionTransfer : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (N : IntermediateField F E),
  (∀ S : Set E, S ⊆ N → adjoin M S = ⊤ → FiniteDimensional N E → HasIndependentFamily N (range (algebraMap M E)) (finrank N E)) ∧
    ∀ (S : Set M) (d : ℕ), HasIndependentFamily N (Submodule.span N (algebraMap M E '' S) : Set E) d → HasIndependentFamily F S d

def monomialCount : Prop := ∀ m n : ℕ, ∃ α : Fin ((n + m).choose m) → Fin m →₀ ℕ, Function.Injective α ∧ ∀ i, ∑ j, α i j ≤ n

def ActiveKeysBounded : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (W : Fin m × M → E) (A : Finset M), IsRationalFunctionBasis M W →
  IsAlgebraicGeneratingSet F A → IsFiniteTranscendenceBasis F (point2 W id fun _ => A) → ∃ c : ℕ, ∀ n : ℕ,
    HasIndependentFamily F (boundedSections F ((n + c) • logSize id A)) (indexWeight F (point2 W id fun _ => A) * (n + m).choose m)

def ValuationOfIndependentWeightedSum : Prop := ∀ (F E ι : Type) [Field F] [Field E] [Algebra F E] (a w : ι → E) (s : Finset ι)
  (v : Valuation E ℝ≥0), AlgebraicIndependent F w → (∀ i j, Transcendental F (a i) → IsAlgebraic F⟮a i⟯ (a j)) →
    IsTrivialOnConstants (adjoin F (range w)) v → 1 ⊔ v (∑ i ∈ s, w i * a i) = size (fun i => v (a i)) s

def SingleTranscendentalGenerates : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (S : Set E) (z : Fin r → E),
  IsFiniteTranscendenceBasis F x → AlgebraicIndependent (adjoin F S) z → (∀ j, z j ∈ adjoin M S) → ∀ u u' : M,
    Transcendental (adjoin F (S ∪ range z)) (algebraMap M E u) →
      IsAlgebraic (adjoin F (S ∪ range z))⟮algebraMap M E u⟯ (algebraMap M E u')

def GenericSumValueFormula : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (W : Fin (r + 1) × M → E)
  (A : Fin (r + 1) → Finset M) (v : Valuation E ℝ≥0), IsFiniteTranscendenceBasis F x → AlgebraicIndependent F (point2 W id A) →
    IsTrivialOnConstants (adjoin F (point2 W id A '' {.inr 0}ᶜ)) v →
      1 ⊔ v (point2 W id A (.inr 0)) = size (fun a => v (algebraMap M E a)) (A 0)

def DegreeEqualsMeanLogHeight : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ (N : FiniteIntermediateField L t),
  ∀ y ∈ N.1, Transcendental L y → finrank L⟮t⟯ N.1 * mean2 (fun b : NormalizedPlace L t => Real.log (1 ⊔ b.1 y : ℝ≥0)) =
    L⟮y⟯.relfinrank (N.1.restrictScalars L)

def GaloisRelIndexCorrespondence : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [IsAlgClosed Ω]
  (A B : IntermediateField F Ω), A ≤ B → Algebra.IsAlgebraic A Ω →
    A.relfinrank B = B.fixingSubgroup.relIndex A.fixingSubgroup

def RelIndexKernelFormula : Prop := ∀ (G Γ : Type) [Group G] [Group Γ] (ρ : G →* Γ) (H S : Subgroup G), H ≤ S → S.map ρ = ⊤ →
  H.relIndex S = (H.map ρ).index * (H ⊓ ρ.ker).relIndex (S ⊓ ρ.ker)

def AutomorphismExtensionFixingTranscendental : Prop := forAllTowers fun F L Ω _ _ _ _ _ _ _ => IsAlgClosed Ω → ∀ y : Ω, Transcendental L y →
  Algebra.IsAlgebraic L⟮y⟯ Ω → ∀ σ : L ≃ₐ[F] L, ∃ τ : Ω ≃ₐ[F] Ω, τ y = y ∧
    ∀ l, τ (algebraMap L Ω l) = algebraMap L Ω (σ l)

def ConstantExtensionDegreeFormula : Prop := forAllTowers fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∃ c : ℕ, ∀ y : E, Transcendental F y → Algebra.IsAlgebraic F⟮y⟯ E → finrank F⟮y⟯ E =
    c * (algebraicClosure F Ω)⟮algebraMap E Ω y⟯.relfinrank (adjoin (algebraicClosure F Ω) (range (algebraMap E Ω)))

def FinrankFirstMomentFormula : Prop := forAllTowers fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∀ t : E, Transcendental F t → FiniteDimensional F⟮t⟯ E → FunctionFieldBase (algebraicClosure F Ω) (algebraMap E Ω t) ∧
    ∀ y : E, Transcendental F y → FiniteDimensional F⟮y⟯ E → (finrank F⟮y⟯ E : ℝ) = finrank F⟮t⟯ E *
      mean2 fun b : NormalizedPlace (algebraicClosure F Ω) (algebraMap E Ω t) => Real.log (1 ⊔ b.1 (algebraMap E Ω y) : ℝ≥0)

def IndexWeightPositiveMultipleRepresentation : Prop := forAllTowers fun F M E _ _ _ _ _ _ _ => CharZero F → ∀ (r : ℕ) (x : Fin (r + 1) → M)
  (W : Fin (r + 1) × M → E) (A : Fin r → Finset M), IsFiniteTranscendenceBasis F x → IsRationalFunctionBasis M W → (∀ j, IsAlgebraicGeneratingSet F (A j)) →
    ∃ (η : Finset M → ℝ) (γ : ℝ), IsSpecializationHeight F η ∧ 0 < γ ∧ ∀ B, IsAlgebraicGeneratingSet F B → (indexWeight F (point2 W id (Fin.cons B A)) : ℝ) = γ * η B

def IntersectionFunctionExists : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] (r : ℕ) (x : Fin (r + 1) → M),
  IsFiniteTranscendenceBasis F x → ∃ I : (Fin (r + 1) → Finset M) → ℕ, IntersectionNumberAxioms F I

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
