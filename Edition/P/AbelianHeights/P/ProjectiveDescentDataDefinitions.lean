/- Reading edition
Defines the data used for descent of abelian variety points over number fields. These
include integral polynomial equations, Gauss valuation conditions, trace-dual integral
bases, integral addition laws, and projective coordinate representations compatible with
Galois action.
-/

module
public import P.AbelianHeights.A.AbelianHeightBoundStatements
public import P.AbelianHeights.R.ReductionStepStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open Neron2 Dual Semistable2 NumberField IsDedekindDomain Module Polynomial
open scoped NNReal ENNReal

abbrev Ground2 : Type := IntermediateField ℚ AlgebraicNumbers3

def isIntegralDivisorOf (c : AlgebraicNumbers3) (n : ℕ) : Prop := ∃ c', IsIntegral ℤ c' ∧ c * c' = n

variable {G g : ℕ}

def hasIntegralCoeffsIn (L : Ground2) (P : MvPolynomial (Fin G) AlgebraicNumbers3) : Prop := ∀ d, P.coeff d ∈ L ∧ IsIntegral ℤ (P.coeff d)

abbrev specializeAt (u₀ : Fin G → ℤ) : MvPolynomial (Fin G) AlgebraicNumbers3 →+* AlgebraicNumbers3 := MvPolynomial.eval fun i => u₀ i

structure IsGoodEliminationPolynomial (L : Ground2) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : MvPolynomial (Fin G) AlgebraicNumbers3)
    (Φ : (MvPolynomial (Fin G) AlgebraicNumbers3)[X]) : Prop where
  monic : Φ.Monic
  degree : Φ.natDegree ≤ δ
  theta_mem_integral : hasIntegralCoeffsIn L l ∧ ∀ i, hasIntegralCoeffsIn L (Φ.coeff i)
  leading : isIntegralDivisorOf (specializeAt u₀ l) n
  simple : ∃ a b r, (∀ i, hasIntegralCoeffsIn L (coeff a i) ∧ hasIntegralCoeffsIn L (coeff b i)) ∧ a * Φ + b * derivative Φ = C r ∧
    isIntegralDivisorOf (specializeAt u₀ r) n

variable [Algebra AlgebraicNumbers3 ℂ]

abbrev base_proof (K : Ground2) : K →+* ℂ := (algebraMap AlgebraicNumbers3 ℂ).comp (algebraMap K AlgebraicNumbers3)

def IsGaloisFixed (σ : ℂ ≃+* ℂ) (L : Ground2) : Prop := ∀ c, σ (base_proof L c) = base_proof L c

def IsAlgebraicOver {J : Type} (t : J → ℂ) (y : ℂ) : Prop :=
  IsAlgebraic (IntermediateField.adjoin AlgebraicNumbers3 (Set.range t)) y

def IsGaussValuationAt2 (s : FinitePlace5) (w : Valuation ℂ ℝ≥0) {J : Type} (T : J → ℂ) : Prop :=
  ∀ P : MvPolynomial J AlgebraicNumbers3, w (MvPolynomial.aeval T P) = P.support.sup fun d => s.v (P.coeff d)

def value2 {F : Type} [Field F] (φ : F) (x : Fin g → F) (χ : F →+* ℂ) (D : Fin g → Derivation AlgebraicNumbers3 ℂ ℂ) : ℂ :=
  χ φ * (Matrix.of fun k j => D k (χ (x j))).det

structure TraceDualPair (L : Ground2) (m : ℕ) {J : Type} [Fintype J] (θ θ' : J → AlgebraicNumbers3) : Prop where
  theta_mem_integral : ∀ j, θ j ∈ L ∧ IsIntegral ℤ (θ j) ∧ IsIntegral ℤ (m * θ' j)
  one : ∑ j, θ j * θ' j = 1
  zero : ∀ σ : ℂ ≃+* ℂ, ¬IsGaloisFixed σ L → ∑ j, σ (algebraMap AlgebraicNumbers3 ℂ (θ j)) * algebraMap AlgebraicNumbers3 ℂ (θ' j) = 0

section
variable {W ι : Type} (p : W → ι → ℂ)

def ValuesConjugate (σ : ℂ ≃+* ℂ) (b b' : W) : Prop := ∃ κ : ℂ, (fun i => σ (p b i)) = κ • p b'

def QuotientClosure (B : Subfield ℂ) (b : W) : Prop := ∀ i j, p b i / p b j ∈ B

def HasIntegralAdditionLaw [Add W] [Fintype ι] (n : ℕ) : Prop := ∃ (S : ι × ι → (ι × ι) × ι × ι → AlgebraicNumbers3) (T : ι × ι → ι × ι → AlgebraicNumbers3),
  (∀ a t, IsIntegral ℤ (S a t)) ∧ (∀ t a, IsIntegral ℤ (T t a)) ∧ ∀ b c, ∃ y : ι → ℂ,
    (∀ a : ι × ι, p (b + c) a.1 * y a.2 = ∑ t, S a t • (p b t.1.1 * p b t.1.2 * (p c t.2.1 * p c t.2.2))) ∧
    ∀ t : ι × ι, n * (p b t.1 ^ 2 * p c t.2 ^ 2) = ∑ a, T t a • (p (b + c) a.1 * y a.2)

def HasTranscendenceBound (G : ℕ) : Prop := ∀ e : Option (Option (Fin G)) → ι, ∃ (P : MvPolynomial _ AlgebraicNumbers3) (d : ℕ), P ≠ 0 ∧
  P.IsHomogeneous d ∧ ∀ b, MvPolynomial.aeval (p b ∘ e) P = 0

variable (f : Option (Fin G) → ι)

def ratio_const_of_sq_eq (b : W) (i : ι) : ℂ := p b i / p b (f none)

def coordinateRatio5 (b : W) (i : Fin G) : ℂ := ratio_const_of_sq_eq p f b (f (some i))

def ProjectiveChartBounds (L : Ground2) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : ι → MvPolynomial (Fin G) AlgebraicNumbers3)
    (Φ : ι → (MvPolynomial (Fin G) AlgebraicNumbers3)[X]) : Prop := ∀ i, IsGoodEliminationPolynomial L δ n u₀ (l i) (Φ i) ∧ ∀ b, p b (f none) ≠ 0 →
  (Φ i).eval₂ (MvPolynomial.aeval (coordinateRatio5 p f b)).toRingHom (MvPolynomial.aeval (coordinateRatio5 p f b) (l i) * ratio_const_of_sq_eq p f b i) = 0
end

variable {K : Ground2} (A : AbelianVariety2 K)

variable {A} in
def GaloisConjugatePoints (σ : ℂ ≃+* ℂ) (P P' : A.points2 (base_proof K)) : Prop := ∃ h, A.pointsMap2 (σ : ℂ →+* ℂ) h P = P'

structure ThetaCoverData (L : Ground2) (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ) where
  p : W → ι → ℂ
  down : W →+ A.points2 (base_proof K)
  up : A.points2 (base_proof K) → W
  f : Option (Fin G) → ι
  le : K ≤ L
  ne : n ≠ 0
  prime_cast_ne_zero2 : ∀ b, p b ≠ 0
  down_up : ∀ a, down (up a) = a
  galoisStable : ∀ σ, IsGaloisFixed σ L → ∀ b, ∃ b', ValuesConjugate p σ b b'
  mapAdd : ∀ σ, IsGaloisFixed σ L → ∀ b b' c c', ValuesConjugate p σ b b' → ValuesConjugate p σ c c' → ValuesConjugate p σ (b - c) (b' - c')
  imageCompat : ∀ σ, IsGaloisFixed σ L → ∀ b b', ValuesConjugate p σ b b' → GaloisConjugatePoints σ (down b) (down b')
  mapBase : ∀ σ, IsGaloisFixed σ L → ∀ a a', GaloisConjugatePoints σ a a' → ValuesConjugate p σ (up a) (up a')
  addition_certificate_holds : HasIntegralAdditionLaw p n
  dependent : HasTranscendenceBound p G
  equations : ∃ u₀ l Φ, ProjectiveChartBounds p f L δ n u₀ l Φ
  generic2 : ∃ b χ, p b (f none) ≠ 0 ∧ AlgebraicIndependent AlgebraicNumbers3 (coordinateRatio5 p f b) ∧ RepresentsGenericPoint (down b) χ

def IsAdditiveTheta (φ : A.functionField2) (x : Fin g → A.functionField2) : Prop :=
  (∀ (P : A.points2 (base_proof K)) χ, RepresentsGenericPoint P χ →
    ∃ χ', RepresentsGenericPoint (-P) χ' ∧ ∀ y, χ' y ∈ IntermediateField.adjoin AlgebraicNumbers3 (Set.range χ)) ∧
  ∀ (P R : A.points2 (base_proof K)) χ χ' (B : IntermediateField AlgebraicNumbers3 ℂ), RepresentsGenericPoint P χ → RepresentsGenericPoint R χ' → (∀ y, χ' y ∈ B) →
    AlgebraicIndependent B (χ ∘ x) → ∃ ζ, RepresentsGenericPoint (P + R) ζ ∧
      (∀ y, ζ y ∈ IntermediateField.adjoin AlgebraicNumbers3 (Set.range χ ∪ Set.range χ')) ∧ ∀ D : Fin g → Derivation AlgebraicNumbers3 ℂ ℂ,
        (∀ k y, D k (χ' y) = 0) → value2 φ x ζ D = value2 φ x χ D ∨ value2 φ x ζ D = -value2 φ x χ D

omit [Algebra AlgebraicNumbers3 ℂ]

def DiscriminantBound2 (c : ℕ → ℕ → ℕ) : Prop := ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.HasGoodReductionAt2 w) → A.dim ≠ 0 →
    ∃ (_ : Algebra AlgebraicNumbers3 ℂ) (L : Ground2) (_ : NumberField L) (W ι : Type) (_ : AddCommGroup W) (_ : Fintype ι)
      (G δ n : ℕ), Nonempty (ThetaCoverData A L W ι G δ n) ∧ Fintype.card ι * δ ≤ c A.dim (finrank ℚ K) ∧
        max (Real.log n) (Real.log |(discr L : ℝ)|) ≤ c A.dim (finrank ℚ K) *
          (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
