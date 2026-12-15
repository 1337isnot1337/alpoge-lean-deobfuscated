/- Reading edition
Formulates a dichotomy between bounded integral points and infinitely many solutions with
matching signs, with reductions through rational parametrizations, quadratic descent, and
Pell equations.
-/

import P.Arithmetic.E.EffectiveBivariateIntegerZeroBounds

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField Polynomial IntermediateField Module

abbrev AlgebraicNumbers4 := AlgebraicClosure ℚ
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := Height.logHeight₁ x / finrank ℚ F

def BoundedIntegralKernelWitness : Prop := ∀ (E : Type) [Field E] [NumberField E] (i : E →+* AlgebraicNumbers4) (ι κ : Type) [Fintype κ]
  (A : ι → κ → 𝓞 E) (b : κ → 𝓞 E) (l : ℝ), 0 ≤ l → (∀ p q, Real.log (max 1 (house (A p q : E))) ≤ l) →
    ∀ v : κ → AlgebraicNumbers4, (∀ p, ∑ q, i (A p q) * v q = 0) → ∑ q, i (b q) * v q ≠ 0 →
    ∃ w : κ → 𝓞 E, (∀ p, ∑ q, A p q * w q = 0) ∧ ∑ q, b q * w q ≠ 0 ∧
      ∀ q, Real.log (max 1 (house (w q : E))) ≤ Fintype.card κ * (l + Fintype.card κ)

def boundedOrInfiniteSameSigns (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (k : ℕ) : Prop := (∀ j, |z j| ≤ 2 ^ k) ∨
  ({w : Fin 2 → ℤ | MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign}.Infinite ∧
    ∃ w : Fin 2 → ℤ, MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ k)

structure BoundedLaurentParametrization (f : MvPolynomial (Fin 2) ℤ) {E : Type} [Field E] [NumberField E] (i : E →+* AlgebraicNumbers4) (δ e L : ℕ)
    (A : Fin 2 → E[X]) : Prop where
  deg : ∀ j, (A j).natDegree ≤ δ
  small : ∀ j k, ht ((A j).coeff k) ≤ L
  root : MvPolynomial.aeval (fun j => algebraMap AlgebraicNumbers4[X] (RatFunc AlgebraicNumbers4) ((A j).map i) / RatFunc.X ^ e) f = 0
  proper : IntermediateField.adjoin AlgebraicNumbers4
    (Set.range fun j => algebraMap AlgebraicNumbers4[X] (RatFunc AlgebraicNumbers4) ((A j).map i) / RatFunc.X ^ e) = ⊤
  high : ∃ j, e < (A j).natDegree
  low : e = 0 ∨ ∃ j, (A j).coeff 0 ≠ 0

def hasUniqueParameter {E : Type} [Field E] (i : E →+* AlgebraicNumbers4) (e : ℕ) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ) : Prop :=
  ∃! u : AlgebraicNumbers4, (e = 0 ∨ u ≠ 0) ∧ ∀ j, (z j : AlgebraicNumbers4) * u ^ e = ((A j).map i).eval u

def quadraticReciprocalSymmetry {E : Type} [Field E] [NumberField E] (e : ℕ) (A : Fin 2 → E[X]) : Prop :=
  finrank ℚ E = 2 ∧ 0 < e ∧ ∃ (σ : E ≃ₐ[ℚ] E) (ν : ℚ), σ ≠ 1 ∧ ν ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧
    ∀ k ≤ 2 * e, (A j).coeff (2 * e - k) * (ν : E) ^ e = σ ((A j).coeff k) * (ν : E) ^ k

def Reductions : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), Sized2 f δ H → f ≠ 0 →
  MvPolynomial.eval z f = 0 → ∃ f₁, f₁ ∣ f ∧ Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f₁) ∧
    Sized2 f₁ δ (H + 10 * (δ + 1) ^ 2) ∧ MvPolynomial.eval z f₁ = 0

def IntegralZerosSingularOfGeometricReducibility : Prop := ∀ (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ),
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → ¬ Irreducible (MvPolynomial.map (Int.castRingHom AlgebraicNumbers4) f) →
    MvPolynomial.eval z f = 0 → ∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0

def singularIntegralPointBound : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), Sized2 f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → MvPolynomial.eval z f = 0 →
    (∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0) → ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 20 * (H + 1))

def parametrizationPoles (A B Q : AlgebraicNumbers4[X]) : Set (Option AlgebraicNumbers4) := {r | ∃ P ∈ [A, B], P ≠ 0 ∧
  match r with
  | none => Q.natDegree < P.natDegree
  | some c => P.rootMultiplicity c < Q.rootMultiplicity c}

def hasBoundedTwoPoleParametrization (f : MvPolynomial (Fin 2) ℤ) (δ L : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* AlgebraicNumbers4) (A B Q : E[X]), Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, ht (P.coeff k) ≤ L) ∧
    (parametrizationPoles (A.map i) (B.map i) (Q.map i)).encard ≤ 2 ∧
    let r := fun P : E[X] => algebraMap AlgebraicNumbers4[X] (RatFunc AlgebraicNumbers4) (P.map i) / algebraMap AlgebraicNumbers4[X] (RatFunc AlgebraicNumbers4) (Q.map i)
    MvPolynomial.aeval ![r A, r B] f = 0 ∧ IntermediateField.adjoin AlgebraicNumbers4 {r A, r B} = ⊤

def laurentFromTwoPoleParametrization : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ), hasBoundedTwoPoleParametrization f δ L →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* AlgebraicNumbers4) (e : ℕ) (A : Fin 2 → E[X]),
      BoundedLaurentParametrization f i δ e ((δ + 2) ^ 20 * (L + 1)) A

def uniqueParameterAtSmoothPoint : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* AlgebraicNumbers4) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), Irreducible (MvPolynomial.map (Int.castRingHom AlgebraicNumbers4) f) →
    BoundedLaurentParametrization f i δ e L A → MvPolynomial.eval z f = 0 → (∃ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) ≠ 0) →
    hasUniqueParameter i e A z

def laurentParametrizationComparison : Prop := ∀ (δ e L L' : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i i' : E →+* AlgebraicNumbers4) (A A' : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom AlgebraicNumbers4) f) →
    BoundedLaurentParametrization f i δ e L A → BoundedLaurentParametrization f i' δ e L' A' → ∃ α β : AlgebraicNumbers4, α ≠ 0 ∧ (e ≠ 0 → β = 0) ∧
      ((∀ j, C (α ^ e) * (A' j).map i' = ((A j).map i).comp (C α * X + C β)) ∨
        (e ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧ (A' j).natDegree ≤ 2 * e ∧
          ∀ k ≤ 2 * e, i' ((A' j).coeff (2 * e - k)) * α ^ e = i ((A j).coeff k) * α ^ k))

def BoundedLaurentParametrizationDescent : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* AlgebraicNumbers4) (A : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom AlgebraicNumbers4) f) → BoundedLaurentParametrization f i δ e L A →
    (∃ A' : Fin 2 → ℚ[X], BoundedLaurentParametrization f (algebraMap ℚ AlgebraicNumbers4) δ e ((δ + 2) ^ 20 * (L + 1)) A') ∨
    ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (i' : E' →+* AlgebraicNumbers4) (A' : Fin 2 → E'[X]),
      BoundedLaurentParametrization f i' δ e ((δ + 2) ^ 20 * (L + 1)) A' ∧ quadraticReciprocalSymmetry e A'
def LaurentDescentFromAuxiliaryStatement : Prop := laurentParametrizationComparison → BoundedLaurentParametrizationDescent

def rationalPolynomialPointDichotomy : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ),
  BoundedLaurentParametrization f (algebraMap ℚ AlgebraicNumbers4) δ 0 L A → hasUniqueParameter (algebraMap ℚ AlgebraicNumbers4) 0 A z → boundedOrInfiniteSameSigns f z ((δ + 2) ^ 30 * (L + 1))

def rationalLaurentPointBound : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ), 0 < e →
  BoundedLaurentParametrization f (algebraMap ℚ AlgebraicNumbers4) δ e L A → hasUniqueParameter (algebraMap ℚ AlgebraicNumbers4) e A z →
    ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 30 * (L + 1))

def BoundedQuadraticNormParametrization (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (δ k : ℕ) : Prop :=
  ∃ (D : ℤ) (M : ℕ) (c : Fin 2 → ℕ → ℤ√D) (u : ℤ√D), ¬ IsSquare D ∧ |D| ≤ 2 ^ k ∧ 0 < M ∧ M ≤ 2 ^ k ∧ u.norm ≠ 0 ∧
    |u.norm| ≤ 2 ^ k ∧ (∀ j r, |(c j r).re| ≤ 2 ^ k ∧ |(c j r).im| ≤ 2 ^ k) ∧ (∃ j r, 0 < r ∧ r ≤ δ ∧ c j r ≠ 0) ∧
    (∀ j, M * z j = (∑ r ∈ Finset.range (δ + 1), c j r * u ^ r).re) ∧
    ∀ (u' : ℤ√D) (w : Fin 2 → ℤ), u'.norm = u.norm →
      (∀ j, M * w j = (∑ r ∈ Finset.range (δ + 1), c j r * u' ^ r).re) → MvPolynomial.eval w f = 0

def quadraticSymmetryToNormCoordinates : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* AlgebraicNumbers4) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), BoundedLaurentParametrization f i δ e L A → quadraticReciprocalSymmetry e A → hasUniqueParameter i e A z →
    BoundedQuadraticNormParametrization f z δ ((δ + 2) ^ 20 * (L + 1))

def boundedPellSolution : Prop := ∀ D : ℕ, ¬ IsSquare D → ∃ a b : ℕ, 0 < b ∧ a ^ 2 = D * b ^ 2 + 1 ∧ a ≤ 2 ^ (1000 * D ^ 5)

def normCoordinatePointDichotomy : Prop := ∀ (δ k : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), BoundedQuadraticNormParametrization f z δ k →
  boundedOrInfiniteSameSigns f z ((δ + 2) ^ 10 * (k + 1))
def normDichotomyFromPell : Prop := boundedPellSolution → normCoordinatePointDichotomy

def EffectiveIntegralPointBound : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), Sized2 f δ H →
  MvPolynomial.eval z f = 0 → boundedOrInfiniteSameSigns f z (integralPointBound δ H)
def absoluteCurvePointTrichotomy : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized2 f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom AlgebraicNumbers4) f) →
    (∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 → ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))) ∨
    (∃ a b : ℤ, a ≠ 0 ∧ f = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨
    hasBoundedTwoPoleParametrization f δ ((δ + 2) ^ 200 * (H + 1))
def IntegralPointBoundFromAuxiliaryEstimates : Prop := absoluteCurvePointTrichotomy → Reductions → IntegralZerosSingularOfGeometricReducibility → singularIntegralPointBound → laurentFromTwoPoleParametrization → uniqueParameterAtSmoothPoint → BoundedLaurentParametrizationDescent →
  rationalPolynomialPointDichotomy → rationalLaurentPointBound → quadraticSymmetryToNormCoordinates → normCoordinatePointDichotomy → EffectiveIntegralPointBound
def CorollariesFromIntegralPointBound : Prop := EffectiveIntegralPointBound → finiteZeroCoordinateBounds ∧ boundedSameSignZero
def consequenceOfSameSignWitnessBound : Prop := boundedSameSignZero → computableBivariateSolvability

end ArithmeticCore.EffectiveDiophantineBounds
