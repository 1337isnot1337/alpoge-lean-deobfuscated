/- Reading edition
Defines complex mass by integration over embeddings and states change of parameter,
Laurent expansion, regularity and base change criteria for pluriforms.
-/

import P.Curves.P.PluricanonicalSectionHeightDefinitions
import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open LaurentSeries (derivative)
open scoped LaurentSeries TensorProduct ENNReal

section
variable {k : Type} (K : Type) [Field k] [Field K] [Algebra k K]

abbrev embeddingsOver (σ : k →+* ℂ) : Type := {χ : K →+* ℂ // χ.comp (algebraMap k K) = σ}

variable {K} in
def embeddingMass (σ : k →+* ℂ) (m : ℕ) (s t : K) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : embeddingsOver K σ // χ.1 t = T}, ‖χ.1.1 s‖ₑ ^ (2 / m : ℝ)

end

def ForAllNumberFieldFunctionFields (P : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], Prop) : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], IsFunctionField2 F K → P F K

def ForAllLaurentEmbeddings (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : K →ₐ[F] F⸨X⸩) (_ : K) (_ : ℕ),
    Prop) : Prop := ForAllNumberFieldFunctionFields fun F K _ _ _ _ => ∀ (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ), (∃ z, (j z).order = 1) →
  Transcendental F t → 0 < m → P j t m

def GoodReductionData : Prop := ForAllNumberFieldFunctionFields fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t y u d : K) (χ₀ : embeddingsOver K σ),
  Transcendental F t → IntermediateField.adjoin F {t, y} = ⊤ → D F K u = d • D F K t →
  ∃ (U V : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧ DifferentiableOn ℂ f U ∧
    (∀ χ : embeddingsOver K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 u = f (χ.1 t) ∧ χ.1 d = deriv f (χ.1 t)) ∧
      ∀ z ∈ U, (∀ p : Polynomial F, p.eval₂ σ z = 0 → p = 0) → ∃ χ : embeddingsOver K σ, χ.1 t = z ∧ χ.1 y ∈ V

def ComplexParametrization : Prop := ForAllNumberFieldFunctionFields fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t u s d : K), Transcendental F t → d ≠ 0 →
  D F K u = d • D F K t → ∃ (M : ℕ → Set ℂ) (f f' h : ℕ → ℂ → ℂ) (e : embeddingsOver K σ ≃ Σ n, M n),
    (∀ n, MeasurableSet (M n) ∧ Set.InjOn (f n) (M n) ∧ ContinuousOn (h n) (M n) ∧ ContinuousOn (f' n) (M n) ∧
      ∀ z ∈ M n, HasDerivAt (f n) (f' n z) z) ∧ ∀ χ, χ.1 t = (e χ).2 ∧ χ.1 u = f (e χ).1 (e χ).2 ∧
        χ.1 d = f' (e χ).1 (e χ).2 ∧ χ.1 s = h (e χ).1 (e χ).2

def MassChangeOfParameter : Prop := ForAllNumberFieldFunctionFields fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (m : ℕ) (t u s d : K), 0 < m →
  Transcendental F t → D F K u = d • D F K t → embeddingMass σ m s u = embeddingMass σ m (s * d ^ m) t

def CurveMassEqEmbeddingMass : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (σ : F →+* ℂ) (m : ℕ)
  (s t : C.field), C.mass2 σ m s t = embeddingMass σ m s t

def PluriformBasis : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => ∀ (t : K) (m : ℕ), IsSeparatingTranscendental k t →
  (Function.Bijective fun s : K => s • power2 k m (D k K t)) ∧
    ∀ d : Fin m → K, (tprod K fun i => d i • D k K t) = (∏ i, d i) • power2 k m (D k K t)

def LocalCriterion : Prop := ForAllLaurentEmbeddings fun {F K} _ _ _ _ j t _ => derivative F (j t) ≠ 0 ∧
  ∀ u d : K, D F K u = d • D F K t ↔ derivative F (j u) = j d * derivative F (j t)

def UnitMassIffEmbeddingMassLeOne : Prop := ForAllLaurentEmbeddings fun {F K} _ _ _ _ j t m => ∀ (σ : F →+* ℂ) (s : K),
  HasUnitMass2 m (regularOff2 j) (j s * derivative F (j t) ^ m) σ ↔ embeddingMass σ m s t ≤ 1

def IntegralFormIffLogarithmic : Prop := ForAllLaurentEmbeddings fun {F K} _ _ _ _ j t m => ∀ (v : AbsoluteValue F ℝ) (s : K),
  IsIntegralForm2 m (regularOff2 j) (j s * derivative F (j t) ^ m) v ↔ IsLogarithmic2 (s • power2 F m (D F K t)) v

def LocalPluriformParameterExistence : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => ∀ (A : Subalgebra k K) (W : ValuationSubring K), IsAffineDedekindModel A →
  (A : Set K) ⊆ W → ∃ z ∈ A, IsSeparatingTranscendental k z ∧ ∀ (m : ℕ) (s : K),
    s • power2 k m (D k K z) ∈ pluriformsOn2 k m (W : Set K) ↔ s ∈ W

def PluriformRegularityCriterion : Prop := ForAllLaurentEmbeddings fun {F K} _ _ _ _ j t m => ∀ s : K,
  s • power2 F m (D F K t) ∈ pluriformsOn2 F m {f | 0 ≤ (j f).order} ↔ ∀ n < 0, (j s * derivative F (j t) ^ m).coeff n = 0

def PolarFormIffRegularAway : Prop := ForAllLaurentEmbeddings fun {F K} _ _ _ _ j t m => ∀ (n : ℕ) (χ : Fin n → regularOff2 j →ₐ[F] F)
  (P : Fin n → ValuationSubring K), (∀ i, Over F (P i) ∧ ∀ f (c : regularOff2 j), j f = c.1 →
    (P i).valuation (f - algebraMap F K (χ i c)) < 1) → ∀ η, IsPolarForm2 m χ η ↔ ∃ s, η = j s * derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • power2 F m (D F K t) ∈ pluriformsOn2 F m (W : Set K)

def ExpansionParameterAndValueCriteria : Prop := ∀ (F : Type) [Field F] (C : SmoothCurveData F) (x : C.RationalPoint2) j, IsExpansion2 x j →
  (∀ t, IsParameter2 x t ↔ (j t).order = 1) ∧
    ∀ s a, VanishesAt2 x.centre2 (s - algebraMap F _ a) ↔ 0 ≤ (j s).order ∧ (j s).coeff 0 = a

def IntegralClosureBaseChange : Prop := ForAllAlgebraicBaseChanges fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ φ : K, Transcendental k φ →
  integralClosureAdjoin k' (algebraMap K K' φ) = Algebra.adjoin k' (algebraMap K K' '' integralClosureAdjoin k φ)

def LaurentExpansionBaseChange : Prop := ForAllAlgebraicBaseChanges fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ j : K →ₐ[k] k⸨X⸩,
  (∃ z, (j z).order = 1) → ∃ j' : K' →ₐ[k'] k'⸨X⸩, (∀ f, j' (algebraMap K K' f) = (j f).map (algebraMap k k')) ∧
    regularOff2 j' = extend2 (regularOff2 j) k' ∧ ∀ W : ValuationSubring K',
      (∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) → ∀ f, f ∈ W ↔ 0 ≤ (j' f).order

def CurveFunctionFieldBaseChange : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : SmoothCurveData F) (C' : SmoothCurveData E) (p : C'.X ⟶ C.X), IsBaseChange2 p → ∃ i : C.field →+* C'.field,
    (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) ∧ IntermediateField.adjoin E (Set.range i) = ⊤ ∧
      ∀ y f, (i f ∈ localRing2 y ↔ f ∈ localRing2 (p y)) ∧ (VanishesAt2 y (i f) ↔ VanishesAt2 (p y) f)

def RationalPointEnumerationCriterion : Prop := ∀ (F : Type) [Field F] (P : Pair F) (n : ℕ),
  Function.Injective (RationalPoint2.centre2 (C := P.C)) ∧ (P.Δ.card = n ∧ P.degree3 = n ↔
    ∃ y : Fin n → P.C.RationalPoint2, Function.Injective y ∧ (P.Δ : Set P.C.X) = .range fun i => (y i).centre2)

end ArithmeticCore.SmoothCurveData
