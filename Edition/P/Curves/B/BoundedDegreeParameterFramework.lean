/- Reading edition
Defines bounded degree parameters, bidegree relations, convergent Laurent models and
coefficient bound statements, then combines genus cases, height comparisons and cell
systems into a section height bound.
-/

import P.GeometricBounds.D.DifferentialHeightReductionFramework
import P.Curves.L.LogHeightEstimateAssembly
import P.Curves.P.PairHeightBoundStatements

noncomputable section
namespace ArithmeticCore.SmoothCurveData.ShiftChainCondition
open MilnorWood2 CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField
open WeightedCopyFamily NodalFamily2 SmoothCurveData.MainAssembly
open Genus2 (IsMonicPole SupportedIn)
open Approximation3 (IsGenusGapAlgebra AuxiliaryBounds3 ConvergentLaurentAlgebra)
open LaurentSeries (derivative)
open scoped LaurentSeries

def evalBivariateSum2 {K L : Type} [Field K] [Field L] [Algebra K L] {D k : ℕ} (y z : L) (q : Fin D × Fin k → K) : L :=
  ∑ i, algebraMap K L (q i) * (y ^ (i.1 : ℕ) * z ^ (i.2 : ℕ))

def HasBoundedRationalRepr (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (D k : ℕ) (y z u : L) : Prop :=
  ∃ p q : Fin D × Fin k → K, (p ≠ 0 ∨ q ≠ 0) ∧ u * evalBivariateSum2 y z q = evalBivariateSum2 y z p

def IsBoundedDegreeParameter (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (u : L) (n : ℕ) : Prop :=
  Transcendental K u ∧ FiniteDimensional K⟮u⟯ L ∧ finrank K⟮u⟯ L ≤ n

def UniformBivariateRelationBound : Prop := ∀ k n : ℕ, ∃ D, ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (y z u : L),
  IsBoundedDegreeParameter K y k → IsBoundedDegreeParameter K z n → IsBoundedDegreeParameter K u n → HasBoundedRationalRepr K D k y z u

def MonicPoleDegreeBound : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (j : L →ₐ[K] K⸨X⸩) (k : ℕ) (y z : L), 0 < k →
  IsMonicPole k (j y) → IsMonicPole (k + 1) (j z) → (∀ f ∈ Algebra.adjoin K {y, z}, (j f).order ≤ 0) → K⟮y, z⟯ = ⊤ →
    IsBoundedDegreeParameter K y k ∧ IsBoundedDegreeParameter K z (k + 1)

def BoundedDegreeBaseChange : Prop := ∀ (F K F' K' : Type) [Field F] [Field K] [Field F'] [Field K'] [Algebra F K] [Algebra F' K']
  (σ : F →+* F') (ψ : K →+* K') (u : K) (n : ℕ), ψ.comp (algebraMap F K) = (algebraMap F' K').comp σ →
  adjoin F' (Set.range ψ) = ⊤ → Algebra.Transcendental F' K' → IsBoundedDegreeParameter F u n → IsBoundedDegreeParameter F' (ψ u) n

def LaurentDerivativeCompatibility : Prop := ∀ (F K E : Type) [Field F] [Field K] [Field E] [Algebra F K] (σ : F →+* E) (Θ : K →+* E⸨X⸩)
  (τ u d : K), Θ.comp (algebraMap F K) = (algebraMap E E⸨X⸩).comp σ → D F K u = d • D F K τ →
    derivative E (Θ u) = Θ d * derivative E (Θ τ)

def IsConvergentLaurentModel (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ) : Prop := (∀ f, SupportedIn {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ Metric.ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (Metric.ball 0 1))

theorem exists_convergent_model (h : ConvergentLaurentAlgebra) : ∃ B ev, IsConvergentLaurentModel B ev := h

def IsNormalizedPole (k : ℕ) (y : ℂ⸨X⸩) : Prop := IsMonicPole k y ∧ SupportedIn {a | ‖a‖ ≤ 1} y

def IsRegularAfterClearing (B : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (η : ℂ⸨X⸩) : Prop := (∀ n < 0, η.coeff n = 0) ∧ ∃ (y : ℂ⸨X⸩) (n e : ℕ)
  (a : Fin n → ℂ), IsNormalizedPole k y ∧ (∀ i, ‖a i‖ ≤ 1) ∧ (∏ i, (y - algebraMap ℂ _ (a i))) ^ e * η ∈ B

def SimultaneousDominantTermRadius : Prop := ∀ (ι : Type) [Fintype ι] (w : ι → ℕ) (M : ℕ) (Λ ρ : ℝ), Function.Injective w → 0 < ρ →
  ∃ r₀ > (0 : ℝ), ∀ Q : Finset (ι → ℂ), Q.card ≤ M → ∃ r ∈ Set.Icc r₀ ρ, ∀ q ∈ Q, q ≠ 0 →
    ∃ i, q i ≠ 0 ∧ ∀ j ≠ i, Λ * (‖q j‖ / r ^ w j) ≤ ‖q i‖ / r ^ w i

def LogDerivativeSlopeBound : Prop := ∀ k D M : ℕ, 0 < k → ∃ c : ℝ, ∀ B ev (y z : ℂ⸨X⸩) (Q : Finset (Fin D × Fin k → ℂ)),
  IsConvergentLaurentModel B ev → IsNormalizedPole k y → IsNormalizedPole (k + 1) z → Q.card ≤ M → ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 50), ∀ q ∈ Q, q ≠ 0 →
    ∀ a a' : B, a.1 = evalBivariateSum2 y z q → a'.1 = derivative ℂ a.1 → ∀ s : ℂ, ‖s‖ = r →
      ev s a ≠ 0 ∧ ‖ev s a'‖ ≤ c * ‖ev s a‖

def UniformConstantCoeffBound : Prop := ∀ (k D M m N : ℕ), 0 < k → ∃ c ≥ (1 : ℝ), ∀ B ev (y z η : ℂ⸨X⸩) (L : Type) [Field L] [Countable L]
  (Θ : L →+* ℂ⸨X⸩) (Z : Finset (ℂ⸨X⸩ × L)), IsConvergentLaurentModel B ev → IsNormalizedPole k y → IsNormalizedPole (k + 1) z →
  (∀ f, Θ f ∈ ℂ⟮y, z⟯) → IsRegularAfterClearing B k η → Z.card ≤ M →
  (∀ x ∈ Z, x.1 ≠ 0 ∧ HasBoundedRationalRepr ℂ D k y z x.1 ∧ η = Θ x.2 * (derivative ℂ x.1 / x.1) ^ m) →
  (∀ χ : L →+* ℂ, (∀ f a, Θ f = algebraMap ℂ _ a → χ f = a) → ∃ x ∈ Z, ‖χ x.2‖ ≤ N) → ‖η.coeff 0‖ ≤ c

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

variable (F) in
def IsDerivativeRatioWitness (τ : K) (M : ℕ) (z : K × K) : Prop := D F K z.1 = z.2 • D F K τ ∧ z.2 ≠ 0 ∧ finrank F⟮z.1⟯ K ≤ M

def HasBoundedRatioWitnesses (σ : F →+* ℂ) (m M N : ℕ) (s τ : K) : Prop := ∃ Z : Finset (K × K), Z.card ≤ M ∧ (∀ z ∈ Z, IsDerivativeRatioWitness F τ M z) ∧
  ∀ χ : embeddingsOver K σ, ∃ z ∈ Z, ‖χ.1 (s * (z.1 / z.2) ^ m)‖ ≤ N

end

def UniformPluriformConstantCoeffBound : Prop := ∀ k m M N : ℕ, 0 < k → ∃ c ≥ (1 : ℝ), ForAllNumberFieldFunctionFields fun F K _ _ _ _ => ∀ B ev (σ : F →+* ℂ)
  (Θ : K →+* ℂ⸨X⸩) (y z : ℂ⸨X⸩) (s τ : K), IsConvergentLaurentModel B ev → Θ.comp (algebraMap F K) = (algebraMap ℂ _).comp σ →
  IsNormalizedPole k y → IsNormalizedPole (k + 1) z → (∀ f ∈ Algebra.adjoin ℂ {y, z}, f.order ≤ 0) → adjoin ℂ (Set.range Θ) = ℂ⟮y, z⟯ →
  Transcendental F τ → IsRegularAfterClearing B k (Θ s * derivative ℂ (Θ τ) ^ m) → HasBoundedRatioWitnesses σ m M N s τ →
    ‖(Θ s * derivative ℂ (Θ τ) ^ m).coeff 0‖ ≤ c

def TwistedFormCoefficientBound : Prop := ∀ g m M N : ℕ, 0 < g → ∃ c ≥ (1 : ℝ), ForAllNumberFieldFunctionFields fun F K _ _ _ _ => ∀ (E : Type) [Field E]
  [Algebra F E] (j : K →ₐ[F] F⸨X⸩) (n : ℕ) (χ : Fin n → regularOff2 j →ₐ[F] F) (σ : E →+* ℂ) (ι : regularOff2 j →ₐ[F] E⸨X⸩)
  (μ : E) (s τ : K), (j τ).order = 1 → IsGenusGapAlgebra g (regularOff2 j) → IsPointedSmoothFormDisk g χ (InfinitePlace.mk σ).1 ι μ →
  IsPolarForm2 m χ (j s * derivative F (j τ) ^ m) → HasBoundedRatioWitnesses (σ.comp (algebraMap F E)) m M N s τ →
    ‖σ (μ ^ m * algebraMap F E ((j s * derivative F (j τ) ^ m).coeff 0))‖ ≤ c

def RationalCoefficientBound : Prop := ∀ m M N : ℕ, ∃ c ≥ (1 : ℝ), ForAllNumberFieldFunctionFields fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (T s : K) (n e : ℕ)
  (β : Fin n → F) (p : Polynomial F) (R : ℝ), Transcendental F T → F⟮T⟯ = ⊤ → 0 < R → (∀ j, ‖σ (β j)‖ ≤ R) →
  s * (∏ j, (1 - algebraMap F K (β j) * T)) ^ e = Polynomial.aeval T p → HasBoundedRatioWitnesses σ m M N s T →
    ‖σ (p.coeff 0)‖ ≤ c * R ^ m

def SectionLogSumBound {F : Type} [Field F] [NumberField F] {C : SmoothCurveData F} (x : C.RationalPoint2) (T : Set C.X) (m M N : ℕ) (h : ℝ) :
    Prop := ∀ (t : C.field) (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field)
  (a' : FinitePlace F → F), IsParameter2 x t →
  (∀ v, PluriformTangentCondition x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → HasBoundedRatioWitnesses σ m M N (s v) t) →
  (∀ v, PluriformTangentCondition x T m t (s' v) (a' v) ∧ IsLogarithmic2 (s' v • power2 F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def SectionHeightBoundForGenus (g n : ℕ) : Prop := ∀ m M N : ℕ, 0 < m → ∃ c : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (σ : P.Split2 E n) (h : ℝ), P.C.genus2 = g → P.DiscLe2 h →
    SectionLogSumBound σ.x (σ.p ⁻¹' P.Δ) m M N (finrank ℚ E * (m * h + c))

def PositiveGenusSectionBound : Prop := ∀ g n, 0 < g → SectionHeightBoundForGenus g n

def GenusZeroSectionBound : Prop := ∀ n, 2 ≤ n → SectionHeightBoundForGenus 0 n

def HasNormalizedSystem {E : Type} [Field E] {C : SmoothCurveData E} (x : C.RationalPoint2) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field)), IsParameter2 x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, PluriformTangentCondition x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, IsDerivativeRatioWitness E τ M z) ∧
    ∀ β : ℕ+ → Set E, IsHomogeneousGauge β → ∃ y ∈ Y, (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, IsHomogeneousGauge β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, y.1 * (z.1 / z.2) ^ m ∈ β' N

def UniformLogHeightDifferenceBound : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurveData E) (x : C.RationalPoint2) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (h : ℝ), a ≠ 0 → b ≠ 0 →
  HasNormalizedSystem x T a b m k M N → SectionLogSumBound x T m M N h → m * (logHeight a - logHeight b) ≤ k * h + c * finrank ℚ E

def CellSystemExistence : Prop := ∀ (Φ : PointedFamily2) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k : ℕ),
  IsAmple2 Φ.π Φ.chartRatio → IsPresentation2 Φ.chartRatio s r k → ∃ m > 0, ∃ (M : ℕ) (N : ℕ+), ∀ (E : Type) [Field E] [NumberField E]
    (φ : Φ.RelativeHeightBounds E) (x : φ.C.RationalPoint2) a b, φ.i x.centre2 ∉ Set.range Φ.z → IsImage2 (x.1 ≫ φ.i) s a →
      IsImage2 (x.1 ≫ φ.i) r b → HasNormalizedSystem x (φ.i ⁻¹' Set.range Φ.z) a b m k M N

def ApproxImplication : Prop := CopyFamilyHypotheses → UniformBivariateRelationBound
def SlopeBoundStep : Prop := SimultaneousDominantTermRadius → LogDerivativeSlopeBound
def ValuationDataStep : Prop := LogDerivativeSlopeBound → UniformConstantCoeffBound
def LargePrimeSeriesStep : Prop := CopyFamilyHypotheses → UniformBivariateRelationBound → MonicPoleDegreeBound → BoundedDegreeBaseChange → LaurentDerivativeCompatibility → UniformConstantCoeffBound → UniformPluriformConstantCoeffBound
def TwistedFormStep : Prop := CopyFamilyHypotheses → AuxiliaryBounds3 → ConvergentLaurentAlgebra → StepBounds.LocalGermData.CommonDenominatorBound2 → UniformPluriformConstantCoeffBound → TwistedFormCoefficientBound
def RationalCoefficientStep : Prop := CopyFamilyHypotheses → ConvergentLaurentAlgebra → UniformPluriformConstantCoeffBound → RationalCoefficientBound

theorem section_height_bound_of_cells (hGrowthBound11 : PositiveGenusSectionBound) (lines : GenusZeroSectionBound) (bound : UniformLogHeightDifferenceBound) (cells : CellSystemExistence) :
    WeilOfDiscs2 := by
  intro g n hyp Φ ν ν' s r k hCommon hk hPresentation
  obtain ⟨m, hm, M, N, hc⟩ := cells Φ ν ν' s r k hCommon hPresentation
  obtain ⟨c, hb⟩ := bound m k M N hm
  obtain ⟨c', ht⟩ : ∃ c' : ℝ, _ := (g.eq_zero_or_pos.elim (fun e => e ▸ lines n (by omega)) (hGrowthBound11 g n) : SectionHeightBoundForGenus g n)
    m M N hm
  refine ⟨(c' + c / k) / m, ?_⟩
  rintro F _ _ P w gen ⟨E, _, _, _, σ, t, i, a, b, hi, hz, ha, hb', rfl⟩ h hh
  have key := hb E σ.C σ.x _ ν ν' a b _ ha.1 hb'.1
    (hc E ⟨σ.C, t, i, hi⟩ σ.x a b (fun h => P.off (σ.point ▸ hz.le h)) ha hb') (by
      have := ht F E P σ h gen hh
      rwa [← hz] at this)
  have pos : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hm'
  field_simp
  ring

end ArithmeticCore.SmoothCurveData.ShiftChainCondition
