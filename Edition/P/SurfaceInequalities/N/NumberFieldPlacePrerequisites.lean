/- Reading edition
Defines the number-field place prerequisites for heights over the algebraic closure of ℚ,
including extensions of places, sum formulas, prime uniformizers, discriminant bounds,
small integral bases and approximation statements, bundled into one record.
-/

import P.SurfaceInequalities.A.ArithmeticCurveFramesAndVolumeBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4
open scoped Classical

def ForallNumberField (p : ∀ (F : Type) [Field F] [NumberField F] [Algebra F Qbar], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F Qbar], p F

section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

def logAbsNorm (l : FinitePlace F) : ℝ := Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)

variable (F) in
def logAbsDiscriminant2 : ℝ := Real.log |(discr F : ℝ)|

variable (F) in
structure PrimeUniformizerData where
  p : FinitePlace F → ℕ
  π : FinitePlace F → F
  prime : ∀ l, (p l).Prime
  lt : ∀ l : FinitePlace F, l (p l) < 1
  le : ∀ l, Real.log (p l) ≤ logAbsNorm l
  size : ∀ l : FinitePlace F, l (π l) = Real.exp (-logAbsNorm l)
  top : ∀ (l : FinitePlace F) (a : F), l a < 1 → l a ≤ l (π l)

def PrimeUniformizerData.ramificationIndex (P : PrimeUniformizerData F) (l : FinitePlace F) : ℝ := Real.log (l (P.π l / P.p l))

variable [Algebra F Qbar] [Algebra E Qbar]

def IsCompatible6 (v : AbsoluteValue Qbar ℝ) (l : FinitePlace F) : Prop :=
  IsNonarchimedean v ∧ ∃ t : ℝ, 0 < t ∧ ∀ a : F, v (up a) = l a ^ t

structure Std (T : Ext E) : Prop where
  inf : ∀ v, ∃ σ : Qbar →+* ℂ, ∀ a, T.inf v a = ‖σ a‖
  fin : ∀ v, IsNonarchimedean (T.fin v)

variable (F) in
structure ValuationComparison (T : Ext E) where
  inf : InfinitePlace E → InfinitePlace F
  fin : FinitePlace E → FinitePlace F
  t : FinitePlace E → ℝ
  pos : ∀ v, 1 ≤ t v
  inf_eq : ∀ v (a : F), T.inf v (up a) = inf v a
  finPow : ∀ v (a : F), T.fin v (up a) = fin v a ^ t v
  fibre : ∀ l, {v | fin v = l}.Finite
  sumMultFormula : ∀ φ : InfinitePlace F → ℝ,
    finrank ℚ F * ∑ v, v.mult * φ (inf v) = finrank ℚ E * ∑ l, l.mult * φ l
  finsum_fibre_eq_finrank_mul : ∀ φ : FinitePlace F → ℝ, (Function.support φ).Finite →
    finrank ℚ F * ∑ᶠ v, t v * φ (fin v) = finrank ℚ E * ∑ᶠ l, φ l

end

def StandardExtensionExists : Prop := ForallNumberField fun E _ _ _ => ∃ T : Ext E, Std T
def ExtensionFact : Prop := StandardExtensionExists

def RestrictionProperty : Prop := ForallNumberField fun F _ _ _ => ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v →
  (∃ n : ℕ, n ≠ 0 ∧ v n < 1) → ∃ l : FinitePlace F, IsCompatible6 v l
def FinitePlaceRestriction : Prop := RestrictionProperty

def FinitePlaceNormalization : Prop := ForallNumberField fun F _ _ _ => ∀ v (l : FinitePlace F), IsCompatible6 v l →
  ∃ v' : AbsoluteValue Qbar ℝ, (∀ a : F, v' (up a) = l a) ∧ ∀ a, v' a ≤ 1 ↔ v a ≤ 1
def FinitePlaceNormalization2 : Prop := FinitePlaceNormalization

def NumberFieldPlaceFacts : Prop := ForallNumberField fun E _ _ _ =>
  (∀ (T : Ext E) (φ : InfinitePlace E → ℝ) (ψ : FinitePlace E → ℝ), ∃ y : AbsoluteValue Qbar ℝ → ℝ,
    (∀ v, y (T.inf v) = φ v) ∧ ∀ v, y (T.fin v) = ψ v) ∧
  (∀ Z : Finset Qbar, ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra E' Qbar),
    IsInBaseField E ≤ IsInBaseField E' ∧ ∀ a ∈ Z, IsInBaseField E' a) ∧
  (∀ a : Qbar, (∀ γ : Qbar ≃ₐ[E] Qbar, γ a = a) → IsInBaseField E a) ∧ 0 ≤ logAbsDiscriminant2 E ∧
  ∀ n : ℕ, n ≠ 0 → (Function.support fun v : FinitePlace E => Real.log (v n)).Finite ∧
    ∑ᶠ v : FinitePlace E, Real.log (v n) = -(finrank ℚ E * Real.log n)
def PlainFactsStatement : Prop := NumberFieldPlaceFacts

def InfinitePlaceSumFormula : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (φ : InfinitePlace F → ℝ),
    ∑ v : InfinitePlace E, v.mult * φ (v.comap (algebraMap F E)) = finrank F E * ∑ l, l.mult * φ l
def InfiniteSumFact : Prop := InfinitePlaceSumFormula

def FinitePlaceFibreDecomposition : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  ∃ (f : FinitePlace E → FinitePlace F) (t : FinitePlace E → ℕ), (∀ v, 0 < t v) ∧
    (∀ v (a : F), v (algebraMap F E a) = f v a ^ t v) ∧
    ∀ l, ∃ S : Finset (FinitePlace E), (∀ v, v ∈ S ↔ f v = l) ∧ ∑ v ∈ S, t v = finrank F E
def FiniteFibreFact : Prop := FinitePlaceFibreDecomposition

def BelowDataExists : Prop := ForallNumberField fun F _ _ _ => ForallNumberField fun E _ _ _ => ∀ T : Ext E, IsInBaseField F ≤ IsInBaseField E →
  Nonempty (ValuationComparison F T)
def BelowFromSumFormulas : Prop := InfinitePlaceSumFormula → FinitePlaceFibreDecomposition → BelowDataExists

def LogHeightMatchesUp : Prop := ForallNumberField fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E),
  Height.logHeight a = finrank ℚ E * absoluteLogHeight2 fun i => up (a i)
def HeightMatchFromSumFormulas : Prop := InfinitePlaceSumFormula → FinitePlaceFibreDecomposition → LogHeightMatchesUp

def LocalHeightSumFormulas : Prop := ForallNumberField fun E _ _ _ => ∀ (T : Ext E) (ι : Type) [Finite ι] (a : ι → Qbar),
  (∀ i, IsInBaseField E (a i)) → (a ≠ 0 → (Function.support fun v => Real.log (⨆ i, T.fin v (a i))).Finite ∧
    T.total_layout_size_le (fun v => Real.log (⨆ i, v (a i))) = finrank ℚ E * absoluteLogHeight2 a) ∧
  (Function.support fun v => Real.log (max 1 (⨆ i, T.fin v (a i)))).Finite ∧
    T.total_layout_size_le (fun v => Real.log (max 1 (⨆ i, v (a i)))) = finrank ℚ E * ht a
def SumFormulaFromHeightMatch : Prop := LogHeightMatchesUp → LocalHeightSumFormulas

def HeightMonotonicity : Prop := (∀ (ι κ : Type) [Finite ι] [Finite κ] (a : ι → Qbar) (a' : κ → Qbar),
  (∀ j, a' j = 0 ∨ a' j = 1 ∨ ∃ i, a' j = a i) → 0 ≤ ht a' ∧ ht a' ≤ ht a) ∧
  ForallNumberField fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E) (i : ι),
    Height.logHeight₁ (a i) ≤ finrank ℚ E * ht fun i => up (a i)
def MonotonicityFromPlainFacts : Prop := NumberFieldPlaceFacts → LogHeightMatchesUp → HeightMonotonicity

def UniformizersExist : Prop := ∀ (F : Type) [Field F] [NumberField F], Nonempty (PrimeUniformizerData F)
def UniformizerFact : Prop := UniformizersExist

def CorrectionSumBoundedByDisc : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : PrimeUniformizerData F),
  (Function.support P.ramificationIndex).Finite ∧ ∑ᶠ l, P.ramificationIndex l ≤ logAbsDiscriminant2 F
def CorrectionSumFact : Prop := CorrectionSumBoundedByDisc

def SmallIntegralBasisExists : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (logAbsDiscriminant2 F + 1))
def SmallBasisFact : Prop := SmallIntegralBasisExists

def SimultaneousValuationApproximation : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (logAbsDiscriminant2 F + 1))
def ApproximationFromSmallBasis : Prop := SmallIntegralBasisExists → SimultaneousValuationApproximation

def FinitePlaceApproximationWithHeightBound : Prop := ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + logAbsNorm l) + logAbsDiscriminant2 F + 1)
def HeightApproximationReduction : Prop := NumberFieldPlaceFacts → LogHeightMatchesUp → UniformizersExist → SimultaneousValuationApproximation → FinitePlaceApproximationWithHeightBound

def Flat : Prop := ForallNumberField fun F _ _ _ => ∀ v (l : FinitePlace F), IsCompatible6 v l → ∀ (ι : Type) [Finite ι]
  (x : ι → Qbar), (∀ i, v (x i) ≤ 1) → ∃ (n : ℕ) (β : Fin n → Qbar) (z : Fin n → ι → F), LinearIndependent F β ∧
    (∀ j, v (β j) ≤ 1 ∧ ∀ i, l (z j i) ≤ 1) ∧ ∀ i, x i = ∑ j, β j * up (z j i)
def FlatFact : Prop := Flat

structure PlaceProperties : Prop where
  ext : StandardExtensionExists
  restrict : RestrictionProperty
  root : FinitePlaceNormalization
  plain : NumberFieldPlaceFacts
  below : BelowDataExists
  rel : LogHeightMatchesUp
  sum : LocalHeightSumFormulas
  part : HeightMonotonicity
  exists_primes_under_ker_containing_and_avoiding : UniformizersExist
  not_dvd_different_of_not_mem : CorrectionSumBoundedByDisc
  patch : FinitePlaceApproximationWithHeightBound
  flat : Flat

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
