/- Reading edition
Defines when two functions share a zero place and proves this relation is uniformly
definable for definable function families, along with reindexing stability of definable
value families.
-/

import P.Vojta.P.PlaceOrderArithmeticRestated
noncomputable section
namespace ArithmeticCore.Vojta.PlaceFamilyExtensions
open MvPolynomial ValuedFunctionFields

abbrev Z {K : Type} [Field K] [Algebra ℂ K] (u v : K) : Prop := ∃ P : Place5 ℂ K, P.OrderAtLeast3 1 u ∧ P.OrderAtLeast3 1 v

theorem definableFamily_reindex {Γ : GaussianRayAgreement} {W V : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (h : IsDefinableFamily Γ W a)
    (f : ∀ π, V π → W π) : IsDefinableFamily Γ V fun π x v => a π x (f π v) :=
  IsDefinableFamily.intro fun _ ρ j => h.pullback4 ρ fun π => f _ (j π)

theorem definable_common_zero (dl : DefinableLogic) (complexDefinable : DefinableComplexFunctions) (rel : CommonZeroAndDerivativeCriterion) (kl : DefinableFieldArithmetic) {Γ : GaussianRayAgreement}
    {C : ∀ π, Γ.X π → PlaneCurveField} {u v : ∀ π x, (C π x).K} (hc : UniformlyFilteredDefinable Γ C) (hu : definableFunctionFamily Γ C u)
    (hWitness : definableFunctionFamily Γ C v) : UniformlyDefinable Γ fun π x => Z (u π x) (v π x) := by
  obtain ⟨baseShift, hBaseChain, hBaseRest⟩ := hu.1
  obtain ⟨ev, hEvalChain, hEval⟩ := hWitness.1
  have hSumChain : ShiftChainCondition fun π => baseShift π + ev π + 1 := (hBaseChain.add hEvalChain).add (.const 1)
  refine UniformlyDefinable.congr (R := fun π x => ∀ y : ℕ × ℕ → ℂ,
      aeval ![u π x, v π x] (coordinateForm (baseShift π + ev π + 1) y) = 0 → y (0, 0) = 0) ?_ fun π x =>
    (rel (C π x).K (u π x) (v π x) _ (by have := hBaseRest π x; omega) (by have := hEval π x; omega)).1
  refine dl.existsFunction fun Γ' ρ a ha => dl.imp ?_ ?_
  · exact kl.eq (hc.pull ρ) (kl.coordinateForm (hc.pull ρ) (hSumChain.comp ρ.components2) (hu.pull ρ) (hWitness.pull ρ) ha)
      (kl.zero (hc.pull ρ))
  · exact complexDefinable.eq (ha.pullback4 (Hom.identity4 Γ') fun _ => ((0, 0) : ℕ × ℕ)) complexDefinable.zero

end ArithmeticCore.Vojta.PlaceFamilyExtensions
