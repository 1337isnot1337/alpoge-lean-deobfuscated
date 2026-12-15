/- Reading edition
Proves that a multiplicity-weighted sum over zeros of a finite product of entire
functions, each nonvanishing at a common point, equals the sum of the corresponding zero
sums of the factors.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.E.EntireFunctionZeroMultiplicities

namespace Deduction2
namespace Core
namespace LocalZeroCount

open Complex Filter Topology Metric

private lemma analyticOrder_prod_eq_sum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ j ∈ S, Differentiable ℂ (F j)) (s₀ : ℂ) (h₀ : ∀ j ∈ S, F j s₀ ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) z = ∑ j ∈ S, analyticOrderNatAt (F j) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h1 : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) z = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)
    simp [analyticOrderNatAt, h1]
  | insert a S ha ih =>
    have hFa : Differentiable ℂ (F a) := hF a (Finset.mem_insert_self a S)
    have hDiffS : ∀ j ∈ S, Differentiable ℂ (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hFaNe : F a s₀ ≠ 0 := h₀ a (Finset.mem_insert_self a S)
    have hFjNe : ∀ j ∈ S, F j s₀ ≠ 0 := fun j hj => h₀ j (Finset.mem_insert_of_mem hj)
    have hDiffProd : Differentiable ℂ (fun s => ∏ j ∈ S, F j s) := by
      intro s
      exact DifferentiableAt.fun_finsetProd (fun j hj => hDiffS j hj s)
    have hP0 : (fun s => ∏ j ∈ S, F j s) s₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr hFjNe
    have hProdInsert : (fun s => ∏ j ∈ insert a S, F j s) = F a * (fun s => ∏ j ∈ S, F j s) := by
      funext s
      simp [Finset.prod_insert ha]
    rw [hProdInsert, analyticOrderNatAt_mul (hFa.analyticAt z) (hDiffProd.analyticAt z)
      (Deduction2.Core.ZeroCount.analytic_order_at_ne_top_of_ne_zero (F a) hFa s₀ hFaNe z)
      (Deduction2.Core.ZeroCount.analytic_order_at_ne_top_of_ne_zero _ hDiffProd s₀ hP0 z), ih hDiffS hFjNe, Finset.sum_insert ha]

private lemma support_order_weight_subset_zeros (F : ℂ → ℂ) (g : ℂ → ℝ) :
    Function.support (fun ρ : ℂ => (analyticOrderNatAt F ρ : ℝ) * g ρ) ⊆ {ρ | F ρ = 0} := by
  intro ρ hρ
  by_contra h
  apply hρ
  have h0 : analyticOrderAt F ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr h)
  simp [analyticOrderNatAt, h0]

theorem zeroMultiplicitySumReal_prod {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ j ∈ S, Differentiable ℂ (F j)) (s₀ : ℂ) (h₀ : ∀ j ∈ S, F j s₀ ≠ 0) (g : ℂ → ℝ)
    (hg : ∀ j ∈ S, Summable (fun ρ : {ρ : ℂ // F j ρ = 0} =>
      (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * g ρ)) :
    zeroMultiplicitySumReal (fun s => ∏ j ∈ S, F j s) g = ∑ j ∈ S, zeroMultiplicitySumReal (F j) g := by
  classical
  have hsum : ∀ j ∈ S, Summable (fun ρ : ℂ => (analyticOrderNatAt (F j) ρ : ℝ) * g ρ) := by
    intro j hj
    have h1 := (summable_subtype_iff_indicator (s := {ρ | F j ρ = 0})
      (f := fun ρ : ℂ => (analyticOrderNatAt (F j) ρ : ℝ) * g ρ)).mp (by exact hg j hj)
    rwa [Set.indicator_eq_self.mpr (support_order_weight_subset_zeros (F j) g)] at h1
  have hDivisorSum : ∀ j ∈ S, zeroMultiplicitySumReal (F j) g = ∑' ρ : ℂ, (analyticOrderNatAt (F j) ρ : ℝ) * g ρ := by
    intro j _
    unfold zeroMultiplicitySumReal
    exact tsum_subtype_eq_of_support_subset (s := {ρ | F j ρ = 0})
      (support_order_weight_subset_zeros (F j) g)
  have hP : zeroMultiplicitySumReal (fun s => ∏ j ∈ S, F j s) g = ∑' ρ : ℂ,
      (analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) ρ : ℝ) * g ρ := by
    unfold zeroMultiplicitySumReal
    exact tsum_subtype_eq_of_support_subset (s := {ρ | (fun s => ∏ j ∈ S, F j s) ρ = 0})
      (support_order_weight_subset_zeros _ g)
  rw [hP]
  have hFunEq : (fun ρ : ℂ => (analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) ρ : ℝ) * g ρ) =
      fun ρ => ∑ j ∈ S, (analyticOrderNatAt (F j) ρ : ℝ) * g ρ := by
    funext ρ
    rw [analyticOrder_prod_eq_sum S F hF s₀ h₀ ρ, Nat.cast_sum, Finset.sum_mul]
  rw [hFunEq, Summable.tsum_finsetSum hsum]
  exact Finset.sum_congr rfl (fun j hj => (hDivisorSum j hj).symm)

end LocalZeroCount
end Core
end Deduction2
