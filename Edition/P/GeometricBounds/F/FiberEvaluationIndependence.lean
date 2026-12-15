/- Reading edition
Proves that evaluation vectors of distinct points in a fiber are linearly independent,
bounding the fiber cardinality by the polynomial basis size.
-/

import P.GeometricBounds.L.LaurentPoleOrderToolkit
import P.GeometricBounds.F.FiberEvaluationMatricesAndDeterminants

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : WeightedPlaneAndMonicCoefficients k d}

private theorem IsPolyBasis.linearIndependent_fiber_evaluations (hb : IsPolyBasis φ b) (T : ℂ) :
    LinearIndependent ℂ fun (x : periodPoints2 φ T) (a : Fin k) => x.1 (b a) := by
  have hli := (linearIndependent_algHom_toLinearMap ℂ A ℂ).comp _ (Subtype.val_injective (p := (· ∈ periodPoints2 φ T)))
  rw [linearIndependent_iff'] at hli ⊢
  refine fun s l hl => hli s l (LinearMap.ext fun y => ?_)
  obtain ⟨q, hq⟩ := (hb y).exists
  have h1 : ∀ a, ∑ x ∈ s, l x * x.1 (b a) = 0 := fun a => by simpa using congrFun hl a
  have h2 : ∀ x : periodPoints2 φ T, x.1 y = ∑ a, (q a).eval T * x.1 (b a) := fun x => by rw [hq, eval_polynomial_sum_on_fiber x.2]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [mul_left_comm _ ((q a).eval T)]
  rw [← Finset.mul_sum, h1, mul_zero]

theorem IsPolyBasis.periodPoints_finite (hb : IsPolyBasis φ b) (T : ℂ) : (periodPoints2 φ T).Finite :=
  (hb.linearIndependent_fiber_evaluations T).finite

theorem IsPolyBasis.fiber_ncard_le_basis_size (hb : IsPolyBasis φ b) (T : ℂ) : (periodPoints2 φ T).ncard ≤ k := by
  have := (hb.periodPoints_finite T).fintype
  have h := (hb.linearIndependent_fiber_evaluations T).fintype_card_le_finrank
  rwa [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card] at h

end ArithmeticCore.MilnorWood2.LaurentBasics
