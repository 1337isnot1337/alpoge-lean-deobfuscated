/- Reading edition
Proves that σ raised to the power R! fixes any algebraic number of degree at most R, and
hence fixes the whole field it generates over ℚ.
-/

import Mathlib
import P.SpecialPoints.A.AlgebraicNumberBoundStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction.CoordPolynomial
open Polynomial

theorem factorial_power_fixes_root (R : ℕ) (a : ℂ) (ha : flagWeightsSatisfy R a) (σ : ℂ ≃+* ℂ) : (σ ^ R.factorial) a = a := by
  classical
  obtain ⟨P, p0, d, -, e⟩ := ha
  let S : Finset ℂ := (P.aroots ℂ).toFinset
  have mem : ∀ z, z ∈ S ↔ aeval z P = 0 := fun z => by
    simp only [S, Multiset.mem_toFinset, mem_aroots', ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℤ ℂ).injective_int, p0,
      not_false_eq_true, true_and]
  have card : S.card ≤ R := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_map_le).trans d))
  refine PureShimura2.hasTranslationInvariantSize.remaining_condition card (fun z m => ?_) ((mem a).2 e)
  rw [mem] at m ⊢
  have : σ (aeval z P) = aeval (σ z) P := (aeval_algHom_apply ((σ : ℂ →+* ℂ).toIntAlgHom) z P).symm
  rw [← this, m, map_zero]

theorem factorial_power_fixes_adjoin : factorialPowerFixesField := by
  intro R a ha σ x hx
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℚ) x).1 hx
  rw [map_div₀, PureShimura2.hasTranslationInvariantSize.map_aeval_eq_aeval, PureShimura2.hasTranslationInvariantSize.map_aeval_eq_aeval, factorial_power_fixes_root R a ha σ]

end PureShimuraBounds2.QuantitativeReduction.CoordPolynomial
