/- Reading edition
Shows scaled coefficient extraction at a place is linear over finite linear combinations,
then deduces a monomial dependence statement using the finite set of places with positive
order.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

section

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem scalar_descends_linear_combination (hC : FunctionFieldInputs) (P : Place5 k F) {z : F} (hz : P.order3 z = 1) (i : ℤ)
    {m : ℕ} (c : Fin m → k) (r : Fin m → F) :
    P.laurentCoeff z i (∑ j, c j • r j) = ∑ j, c j * P.laurentCoeff z i (r j) := by
  obtain ⟨φ, hφ, -⟩ := hC.latticeCount k F P z hz
  have key : ∀ f, P.laurentCoeff z i f = (φ f).coeff i := by
    intro f
    have hSupportPWO : (Function.support fun i => P.laurentCoeff z i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.order3 f, fun j hj => ?_⟩).isPWO
      by_contra h
      exact Function.mem_support.mp hj (by simp [Place5.laurentCoeff, not_le.mp h])
    simp only [hφ f, Place5.laurentExpansion, hSupportPWO, dite_true]
  rw [key, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hC' : algebraMap k (LaurentSeries k) (c j) = HahnSeries.C (c j) := by
    exact LaurentSeries.algebraMap_apply k (c j)
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, hC', HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    key, smul_eq_mul]

end

theorem monomial_dependence_of_inputs : MonomialDependenceOfInputs := by
  intro hC k F _ _ _ _ C u n r hu hint hsum
  obtain ⟨T, hT⟩ : ∃ T : Finset (Place5 k F), ∀ x, x ∈ T ↔ C x ∧ x.order3 u ≠ 0 :=
    ⟨_, fun x => (finite_setOf_order_ne_zero hC C hu).mem_toFinset⟩
  have hValNonneg : ∀ x, C x → 0 ≤ x.order3 u := fun x hx => (x.upperTail_iff_of_ne_zero hu).1 (hint x hx).1
  have hSumEq : ∑ x ∈ T, (x.order3 u).toNat = n := by
    have h1 : ∑ x ∈ T with C x, x.order3 u = n :=
      (finsum_cond_eq_finset_sum_filter C (fun x => x.order3 u) T fun x h1 h2 => (hT x).2 ⟨h1, h2⟩).symm.trans hsum
    rw [Finset.filter_true_of_mem fun x hx => ((hT x).1 hx).1] at h1
    have h2 : ((∑ x ∈ T, (x.order3 u).toNat : ℕ) : ℤ) = n := by
      rw [Nat.cast_sum, ← h1]
      exact Finset.sum_congr rfl fun x hx => Int.toNat_of_nonneg (hValNonneg x ((hT x).1 hx).1)
    exact_mod_cast h2
  let I := T.sigma fun x => Finset.range (x.order3 u).toNat
  let Φ : (Fin (n + 1) → k) →ₗ[k] (I → k) :=
    { toFun := fun c p => ∑ j, c j * p.1.1.laurentCoeff p.1.1.uniformizer5 (p.1.2 : ℤ) (r j)
      map_add' := by
        intro c c'
        funext p
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext p
        simp [Finset.mul_sum, mul_assoc] }
  have hdim : finrank k (I → k) < finrank k (Fin (n + 1) → k) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Finset.card_sigma, Fintype.card_fin]
    simp only [Finset.card_range]
    omega
  obtain ⟨c, hcKer, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  refine ⟨c, hc0, fun x hx => ?_⟩
  have hg0 : x.OrderAtLeast3 0 (∑ j, c j • r j) := x.bounded_sum27 hC.dualSpan _ _ _ fun j _ => by
    rw [Algebra.smul_def]
    simpa using x.bounded_mul67 hC.existence3 (x.ordGe_zero_algebraMap hC.valZero (c j)) ((hint x hx).2 j)
  by_cases hg : ∑ j, c j • r j = 0
  · left
    rw [hg, zero_div]
  by_cases hxT2 : x ∈ T
  · have hz := x.order_uniformizer hC.valNeZero
    have hVanish : ∀ i : ℕ, i < (x.order3 u).toNat → x.laurentCoeff x.uniformizer5 i (∑ j, c j • r j) = 0 := by
      intro i hi
      have h : Φ c ⟨⟨x, i⟩, Finset.mem_sigma.2 ⟨hxT2, Finset.mem_range.2 hi⟩⟩ = 0 := by
        rw [LinearMap.mem_ker.mp hcKer]
        rfl
      rw [scalar_descends_linear_combination hC x hz]
      exact h
    have hgn : 0 ≤ x.order3 (∑ j, c j • r j) := (x.upperTail_iff_of_ne_zero hg).1 hg0
    have hle : x.order3 u ≤ x.order3 (∑ j, c j • r j) := by
      by_contra hlt
      apply (hC.latticeWitness k F x x.uniformizer5 _ hz hg).2
      have h := hVanish (x.order3 (∑ j, c j • r j)).toNat (by omega)
      rwa [Int.toNat_of_nonneg hgn] at h
    right
    rw [x.order_div9 hC.existence3 hg hu]
    omega
  · have h0 : x.order3 u = 0 := by
      by_contra h
      exact hxT2 ((hT x).2 ⟨hx, h⟩)
    rw [div_eq_mul_inv]
    simpa using x.bounded_mul67 hC.existence3 hg0 (x.inv_upperTail_zero hC hu h0)

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
