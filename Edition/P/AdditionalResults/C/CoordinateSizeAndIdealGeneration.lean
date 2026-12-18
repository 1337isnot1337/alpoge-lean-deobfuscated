/- Reading edition
Combines degree bounds for minimal primes with polynomial closure and prime witnesses to
relate coordinate sizes over independent parameters to generators of evaluation kernels.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialMonotonicity
import P.AdditionalResults.M.MinimalPrimeLiftingAndCoefficientDescent
set_option autoImplicit false

open MvPolynomial IntermediateField BoundContext ArithmeticBackground BoundConditions EffectiveAlgebra.Vojta
open Fintype (card)
open scoped Classical
noncomputable section
namespace ImportedFramework.K
namespace KernelConsequences
variable {σ τ : Type} {g : ℕ}
theorem productCoeff_X_mul {P : MvPolynomial σ Qbar} (h : productCoeff g P) (o : 1 ≤ g) (i : σ) : productCoeff (g + 1) (X i * P) :=
  ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; have := h.1; omega), fun m => by
    rw [coeff_X_mul']
    split_ifs
    exacts [(h.2 _).mono g.le_succ, boundedNum_zero (by omega)]⟩
theorem discriminant_estimates_le_bound (g : ℕ) : (g + 1) * (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ {j}, SupplementaryConsequences.Le j (SupplementaryConsequences.T 0 (U 0 g)) g := .pairSub ((le_U 0 g).trans (SupplementaryConsequences.self_le_T 0 _))
  le_uniform_of_tower_le 0 5 (.add (.mul (.add x .discriminant_estimates_le_bound) (.pow (.add x .discriminant_estimates_le_bound) x)) (.add (.add x x) .discriminant_estimates_le_bound))

theorem degreeGenerated_of_minimal_prime (right_base_of_compatible_forms : polynomialClosureProperties) (hFiberBounds4 : fiberIdealAndSubspaceBounds) (hundred_le_lam : boundedCommonFieldExtension) [Fintype σ] [Fintype τ] (a : card σ ≤ g) (b : card τ ≤ g) (H : σ → MvPolynomial τ Qbar)
    (d : ∀ l, (H l).totalDegree ≤ g) (p : Ideal (MvPolynomial τ Qbar)) [p.IsPrime] (hH : ∀ l, H l ∈ p)
    (hMinimal : ∀ p' : Ideal (MvPolynomial τ Qbar), p'.IsPrime → (∀ l, H l ∈ p') → p' ≤ p → p ≤ p') : degreeGenerated (U 11 g) p := by
  obtain ⟨K, _, _, cl, -, -, un, -⟩ := hundred_le_lam Qbar Qbar
  obtain ⟨q, hq, hLiftCondition, hLiftRelation⟩ := lift K H p hH hMinimal
  have n := discriminant_estimates_le_bound g
  have s : ∀ l, card (H l).support ≤ (g + 1) ^ g := fun l =>
    (Fintype.card_coe _).trans_le ((support_card_and_exponent_bounds (d l)).trans (Nat.pow_le_pow_right g.succ_pos b))
  have c : card (Σ l, (H l).support) ≤ g * (g + 1) ^ g := Fintype.card_sigma.trans_le
    ((Finset.sum_le_card_nsmul _ _ _ fun l _ => s l).trans (Nat.mul_le_mul_right _ a))
  rw [add_one_mul] at n
  have u : U 1 g ≤ U 1 (U 1 g) := le_U _ _
  have homogenizingEval : ∀ l, productCoeff (U 1 (U 1 g)) (gen H l) := fun l =>
    ((right_base_of_compatible_forms K ((Σ l, (H l).support) ⊕ τ) (H l).support (U 1 g) (by have := s l; rw [Fintype.card_sum]; omega)).2.1 _ fun m =>
      (productCoeff_X_mul ((productCoeff_monomial (g := g + 2) (by omega) (boundedNum_one (by omega)) (((le_totalDegree m.2).trans (d l)).trans (by omega))).reindex2 (by omega)
        Sum.inr_injective) (by omega) _).mono (by omega)).1
  have k := (hFiberBounds4 K τ (Σ l, (H l).support) (U 1 (U 1 g)) (by omega) cl).1 {w | ∀ l, aeval w (gen H l) = 0}
    (fun u => algebraMap Qbar K ((H u.1).coeff u.2)) un fun z z' e h l => (e _ (homogenizingEval l)).1 (h l)
  simp only [Set.mem_setOf_eq, aeval_generic_coefficients] at k
  have e := (k.2 q (.inr hq)).1
  refine le_antisymm (fun P m => dropUnit (Ideal.span {P ∈ p | P.totalDegree ≤ U 11 g}) (fun f h μ => Ideal.subset_span ⟨hLiftRelation f h.1 μ, ?_⟩)
    (e.le (hLiftCondition P m))) (Ideal.span_le.2 fun _ h => h.1)
  exact ((total_degree_map_linear_le μ f).trans h.2).trans (uniform_comp_le (uniform_comp_le (c := 2) le_rfl))
end KernelConsequences
open KernelConsequences
theorem coordinate_size_and_ideal_bounds2 (right_base_of_compatible_forms : polynomialClosureProperties) (cmp : HolomorphicCoordinateHeightComparison) (hFiberBounds4 : fiberIdealAndSubspaceBounds) (hClosureBounds2 : tupleAndIdealClosureBounds) (hundred_le_lam : boundedCommonFieldExtension) : coordinateSizeAndIdealBounds := fun K σ κ _ _ _ _ g c a y i => by
  have n := (Nat.le_add_left _ _).trans (discriminant_estimates_le_bound g)
  have c' : card (κ ⊕ σ) ≤ g := by rw [Fintype.card_sum]; omega
  have : (defectIdeal Qbar (Sum.elim y a)).IsPrime := RingHom.ker_isPrime _
  refine ⟨fun h => ?_, fun h => ?_, fun h r l m => ?_⟩
  · choose H H0 heightsBoundedBy hEval88 using fun l => (h l).2
    obtain ⟨L, _, _, -, _, _, -, gp⟩ := hundred_le_lam Qbar K
    have ev : ∀ f, aeval (algebraMap K L ∘ Sum.elim y a) f = 0 ↔ aeval (Sum.elim y a) f = (0 : K) := fun f : MvPolynomial (κ ⊕ σ) Qbar => by
      rw [show aeval (algebraMap K L ∘ Sum.elim y a) f = algebraMap K L (aeval (Sum.elim y a) f) from aeval_algebraMap_apply L _ f, map_eq_zero]
    have homogenizingEval : ∀ l, productCoeff (U 1 g) (rename (optionElimSum l) (map (algebraMap ℤ Qbar) (H l))) := fun l =>
      (((right_base_of_compatible_forms K (Option κ) Empty (g + 1) (by simp; omega)).2.2.1 _ (bounded_mono13 g.le_succ (heightsBoundedBy l))).mono (by omega)).reindex2 (by omega) (option_to_sum_injective l)
    obtain ⟨p, pp, s, le, hp⟩ := cmp L (κ ⊕ σ) Empty (U 1 g) (by rw [Fintype.card_empty]; omega)
      {w | ∀ l, aeval w (rename (optionElimSum l) (map (algebraMap ℤ Qbar) (H l))) = 0} (algebraMap K L ∘ Sum.elim y a)
      (fun z z' e h l => (e _ (homogenizingEval l)).1 (h l)) fun l => (ev _).2 ((aeval_rename_option_to_sum _ l _).trans ((aeval_map_algebraMap Qbar _ _).trans (hEval88 l)))
    obtain ⟨z, rfl⟩ := (gp _).1 p pp
    have e : defectIdeal Qbar z = defectIdeal Qbar (Sum.elim y a) := le_antisymm (fun f m => (ev f).1 (le m)) (KernelConsequences.min (z := Sum.elim y a) i
      (H := fun l => map (algebraMap ℤ Qbar) (H l))
      (fun l e => H0 l (map_injective _ (algebraMap ℤ Qbar).injective_int (e.trans (map_zero _).symm))) (defectIdeal Qbar z) (hp z (FrameworkConditions.self z))
      fun f m => (ev f).1 (le m))
    have u : U 1 g ≤ U 20 (U 1 g) := le_U _ _
    exact ((hClosureBounds2 K (κ ⊕ σ) σ (U 20 (U 1 g)) (by omega)).1 (Sum.elim y a) a ⟨by omega, e ▸ s⟩
      fun l => boundedRational_coord (Sum.elim y a) (by omega) (.inr l)).mono (uniform_comp_le (uniform_comp_le (c := 21) le_rfl))
  · choose H H0 hDegBound50 hEval88 using h
    have u : U 1 g ≤ U 11 g := uniform_mono
    exact ((hClosureBounds2 K (κ ⊕ σ) σ (U 11 g) (by omega)).2.2.2.1 (Sum.elim y a) .inr (degreeGenerated_of_minimal_prime right_base_of_compatible_forms hFiberBounds4 hundred_le_lam (by omega) c' (fun l => rename (optionElimSum l) (H l))
      (fun l => (totalDegree_rename_le _ _).trans (hDegBound50 l)) _ (fun l => (aeval_rename_option_to_sum _ l _).trans (hEval88 l))
        fun p _ hH le => KernelConsequences.min (z := Sum.elim y a) i H0 p hH le)).mono (uniform_comp_le le_rfl)
  · have s := (hClosureBounds2 K σ (Option κ) (U 1 g) (by rw [Fintype.card_option]; omega)).1 a (fun o => o.elim (a l) y) (h.mono (by omega)) (by
      rintro (_ | t)
      · exact boundedRational_coord a (by omega) l
      · obtain ⟨j, e⟩ := r ⟨t, rfl⟩
        have := boundedRational_coord a (g := U 1 g) (by omega) j
        rw [e] at this
        exact this)
    refine ⟨(by omega : card κ ≤ U 1 g).trans uniform_mono, exceptional_mono7 (g := U 1 (U 35 (U 1 g))) (uniform_comp_le (uniform_comp_le (c := 36) le_rfl))
      ((right_base_of_compatible_forms K (Option κ) Empty (U 35 (U 1 g)) (by simpa using s.1)).2.2.2.2.2.1 _ (by_contra fun z => ?_))⟩
    refine (i.option_iff_transcendental (a l)).1 (algebraicIndependent_iff.2 fun P e => ?_) (isAlgebraic_adjoin_iff.1 (mem_relative_closure_iff_algebraic.1 m))
    exact s.2.le (J := ⊥) (fun P e homogenizingEval => by_contra fun n => z ⟨P, n, homogenizingEval, e⟩) e

end ImportedFramework.K
