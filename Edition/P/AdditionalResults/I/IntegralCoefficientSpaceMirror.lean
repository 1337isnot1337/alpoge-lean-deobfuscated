/- Reading edition
A parallel copy of the construction of a finitely generated integral coefficient space
with bounded generators, placed in a second namespace.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
set_option autoImplicit false

namespace ValuationHeights3.Assembly5
end ValuationHeights3.Assembly5
namespace DynamicalHeightDescent.Assembly5
open ValuationHeights3 ValuationHeights3.Assembly5
variable [HeightEliminationData]
open MvPolynomial BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences
attribute [local irreducible] SupplementaryConsequences.slotDegree
noncomputable section

theorem bounded_integral_coefficient_space : EffectiveNullstellensatz5 := fun M κ δ D k G ok => by
  classical
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := FinSuccPolynomial M Qbar) {P ∈ D.I | P.totalDegree ≤ k}).1
    (IsNoetherian.noetherian _)
  have l := ok.le
  have t2 := D.two
  choose h d e using fun i => ArithmeticCore.PointBounds2.nullstellensatz_effective_holds Qbar (Fin (M + 1)) (Option (Fin (M + 1)) ⊕ s) k
    (Sum.elim (fun o => o.elim (X i - 1) D.F) Subtype.val) (by
      rintro ((_ | j) | P)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (totalDegree_one.trans_le k.zero_le))
      · exact (D.mapFilt j).totalDegree_le.trans (by omega)
      · exact (s1 P.2).2) fun y => by_contra fun z => by
      obtain ⟨x, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Qbar) (K := AlgebraicClosure Qbar)).2.comp_left y
      simp only [aeval_algebraMap_apply, map_ne_zero, not_exists, not_not] at z
      have := z (.inl none)
      rw [D.nd x (ok.cut x fun P a b => (Submodule.span_le (p := defectIdeal Qbar x)).2 (fun Q c => z (.inr ⟨Q, c⟩))
        (s2.le (Submodule.subset_span ⟨a, b⟩))) (funext fun j => z (.inl (some j)))] at this
      simp at this
  obtain ⟨t, ht⟩ : ∃ t, t = ArithmeticCore.HeightGrowth.bezoutDegreeBound (Fintype.card (Fin (M + 1))) k := ⟨_, rfl⟩
  rw [← ht] at d
  obtain ⟨L, _, _, _, x, hx⟩ := BoundContext.D.trivialAbelianVariety D.prime
  refine ⟨t, ?_, fun i j => if x i = 0 then 0 else ∑ m ∈ Finset.range (t + 1), X i ^ (t - m) * homogeneousComponent m (h i (.inl (some j))),
    fun i => ?_⟩
  · have a := le_tower3 (a := M) (x := k) 0
    have b := self_le_T 0 k
    rw [ht, Fintype.card_fin]
    exact boostedConfig 5 0 ((((Le.pairSub a).add Le.discriminant_estimates_le_bound).add Le.discriminant_estimates_le_bound).mul (((Le.pairSub b).add Le.discriminant_estimates_le_bound).pow (((Le.pairSub a).add Le.discriminant_estimates_le_bound).add Le.discriminant_estimates_le_bound)))
  have hm : ∀ j, (∑ m ∈ Finset.range (t + 1), X i ^ (t - m) * homogeneousComponent m (h i (.inl (some j)))).IsHomogeneous t := fun j =>
    IsHomogeneous.sum _ _ _ fun m a => (Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 a)).subst
      ((isHomogeneous_X_pow i _).mul (homogeneousComponent_isHomogeneous m _))
  rw [← hx]
  by_cases z : x i = 0
  · simp only [if_pos z, zero_mul, Finset.sum_const_zero, sub_zero]
    exact ⟨Ideal.pow_mem_of_mem _ ((aeval_X x i).trans z) _ (by omega), fun _ => isHomogeneous_zero _ _ _⟩
  simp only [if_neg z]
  refine ⟨?_, hm⟩
  have w : ((x i)⁻¹ • x) i = 1 := inv_mul_cancel₀ z
  have u := congrArg (aeval ((x i)⁻¹ • x)) (e i)
  have v : ∀ P : s, aeval ((x i)⁻¹ • x) P.1 = 0 := fun P => Homogeneous3.ideal_le_smul_of_homogeneous D.hom hx.ge _ (s1 P.2).1
  have c : ∀ P : FinSuccPolynomial M Qbar, P.totalDegree ≤ t → ∑ m ∈ Finset.range (t + 1), aeval ((x i)⁻¹ • x) (homogeneousComponent m P) =
      aeval ((x i)⁻¹ • x) P := fun P b => by
    rw [← map_sum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ b)) fun m _ q => homogeneousComponent_eq_zero _ _
      (not_le.1 (mt Finset.mem_range_succ_iff.2 q)), sum_homogeneousComponent]
  show aeval x _ = 0
  rw [← smul_inv_smul₀ z x, ArithmeticBackground.aeval_smul_of_is_homogeneous ((isHomogeneous_X_pow i _).sub (IsHomogeneous.sum _ _ _ fun j _ => (hm j).mul (D.mapFilt j)))]
  refine mul_eq_zero_of_right _ ?_
  simp only [Fintype.sum_sum_type, Fintype.sum_option, map_add, map_sum, map_mul, map_sub, map_one, Sum.elim_inl, Sum.elim_inr,
    Option.elim, aeval_X, w, v, sub_self, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero] at u
  simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, w, one_pow, one_mul, c _ (d _ _), sub_eq_zero]
  exact u.symm

end
end DynamicalHeightDescent.Assembly5
