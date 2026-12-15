/- Reading edition
Combines pullback properties and pairwise coprimality of invariant forms to prove the
invariant subfield implication, and chains the fibration exclusion into the overall
implication sequence.
-/

import P.AdditionalResults.I.InvariantQuotientsFromCoprimeForms
import P.AdditionalResults.A.AlgebraicDependenceOfFormRatios
import P.AdditionalResults.A.AlgebraicityInTranscendenceDegreeTwo
import P.AdditionalResults.B.BihomogeneousRenameAndFibrationExclusion
import P.AdditionalResults.I.ImplicationChainFromFibrationExclusion
import P.AdditionalResults.F.FibrationFromAlgebraicPullbackQuotient
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.TraceForms
open MvPolynomial IntermediateField ArithmeticBackground
open BoundContext (embed2)
variable {κ : Type} [Field κ]

theorem invariant_subfield_reduction_holds : PowerSpanFromAlgebraicity := fun wittAdditionPullback scaledPairConfig κ _ _ _ f d2 T O E scaleChain hE evenLinearForm piNorm hT => by
  classical
  have cp : ∀ i j, i ≠ j → IsRelPrime ((f.pow i).pull E) ((f.pow j).pull E) := fun i j ne => by
    wlog l : i < j generalizing i j
    · exact (this j i ne.symm (by omega)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    rw [add_assoc, pull_pow_add2]
    exact (wittAdditionPullback.1 κ 2 _).2 _ _ (hE.irreducible.isRelPrime_iff_not_dvd.2 fun h => piNorm ⟨evenLinearForm, fun E' _ d =>
      ⟨E, 0, ⟨hE, evenLinearForm, k + 1, k.succ_pos, h⟩, by rwa [HomogeneousSelfMap.pow_zero2, HomogeneousSelfMap.one_pull]⟩⟩)
  obtain ⟨H, hH⟩ : ∃ H, H = fun i : Fin 4 => (f.pow i).pull E ^ f.d ^ (3 - i : ℕ) := ⟨_, rfl⟩
  have H0 : ∀ i, H i ≠ 0 := fun i => hH ▸ pow_ne_zero _ ((f.pow i).pull_form_and_total_degree evenLinearForm).1.1
  have H1 : ∀ i j, i ≠ j → IsRelPrime (H i) (H j) := fun i j ne => hH ▸ (cp i j (Fin.val_ne_of_ne ne)).pow
  have H2 : ∀ i, ¬ IsUnit (H i) := fun i u => by
    have := (isUnit_iff_totalDegree_of_isReduced.1 ((isUnit_pow_iff (pow_pos f.d_pos _).ne').1 (hH ▸ u :))).2
    rw [((f.pow i).pull_form_and_total_degree evenLinearForm).2, mul_eq_zero, or_iff_right (f.pow i).d_pos.ne', totalDegree_eq_zero_iff_eq_C] at this
    exact hE.not_unit (this ▸ (Ne.isUnit fun z => hE.ne_zero (this.trans (by simp [z]))).map C)
  have hh : ∀ i, (H i).IsHomogeneous (f.d ^ 3 * E.totalDegree) := fun i => by
    have := ((f.pow i).pull_is_homogeneous evenLinearForm.2).pow (f.d ^ (3 - i : ℕ))
    rwa [f.pow_degree, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2), ← congrFun hH i] at this
  have hG : ∀ i, H i ∣ (∏ i ∈ Finset.range 4, (f.pow i).pull E) ^ f.d ^ 3 := fun i => by
    rw [congrFun hH i]
    exact (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i => (f.pow i).pull E) (Finset.mem_range.2 i.2)) _).trans
      (pow_dvd_pow _ (Nat.pow_le_pow_right f.d_pos (Nat.sub_le _ _)))
  obtain ⟨m, A, B, hA, hB, hASpec, hBSpec, hQuotSpec⟩ := exists_invariant_quotient_of_coprime_forms scaleChain hh H0 H1 H2 hG fun A n h => hT A (f.d ^ 3 * n) 4 (by rwa [pow_mul])
  have inj := IsFractionRing.injective (ArithmeticCompatibleForms κ 2) (Frame2 κ)
  have hRatioTransc : Transcendental κ (survives A B) := fun h => by
    obtain ⟨a, z⟩ := exists_algebraMap_eq_of_isAlgebraic h
    refine hQuotSpec a (inj ?_)
    rw [map_mul]
    exact ((eq_div_iff ((map_ne_zero_iff _ inj).2 hASpec)).1 ((IsScalarTower.algebraMap_apply κ (ArithmeticCompatibleForms κ 2) (Frame2 κ) a).symm.trans z)).symm
  have hFieldLe : ratioField κ ≤ adjoin κ (embed2 fun i : Fin (2 + 1) => algebraMap (ArithmeticCompatibleForms κ 2) (Frame2 κ) (X i)) :=
    adjoin.mono κ _ _ fun a ⟨i, h⟩ => ⟨i.1, i.2, h.symm⟩
  exact fibration_of_algebraic_pullback_quotient (AlgebraicClosure (Frame2 κ)) wittAdditionPullback scaledPairConfig d2 hA hB hRatioTransc (isAlgebraic_map_adjoin (IsScalarTower.toAlgHom κ (Frame2 κ) (AlgebraicClosure (Frame2 κ)))
    (isAlgebraic_over_transcendental_of_trdeg_two scaleChain.lt scaleChain.exists_eq_of_isIntegralElem (fun a m => not_algebraicIndependent_in_projective_adjoin _ a fun i => hFieldLe (m i)) hBSpec (scaleChain.pull _ _ hBSpec) hRatioTransc))

theorem implication_chain_holds : FrameGluingFromCases := implication_chain_of_fibration_exclusion false_of_fibration_and_dense_points

end SupplementaryConditions.TraceForms
