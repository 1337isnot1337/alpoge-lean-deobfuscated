/- Reading edition
Proves that specialisation sends weighted components to homogeneous components, does not
raise total degree, and preserves boundedness of components.
-/

module
public import P.AbelianHeights.E.ExplicitPresentationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open MvPolynomial ArithmeticCore.V.Vojta

variable {c ι B : Type} [CommRing B] (w : ι → B)

private theorem specialise_monomial_isHomogeneous (s : c ⊕ ι →₀ ℕ) (a : ℤ) :
    (specializeRight3 c w (monomial s a)).IsHomogeneous
      (Finsupp.weight (Sum.elim (fun _ => 1) fun _ => 0) s) := by
  have hElimHomog (i : c ⊕ ι) : (Sum.elim X (fun j => C (w j)) i : MvPolynomial c B).IsHomogeneous
      (Sum.elim (fun _ => 1) (fun _ => 0) i) := by
    cases i with
    | inl j => exact isHomogeneous_X B j
    | inr j => exact isHomogeneous_C c (w j)
  rw [specializeRight3, coe_eval₂Hom, eval₂_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum,
    ← zero_add (Finset.sum _ _), eq_intCast, ← map_intCast (C : B →+* MvPolynomial c B)]
  refine (isHomogeneous_C c (a : B)).mul (IsHomogeneous.prod _ _ _ fun i _ => ?_)
  simpa [mul_comm] using (hElimHomog i).pow (s i)

private theorem left_weight_le_degree (s : c ⊕ ι →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ => 1) fun _ => 0) s ≤ s.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree]
  refine Finset.sum_le_sum fun i _ => ?_
  cases i <;> simp

theorem component_specialise_holds : componentSpecialiseStatement := by
  classical
  intro c ι B _ w n P
  refine ⟨?_, ?_, fun g ⟨hgMem, hsum⟩ => ?_⟩
  · induction P using MvPolynomial.induction_on' with
    | monomial s a =>
      rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial _ s a rfl),
        homogeneousComponent_of_mem (specialise_monomial_isHomogeneous w s a)]
      split_ifs <;> simp
    | add P Q hP hQ => simp only [map_add, hP, hQ]
  · conv_lhs => rw [P.as_sum, map_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    exact (specialise_monomial_isHomogeneous w s _).totalDegree_le.trans
      ((left_weight_le_degree s).trans (le_totalDegree hs))
  · have hsub : (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P).support ⊆
        P.support := by
      rw [support_weightedHomogeneousComponent]
      exact Finset.filter_subset _ _
    refine ⟨(totalDegree_le_of_support_subset hsub).trans hgMem, le_trans ?_ hsum⟩
    calc _ = ∑ s ∈ (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P).support,
          (P.coeff s).natAbs := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [support_weightedHomogeneousComponent, Finset.mem_filter] at hs
          simp [coeff_weightedHomogeneousComponent, hs.2]
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub

end ArithmeticCore.AbelianHeights2.WittVectors2
