/- Reading edition
Combines individual integrality arguments for normalized determinants to obtain one
positive exponent making every powered determinant ratio divided by the prescribed scalar
integral.
-/

module
public import P.Consequences.C.CotangentGenerationHeightBounds
public import P.Consequences.L.LogDerivativeByRowDeterminants
public import P.Consequences.C.ClearingDenominatorsInIntegralRelations
public import P.Consequences.C.CommonExponentForIntegralQuotients
public import P.Consequences.N.NonintegralInverseDerivationWitness

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

theorem determinant_integrality : DeterminantIntegrality := by
  classical
  intro K _ _ n g D A hA hK w s f hw _ _ _ hDetAux4 hIdentity2
  refine exists_common_integral_pow_div A _ hDetAux4 s fun I => ?_
  set y := (Matrix.of fun i => w (I i)).det / f
  by_cases hy0 : y = 0
  · exact ⟨1, one_pos, by rw [hy0, zero_pow one_ne_zero, zero_div]; exact isIntegral_zero⟩
  refine exists_pos_pow_div_isIntegral A (hDetAux4 I) s (by_contra fun hs => ?_)
  have hAB : A ≤ Algebra.adjoin ℚ (insert y⁻¹ (A : Set K)) :=
    fun a ha => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha)
  have hFG8 : (Algebra.adjoin ℚ (insert y⁻¹ (A : Set K))).FG := by
    obtain ⟨S, hS⟩ := hA
    refine ⟨insert y⁻¹ S, ?_⟩
    rw [Finset.coe_insert, ← Algebra.adjoin_insert_adjoin, hS]
  obtain ⟨O, δ, hO, hδ, hsMem⟩ := exists_log_deriv_outside_of_not_int _ hFG8
    (fun x => by obtain ⟨p, hp, q, hq, rfl⟩ := hK x; exact ⟨p, hAB hp, q, hAB hq, rfl⟩) hs
  exact hsMem (log_deriv_mem_of_det_ratios D A w s f hw hIdentity2 O (fun a ha => hO a (hAB ha)) δ
    (fun a ha => hδ a (hAB ha)) I hy0 (hO _ (Algebra.subset_adjoin (Set.mem_insert _ _))))

end ArithmeticResults.GeneratedCotangent2
