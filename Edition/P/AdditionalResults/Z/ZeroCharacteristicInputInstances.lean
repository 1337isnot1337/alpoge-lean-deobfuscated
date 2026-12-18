/- Reading edition
Supplies instances of auxiliary inputs over algebraic number fields, including positive
monodromy decompositions from prime valuations and matrix height bounds assembled from
transport and growth results.
-/

import P.AdditionalResults.M.ModPReductionHypothesisStatements
import P.AdditionalResults.G.GoodReductionValuationRings
import P.AdditionalResults.C.CompatibleValuationSubringsAtLargePrimes
set_option autoImplicit false

noncomputable section
namespace DerivationHeights.ModPReduction
open IsLocalRing Filter BoundContext ArithmeticBackground DerivationHeights.ModPReduction.M
open DerivationHeights.Frame2 (residueImage2)
open DerivationHeights.Frame2.M (orbitPoint reduce_coe2 mem_hom_iff_intertwines gauss_norm_mul residue_coeff_eq_zero_of_sum_eq_zero)
theorem M.irreducible_mod_p {V : ℕ → ValuationSubring Qbar} (hV : ∀ p : ℕ, p.Prime → (V p).valuation p < 1) : IrreducibleModPrime V := fun σ _ P i => by
  have := Fintype.ofFinite σ
  obtain ⟨n, n0, h⟩ := almost_all_irreducible_reduction i
  refine (eventually_gt_atTop n).mono fun p l q t e => ?_
  obtain ⟨t', e1, e2⟩ := reduce_integral_polynomial_eq (V p) P fun m => by rw [← e, MvPolynomial.coeff_map]; exact (t.coeff m).2
  rw [MvPolynomial.map_injective _ Subtype.val_injective (e.trans e1.symm), e2]
  exact h p q (Nat.not_dvd_of_pos_of_lt n0 l) _ (hV p q)
theorem M.hFlatRep (k K : Type) [Field k] [Field K] [Algebra k K] [r : boundedStrip k K] : FinitelyGeneratedRegular k K := ⟨r.fg, r.reg⟩
theorem definingMatrixHeightBound_holds {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] : DefiningMatrixHeightBound k := by
  obtain ⟨_, V, _, _, hV⟩ := exists_prime_valuations k
  refine ⟨fun K _ _ => chosenValuation k V K, orbitPoint (.of_forall fun p q => (isGaussValuationAt_chosen self3 q (hV p q)).1.lt),
    fun K _ _ _ a => orbitPoint ((mem_hom_iff_intertwines (finite_transcendenceBasis_over_integers (hFlatRep k K)).2 a).mono fun p h q => h _ (isGaussValuationAt_chosen (hFlatRep k K) q (hV p q)).1),
    fun K K' _ _ _ _ _ _ α => orbitPoint ((eventually_comap_chosen_valuation_eq (hFlatRep k K) (irreducible_mod_p hV) (hFlatRep k K') α).mono fun p h q => h q (hV p q)),
    fun K K' ι _ _ _ _ _ _ _ _ _ g hg => orbitPoint ?_, fun K ι _ _ _ _ z hz => orbitPoint ?_⟩
  · obtain ⟨f, b⟩ := finite_transcendenceBasis_over_integers (hFlatRep k K')
    have := Fintype.ofFinite ι
    filter_upwards [eventually_coeff_valuation_le_of_linearIndependent (hFlatRep k K') (irreducible_mod_p hV) b (hFlatRep k K) hg, eventually_all.2 fun i => mem_hom_iff_intertwines b (g i)] with p h m q o
    have G := isGaussValuationAt_chosen (hFlatRep k K') q (hV p q)
    lift g to ι → chosenValuation k V K' p using fun i => m i _ G.1
    exact Fintype.linearIndependent_iff.2 fun c e => residue_coeff_eq_zero_of_sum_eq_zero o.bounded_of_le9.1 (β := o.β) (fun a k => ((congrArg o.β (reduce_coe2 _ a)).symm.trans
      (o.bounded_of_le9.2 a)).trans (reduce_coe2 _ ⟨_, k⟩)) (fun c _ l i => (h _ G c i).trans_lt l) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (reduce_coe2 _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := finite_transcendenceBasis_over_integers (hFlatRep k K)
    filter_upwards [gauss_norm_mul b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (isGaussValuationAt_chosen (hFlatRep k K) q (hV p q)).1
    lift z to ι → chosenValuation k V K p using h.mem
    rw [show (residueImage2 (chosenValuation k V K p) ∘ fun i => (z i : K)) = _ from funext fun i => reduce_coe2 _ (z i)]
    let _ : Algebra (ResidueField (chosenValuation k V k p)) (ResidueField (chosenValuation k V K p)) := o.β.toAlgebra
    exact residue_algebraicIndependent h _
end DerivationHeights.ModPReduction
