/- Reading edition
Combines eventual irreducibility modulo primes with valuation subring constructions to
obtain compatible reductions preserving linear and algebraic independence.
-/

import P.AdditionalResults.D.DerivationFramesAndCartierReduction
import P.AdditionalResults.V.ValuationSubringsFromTranscendenceBases
import P.AdditionalResults.G.GoodReductionOfPolarizedSystems
set_option autoImplicit false

noncomputable section
namespace DerivationHeights.Frame2
open MvPolynomial Filter IsLocalRing BoundContext ArithmeticBackground M
theorem M.irreducible_mod_p : IrreducibleModPrime := eventual_irred_of_residue_irred fun σ _ P i => by
  have := Fintype.ofFinite σ
  refine (almost_all_irreducible_reduction i).imp fun n h => ⟨h.1, fun p q l V v => (congrArg Irreducible ?_).mp (h.2 p q l V v)⟩
  rw [reducePoly, support_map_of_injective _ (Int.castRingHom Qbar).injective_int]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_monomial, coeff_map]
  exact congrArg _ ((dif_pos (intCast_mem V _)).trans (map_intCast (residue V) _))
theorem M.hFlatRep (K : Type) [Field K] [r : boundedStrip K] : FgRegularField K := finitelyGenerated_property r.fg r.reg
theorem M.reduce_coe2 {K : Type} [Field K] (O : ValuationSubring K) (a : O) : residueImage2 O a = residue O a := dif_pos a.2
theorem M.orbitPoint {P : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → P p) : ∀ᶠ p in primesAtTop, P p := eventually_inf_principal.2 h
theorem definingMatrixHeightBound_holds : DefiningMatrixHeightBound := by
  refine ⟨@W, orbitPoint (.of_forall fun p q => (equalityExponent rat_property q).lt), fun K _ _ a => orbitPoint ((mem_hom_iff_intertwines (chosen_trans_basis_spec (hFlatRep K)).2 a).mono fun p h q => h _ (equalityExponent (hFlatRep K) q)),
    fun K K' _ _ _ _ α => orbitPoint (eventually_comap_eq (hFlatRep K) irreducible_mod_p (hFlatRep K') α), fun K K' ι _ _ _ _ _ _ g hg => orbitPoint ?_, fun K ι _ _ _ z hz => orbitPoint ?_⟩
  · obtain ⟨f, b⟩ := chosen_trans_basis_spec (hFlatRep K')
    have := Fintype.ofFinite ι
    filter_upwards [indicator2 (hFlatRep K') irreducible_mod_p b (hFlatRep K) hg, eventually_all.2 fun i => mem_hom_iff_intertwines b (g i)] with p h m q o
    lift g to ι → W K' p using fun i => m i _ (equalityExponent (hFlatRep K') q)
    exact Fintype.linearIndependent_iff.2 fun c e => residue_coeff_eq_zero_of_sum_eq_zero o.bounded_of_le9.1 (β := o.β) (fun a k => ((congrArg o.β (reduce_coe2 _ a)).symm.trans
      (o.bounded_of_le9.2 a)).trans (reduce_coe2 _ ⟨_, k⟩)) (h _ (equalityExponent (hFlatRep K') q)) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (reduce_coe2 _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := chosen_trans_basis_spec (hFlatRep K)
    filter_upwards [gauss_norm_mul b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (equalityExponent (hFlatRep K) q)
    lift z to ι → W K p using h.mem
    rw [show (residueImage2 (W K p) ∘ fun i => (z i : K)) = _ from funext fun i => reduce_coe2 _ (z i)]
    exact @ResidueIndependenceConditions.upper_companion _ _ _ _ _ _ h _ (equalityExponent rat_property q).tailWittPolynomial o.β.toAlgebra
end DerivationHeights.Frame2
