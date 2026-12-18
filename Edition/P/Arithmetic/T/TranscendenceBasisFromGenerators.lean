/- Reading edition
Shows that any finite family generating the field over ℚ contains a subfamily forming a
transcendence basis indexed by the transcendence degree.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework
public import P.Arithmetic.F.FiniteTranscendenceDerivationBasis

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.LogFormBoundedPresentation
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

theorem exists_transcendence_basis_subfamily (P : Pair) {ι : Type} [Finite ι] (y : ι → P.K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    ∃ S : Fin P.n → ι, IsTranscendenceBasis ℚ (y ∘ S) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) P.K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hy, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, htSub, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  have : Finite t := ((Set.finite_range y).subset htSub).to_subtype
  let e := (Finite.equivFin t).symm
  have hT : IsTranscendenceBasis ℚ (((↑) : t → P.K) ∘ e) := ht.comp_equiv e
  obtain ⟨b⟩ := ArithmeticCore.AmpleCotangent2.ForGenericSequence.nonempty_derivation_basis_of_trans_basis hT
  have hc : Nat.card t = P.n := by
    have := Module.Finite.of_basis P.basisOfQDerivations
    have h := (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis P.basisOfQDerivations)
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  choose S hS using fun j : Fin (Nat.card t) => htSub (e j).2
  refine ⟨S ∘ finCongr hc.symm, ?_⟩
  have hyS : y ∘ (S ∘ finCongr hc.symm) = (((↑) : t → P.K) ∘ e) ∘ finCongr hc.symm := by
    funext j
    exact hS _
  rw [hyS]
  exact hT.comp_equiv _

end ArithmeticCore.EffectiveHeights.LogFormBoundedPresentation
