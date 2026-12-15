/- Reading edition
Argues by contradiction using ultrapower constructions and the supplied inputs to
establish the stated finite generation proposition for fields.
-/

import P.AdditionalResults.S.SubfieldDescentAndFinitenessPipeline
import P.AdditionalResults.U.UniformGeneralTypeViaUltraproducts
import P.AdditionalResults.U.UltrapowerFieldEmbeddings

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.ConstantUltrapower
open Filter MvPolynomial Set IntermediateField GT UniformBounds2.ComputablePointCovers

theorem fg_field_bound_holds : UniformBounds2.GeneralTypeSubfieldFinitenessStep := by
  intro sub _ hSubHyp main_reduction hFinal k K _ _ _ _ _ fg
  by_contra H
  obtain ⟨V, v, hV⟩ := main_reduction k K inferInstance fg
  obtain ⟨σ, _, ξ, top, le⟩ := exists_generators_containing fg v
  obtain ⟨W, inj, hWProp, hWNeBot⟩ : ∃ W : ℕ → IntermediateField k K, W.Injective ∧ (∀ n, GeneralType2 k (W n)) ∧ ∀ n, W n ≠ ⊥ := by
    have e := (Set.Infinite.diff H (finite_singleton ⊥)).natEmbedding
    exact ⟨fun n => e n, Subtype.val_injective.comp e.injective, fun n => (e n).2.1, fun n => (e n).2.2⟩
  choose a b ha hb hDenomNe14 hW using fun n => (hV (W n) (hWProp n)).elim fun E p => exists_linear_fraction_generators (p.1.trans le) p.2 (hWNeBot n)
  obtain ⟨δ, d, T, hT, hξ⟩ := exists_bounded_degree_defining_set (k := k) ξ
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, hlSpec, h, hk, hy, top'⟩ := exists_ultraproduct_setup k (B := fun _ => K) fun _ => ξ
  have hTotalDegLe (n) (o : Option σ) : (o.elim 1 (a n)).totalDegree ≤ δ := by
    cases o
    exacts [totalDegree_one.trans_le δ.zero_le, (ha n _).trans d]
  have hb1 (n) := (hb n).trans d
  obtain ⟨η, hη⟩ := exists_ultraproduct_quotient_lift (B := fun _ => K) (ξ := fun _ => ξ) hlSpec ρ h hTotalDegLe hb1 hDenomNe14 hy
  have f := eventually_specialize_relations (B := fun _ => K) (ξ := fun _ => ξ) (Y := fun _ => {x | ∀ A ∈ T, eval x A = 0}) l ρ h (fun _ => hξ) (T := fun _ => T) (fun _ => hT) (fun _ => rfl) hTotalDegLe hb1 hDenomNe14 none
    (fun _ => rfl) hη
  have g := generalType_ultraproduct_adjoin (B := fun _ => K) sub hSubHyp l hlSpec ρ h hk hη f (fun i => .inr (some i)) hW hWProp
  obtain ⟨j, hj, fr⟩ := exists_algHom_constant_embedding l hlSpec ρ h hk top hy top'
  obtain ⟨C, e⟩ := hFinal k F E K j inferInstance fg fr _ g
  obtain ⟨C', e⟩ := target_matches l hlSpec ρ h j hj (w := fun n i => aeval ξ (a n i) / aeval ξ (b n)) (fun i => hη (.inr (some i))) e
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m p n q => inj ?_) e
  exact (hW m).trans ((Eq.trans p (Eq.symm q)).trans (hW n).symm)
end UniformBounds2.ConstantUltrapower
