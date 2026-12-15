/- Reading edition
Derives a dimension statement for irreducible closed sets from a theta height
parallelogram bound by analyzing closed subsets of the period domain.
-/

import P.PureShimura.O.OptimalMaximalSubvarietyStatements
import P.PureShimura.G.GroupQuotientOptimalTransfer

set_option autoImplicit false
namespace PureShimura2.FiniteCoords
open Set Siegel2.F Siegel4.FiniteIndexZilberPink GradedForms

theorem dimension_statement_of_height : QuotientTransferReduction := fun n1 A G _ a Λ X 𝓕 𝓕' hFamily hFamilyPrime c n s1 s2 hIterates => by
  have hFamilyIterate := fun {W} (w : Siegel2.F.Subvariety2 X 𝓕 W) => defect_saturate_eq c.cl n1 n c.act c.finite_top (fun S u γ _ => s1 S u γ) s2 hIterates w
  have := c.fin
  have m : ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ s : Set (G ⧸ Λ),
      translateIntersection a V s ∈ 𝒦 := fun 𝒦 k V v s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [translateIntersection, biInter_empty, inter_univ]
    | insert _ _ ih => rw [translateIntersection, biInter_insert, inter_left_comm]; exact (k _ ((k V v).1 _)).2 _ ih
  have hFamilyAction := fun {W} (w : Siegel2.F.Subvariety2 X 𝓕 W) => subset_saturate c.act (subset_of_closed3 w.1)
  refine ⟨fun V W => down2 c n1 n hFamilyIterate, fun 𝒦 k V v W w => have i := m 𝒦 (fun V v => (k V v).2) V v _
    ⟨_, i, up c n1 n hFamilyIterate (k V v).1 (k _ i).1 w⟩, fun Z W z w h => ⟨⟨w, (hFamilyAction w).trans h.1.2⟩, fun Y y l => c.strict n.wf w.1 y.1 l
      ((hFamilyAction y.1).trans (h.2 ⟨c.sub2 y.1, (saturate_mono y.2).trans ((c.cl Z).1 z).2.subset⟩ (saturate_mono l)))⟩, fun Z W z h =>
    ⟨{q | W ⊆ cosetTranslate a Z q}, ⟨c.sub2 h.1.1, saturate_mono (subset_inter h.1.2 (subset_iInter₂ fun _ u => u))⟩, fun Y' y l => ?_⟩⟩
  obtain ⟨Y, hYMem, y2, rfl⟩ := exists_subvariety_of_saturate c.cl n1 n c.act c.finite_top y.1
    (m {V | Siegel2.F.Closed2 X 𝓕 V} (fun V v => ⟨c.mv V v, fun V' => (n1 A X 𝓕 n).1 V V' v⟩) Z z _) y.2
  obtain ⟨γ, t, b⟩ := exists_translate_containing n1 n c.finite_top h.1.1 hYMem.1 ((hFamilyAction h.1.1).trans l)
  exact (saturate_image c.act t (subset_of_closed3 hYMem.1)).superset.trans
    (saturate_mono (h.2 ⟨subvariety_image c.act c.finite_top t hYMem, eq_of_comp_equiv_symm_eq c z h.1.2 b y2⟩ b))

end PureShimura2.FiniteCoords
