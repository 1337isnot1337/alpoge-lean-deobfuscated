/- Reading edition
Combines the pairing condition, the right intermediate consequence, extended group law
consequences, and two auxiliary inputs to establish the graph subgroup condition.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.L.LatticeTorsionCountsAndFiniteness
import P.Heights.L.LatticeIntegralityAndGraphMaps
set_option autoImplicit false

theorem CanonicalHeights2.P.graph_subgroup_of_pairing_inputs (pairing5 : CanonicalHeights2.TensorProductThetaEmbedding) (hul : CanonicalHeights2.SubgroupClosurePeriodSubspace) (sub : CanonicalHeights2.DensePeriodSubspaceIsTop) (extended_group_law_consequences : CanonicalHeights2.SubgroupClosureAndRationality) (hLift50 : CanonicalHeights2.TwistedTensorAdditionAndSpans) : CanonicalHeights2.TwistedTorsionPeriodLift := by
  intro g I G _ _ e Λ u H ϑ x f L s g' Λ' u' H' evalMap Γ gammaMap f' den hDen
  obtain ⟨Λ₂, hLambda, H₂, bs, hBasis, hp⟩ := pairing5 g I G e Λ u H ϑ x f g' I G e Λ' u' H' evalMap _ f' rfl
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (G × G), (Δ : Set (G × G)) = CanonicalHeights2.degree4 Γ 0 := ⟨Γ.map ((AddMonoidHom.id G).prod (AddMonoidHom.id G)),
    congrArg (· '' (Γ : Set G)) (funext fun a => congrArg (Prod.mk a) (add_zero a).symm)⟩
  have m : ∀ a ∈ Γ, (a, a) ∈ Δ := fun a q => hΔ.ge ⟨a, q, congrArg (Prod.mk a) (add_zero a)⟩
  obtain ⟨U, n, n0, hUSpec, hU⟩ := hul _ _ e Λ₂ hLambda bs _ H₂ _ Δ hBasis
  obtain ⟨L', xPrime⟩ := (hLift50 I G x L s gammaMap).1
  obtain ⟨Y, hY⟩ := (extended_group_law_consequences _ _ _ L' xPrime).1 Δ
  obtain ⟨b, hb⟩ := CanonicalHeights2.P.BasisChange3.right_independent_of_basis_change Λ f.base.localShiftPoint.1 f.base.localShiftPoint.2
  obtain ⟨b', hb'⟩ := CanonicalHeights2.P.BasisChange3.right_independent_of_basis_change Λ' f'.base.localShiftPoint.1 f'.base.localShiftPoint.2
  exact CanonicalHeights2.P.LatticeGraphMaps.evalGraphClosure b hb b' hb' f.base.jet_block_map_eq_top f'.base.jet_block_map_eq_top f.base.ker.1 f'.base.ker f'.base.tor hp Γ Y (fun a q => hY.ge fun _ _ h => h _ (m a q))
    (fun c q => hDen c ((congrArg (CanonicalHeights2.valClosure (CanonicalHeights2.hGram x s)) hΔ).le (hY.le q))) U n0 hUSpec (fun z p q v => hY.ge ((hU z p q).1 v)) (fun z a q v => (hU z _ v).2 (m a q))
    fun V r d => sub g G e Λ u f.base I H ϑ x V n f.hTheta30 f.ne f.val f.inj n0 r fun c j p h => den c j p fun a q => h a (d a q)
