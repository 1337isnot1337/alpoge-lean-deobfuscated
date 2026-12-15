/- Reading edition
Combines graph subgroup data, compatibility of lattice maps and heights, uniqueness of the
associated form, and finiteness of height zero points to establish the first joint
condition.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.T.ThetaProportionalityAndMatrixDescent
set_option autoImplicit false

open Matrix CanonicalHeights2.P.EquivariantBasisChanges in
theorem CanonicalHeights2.P.first_joint_of_inputs (hk : CanonicalHeights2.ProjectiveHeightLaws) (hFinMod : CanonicalHeights2.DefiningMatrixHeightBound) (cn : CanonicalHeights2.DomainThetaEmbeddingExists) (inducedMap : CanonicalHeights2.TwistedTorsionPeriodLift) (hyPolar : CanonicalHeights2.ThetaPullbackAndHeightAdditivity) (hConjugate3 : CanonicalHeights2.FormEqualityOfHeightsOnDenseSubgroup) (hHeightBounds2 : CanonicalHeights2.FiniteRationalZeroHeightSet) : CanonicalHeights2.LinearDescentOfTrivialTorsionFiber := by
  intro ι T D _ _ _ k R β x ξ τ m e g Λ u H ϑ W ρ J Γ s F boxFinset cp aevalClosure hSum hValAlg de st hScaleBound
  obtain ⟨L, G, eq, -⟩ := hFinMod ι T D k R β x ξ τ m
  obtain ⟨g', Λ', u', H', hLift, F₀⟩ := cn ι T D k R β x ξ τ m (e.comp s.toRingHom)
  have F' : FaithfulThetaEmbedding e Λ' u' H' hLift fun a => s ∘ x a := ⟨F₀.base, F₀.hTheta30, F₀.ne, F₀.val, F₀.inj, fun z c η o => F₀.all z c (s.symm ∘ η)
    (o.trans (congrArg (c • ·) (funext fun i => congrArg e (s.apply_symm_apply (η i)).symm)))⟩
  obtain ⟨N, n1, hSchedule⟩ := inducedMap g ι T e Λ u H ϑ x F L s g' Λ' u' H' hLift Γ eq.ResidueVector F' de hScaleBound
  obtain ⟨f, f1, f2⟩ := hyPolar.1 g ι T e Λ u H ϑ x F g' ι T e Λ' u' H' hLift _ F' rfl N n1
  have hFixGamma : ∀ a ∈ Γ, f a = a := fun a o => (F.base.jet_block_map_eq_top a).elim fun z p => eq_of_mem_graph_same_left F'.base (f1 z a p) (hSchedule z a o p)
  have e1 : Nᴴ * H' * N = H := hConjugate3 g ι T e Λ u H ϑ x F W ρ ι _ _ Γ boxFinset f2 de st
    ((hHeightBounds2 ι T D k R β x ξ τ m).subset fun a o => ⟨hValAlg a o.1, o.2⟩)
    (canonical_height_congr_on_subgroup Γ fun a o => ((hk ι ι (x (f a)) (x a)).2.2.1 s.toRingHom).trans (congrArg (fun b => ht (x b)) (hFixGamma a o)))
  have c1 := theta_translation_of_negation_symmetry F₀.base F₀.hTheta30 F₀.ne F₀.val J aevalClosure hSum
  have d1 := differentiable_comp_mulVec N F₀.hTheta30.diff
  choose M hM using fun i => cp (fun z => hLift (N *ᵥ z) i) (differentiable_pi.1 d1 i) fun l o z => by
    rw [← e1, pairing_conjTranspose_mul_mul, pairing_conjTranspose_mul_mul]
    exact (congrArg (fun w => hLift w i) (mulVec_add N z l)).trans (congrFun (c1 _ (n1 l o) _) i)
  obtain ⟨P, hP⟩ := ratio_scalar_descends F.base F.hTheta30 F.ne F.val (y := fun a => s ∘ x (f a)) d1 (fun z => F₀.ne _) (fun z a p => F'.val _ _ (f1 z a p)) (Matrix.of M)
    fun z => funext fun i => hM i z
  refine ⟨P, fun a o => ?_⟩
  have := hP a
  rwa [hFixGamma a o] at this
