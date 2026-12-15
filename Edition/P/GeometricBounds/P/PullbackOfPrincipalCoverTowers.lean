/- Reading edition
Constructs the pullback of a principal covering tower along a continuous map and transfers
the specified group predicates from composed maps to the pullback.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.RootMonodromy

variable {B X Z : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Z]

private theorem isCoveringMap_pullback_projection {p : Z → B} (hp : IsCoveringMap p) {y : X → B} (hy : Continuous y) :
    IsCoveringMap fun q : {q : X × Z // y q.1 = p q.2} => q.1.1 := by
  intro x
  obtain ⟨hd, U, hxU, hU, hpU, H, hH⟩ := hp (y x)
  have mem : ∀ q : {q : X × Z // y q.1 = p q.2}, y q.1.1 ∈ U → p q.1.2 ∈ U := fun q hq => q.2 ▸ hq
  have back : ∀ u : y ⁻¹' U, ∀ i, y u.1 = p (H.symm (⟨y u.1, u.2⟩, i)).1 := fun u i => by
    rw [← hH]; simp
  let H' : ((fun q : {q : X × Z // y q.1 = p q.2} => q.1.1) ⁻¹' (y ⁻¹' U)) ≃ₜ (y ⁻¹' U) × (p ⁻¹' {y x}) :=
  { toFun := fun q => (⟨q.1.1.1, q.2⟩, (H ⟨q.1.1.2, mem q.1 q.2⟩).2)
    invFun := fun pt3 => ⟨⟨(pt3.1.1, (H.symm (⟨y pt3.1.1, pt3.1.2⟩, pt3.2)).1), back pt3.1 pt3.2⟩, pt3.1.2⟩
    left_inv := fun q => by
      have e : ((⟨y q.1.1.1, q.2⟩ : U), (H ⟨q.1.1.2, mem q.1 q.2⟩).2) = H ⟨q.1.1.2, mem q.1 q.2⟩ :=
        Prod.ext (Subtype.ext (q.1.2.trans (hH ⟨q.1.1.2, mem q.1 q.2⟩).symm)) rfl
      apply Subtype.ext; apply Subtype.ext
      simp only [e, Homeomorph.symm_apply_apply]
    right_inv := fun pt3 => by simp
    continuous_toFun := by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp (H.continuous.comp ?_))
      · exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
      · exact Continuous.subtype_mk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
        (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp
          (H.symm.continuous.comp (Continuous.prodMk ?_ continuous_snd)))) _) _
      exact Continuous.subtype_mk (hy.comp (continuous_subtype_val.comp continuous_fst)) _ }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := p ⁻¹' {y x})
    ⟨hd, y ⁻¹' U, hxU, hU.preimage hy, (hU.preimage hy).preimage (continuous_fst.comp continuous_subtype_val),
      H', fun _ => rfl⟩

@[instance_reducible]
private def pullbackAction (A : TowerConstants2 B) (y : X → B) : MulAction A.G {q : X × A.Z // y q.1 = A.π q.2} where
  smul g q := ⟨(q.1.1, g • q.1.2), q.2.trans (A.principal.inv g q.1.2).symm⟩
  one_smul _ := Subtype.ext (Prod.ext rfl (one_smul _ _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext rfl (mul_smul _ _ _))

private def pullbackTower2 (A : TowerConstants2 B) (y : X → B) (hy : Continuous y) : TowerConstants2 X := by
  letI := pullbackAction A y
  exact
  { G := A.G
    Z := {q : X × A.Z // y q.1 = A.π q.2}
    π := fun q => q.1.1
    principal :=
      { covering := (isCoveringMap_pullback_projection (isCoveringMap_iff_isCoveringMapOn_univ.2 A.principal.covering)
          hy).isCoveringMapOn
        cont := fun g => Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
          ((A.principal.cont g).comp (continuous_snd.comp continuous_subtype_val))) _
        inv := fun _ _ => rfl
        surj := fun x _ => by
          obtain ⟨z, hz⟩ := A.principal.surj (y x) (mem_univ _)
          exact ⟨⟨(x, z), hz.symm⟩, rfl⟩
        trans := fun q q' _ hq => by
          obtain ⟨g, hg, hu⟩ := A.principal.trans q.1.2 q'.1.2 (mem_univ _)
            (q'.2.symm.trans ((congrArg y hq).trans q.2))
          exact ⟨g, Subtype.ext (Prod.ext hq.symm hg), fun g' hg' => hu g' (congrArg (fun r => r.1.2) hg')⟩ }
    N := A.N
    residual := A.residual
    anti := A.anti
    free := A.free
    T := A.T
    t₀ := A.t₀
    c := A.c
    orderLaws := A.orderLaws
    compose2 := A.compose2 }

private theorem group_predicate_on_pullback (A : TowerConstants2 B) (y : X → B) (hy : Continuous y) (σ : ℂ → X) (P : A.G → Prop)
    (h : A.EventuallyMonodromySatisfies (y ∘ σ) P) : (pullbackTower2 A y hy).EventuallyMonodromySatisfies σ P := by
  refine h.mono fun r hr γ hγ hlift g hg => hr (fun θ => (γ θ).1.2) ?_ ?_ g ?_
  · exact (continuous_snd.comp continuous_subtype_val).comp_continuousOn hγ
  · exact fun θ hθ => (γ θ).2.symm.trans (congrArg y (hlift θ hθ))
  · exact congrArg (fun q => q.1.2) hg

theorem tower_pullback_property : towerPullbackProperty := fun _ _ _ _ A y hy =>
  ⟨pullbackTower2 A y hy, fun σ => ⟨fun _ h => group_predicate_on_pullback A y hy σ _ h,
    fun _ h => group_predicate_on_pullback A y hy σ _ h⟩⟩

end ArithmeticCore.MilnorWood2.RootMonodromy
