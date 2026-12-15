/- Reading edition
Constructs pullbacks along continuous configurations with distinct coordinates and
verifies the covering property and preservation of fiber cardinalities.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Topology

namespace ArithmeticCore.MilnorWood2.Order

section Pullback
variable {E B X : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]

private theorem isCoveringMapOn_pullback {f : E → B} {s : Set B} (hf : IsCoveringMapOn f s) {y : X → B}
    (hy : Continuous y) (hMemS13 : ∀ x, y x ∈ s) :
    IsCoveringMapOn (fun z : {p : X × E // y p.1 = f p.2} => z.1.1) univ := by
  intro x _
  obtain ⟨hI, U, hxU, hU, hfU, H, hH⟩ := hf (y x) (hMemS13 x)
  have hmem : ∀ z : {p : X × E // y p.1 = f p.2}, y z.1.1 ∈ U → z.1.2 ∈ f ⁻¹' U := fun z hz => by
    show f z.1.2 ∈ U
    rw [← z.2]
    exact hz
  have hComp : ∀ (u : U) (i : f ⁻¹' {y x}), f (H.symm (u, i)) = u := fun u i => by
    rw [← hH, Homeomorph.apply_symm_apply]
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage ⟨hI, y ⁻¹' U, hxU, hU.preimage hy,
    (hU.preimage hy).preimage (by fun_prop), ?_⟩
  refine ⟨
  { toFun := fun z => (⟨z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z.1 z.2⟩).2)
    invFun := fun w => ⟨⟨(w.1.1, H.symm (⟨y w.1.1, w.1.2⟩, w.2)), (hComp ⟨y w.1.1, w.1.2⟩ w.2).symm⟩, w.1.2⟩
    left_inv := fun z => by
      have h1 : H ⟨z.1.1.2, hmem z.1 z.2⟩ = (⟨y z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z.1 z.2⟩).2) :=
        Prod.ext (Subtype.ext ((hH _).trans z.1.2.symm)) rfl
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · show (H.symm (⟨y z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z.1 z.2⟩).2) : E) = z.1.1.2
        rw [← h1, Homeomorph.symm_apply_apply]
    right_inv := fun w => by
      refine Prod.ext (Subtype.ext rfl) ?_
      show (H ⟨(H.symm (⟨y w.1.1, w.1.2⟩, w.2) : E), _⟩).2 = w.2
      simp
    continuous_toFun := by
      refine Continuous.prodMk (by fun_prop) (continuous_snd.comp (H.continuous.comp ?_))
      exact Continuous.subtype_mk (by fun_prop) _
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _) _
      exact continuous_subtype_val.comp (H.symm.continuous.comp
        (Continuous.prodMk (Continuous.subtype_mk (hy.comp (by fun_prop)) _) continuous_snd)) },
    fun _ => rfl⟩

omit [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X] in
private theorem encard_pullback_fiber (f : E → B) (y : X → B) (x : X) :
    ((fun z : {p : X × E // y p.1 = f p.2} => z.1.1) ⁻¹' {x}).encard = (f ⁻¹' {y x}).encard := by
  refine Set.encard_congr
    { toFun := fun z => ⟨z.1.1.2, by
        show f z.1.1.2 = y x
        rw [← z.1.2]
        exact congrArg y z.2⟩
      invFun := fun e => ⟨⟨(x, e.1), e.2.symm⟩, rfl⟩
      left_inv := fun z => by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext z.2.symm rfl
      right_inv := fun e => rfl }

end Pullback

theorem configuration_cover_pullbacks : ConfigurationCoverPullbacks := by
  intro d X _ y hy hinj
  refine ⟨fun E n U => ⟨?_, fun x _ => ?_⟩, fun A => ?_⟩
  · exact (isCoveringMapOn_pullback E.covering hy hinj).mono (subset_univ _)
  · exact (encard_pullback_fiber E.q y x).trans (E.card _ (hinj x))
  · let Z := {p : X × A.E // y p.1 = A.q p.2}
    let act : MulAction A.G Z :=
      { smul := fun g z => ⟨(z.1.1, g • z.1.2), z.2.trans (A.principal.inv g z.1.2).symm⟩
        one_smul := fun z => Subtype.ext (Prod.ext rfl (one_smul _ _))
        mul_smul := fun g h z => Subtype.ext (Prod.ext rfl (mul_smul _ _ _)) }
    refine ⟨Z, inferInstance, act, fun z => z.1.1, fun z => z.1.2, ⟨⟨?_, fun g => ?_, fun g z => rfl,
      fun x _ => ?_, fun z z' _ hEq => ?_⟩, by fun_prop, fun g z => rfl, fun z => z.2.symm⟩⟩
    · exact isCoveringMapOn_pullback A.principal.covering hy hinj
    · exact Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
        ((A.principal.cont g).comp (by fun_prop))) _
    · obtain ⟨e, he⟩ := A.principal.surj (y x) (hinj x)
      exact ⟨⟨(x, e), he.symm⟩, rfl⟩
    · have hq : A.q z'.1.2 = A.q z.1.2 := by rw [← z.2, ← z'.2]; exact congrArg y hEq
      have key : ∀ g : A.G, g • z = z' ↔ g • z.1.2 = z'.1.2 := fun g =>
        ⟨fun h => congrArg (fun w : Z => w.1.2) h,
          fun h => Subtype.ext (Prod.ext hEq.symm h)⟩
      obtain ⟨g, hg, huniq⟩ := A.principal.trans z.1.2 z'.1.2 (by rw [← z.2]; exact hinj _) hq
      exact ⟨g, (key g).2 hg, fun g' hg' => huniq g' ((key g').1 hg')⟩

end ArithmeticCore.MilnorWood2.Order
