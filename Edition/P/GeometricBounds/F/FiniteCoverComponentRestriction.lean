/- Reading edition
Shows that restricting a finite covering to a connected component over an open connected
locally connected base gives a covering of constant positive degree.
-/

import Mathlib

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Normalization2.ComplexBranchEstimates.ExistsRootCover.CoverComponents

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

theorem is_open_connected_component_in {Ω W : Set Z}
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hW : IsOpen W) (hWSub3 : W ⊆ Ω) (x : Z) : IsOpen (connectedComponentIn W x) := by
  rw [isOpen_iff_mem_nhds]
  intro v hWitness
  have hvMem : v ∈ W := connectedComponentIn_subset W x hWitness
  obtain ⟨N, hNSub, hN, hNSpec⟩ := hloc v (hWSub3 hvMem) W (hW.mem_nhds hvMem)
  rw [connectedComponentIn_eq hWitness]
  exact Filter.mem_of_superset hNSpec (hN.subset_connectedComponentIn (mem_of_mem_nhds hNSpec) hNSub)

theorem exists_component_cover_degree (f : Y → Z) (Ω : Set Z) (d : ℕ) (hOpen38 : IsOpen Ω) (hc : IsConnected Ω)
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hf : IsCoveringMapOn f Ω) (hcard : ∀ x ∈ Ω, (f ⁻¹' {x}).encard = d) (z : Y) (hz : f z ∈ Ω) :
    ∃ e : ℕ, 0 < e ∧ IsCoveringMapOn (f ∘ ((↑) : connectedComponentIn (f ⁻¹' Ω) z → Y)) Ω ∧
      ∀ x ∈ Ω, ((f ∘ ((↑) : connectedComponentIn (f ⁻¹' Ω) z → Y)) ⁻¹' {x}).encard = e := by
  set C := connectedComponentIn (f ⁻¹' Ω) z with hC
  set g : C → Z := f ∘ (↑) with hg
  have hCSub : C ⊆ f ⁻¹' Ω := connectedComponentIn_subset _ _
  have hgCont : Continuous g := continuous_iff_continuousAt.2 fun c =>
    (hf.continuousAt (hCSub c.2)).comp continuous_subtype_val.continuousAt
  have key : ∀ x ∈ Ω, ∃ V : Set Z, V ∈ 𝓝 x ∧ IsEvenlyCovered g x (g ⁻¹' {x}) ∧
      ∀ x' ∈ V, (g ⁻¹' {x'}).encard = (g ⁻¹' {x}).encard := by
    intro x hx
    obtain ⟨inst, U, hxU, hU, -, H, hH⟩ := hf x hx
    set V := connectedComponentIn (U ∩ Ω) x
    have hVo : IsOpen V := is_open_connected_component_in hloc (hU.inter hOpen38) inter_subset_right x
    have hxV : x ∈ V := mem_connectedComponentIn ⟨hxU, hx⟩
    have hVU : V ⊆ U ∩ Ω := connectedComponentIn_subset _ _
    have hVConn : IsPreconnected V := isPreconnected_connectedComponentIn
    let s : (f ⁻¹' {x}) → V → Y := fun j v => (H.symm (⟨v.1, (hVU v.2).1⟩, j)).1
    have hSection : ∀ j v, f (s j v) = v.1 := fun j v => by
      have := hH (H.symm (⟨v.1, (hVU v.2).1⟩, j))
      simp only [Homeomorph.apply_symm_apply] at this
      exact this.symm
    have hSheet : ∀ j v h, (H ⟨s j v, h⟩).2 = j := fun j v h => by
      change (H (H.symm (⟨v.1, (hVU v.2).1⟩, j))).2 = j
      rw [Homeomorph.apply_symm_apply]
    have hSecCont : ∀ j, Continuous (s j) := fun j => continuous_subtype_val.comp
      (H.symm.continuous.comp (Continuous.prodMk
        ((continuous_subtype_val).subtype_mk _) continuous_const))
    have hPreimMem : ∀ j v, s j v ∈ f ⁻¹' Ω := fun j v => by
      simp only [mem_preimage, hSection]; exact (hVU v.2).2
    have hSecMem : ∀ j (v w : V), s j v ∈ C → s j w ∈ C := by
      intro j v w hWitness
      have : PreconnectedSpace V := Subtype.preconnectedSpace hVConn
      have hR : IsPreconnected (range (s j)) := isPreconnected_range (hSecCont j)
      rw [hC, connectedComponentIn_eq hWitness]
      exact hR.subset_connectedComponentIn (mem_range_self v) (range_subset_iff.2 (hPreimMem j))
        (mem_range_self w)
    have hSecInv : ∀ (y : Y) (hy : f y ∈ V), s (H ⟨y, (hVU hy).1⟩).2 ⟨f y, hy⟩ = y := by
      intro y hy
      have h1 : H ⟨y, (hVU hy).1⟩ = (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2) :=
        Prod.ext (Subtype.ext (hH _)) rfl
      change (H.symm (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2)).1 = y
      rw [← h1, Homeomorph.symm_apply_apply]
    let J : Set (f ⁻¹' {x}) := {j | s j ⟨x, hxV⟩ ∈ C}
    have hSheetMem : ∀ (c : C) (hc : f c.1 ∈ V), (H ⟨c.1, (hVU hc).1⟩).2 ∈ J := fun c hc =>
      hSecMem _ ⟨f c.1, hc⟩ ⟨x, hxV⟩ (by rw [hSecInv c.1 hc]; exact c.2)
    have : DiscreteTopology J := by have := inst; infer_instance
    let H' : g ⁻¹' V ≃ₜ V × J :=
      { toFun := fun c => (⟨g c.1, c.2⟩, ⟨(H ⟨c.1.1, (hVU c.2).1⟩).2, hSheetMem c.1 c.2⟩)
        invFun := fun p => ⟨⟨s p.2.1 p.1, hSecMem _ ⟨x, hxV⟩ p.1 p.2.2⟩,
          show f (s _ _) ∈ V by rw [hSection]; exact p.1.2⟩
        left_inv := fun c => Subtype.ext (Subtype.ext (hSecInv c.1.1 c.2))
        right_inv := fun p => by
          refine Prod.ext (Subtype.ext (hSection _ _)) (Subtype.ext (hSheet _ _ _))
        continuous_toFun := by
          refine Continuous.prodMk ((hgCont.comp continuous_subtype_val).subtype_mk _) ?_
          exact (continuous_snd.comp (H.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
        continuous_invFun := by
          refine ((continuous_subtype_val.comp (H.symm.continuous.comp (Continuous.prodMk
            ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
            (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _ }
    have hEvenly : IsEvenlyCovered g x J := ⟨inferInstance, V, hxV, hVo, hVo.preimage hgCont, H', fun _ => rfl⟩
    have hFiberCard : ∀ x' (hx' : x' ∈ V), (g ⁻¹' {x'}).encard = (univ : Set J).encard := by
      intro x' hx'
      let φ : J → C := fun j => ⟨s j.1 ⟨x', hx'⟩, hSecMem _ ⟨x, hxV⟩ ⟨x', hx'⟩ j.2⟩
      have hinj : Function.Injective φ := by
        intro j k hjk
        have h1 := hSheet j.1 ⟨x', hx'⟩ (by show f (s _ _) ∈ U; rw [hSection]; exact (hVU hx').1)
        have h2 := hSheet k.1 ⟨x', hx'⟩ (by show f (s _ _) ∈ U; rw [hSection]; exact (hVU hx').1)
        have h3 := congrArg Subtype.val hjk
        change s j.1 ⟨x', hx'⟩ = s k.1 ⟨x', hx'⟩ at h3
        apply Subtype.ext
        rw [← h1, ← h2]
        simp only [h3]
      have hFiberEq : g ⁻¹' {x'} = φ '' univ := by
        ext c
        simp only [mem_preimage, mem_singleton_iff, image_univ, mem_range]
        constructor
        · intro hc
          change f c.1 = x' at hc
          subst hc
          refine ⟨⟨_, hSheetMem c hx'⟩, Subtype.ext ?_⟩
          exact hSecInv c.1 hx'
        · rintro ⟨j, rfl⟩
          exact hSection _ _
      rw [hFiberEq, hinj.injOn.encard_image]
    refine ⟨V, hVo.mem_nhds hxV, hEvenly.to_isEvenlyCovered_preimage, fun x' hx' => ?_⟩
    rw [hFiberCard x' hx', hFiberCard x hxV]
  have : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hc
  have hlc : IsLocallyConstant fun x : Ω => (g ⁻¹' {x.1}).encard := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨V, hV, -, hVc⟩ := key x.1 x.2
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hV] with x' hx'
    exact hVc x'.1 hx'
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hconst : ∀ x ∈ Ω, (g ⁻¹' {x}).encard = (g ⁻¹' {f z}).encard := fun x hx =>
    hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨f z, hz⟩
  have hle : (g ⁻¹' {f z}).encard ≤ d := by
    rw [← hcard _ hz]
    exact encard_le_encard_of_injOn (fun c hc => hc) Subtype.val_injective.injOn
  have hpos : (g ⁻¹' {f z}).encard ≠ 0 := by
    rw [Set.encard_ne_zero]
    exact ⟨⟨z, hzC⟩, rfl⟩
  have hfin : (g ⁻¹' {f z}).encard ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  refine ⟨(g ⁻¹' {f z}).encard.toNat, ?_, fun x hx => (key x hx).choose_spec.2.1, fun x hx => ?_⟩
  · rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat hfin]
    exact pos_iff_ne_zero.2 hpos
  · rw [ENat.natCast_toNat hfin]
    exact hconst x hx

end ArithmeticCore.MilnorWood2.Normalization2.ComplexBranchEstimates.ExistsRootCover.CoverComponents
