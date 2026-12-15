/- Reading edition
Counts the connected components of a topological subspace by comparing them with a
quotient of an index type via a locally constant map and a family of component
representatives.
-/

import Mathlib

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.RootMonodromy.ConnectedComponentsQuotient

theorem mem_connectedComponentIn_of_quot_eq {α ι : Type*} [TopologicalSpace α]
    {X : Set α} {r : ι → ι → Prop} (g : ι → α) (hg : ∀ i, g i ∈ X)
    (hRelConn : ∀ i j, r i j → g j ∈ connectedComponentIn X (g i))
    {i j : ι} (h : Quot.mk r i = Quot.mk r j) : g j ∈ connectedComponentIn X (g i) := by
  have he := Quot.eqvGen_exact h
  clear h
  induction he with
  | rel x y hxy => exact hRelConn x y hxy
  | refl x => exact mem_connectedComponentIn (hg x)
  | symm x y _ ih =>
    rw [← connectedComponentIn_eq ih]
    exact mem_connectedComponentIn (hg x)
  | trans x y z _ _ ih₁ ih₂ =>
    rw [connectedComponentIn_eq ih₁]
    exact ih₂

theorem card_connectedComponents_eq_card_quot {α ι : Type*} [TopologicalSpace α]
    {X : Set α} {r : ι → ι → Prop} (Φ : α → Quot r) (hΦ : ∀ z ∈ X, ∀ᶠ z' in 𝓝[X] z, Φ z' = Φ z)
    (g : ι → α) (hg : ∀ i, g i ∈ X) (hPhiCardLe : ∀ i, Φ (g i) = Quot.mk r i)
    (hRelConn : ∀ i j, r i j → g j ∈ connectedComponentIn X (g i))
    (hcover : ∀ z ∈ X, ∃ i, g i ∈ connectedComponentIn X z) :
    Nat.card (ConnectedComponents X) = Nat.card (Quot r) := by
  have hloc : IsLocallyConstant (fun z : X => Φ z) := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => ?_
    have := hΦ z z.2
    rw [← map_nhds_subtype_val] at this
    exact this
  have hmem : ∀ z w : X, (w : α) ∈ connectedComponentIn X z → w ∈ connectedComponent z := by
    intro z w hw
    rw [connectedComponentIn_eq_image z.2] at hw
    obtain ⟨w', hw', hww'⟩ := hw
    have : w' = w := Subtype.ext hww'
    exact this ▸ hw'
  have hPhiConstOnComp : ∀ z w : X, w ∈ connectedComponent z → Φ w = Φ z := fun z w hw =>
    hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hw
      mem_connectedComponent
  let F : ConnectedComponents X → Quot r := Quotient.lift (fun z : X => Φ z) fun z w hzw => by
    have : w ∈ connectedComponent z := by
      have hCompEq : connectedComponent z = connectedComponent w := hzw
      rw [hCompEq]
      exact mem_connectedComponent
    exact (hPhiConstOnComp z w this).symm
  refine Nat.card_eq_of_bijective F ⟨fun c c' hFEq => ?_, fun q => ?_⟩
  · induction c using Quotient.inductionOn with | h z => ?_
    induction c' using Quotient.inductionOn with | h w => ?_
    obtain ⟨i, hi⟩ := hcover z z.2
    obtain ⟨j, hj⟩ := hcover w w.2
    have hzi := hmem z ⟨g i, hg i⟩ hi
    have hMemAtJ := hmem w ⟨g j, hg j⟩ hj
    have hij : Quot.mk r i = Quot.mk r j := by
      have e1 := hPhiConstOnComp z _ hzi
      have e2 := hPhiConstOnComp w _ hMemAtJ
      simp only [hPhiCardLe] at e1 e2
      rw [e1, e2]
      exact hFEq
    have hgij := hmem ⟨g i, hg i⟩ ⟨g j, hg j⟩
      (mem_connectedComponentIn_of_quot_eq g hg hRelConn hij)
    apply ConnectedComponents.coe_eq_coe.2
    rw [connectedComponent_eq hzi, connectedComponent_eq hgij, ← connectedComponent_eq hMemAtJ]
  · induction q using Quot.ind with | mk i => ?_
    exact ⟨ConnectedComponents.mk ⟨g i, hg i⟩, hPhiCardLe i⟩

end ArithmeticCore.MilnorWood2.RootMonodromy.ConnectedComponentsQuotient
