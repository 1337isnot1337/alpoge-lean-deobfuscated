/- Reading edition
Uses density of finite intersections of open dense sets together with finite cover
properties to establish a common chart domain.
-/

import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates

open MeasureTheory Set Filter Topology

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

private theorem dense_iInter_of_open_dense {Y : Type} [TopologicalSpace Y] {N : ℕ} (D : Fin N → Set Y)
    (hopen : ∀ γ, IsOpen (D γ)) (hDense2 : ∀ γ, Dense (D γ)) : Dense (⋂ γ, D γ) := by
  have key : ∀ s : Finset (Fin N), IsOpen (⋂ γ ∈ s, D γ) ∧ Dense (⋂ γ ∈ s, D γ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hopen a).inter ih.1, (hDense2 a).inter_of_isOpen_left ih.2 (hopen a)⟩
  simpa using (key Finset.univ).2

theorem common_chart_domain_reduction : CommonChartDomainReduction := by
  intro hStructure n N X _ U V J hU hV
  obtain ⟨hUOpen, hconn⟩ := hU
  obtain ⟨-, -, -, -, -, hcont, hident, -⟩ := hStructure.hAddition3 n X U hUOpen
  choose h hHolo5 hRangeEq7 _ using fun γ => (hV γ).2.2.1
  have hNonvanish : ∀ γ, ∃ x ∈ U.Ω, h γ x ≠ 0 := fun γ => by
    obtain ⟨x, hx⟩ := (hV γ).2.1
    rw [hRangeEq7 γ] at hx
    exact ⟨x, hx⟩
  have hDenseNonzero : ∀ γ, U.Ω ⊆ closure {x ∈ U.Ω | h γ x ≠ 0} ∧ volume (U.p '' {x ∈ U.Ω | h γ x = 0}) = 0 :=
    fun γ => hident hconn.isPreconnected (h γ) (hHolo5 γ).1 (hNonvanish γ)
  have hc : ∀ γ, ContinuousOn (h γ) U.Ω := fun γ => hcont _ (hHolo5 γ).1
  refine ⟨?_, ?_, ?_⟩
  · refine measure_mono_null ?_ (measure_iUnion_null fun γ => (hDenseNonzero γ).2)
    rintro _ ⟨x, ⟨hx, γ, hXMemV⟩, rfl⟩
    refine mem_iUnion.2 ⟨γ, x, ⟨hx, ?_⟩, rfl⟩
    by_contra h0
    exact hXMemV (by rw [hRangeEq7 γ]; exact ⟨hx, h0⟩)
  · intro γ x hx
    rw [hRangeEq7 γ] at hx ⊢
    filter_upwards [self_mem_nhdsWithin, (hc γ x hx.1).eventually_ne hx.2] with y hy hy' using ⟨hy, hy'⟩
  · intro X' _ π e hπ z hz
    let D : Fin N → Set U.Ω := fun γ => {y | h γ y ≠ 0}
    have hopen : ∀ γ, IsOpen (D γ) := fun γ => isOpen_ne_fun (hc γ).domRestrict continuous_const
    have hDense2 : ∀ γ, Dense (D γ) := fun γ =>
      Subtype.dense_iff.2 ((hDenseNonzero γ).1.trans (closure_mono fun x hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩))
    have hDenseInter : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω} := by
      refine (Subtype.dense_iff.1 (dense_iInter_of_open_dense D hopen hDense2)).trans (closure_mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2, fun γ => by rw [hRangeEq7 γ]; exact ⟨y.2, mem_iInter.1 hy γ⟩⟩
    have hMapNhds := hπ.1.isLocalHomeomorphOn.map_nhds_eq hz
    have hFreq := mem_closure_iff_frequently.1 (hDenseInter hz)
    rw [← hMapNhds] at hFreq
    exact mem_closure_iff_frequently.2 (frequently_map.1 hFreq)

end ArithmeticCore.MilnorWood2.ArithmeticModel
