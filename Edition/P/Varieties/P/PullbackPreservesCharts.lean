/- Reading edition
Proves that composing charts with a homeomorphism between manifolds preserves the
holomorphic chart conditions, since transition maps of pulled-back charts coincide with
the original transition maps.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle

set_option autoImplicit false
namespace ProjectiveVarieties2.OperatorModel

theorem pullback_preserves_charts_proof : HolomorphicChartLaws → pullbackPreservesCharts := by
  intro l n Z₀ Z Φ
  have e : ∀ c c' : ComplexChart n Z.M, pullbackChart Φ c ∘ (pullbackChart Φ c').symm = c ∘ c'.symm := fun c c' =>
    funext fun y => congrArg c (Φ.apply_symm_apply (c'.symm y))
  have m : ∀ x : Z₀.M, x ∈ (pullbackChart Φ (chartAt (E n) (Φ x))).source := fun x => ⟨trivial, mem_chart_source (E n) (Φ x)⟩
  have s : ∀ x : Z.M, IsOrientedSmoothChart (chartAt (E n) x) := fun x => ((l n Z).1 _ (Z.holomorphic x)).1
  refine ⟨fun h => ⟨fun z => (l n Z).2.2.2.2.1 _ fun x hx => ?_, fun c hc => (l n Z₀).2.2.2.2.1 _ fun x hx => ?_⟩,
    fun h => ⟨fun z => ((l n Z₀).1 _ (h z)).1, fun c hc => (l n Z₀).2.2.2.2.2 _ fun x hx => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := Φ.surjective x
    have hx' : Φ.symm (Φ x) ∈ (chartAt (E n) z).source := hx.2
    rw [Φ.symm_apply_apply] at hx'
    have := h (Φ x) z x ⟨m x, hx'⟩
    exact ⟨_, s (Φ x), mem_chart_source (E n) (Φ x), this.1, this.2.2⟩
  · have := (l n Z).2.2.2.1 _ c (s (Φ x)) hc (Φ x) ⟨mem_chart_source (E n) (Φ x), hx.2⟩
    refine ⟨_, h (Φ x), m x, ?_⟩
    unfold translateWitt
    rw [e]
    exact ⟨this.1, this.2.1⟩
  · have := hc (Φ x) (Φ x) ⟨hx.2, mem_chart_source (E n) (Φ x)⟩
    refine ⟨_, h (Φ x), m x, ?_⟩
    rw [e, e]
    exact ⟨this.2, this.1⟩

end ProjectiveVarieties2.OperatorModel
