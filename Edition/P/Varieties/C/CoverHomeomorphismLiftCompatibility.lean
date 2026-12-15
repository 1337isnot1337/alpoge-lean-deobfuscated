/- Reading edition
Shows charts pulled back along homeomorphisms behave well, that cover charts induce
identical chart metrics, and that lifted homeomorphisms between cyclic covers preserve
holomorphic structure and local primitives.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex
open Matrix hiding vec
open scoped ContDiff
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel
namespace boundTransfer
variable {n : ℕ} {Y Z Y₀ Z₀ : KahlerManifold n}

theorem mem_pulled_chart_source_iff {Φ : Z₀.M ≃ₜ Z.M} {c : ComplexChart n Z.M} {x : Z₀.M} : x ∈ (pullbackChart Φ c).source ↔ Φ x ∈ c.source := by
  simp [pullbackChart]
theorem pullbackChart_apply (Φ : Z₀.M ≃ₜ Z.M) (c : ComplexChart n Z.M) (x : Z₀.M) : pullbackChart Φ c x = c (Φ x) := rfl
theorem up {π : Y.M → Z.M} {π₀ : Y₀.M → Z₀.M} {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} (h : ∀ y, π (Ψ y) = Φ (π₀ y))
    {c' : ComplexChart n Y.M} {c : ComplexChart n Z.M} (u : IsChartLift π c' c) : IsChartLift π₀ (pullbackChart Ψ c') (pullbackChart Φ c) := fun y hy => by
  have := u _ (mem_pulled_chart_source_iff.1 hy)
  rw [h] at this
  exact ⟨mem_pulled_chart_source_iff.2 this.1, this.2⟩
theorem cover_chart_metric_eq (C : CyclicCoverIsCovering) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (hCover58 : IsCyclicCover a Z Γ Y π Ω)
    {c' : ComplexChart n Y.M} {c : ComplexChart n Z.M} (u : IsChartLift π c' c) {z : E n} (hz : z ∈ c'.target) : chartMetric Y.g c' z = chartMetric Z.g c z := by
  obtain ⟨-, e, t, -⟩ := ((C n a Z Γ Y π Ω hCover58).2.2.2.1 c' c u).2.1 z hz
  unfold chartMetric
  rw [hCover58.g, e, t]
theorem distancePotential (C : CyclicCoverIsCovering) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (hCover58 : IsCyclicCover a Z Γ Y π Ω)
    {c' : ComplexChart n Y.M} {c : ComplexChart n Z.M} (u : IsChartLift π c' c) {y : Y.M} (hy : y ∈ c'.source) {θ : E n → Fin n → ℂ}
    (p : IsLocalKahlerPrimitive (chartMetric Z.g c) θ (c (π y))) : IsLocalKahlerPrimitive (chartMetric Y.g c') θ (c' y) := by
  rw [← (u y hy).2] at p
  unfold IsLocalKahlerPrimitive at p ⊢
  filter_upwards [p, c'.open_target.mem_nhds (c'.map_source hy)] with z holomorphicPartial hz
  rw [cover_chart_metric_eq C hCover58 u hz]
  exact holomorphicPartial

theorem modelValuation_of_bounds (C : CyclicCoverIsCovering) : liftedHomeomorphPreservesStructure := by
  intro n a Z Γ Y π Ω hCover58 Z₀ Γ₀ Y₀ π₀ Ω₀ Φ Ψ hTower4 h
  obtain ⟨-, -, ex, L, -⟩ := C n a Z Γ Y π Ω hCover58
  obtain ⟨-, -, hCSpec, L₀, -⟩ := C n a Z₀ Γ₀ Y₀ π₀ Ω₀ hTower4
  refine ⟨fun b z => (L₀ _ _ (up h (hCover58.exists_holomorphic_chart_of_graph_projection z))).1 (b (π z)), fun ⟨η, hη⟩ => ⟨η ∘ π₀, fun y => ?_⟩, fun μ μ₀ l y => ?_⟩
  · obtain ⟨c₀, c, hcSpec, θ, ψ, h₀, h₁, m₀, m₁, p₀, p₁, ev⟩ := hη (π₀ y)
    rw [← h] at m₁ p₁
    obtain ⟨chartY, n₀, u₀⟩ := hCSpec c₀ y m₀
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) m₁
    refine ⟨chartY, c', hcSpec, θ, ψ, (L₀ _ _ u₀).1 h₀, (L _ _ u₁).1 h₁, n₀, n₁, distancePotential C hTower4 u₀ n₀ p₀, distancePotential C hCover58 u₁ n₁ p₁, ?_⟩
    rw [← (u₀ y n₀).2] at ev
    have nb := chartY.open_target.mem_nhds (chartY.map_source n₀)
    have t : Tendsto (fun z => Ψ (chartY.symm z)) (𝓝 (chartY y)) (𝓝 (Ψ y)) :=
      (Ψ.continuous.tendsto y).comp (chartY.tendsto_symm n₀)
    have e : (pullbackChart Ψ c' ∘ chartY.symm) =ᶠ[𝓝 (chartY y)] (pullbackChart Φ c ∘ c₀.symm) := by
      filter_upwards [nb, t.eventually (c'.open_source.mem_nhds n₁)] with z hz hz'
      change c' (Ψ (chartY.symm z)) = c (Φ (c₀.symm z))
      rw [(u₁ _ hz').2, h, ((L₀ _ _ u₀).2.1 z hz).2.1]
    filter_upwards [ev, nb, e.eventuallyEq_nhds] with z ⟨s, q⟩ hz hEventuallyEq15
    obtain ⟨-, e1, e2, -⟩ := (L₀ _ _ u₀).2.1 z hz
    have hCovectorEq : chartCovector (η ∘ π₀) chartY z = chartCovector η c₀ z := by
      unfold chartCovector
      rw [Function.comp_apply, e1, e2]
    have hEvalEq : c' (Ψ (chartY.symm z)) = c (Φ (c₀.symm z)) := hEventuallyEq15.self_of_nhds
    have hFderivEq : translateWitt chartY (pullbackChart Ψ c') z = translateWitt c₀ (pullbackChart Φ c) z := hEventuallyEq15.fderiv_eq
    rw [hCovectorEq, hEvalEq, hFderivEq]
    exact ⟨s, q⟩
  · obtain ⟨c, W, l₁, l₀⟩ := l (π₀ y)
    rw [← h] at l₁
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) l₁.2.1
    exact ⟨c', W, (L _ _ u₁).2.2 μ W _ n₁ l₁, (L₀ _ _ (up h u₁)).2.2 μ₀ W y (mem_pulled_chart_source_iff.2 n₁) l₀⟩
end boundTransfer

theorem lift_structure_of_cover_facts : ChartAnalysisLaws → CyclicCoverIsCovering → liftedHomeomorphPreservesStructure := fun _ C => boundTransfer.modelValuation_of_bounds C

end ProjectiveVarieties2.OperatorModel
