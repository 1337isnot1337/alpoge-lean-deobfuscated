/- Reading edition
Shows theta null height bounds are monotone in the constant, and that each bound class is
preserved when the bounding function increases pointwise.
-/

import P.Periods.C.ConcreteEstimateInterfaces

namespace PeriodLatticeRealization.ConcreteEstimates

open NumberFieldHeights4 NumberField Height

private theorem canonicalHeight_nonneg {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {m} {X : A.importedCharts m} {P q}
    (h : X.HasCanonicalHeight2 P q) : 0 ≤ q :=
  have key (Q) : 0 ≤ X.heightBound16 Q := Real.sInf_nonneg fun _ ⟨_, _, e⟩ =>
    e ▸ div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  ge_of_tendsto' h fun _ => div_nonneg (add_nonneg (key _) (key _)) (by positivity)

private theorem theta_null_height_mono {g C C' : ℕ} {x : ℝ} {Ω : sourceSiegel g} (h : ThetaHeightBounded Ω C (C * x)) (hC : C ≤ C') (hx : 0 ≤ x) :
    ThetaHeightBounded Ω C' (C' * x) := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hC, c.trans (by gcongr)⟩

theorem estimates_hold : MonotoneBoundClasses := fun c c' le => by
  refine ⟨fun h K _ A m X P q hq => ?_, fun h K _ A m X P q hq g₀ o => ?_, fun h K _ A m X P q hq g₀ o σ Λ hΛ => ?_,
    fun h K _ A m X P q hq g₀ o σ Λ hΛ => ?_⟩
  all_goals
    have q₀ := canonicalHeight_nonneg hq
    have hC := le A.dim2 (Module.finrank ℚ K)
  · exact (h K A m X P q hq).imp (.imp fun _ k => ⟨k.1, k.2.1.trans hC, k.2.2⟩) fun k => k.trans (by gcongr)
  · exact (h K A m X P q hq g₀ o).imp fun _ k => ⟨k.1, k.2.trans (by gcongr)⟩
  · obtain ⟨g, hg, Ω, k, k₀, hk, a, b⟩ := h K A m X P q hq g₀ o σ Λ hΛ
    exact ⟨g, hg, Ω, k, k₀, hk.trans hC, a, theta_null_height_mono b hC q₀⟩
  · have x₀ : 0 ≤ q + Real.log |(discr K : ℝ)| := add_nonneg q₀ (by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _)
    obtain ⟨a, b⟩ := h K A m X P q hq g₀ o σ Λ hΛ
    exact ⟨a.imp fun _ k => ⟨k.1, theta_null_height_mono k.2 hC x₀⟩, fun Ω k => theta_null_height_mono (b Ω k) hC x₀⟩

end PeriodLatticeRealization.ConcreteEstimates
