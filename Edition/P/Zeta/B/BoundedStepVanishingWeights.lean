/- Reading edition
Shows bounded step profiles are at most one, and that under band approximant hypotheses
suitable moduli admit vanishing-weight families for every profile within bounds.
-/

module

public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.L.LogGridStepProfiles

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates

theorem WeightSystem.toBoundedStep_le_one {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    P.toBoundedStep h η j μ ≤ 1 := by
  unfold WeightSystem.toBoundedStep
  split_ifs
  · exact hP.2.1 _ _
  · exact zero_le_one

theorem exists_vanishing_weights_of_bounded_steps : ∃ lowerWeights : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (T' : ℝ), sc.T ≤ T' → T'⁻¹ ≤ sc.e →
    GridParameters lowerWeights sc g T' → (g.β * T') ^ lowerWeights ≤ sc.G → sc.τ ≤ (T' ^ lowerWeights)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ {σ : Type} (P : σ → WeightSystem) (k₁ : ℤ), (∀ α, (P α).withinBounds sc.n 0 k₁) → k₁ ≤ g.K →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (g.β * T') ^ lowerWeights ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α, w.VanishingWeights sc q ((P α).toBoundedStep g.β g.η)) := by
  obtain ⟨c, hc⟩ := ZeroEstimates.exists_vanishing_weights_wide bandApproximant_exists
  refine ⟨c, fun w sc g T' h1 h2 h3 h4 h5 hDepthExpLower σ P k₁ hP hk q _ hQLower hTwoLe => ?_⟩
  have hStepNonempty : ∀ α, Nonempty (w.VanishingWeights sc q ((P α).toBoundedStep g.β g.η)) := fun α =>
    hc w sc g T' h1 h2 h3 h4 h5 hDepthExpLower _ q (WeightSystem.toBoundedStep_isBounded (hP α) _ _)
      (WeightSystem.toBoundedStep_adapted (hP α) g le_rfl hk) (WeightSystem.toBoundedStep_le_one (hP α) _ _) hQLower hTwoLe
  exact ⟨fun α => (hStepNonempty α).some⟩

end ZetaTheory
