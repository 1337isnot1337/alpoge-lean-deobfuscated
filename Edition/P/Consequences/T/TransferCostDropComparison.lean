/- Reading edition
Compares transfer cost and distance potential decreases along forward steps and obtains a
strict inequality when incrementing one prime level under the stated state hypotheses.
-/

module
public import P.Consequences.E.EntropySumProductStateDefinitions
public import P.Consequences.S.SumProductStateRefinement

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.TransferCostDropComparison
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

theorem first_moment_eq_left_of_empty_right (σ τ₁ τ₂ : SumProductState K) (f : SumProductState K → ℝ) (h₁ : τ₁.A' = σ.A') (hNonzero : σ.A'.Nonempty)
    (h₂ : τ₂.A' = ∅) : SumProductState.mean2 σ τ₁ τ₂ f = f τ₁ := by
  have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast hNonzero.card_pos.ne'
  simp [SumProductState.mean2, h₁, h₂, hc]

theorem scaled_potential_drop_le_cost_drop (σ τ₁ τ₂ : SumProductState K) (ε : ℝ) (hε : 0 ≤ ε) (hs : SumProductState.ForwardStep P A C σ τ₁ τ₂)
    (hnc : ¬ SumProductState.IsGoodSplit P A B C σ τ₁ τ₂ ε)
    (hCostNonneg2 : 0 ≤ σ.transferCost P B C - SumProductState.mean2 σ τ₁ τ₂ (SumProductState.transferCost P B C)) :
    ε * (σ.distancePotential P B C - SumProductState.mean2 σ τ₁ τ₂ (SumProductState.distancePotential P B C)) ≤
      σ.transferCost P B C - SumProductState.mean2 σ τ₁ τ₂ (SumProductState.transferCost P B C) := by
  by_contra hlt
  push Not at hlt
  by_cases hg : SumProductState.mean2 σ τ₁ τ₂ (SumProductState.distancePotential P B C) < σ.distancePotential P B C
  · exact hnc ⟨hs, hlt.le, Or.inl hg⟩
  · push Not at hg
    have : ε * (σ.distancePotential P B C - SumProductState.mean2 σ τ₁ τ₂ (SumProductState.distancePotential P B C)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε (by linarith)
    linarith

theorem scaled_drop_lt_cost_drop_increment (σ : SumProductState K) (ε κ : ℝ) (R₀ : ℕ) (hσ : σ.IsStuck P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    ε * (σ.distancePotential P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : SumProductState K).distancePotential P B C) <
      σ.transferCost P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : SumProductState K).transferCost P B C := by
  set τ₁ : SumProductState K := ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ with hτ₁
  set τ₂ : SumProductState K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ with hτ₂
  have hSigmaFirst := hσ.1
  have hs : SumProductState.ForwardStep P A C σ τ₁ τ₂ :=
    SumProductStateRefinement.forward_step_increment_empty_right P A C σ hSigmaFirst q τ₂ rfl le_rfl le_rfl le_rfl le_rfl
  have hnc := hσ.2.2.2 τ₁ τ₂
  have hm : ∀ f : SumProductState K → ℝ, SumProductState.mean2 σ τ₁ τ₂ f = f τ₁ := fun f =>
    first_moment_eq_left_of_empty_right σ τ₁ τ₂ f rfl hSigmaFirst.2.1 rfl
  by_contra hle
  push Not at hle
  refine hnc ⟨hs, by rw [hm, hm]; exact hle, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩

end ArithmeticResults.SumProduct2.TransferCostDropComparison
