/- Reading edition
Completes a prescribed nondegenerate first coordinate with bounded second-coordinate error
and bounds image probabilities for maps injective outside an exceptional set.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
import P.AuxiliaryBounds.F.FiniteDistributionCoupling

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {Γ Δ : Type}

theorem exists_nondegenerate_pair_completion [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] [DecidableEq Γ] [DecidableEq Δ]
    {V : SampleDomain → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (hNearUniform : ∀ A : Finset (Γ × Δ), prob (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : SampleDomain → Γ} (hCoordPairNondeg : Uniform2 Ê) (h₀ : prob (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : SampleDomain → Δ, Uniform2 (pair2 Ê Z) ∧ prob (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ :=
  FiniteCoupling.exists_pair_completion_of_prob_le hV hNearUniform hCoordPairNondeg h₀

theorem prob_mem_image_le_of_inj_on {α : Type} [Fintype α] [Fintype Γ] [DecidableEq Γ] {T : SampleDomain → α} (hT : Uniform2 T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    prob (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + prob (fun o => T o ∉ G) :=
  FiniteCoupling.prob_image_mem_le_of_inj_on hT φ hφ hc A

end ZeroEstimates
