/- Reading edition
Computes finite uniform event probabilities and uses approximate uniformity to complete a
prescribed first coordinate to a nondegenerate pair with controlled mismatch.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.FiniteCoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {Γ Δ : Type}

open Classical in
theorem expect_indicator_eq_card_div_card [Fintype Γ] (A : Finset Γ) :
    (𝔼 x : Γ, if x ∈ A then (1 : ℝ) else 0) = A.card / Fintype.card Γ := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  simp

open Classical in
theorem prob_mem_eq_card_div_card [Fintype Γ] {E : SampleDomain → Γ} (hE : Uniform2 E) (A : Finset Γ) :
    prob (fun o => E o ∈ A) = A.card / Fintype.card Γ := by
  rw [FiniteProbability.prob_eq_average_indicator hE]
  convert expect_indicator_eq_card_div_card A

open Classical in
theorem expect_section_prob_eq_product_mean [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (hE : Uniform2 E) (A : Set (Γ × Δ)) :
    (𝔼 c : Δ, prob fun o => (E o, c) ∈ A) = 𝔼 x : Γ × Δ, if x ∈ A then (1 : ℝ) else 0 := by
  have key : ∀ c : Δ, (prob fun o => (E o, c) ∈ A) = 𝔼 g : Γ, if (g, c) ∈ A then (1 : ℝ) else 0 := fun c => by
    convert FiniteProbability.prob_eq_average_indicator hE (fun g => (g, c) ∈ A)
  simp_rw [key]
  rw [Finset.expect_comm, ← Finset.univ_product_univ, Finset.expect_product]

open Classical in
theorem exists_pair_completion_of_prob_le [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ]
    {V : SampleDomain → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (hNearUniform : ∀ A : Finset (Γ × Δ), prob (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : SampleDomain → Γ} (hCoordPairNondeg : Uniform2 Ê) (h₀ : prob (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : SampleDomain → Δ, Uniform2 (pair2 Ê Z) ∧ prob (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ := by
  have hV2 : Loc fun o => (V o).2 := FiniteProbability.loc_comp_binary hV hV (fun a _ => a.2)
  obtain ⟨Z, hZSpec, hi, hConditionalSamples⟩ := FiniteProbability.exists_fresh_conditional_samples (Z := Ê) (V := fun o => (V o).2) hCoordPairNondeg.1 hV2
    (τ := τ + τ₀) (by
      intro A
      have h1 : prob (fun o => (Ê o, (V o).2) ∈ A) ≤ prob (fun o => V o ∈ A) +
          prob (fun o => (Ê o, (V o).2) ≠ V o) := FiniteProbability.prob_le_add_prob_ne (fun o => (Ê o, (V o).2)) V (· ∈ A)
      have h2 : (prob fun o => (Ê o, (V o).2) ≠ V o) = prob fun o => Ê o ≠ (V o).1 :=
        FiniteProbability.prob_congr fun o => by simp [Prod.ext_iff]
      have h3 : (prob fun o => V o ∈ A) ≤ A.toFinset.card / Fintype.card (Γ × Δ) + τ := by
        have := hNearUniform A.toFinset
        simpa using this
      have h4 : (𝔼 c : Δ, prob fun o => (Ê o, c) ∈ A) = A.toFinset.card / Fintype.card (Γ × Δ) := by
        rw [expect_section_prob_eq_product_mean hCoordPairNondeg A, ← expect_indicator_eq_card_div_card A.toFinset]
        refine Finset.expect_congr rfl fun x _ => ?_
        simp [Set.mem_toFinset]
      linarith)
  exact ⟨Z, nondegenerate_pair_iff.2 ⟨hCoordPairNondeg, hZSpec, hi.symm⟩, hConditionalSamples⟩

open Classical in
theorem prob_image_mem_le_of_inj_on {α : Type} [Fintype α] [Fintype Γ] {T : SampleDomain → α} (hT : Uniform2 T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    prob (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + prob (fun o => T o ∉ G) := by
  set S : Finset α := Finset.univ.filter fun a => φ a ∈ A ∧ a ∈ G with hS
  have h1 : prob (fun o => φ (T o) ∈ A) ≤ prob (fun o => T o ∈ S) + prob (fun o => T o ∉ G) :=
    FiniteProbability.event_measure_le_add_of_imp_or fun o hB hC hA => hB (by simp [hS, hA, not_not.1 hC])
  have h2 : prob (fun o => T o ∈ S) = S.card / Fintype.card α := prob_mem_eq_card_div_card hT S
  have h3 : S.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro a ha
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at ha ⊢
      exact ha.1
    · intro a ha b hb e
      simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hφ ha.2 hb.2 e
  have h4 : (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card Γ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | h0
    · have hA : A.card = 0 := by
        have := A.card_le_univ
        omega
      have hS0 : S.card = 0 := by omega
      simp [hS0, hA]
    · calc (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card α :=
            div_le_div_of_nonneg_right (by exact_mod_cast h3) (by positivity)
        _ ≤ A.card / Fintype.card Γ :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h0) (by exact_mod_cast hc)
  linarith

end ZeroEstimates.FiniteCoupling
