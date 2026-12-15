/- Reading edition
Proves that for countably many analytic functions on a connected open domain some point
exists where each function vanishing there vanishes identically on the domain.
-/

import Mathlib
import P.MixedShimura.T.ThetaUnlikelyIntersectionInputs

set_option autoImplicit false

namespace MixedShimura2.K

open Topology Filter

theorem algebraic_independence_witness : MixedShimura2.LocalSetupExists := by
  intro κ _ D 𝓕 hErrorDef hDAux h𝓕 hA
  classical
  let W : ((κ → ℂ) → ℂ) → Set (κ → ℂ) := fun f =>
    if ∀ w ∈ D, f w = 0 then Set.univ else (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ
  have hWOpen : ∀ f ∈ 𝓕, IsOpen (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact isOpen_univ
    · simp only [W, if_neg h]
      exact ((hA f hf).continuousOn.isOpen_inter_preimage hErrorDef isOpen_compl_singleton).union
        isClosed_closure.isOpen_compl
  have hWDense : ∀ f ∈ 𝓕, Dense (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact dense_univ
    · simp only [W, if_neg h]
      rw [dense_iff_inter_open]
      intro V hVo hVNonempty
      by_cases hV : (V ∩ (closure D)ᶜ).Nonempty
      · obtain ⟨v, hv1, hvNotMem⟩ := hV
        exact ⟨v, hv1, Or.inr hvNotMem⟩
      · obtain ⟨v, hvMem⟩ := hVNonempty
        have hvc : v ∈ closure D := by
          by_contra hc
          exact hV ⟨v, hvMem, hc⟩
        obtain ⟨z, hzV, hzD⟩ := (mem_closure_iff.mp hvc) V hVo hvMem
        by_contra hno
        have hNotMem : ∀ x ∈ V, x ∉ (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ := fun x hx hx' => hno ⟨x, hx, hx'⟩
        have hfEventually : f =ᶠ[𝓝 z] 0 := by
          filter_upwards [(hVo.inter hErrorDef).mem_nhds ⟨hzV, hzD⟩] with w hw
          by_contra hfw
          exact hNotMem w hw.1 (Or.inl ⟨hw.2, hfw⟩)
        exact h fun w hw => (hA f hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero hDAux.isPreconnected hzD hfEventually hw
  have hS : (W '' 𝓕).Countable := h𝓕.image _
  have hden := dense_sInter_of_isOpen (S := W '' 𝓕) (by rintro _ ⟨f, hf, rfl⟩; exact hWOpen f hf) hS
    (by rintro _ ⟨f, hf, rfl⟩; exact hWDense f hf)
  obtain ⟨w, hwOpen, hwInter⟩ := hden.inter_open_nonempty D hErrorDef hDAux.nonempty
  refine ⟨w, hwOpen, fun f hf hfw w' hw' => ?_⟩
  have hwW : w ∈ W f := Set.mem_sInter.mp hwInter _ ⟨f, hf, rfl⟩
  by_contra hNonzero
  have h : ¬ ∀ w ∈ D, f w = 0 := fun h => hNonzero (h w' hw')
  simp only [W, if_neg h] at hwW
  rcases hwW with ⟨_, hfne⟩ | hc
  · exact hfne hfw
  · exact hc (subset_closure hwOpen)

end MixedShimura2.K
