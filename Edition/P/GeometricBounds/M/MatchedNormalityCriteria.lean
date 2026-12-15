/- Reading edition
Proves the matched condition on a presentation is equivalent to integral closedness of the
curve ring, and gives separability and fiber-size criteria for the growth property, via
the normalization comparison.
-/

import P.GeometricBounds.B.BranchMultiplicityAndNormalization

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem normality_criteria_holds : NormalityStep := by
  intro hBase dl hLevel A γ k d φ f u hA hk ⟨hφ, hf, he, hD⟩
  obtain ⟨B, γ', -, i, hγ, hn, hiff⟩ := (hBase.2 A γ hA).2.2.2
  obtain ⟨D', η, hD', hd', hη, hmul, -, hmem⟩ := dl.exists_discr_square_factor_conductor hA hγ i hk hφ hf (monicPolynomial_monic _) hD
  have hnormal : IsIntegrallyClosed A → u.MatchedGenerated := fun h β =>
    let ⟨hb, hm, _⟩ := hLevel A γ k d φ f u _ β hA hk hφ hf he h hD
    ⟨_, hb, hm⟩
  have hunit : IsUnit η → IsIntegrallyClosed A := fun h => hiff.2 (le_antisymm (fun y hy => by
    simpa only [hη.eq_one_of_isUnit h, map_one, one_mul] using hmem y hy) i)
  refine ⟨⟨fun h => hunit ?_, hnormal⟩, fun h => ⟨hnormal (hunit (h.squarefree η ⟨D', by rw [hmul]; ring⟩)), h⟩,
    fun h hc => ⟨hnormal h, ?_⟩⟩
  · by_contra hu
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root η fun e => hu (isUnit_iff_degree_eq_zero.2 e)
    obtain ⟨n, h₂, h₃⟩ := h β
    obtain ⟨hb, hm, -⟩ := hLevel B γ' k d _ _ u D' β hγ hk hφ hf (plane_relation_of_inclusion i he) hn hd'
    have hProdNe : D' * (η * η) ≠ 0 := (hD'.mul (hη.mul hη)).ne_zero
    rw [hmul, pow_two, rootMultiplicity_mul hProdNe, rootMultiplicity_mul (right_ne_zero_of_mul hProdNe),
      eq_of_both h₂ hb] at h₃
    have := (rootMultiplicity_pos hη.ne_zero).2 hβ
    omega
  · classical
    refine (nodup_roots_iff_of_splits (monicPolynomial_monic _).ne_zero (IsAlgClosed.splits _)).1
      (Multiset.nodup_iff_count_le_one.2 fun β => ?_)
    obtain ⟨-, hm, -⟩ := hLevel A γ k d φ f u _ β hA hk hφ hf he h hD
    have := hc β
    rw [count_roots]
    omega

end ArithmeticCore.MilnorWood2.LaurentBasics
