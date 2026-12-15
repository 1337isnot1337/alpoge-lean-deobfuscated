/- Reading edition
Combines finite cover sheet properties with the one-variable exterior circle growth bound
along complex lines from a base point to prove a bundled growth estimate from a closed
ball bound.
-/

import P.GeometricBounds.C.ComplexLineFiberSumEstimates

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

theorem cover_exterior_growth_from_ball : SectionGrowthFromExteriorBound := by
  intro sh lm n X _ U ι _ f m pZero r b hU hf hr hb ξ
  have h₀ := hb pZero (mem_closedBall_self hr.le)
  have hb₀ : 0 ≤ b := le_trans (finsum_nonneg fun x => finsum_nonneg fun _ => sum_norm_sq_nonneg19 _) h₀.2
  by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
  · rw [fiber_eq_empty_of_discriminant_zero hU hξ, finsum_mem_empty]
    positivity
  rcases le_or_gt ‖ξ - pZero‖ r with hle | hlt
  · exact (hb ξ (mem_closedBall_iff_norm.2 hle)).2.trans (le_mul_of_one_le_right hb₀ (one_le_pow₀ (le_max_left _ _)))
  set t := ‖ξ - pZero‖ / r with ht
  have ht₁ : 1 ≤ t := (one_le_div hr).2 hlt.le
  have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le ht₁).ne'
  have hNormT : ‖(t : ℂ)‖ = t := Complex.norm_of_nonneg (zero_le_one.trans ht₁)
  set v := (t : ℂ)⁻¹ • (ξ - pZero) with hWitness
  have hNormV : ‖v‖ = r := by
    have := (hr.trans hlt).ne'
    rw [hWitness, norm_smul, norm_inv, hNormT, ht]
    field_simp
  have hMemBall : ∀ s : ℂ, ‖s‖ ≤ 1 → pZero + s • v ∈ closedBall pZero r := fun s hs => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hNormV]
    exact mul_le_of_le_one_left hr.le hs
  have he : pZero + (t : ℂ) • v = ξ := by rw [hWitness, smul_inv_smul₀ ht₀, add_sub_cancel]
  have hT := LineRestriction2.finite_line_zeros_of_eval_ne_zero h₀.1 v
  obtain ⟨C, hC⟩ := LineRestriction2.fiber_sum_line_le_mul_pow sh hU hf pZero v
  have key := lm hT.toFinset (fun s => ∑ᶠ x ∈ U.stableLead (pZero + s • v), exists_lattice_matrix_factorization f x) m b C
    (fun s hs => not_le.1 fun h => (hb _ (hMemBall s h)).1 (hT.mem_toFinset.1 hs))
    (fun s hs => LineRestriction2.exists_local_analytic_fiber_sum_line sh hU (fun i => (hf i).1) pZero v fun h => hs (hT.mem_toFinset.2 h))
    (fun s _ => hC s) (fun s hs => (hb _ (hMemBall s hs.le)).2) t
    (fun h => hξ (he ▸ hT.mem_toFinset.1 h)) (hNormT.symm ▸ ht₁)
  rwa [he, hNormT, ← max_eq_right ht₁] at key

end ArithmeticCore.MilnorWood2.ChartCover2
