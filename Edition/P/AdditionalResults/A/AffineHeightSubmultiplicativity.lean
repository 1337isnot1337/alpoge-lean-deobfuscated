/- Reading edition
Shows that the absolute logarithmic height of a product of two algebraic complex numbers
is at most the sum of their heights, and packages this as the required multiplicativity
statement.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.H.HeightInvarianceUnderFieldEmbeddings
import P.AdditionalResults.Z.ZilberPinkReductionInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightMultiplicativity

open IntermediateField

noncomputable section

theorem affineHeight_mul_le2 (u v : ℂ) (hu : IsAlgebraic ℚ u) (hWitness : IsAlgebraic ℚ v) :
    CyclicIsogenyBounds.affineHeight2 (u * v) ≤ CyclicIsogenyBounds.affineHeight2 u + CyclicIsogenyBounds.affineHeight2 v := by
  have hu' : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.mp hu
  have hv' : IsIntegral ℚ v := isAlgebraic_iff_isIntegral.mp hWitness
  have hIntegral : ∀ x ∈ ({u, v} : Set ℂ), IsIntegral ℚ x := by
    intro x hx
    rcases hx with rfl | hx
    · exact hu'
    · rw [Set.mem_singleton_iff.mp hx]; exact hv'
  haveI : Finite ({u, v} : Set ℂ) := ((Set.finite_singleton v).insert u).to_subtype
  haveI : FiniteDimensional ℚ (adjoin ℚ ({u, v} : Set ℂ)) := finiteDimensional_adjoin hIntegral
  haveI : NumberField (adjoin ℚ ({u, v} : Set ℂ)) := {}
  let u' : adjoin ℚ ({u, v} : Set ℂ) := ⟨u, subset_adjoin ℚ _ (Set.mem_insert u _)⟩
  let v' : adjoin ℚ ({u, v} : Set ℂ) :=
    ⟨v, subset_adjoin ℚ _ (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  have h1 : CyclicIsogenyBounds.affineHeight2 u = Height.logHeight₁ u' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    CyclicIsogenyBounds.G.HeightReduction.affine_height_map_eq_log_div_degree (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) u'
  have h2 : CyclicIsogenyBounds.affineHeight2 v = Height.logHeight₁ v' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    CyclicIsogenyBounds.G.HeightReduction.affine_height_map_eq_log_div_degree (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) v'
  have h3 : CyclicIsogenyBounds.affineHeight2 (u * v) = Height.logHeight₁ (u' * v') /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    CyclicIsogenyBounds.G.HeightReduction.affine_height_map_eq_log_div_degree (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) (u' * v')
  have hd : (0 : ℝ) < (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [h1, h2, h3, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le u' v') hd.le

end

end ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightMultiplicativity

namespace ModularFiniteness.ZilberPinkReductionInterfaces

theorem mul_height_bound_holds : ModularFiniteness.ZilberPinkReductionInterfaces.heightMulSubadditive :=
  fun u v hu hWitness => ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightMultiplicativity.affineHeight_mul_le2 u v hu hWitness

end ModularFiniteness.ZilberPinkReductionInterfaces
