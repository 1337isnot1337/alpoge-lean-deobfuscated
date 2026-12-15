/- Reading edition
Bounds the computable depth index by Ackermann level 6 and the height error by level 16
using explicit iteration counts for growth functions.
-/

import P.Arithmetic.I.IterationBoundsForFramesAndRelationsPart2
import P.Arithmetic.I.IterationBoundsForSectionsAndHeights
import P.Arithmetic.E.ExplicitConeAndHeightWitnessesPart2
import P.Vojta.A.AckermannBoundsForEffectiveGrowth

namespace ArithmeticCore.Effective.EffectiveHeightBounds3

open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.CyclotomicSpecialization ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations ArithmeticCore.V.Vojta ArithmeticCore.Effective.TranscendenceBasisAlgSize PeriodLatticeRealization
open ArithmeticCore.Specialization12 (sixfoldJumpGrowth baseGrowth_le_ack_four_iterate)

variable {m m' c b x : ℕ}

theorem ack_iterate_mono_level (h : m ≤ m') (i b : ℕ) : (ack m)^[i] b ≤ (ack m')^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ack_mono_right m ih).trans (ack_mono_left _ h)

theorem isGrowthFunction_ack_iterate (hm : 4 ≤ m) : Good (ack m)^[5] :=
  ⟨(ack_mono_right m).iterate 5, fun b => (baseGrowth_le_ack_four_iterate b).trans (ack_iterate_mono_level hm 5 b)⟩

theorem iterate_le_ack_succ_fivefold (hm : 4 ≤ m) (hx : x ≤ ((ack m)^[5])^[c] b) (hc : c ≤ 10 ^ 9) : x ≤ (ack (m + 1))^[5] b :=
  have h := isGrowthFunction_ack_iterate hm
  hx.trans ((h.iterate_le_jump (h.up (hc.trans (h.billion_le_growth_iterate_three b)) (by omega))).trans
    (amplify_growth_le_ack_succ_iterate hm (fun _ => le_rfl) b))

theorem explicit_upper_bound (k : ℕ) : E.importedConstantZero k ≤ (ack 5)^[5] k := by
  have h := isGrowthFunction_ack_iterate (le_refl 4)
  have small : E.TowerArith.ImportedBelow 0 (k + 20) 0 k :=
    E.TowerArith.tower_bound_of_le_two_pow (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have h₁ : E.importedConstantZero k ≤ ack 4 (8 + (k + 20 + 130)) :=
    le_trans (E.TowerArith.integer_vanishing_tower_bound (by omega) small) (tower_le_ack_four 8 (k + 20 + 130))
  have h₂ : k + 158 ≤ ((ack 4)^[5])^[2 + 1] k := h.val_add_le (h.le_growth_iterate 2 k) (le_iterate_of_le_thousand h (by omega) le_rfl)
  have h₃ : ∀ t, ack 4 t ≤ (ack 4)^[5] t := fun t => Function.id_le_iterate_of_id_le
    (fun s => (lt_ack_right 4 s).le) 4 (ack 4 t)
  refine iterate_le_ack_succ_fivefold le_rfl (c := 2 + 1 + 1) (h₁.trans ?_) (by omega)
  rw [show 8 + (k + 20 + 130) = k + 158 by omega]
  exact unary_iterate_bound_of_le h h₃ h₂

theorem six_jumps_le_ack_ten_iterate (t : ℕ) : sixfoldJumpGrowth t ≤ (ack 10)^[5] t := iterate_amplify_le_ack_iterate baseGrowth_le_ack_four_iterate 6 t

theorem relation_growth_le_ack_fourteen (t : ℕ) : finalGrowth (cumulativeTowerBudget vanishingOrderSlopeBound) t ≤ (ack 14)^[5] t := by
  have h := isGrowthFunction_ack_iterate (show 4 ≤ 10 by omega)
  have base : ∀ b, sixfoldJumpGrowth b + ∑ j ∈ Finset.range (b + 1), cumulativeTowerBudget vanishingOrderSlopeBound j ≤ (ack 11)^[5] b :=
    fun b => iterate_le_ack_succ_fivefold (by omega) (h.val_add_le (h.up (i := 1) (six_jumps_le_ack_ten_iterate b) (by omega))
      (val_sum_le_log_card h (n := 2 + 1) 4992 (h.val_add_le (h.le_growth_iterate 2 b) (le_iterate_of_le_thousand h (by omega) le_rfl)) fun _ hi =>
        relation_tower_sum_le_iterate h (fun _ _ _ hx hy => h.up (relation_slope_le_iterate h hx hy) (by omega)) hi)) (by omega)
  have h₁ := amplify_growth_le_ack_succ_iterate (by omega) base
  have h₂ := amplify_growth_le_ack_succ_iterate (by omega) h₁
  have h₃ := amplify_growth_le_ack_succ_iterate (by omega) h₂ t
  rwa [finalGrowth, Function.iterate_succ_apply' jump2, Function.iterate_succ_apply' jump2, Function.iterate_one]

section
variable {H S G G₁ : ℕ → ℕ} {n y z u : ℕ} (h : Good H)
include h

theorem height_error_le_iterate (hS : UnaryIterateBound H b 4 S) (hB : UnaryIterateBound H b 1 E.importedConstantZero) (hG : UnaryIterateBound H b 1 G) (hG₁ : UnaryIterateBound H b 1 G₁)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    heightErrorBound S G G₁ x y z u ≤ H^[n + 6806] b := by
  unfold heightErrorBound
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hS
    | apply hB | apply hG | apply hG₁ | apply height_error_by_genus_le_iterate h | apply frame_bound_le_iterate h
    | apply scaled_section_bound_le_iterate h | apply succ_pow_self_le_iterate h | apply section_bound_le_iterate_3110 h
    | apply h.val_add_le | apply h.val_prod_le_add

theorem explicit_depth_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) : explicitDepthIndex x y ≤ H^[n + 604] b := by
  unfold explicitDepthIndex depthIndex
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega)
    | apply depth_index_by_genus_le_iterate h | apply depth_binary_factor_le_iterate h | apply depth_modulus_le_iterate h | apply h.val_add_le | apply h.val_prod_le_add

end

theorem explicit_depth_le_ack_six (g n : ℕ) : explicitDepthIndex g n ≤ ack 6 (g + n + 5) := by
  rw [Nat.add_comm]
  exact (iterate_le_ack_succ_fivefold le_rfl (explicit_depth_le_iterate (isGrowthFunction_ack_iterate le_rfl) (n := 0) (Nat.le_add_right g n)
    (Nat.le_add_left n g)) (by omega)).trans (iterate_ack_le_ack_succ 5 5 _)

theorem explicit_height_error_le_ack_sixteen (g n M d : ℕ) : explicitHeightError g n M d ≤ ack 16 (g + n + M + d + 5) := by
  have h := isGrowthFunction_ack_iterate (show 4 ≤ 14 by omega)
  have le : ∀ {t : ℕ}, t ≤ g + n + M + d → t ≤ ((ack 14)^[5])^[0] (g + n + M + d) := id
  rw [Nat.add_comm]
  refine (iterate_le_ack_succ_fivefold (by omega) (height_error_le_iterate h (fun _ _ hx => ?_)
    (unary_iterate_bound_of_le h fun t => (explicit_upper_bound t).trans (ack_iterate_mono_level (by omega) 5 t))
    (unary_iterate_bound_of_le h fun t => (six_jumps_le_ack_ten_iterate t).trans (ack_iterate_mono_level (by omega) 5 t))
    (unary_iterate_bound_of_le h fun t => (amplify_growth_le_ack_succ_iterate (m := 11) (by omega) (amplify_growth_le_ack_succ_iterate (by omega) six_jumps_le_ack_ten_iterate) t).trans
      (ack_iterate_mono_level (by omega) 5 t))
    (le (by omega)) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)).trans (iterate_ack_le_ack_succ 15 5 _)
  exact h.val_prod_le_add (le_iterate_of_le_thousand h (by omega) (by omega)) (h.up (unary_iterate_bound_of_le h relation_growth_le_ack_fourteen hx) (by omega))

theorem computable_explicit_depth : Computable₂ explicitDepthIndex :=
  computable_genusAdjustedLevel computable_frame_level_constant (.const 4) computable_levelBoundGrowth

theorem height_bound_ack_sixteen : thetaHeightBoundWith explicitDepthIndex fun g n M d => ack 16 (g + n + M + d + 5) := fun g n =>
  ⟨(explicit_height_bound g n).1, fun M hM hd d τ hτ L _ _ i y hL hy =>
    ((explicit_height_bound g n).2 M hM hd d τ hτ L i y hL hy).trans
      (add_le_add le_rfl (Nat.cast_le.2 (explicit_height_error_le_ack_sixteen g n M d)))⟩

end ArithmeticCore.Effective.EffectiveHeightBounds3
