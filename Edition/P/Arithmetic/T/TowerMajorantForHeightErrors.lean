/- Reading edition
Uses monotonicity of the degree and logarithmic discriminant error expression to replace a
given bound by a pointwise larger tower bound.
-/

import P.Arithmetic.V.VarietyHeightReductionStatements

noncomputable section
namespace ArithmeticCore.VarietyHeights
open NumberField Module ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly ArithmeticCore.Complete2

namespace TowerMajorantTransfer

theorem log_abs_discr_nonneg39 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))

theorem mul_majorant_mono {X Y d : ℕ} {L : ℝ} (hd : 1 ≤ d) (hL : 0 ≤ L) (h : X ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc h
    gcongr
  have h0 : (0 : ℝ) ≤ d * (1 + Real.log d) ^ X + L := by positivity
  have h2 : (X : ℝ) ≤ Y := by exact_mod_cast h
  exact mul_le_mul h2 h1 h0 (Nat.cast_nonneg Y)

theorem majorant_transfer_of_le {X Y : ℕ → ℕ → ℕ} (hXY : ∀ g j, X g j ≤ Y g j)
    (h : ParameterizedAtlasPlaceBound (fun g j _ => X g j) fun g j d L => X g j * (d * (1 + Real.log d) ^ X g j + L)) :
    ParameterizedAtlasPlaceBound (fun g j _ => Y g j) fun g j d L => Y g j * (d * (1 + Real.log d) ^ Y g j + L) := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  refine (h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp ?_ fun hb c T D hh hc hD =>
    (hb c T D hh hc hD).trans (add_le_add le_rfl ?_)
  · rintro ⟨H, hH, ⟨hd, hc⟩, hz⟩
    exact ⟨H, hH, ⟨hd.trans (hXY g j), hc.trans (Nat.pow_le_pow_right two_pos (hXY g j))⟩, hz⟩
  · exact mul_majorant_mono Module.finrank_pos (log_abs_discr_nonneg39 F) (hXY g j)

end TowerMajorantTransfer

theorem height_bounds_of_tower_majorant : TowerMajorantTransfer := fun hle h =>
  TowerMajorantTransfer.majorant_transfer_of_le (X := auxiliaryBound5) (Y := atlasPlaceTowerBound) hle h

end ArithmeticCore.VarietyHeights
