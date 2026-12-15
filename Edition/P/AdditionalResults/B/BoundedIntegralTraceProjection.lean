/- Reading edition
Uses a power bound to find a bounded integral matrix in a subgroup whose difference from a
positive multiple of the input is trace orthogonal to that subgroup.
-/

import P.UniformPoints.L.LieDomainReductionStatements
import P.UniformPoints.W.WeightedHeightEstimatePropagation
set_option autoImplicit false
open UniformPoints2.W Fintype in
theorem UniformPoints2.ValuationDerivation.V.bounded_integral_trace_projection (pow : UniformBounds2.GenericCompositumExists) : UniformPoints2.V.SizeBoundFiberDescent := by
  refine ⟨fun s => (s + 1) ^ (s + 2), fun s => Control.mono (j := 4) (.pow (.succ_of_scale_by_q .pairSub) (.succ_of_scale_by_q .pairSub)), ?_⟩
  rintro s k _ _ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hSpec tb coordForm ge - ⟨c, -, h⟩
  obtain ⟨a, b⟩ := UniformPoints2.ValuationDerivation.V.weighted_estimate_descends_to_fibers pow hSpec coordForm.fg tb coordForm.tb ge h
  rw [card_sum] at c
  refine ⟨⟨by omega, coordForm.tb, a⟩, fun I _ _ hI A _ L _ _ _ _ ι hIota => ?_⟩
  have l : s + s * s ≤ (s + 1) ^ (s + 2) := le_trans (by nlinarith) (Nat.pow_le_pow_right s.succ_pos (Nat.le_add_left 2 s))
  refine ⟨le_trans ?_ l, (b I A L ι hIota).1, (b I A L ι hIota).2.mono ((Nat.pow_le_pow_left s.le_succ _).trans (Nat.pow_le_pow_right s.succ_pos (by omega)))
    (((Nat.mul_le_mul_left s hI).trans (Nat.le_add_left _ _)).trans l)⟩
  rw [card_sum, card_prod]
  exact add_le_add ((Fintype.card_le_of_injective _ Subtype.val_injective).trans (by omega)) (Nat.mul_le_mul hI (by omega))
