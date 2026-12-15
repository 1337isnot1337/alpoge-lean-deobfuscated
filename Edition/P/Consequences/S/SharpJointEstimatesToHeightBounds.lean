/- Reading edition
Substitutes ε = δ/(36 + 5δ) into the sharp joint estimates and rearranges the resulting
inequalities to obtain two bounds with leading coefficient 6 + δ.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements

namespace ArithmeticResults

open StatementData Real

private lemma delta_ratio_pos {δ : ℝ} (hδ : 0 < δ) : 0 < δ / (36 + 5 * δ) := by
  positivity

private lemma delta_ratio_lt_fifth {δ : ℝ} (hδ : 0 < δ) : δ / (36 + 5 * δ) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma rearrange_height_inequality {δ M Z c : ℝ} (hδ : 0 < δ)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M ≤ (1 + δ / (36 + 5 * δ)) * Z + c) :
    M ≤ (6 + δ) * Z + (36 + 5 * δ) / 6 * c := by
  have ht : 0 < 36 + 5 * δ := by positivity
  have hl : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M = 6 * M / (36 + 5 * δ) := by
    field_simp
    ring
  have hr : (1 + δ / (36 + 5 * δ)) * Z = (36 + 6 * δ) * Z / (36 + 5 * δ) := by
    field_simp
    ring
  rw [hl, hr, div_le_iff₀ ht] at h
  · rw [add_mul, div_mul_cancel₀ _ ht.ne'] at h
    nlinarith

public theorem bounds_of_sharp_joint_estimates : SharpJointEstimatesImplyBounds := by
  intro h
  constructor
  · intro δ hδ d
    obtain ⟨C, hC⟩ := h _ (delta_ratio_pos hδ) (delta_ratio_lt_fifth hδ) d
    refine ⟨(6 + δ) * 8 + (36 + 5 * δ) / 6 * C, fun F _ _ hF W hW => ?_⟩
    have hb := rearrange_height_inequality hδ (hC F hF W hW)
    have hm := le_max_left (logMinDisc2 W) (ht (jInv2 W) - log 1728)
    linarith
  · intro δ hδ d
    obtain ⟨C, hC⟩ := h _ (delta_ratio_pos hδ) (delta_ratio_lt_fifth hδ) d
    refine ⟨(6 + δ) * 8 + (36 + 5 * δ) / 6 * C + log 1728, fun F _ _ hF W hW => ?_⟩
    have hb := rearrange_height_inequality hδ (hC F hF W hW)
    have hm := le_max_right (logMinDisc2 W) (ht (jInv2 W) - log 1728)
    linarith

end ArithmeticResults
