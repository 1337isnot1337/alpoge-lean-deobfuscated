/- Reading edition
Shows the support filtration is the full constant family below minus the total radius and
trivial above it, and that growth rates of saturated families have value at most one when
mass is one.
-/

module
public import P.AuxiliaryBounds.F.FiltrationCenteringAndStepBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : FiniteRankModel.{0} 𝔽}

theorem step_eq_top_of_le_neg3 {k : ℕ} (D : Data2 M k) {a : ℝ} (ha : a ≤ -(D.degree2 : ℝ)) : D.supportFiltration.step a = SaturatedFamily.const ⊤ := by
  show D.generatedFamily (D.stepIndex a) = SaturatedFamily.const ⊤
  have hc : ⌈a⌉ ≤ -(D.degree2 : ℤ) := Int.ceil_le.2 (by exact_mod_cast ha)
  have hi : 2 * D.degree2 < D.stepIndex a := by unfold Data2.stepIndex; omega
  apply SaturatedFamily.ext
  funext e'
  rw [SaturatedFamily.const_top_apply]
  exact D.saturatedFamily_eq_top_of_large hi e'

theorem step_eq_bot_of_lt {k : ℕ} (D : Data2 M k) {a : ℝ} (ha : (D.degree2 : ℝ) < a) : D.supportFiltration.step a = SaturatedFamily.const ⊥ := by
  show D.generatedFamily (D.stepIndex a) = SaturatedFamily.const ⊥
  have hc : (D.degree2 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have hi : D.stepIndex a = 0 := by unfold Data2.stepIndex; omega
  rw [hi]
  apply SaturatedFamily.ext
  funext e'
  rw [SaturatedFamily.const_bot_apply]
  exact D.saturatedFamily_zero_eq_bot e'

theorem growthRate_le_one (hM : M.mass2 = 1) (𝔟 : SaturatedFamily M) : 𝔟.growthRate ≤ 1 := by
  rw [← 𝔟.dim_eval_eq_growthRate (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc _ ≤ FiniteRankModel.size2 (⊤ : M.Sub Unit) := FiniteRankModel.dim_strictMono.monotone le_top
    _ = 1 := by rw [FiniteRankModel.dim_top, hM]; simp

end ZeroEstimates.Field
