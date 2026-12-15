/- Reading edition
Exhibits an explicit computable function of the genus, a ceiling of 2g − 2 times a linear
expression in g − 1, satisfying the required bound statement.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.SurfaceInequalities.E.ExplicitLocalDropConstants

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9
open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem genus_ceiling_bound_holds : ExplicitConstantsReduction := by
  intro T
  refine ⟨fun g => ⌈(2 * g - 2 : ℝ) * (4 * ((2 * 2 - 1) * (g - 1)) + 5 : ℕ)⌉₊, by fun_prop, fun g => ?_⟩
  have hA := Loc.DimensionBound2.explicit_local_drop_bound T g
  obtain ⟨A, eA⟩ : ∃ A, A = (2 * g - 2 : ℝ) * (4 * dim g 2 + 5 : ℕ) := ⟨_, rfl⟩
  dsimp only
  rw [← eA] at hA ⊢
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, hSProp, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.nu_le_dim κ.m_pos2
    κ.alpha_nonneg2 κ.alpha_le_one hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, hSProp, h4.trans ?_⟩
  rw [SpreadIndex.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

end ArithmeticCore.Vojta
