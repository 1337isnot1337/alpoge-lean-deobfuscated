/- Reading edition
Proves the section filling step for reduction models. It applies componentwise dimension
data and pole degree theory to every component of the skeleton.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem section_filling_holds : SectionFillingStep := by
  intro G hS hG hD hV hL hHyp L Ω F _ _ _ _ _ _ t hB X b S M hM
  have g := fun i => (hG L Ω F t hB X b).2 S _ hM.toIsReductionModel i
  refine ⟨hM.toIsReductionModel, fun i => (g i).2.1, fun i => (G.taylorGaussNorm L Ω F t hB b _ _ (g i).1).2.1,
    fun β => (hV L Ω F t hB X b S M hM β).1, fun β => (hV L Ω F t hB X b S M hM β).2, hL L Ω F t hB X b S M hM,
    hM.slope, hM.par, hM.centre, ?_, hD L Ω F t hB X b S M hM⟩
  have h : ∑ i, S.d i = 2 * genus2 Ω F - 2 := hHyp L Ω F t hB X b S M hM
  simp only [(hS L S).1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, S.sum_node_count_eq_card,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  unfold NodalConfiguration.n
  omega

end ArithmeticCore.ValuedFunctionFields.LocalData
