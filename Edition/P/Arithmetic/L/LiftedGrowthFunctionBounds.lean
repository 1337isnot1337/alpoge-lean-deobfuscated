/- Reading edition
Extracts numerical inequalities from the growth lift hypothesis, bounding polynomial
factors and rescaled evaluations of the original function by the lifted function.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Vojta.G.GrowthIterationAndJumpClosure

noncomputable section

namespace ArithmeticCore.TangentBounds.ProjectiveTangentHeight

open ArithmeticCore.V.Vojta

theorem bounds2 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    1 ≤ G g ∧ g + 1 ≤ (g + 1) ^ 5 * G g ∧ (g + 1) ^ 3 ≤ (g + 1) ^ 5 * G g ∧
      G ((g + 1) ^ 5 * G g) + 1 ≤ G' g ∧ g * g * G ((g + 1) ^ 5 * G g) ≤ G' g := by
  have h := hL.1
  have hOneLeG : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (h.2 g)
  have hLePowFive : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hPowThreeLeFive : (g + 1) ^ 3 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hm : (g + 1) ^ 5 ≤ (g + 1) ^ 5 * G g := Nat.le_mul_of_pos_right _ hOneLeG
  have h1 : g + 1 ≤ G^[2] g := by have := h.add_le_iterate 2 g; omega
  have h5 : 5 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_iterate g)
  have hPowLeIterThree : (g + 1) ^ 5 ≤ G^[3] g := h.twice_pow_le h1 h5
  have hGLeIterThree : G g ≤ G^[3] g := h.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl
  have hg' : (g + 1) ^ 5 * G g ≤ G^[4] g := h.val_prod_le_add hPowLeIterThree hGLeIterThree
  have hGProdLeIterFive : G ((g + 1) ^ 5 * G g) ≤ G^[5] g := h.growth_le_step hg'
  have hOneLeIterFive : 1 ≤ G^[5] g := by have := h.add_le_iterate 5 g; omega
  have hSuccLeIterSix : G ((g + 1) ^ 5 * G g) + 1 ≤ G^[6] g := h.val_add_le hGProdLeIterFive hOneLeIterFive
  have hgg : g ≤ G^[6] g := h.le_growth_iterate 6 g
  have hSquareIterateBound : g * g ≤ G^[7] g := h.val_prod_le_add hgg hgg
  have hLeIterSeven : G ((g + 1) ^ 5 * G g) ≤ G^[7] g := h.up hGProdLeIterFive (by norm_num)
  have hfin : g * g * G ((g + 1) ^ 5 * G g) ≤ G^[8] g := h.val_prod_le_add hSquareIterateBound hLeIterSeven
  exact ⟨hOneLeG, hLePowFive.trans hm, hPowThreeLeFive.trans hm, (h.up hSuccLeIterSix (by norm_num : 6 ≤ 99)).trans (hL.2 g),
    (h.up hfin (by norm_num : 8 ≤ 99)).trans (hL.2 g)⟩

end ArithmeticCore.TangentBounds.ProjectiveTangentHeight
