/- Reading edition
Proves the lifting step, which lifts reduced elements at skeleton nodes back to the
function field. It uses the ground structure, coordinate data, denominator clearing and
the reduction model axioms.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem local_value_result_of_branch_data : liftStep5 := by
  intro G hModel hKeyIneq hF L Ω F _ _ _ _ _ _ t hB X b S M hM β y hy
  have hC := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  obtain ⟨-, -, x1, hValOne⟩ := hModel L Ω F t hB X b S M hM β
  have hRed := M.algebraMap_mem_ring_of_le_one hC hV β (b.valuation_algebra_map_le_one12 (β.2.val y))
  suffices h : ∃ a ∈ M.CoordPolynomial β, M.red β.1 a = y - algebraMap L _ (β.2.val y) ∧ (β ∈ S.nodeSupport2 → M.v (S.other4 β).1 a < 1) by
    obtain ⟨a, a1, a2, a3⟩ := h
    refine ⟨_, (M.ring hC β).add_mem a1 hRed, ?_, fun hβ => ?_⟩
    · rw [hV.mulLe _ _ _ a1.2.1 hRed.2.1, a2, hV.chartRegular, sub_add_cancel]
    · rw [hV.mulLe _ _ _ a1.2.2 hRed.2.2, (hV.regularMem _ _ a1.2.2).mpr (a3 hβ), hV.chartRegular, zero_add]
  have h1 := β.2.sub_val_upperTail_one hC hy
  generalize y - algebraMap L _ (β.2.val y) = y' at h1
  rcases eq_or_ne y' 0 with rfl | hyPos
  · exact ⟨0, (M.ring hC β).zero_mem, hV.reduce_zero5 _, fun _ => by simp⟩
  obtain ⟨f, hf, rfl⟩ := hV.evaluate3 β.1 y'
  have f1 := (hV.val_eq_one_iff_reduce_ne_zero hf).mpr hyPos
  obtain ⟨e, k, m, u, he, -, hm, hu, hfFactor, -⟩ := hF L Ω F t hB X b S M hM β f fun h => by simp [h] at f1
  have cl := fun ξ hξ => (hKeyIneq L Ω F t hB X b S M hM β).1 ξ (hm ξ hξ)
  have hValProd := (hV.val_eq_one_iff_reduce_ne_zero x1.le).mp x1
  obtain ⟨p1, j, p2⟩ : M.v β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = 1 ∧
      ∃ j : ℤ, M.red β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = M.red β.1 (M.par β) ^ j :=
    Finset.prod_induction _ (fun g => M.v β.1 g = 1 ∧ ∃ j : ℤ, M.red β.1 g = M.red β.1 (M.par β) ^ j)
      (fun g g' ⟨h1, j, h2⟩ ⟨h3, j', h4⟩ => ⟨by rw [map_mul, h1, h3, one_mul], j + j', by
        rw [hV.addLe _ _ _ h1.le h3.le, h2, h4, zpow_add₀ hValProd]⟩) ⟨map_one _, 0, by rw [hV.red_one, zpow_zero]⟩
      fun ξ hξ => ⟨by rw [map_zpow₀, (cl ξ hξ).1, one_zpow], m ξ, by rw [hV.red_zpow (cl ξ hξ).1, (cl ξ hξ).2.1]⟩
  generalize (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at *
  obtain ⟨u1, hu1Spec⟩ := hu.2 β (.inl rfl)
  have hValZpowOne : ∀ i : ℤ, M.v β.1 (M.par β ^ i) = 1 := fun i => by rw [map_zpow₀, x1, one_zpow]
  have be : b.1 e = 1 := by rwa [hfFactor, hV.val_smul3, map_mul, map_mul, hValZpowOne, p1, u1, mul_one, mul_one, mul_one] at f1
  have e1 : M.red β.1 f = M.red β.1 (e • (M.par β ^ (k + j) * u)) := by
    have h0 := (hV.ext β.1 e).trans be
    have h2 := hV.val_mul_le_one2 (hValZpowOne k).le p1.le
    rw [hfFactor, Algebra.smul_def, Algebra.smul_def, hV.addLe _ _ _ h0.le (hV.val_mul_le_one2 h2 u1.le),
      hV.addLe _ _ _ h0.le (hV.val_mul_le_one2 (hValZpowOne _).le u1.le), hV.addLe _ _ _ h2 u1.le,
      hV.addLe _ _ _ (hValZpowOne _).le u1.le, hV.addLe _ _ _ (hValZpowOne k).le p1.le, p2, hV.red_zpow x1, hV.red_zpow x1,
      zpow_add₀ hValProd]
  obtain ⟨l, hlMem, -, hl⟩ := hV.exists_const_residue_mul (G.degreeSub.mean L Ω t hB) be (hV.val_mul_le_one2 (hValZpowOne (k + j)).le u1.le)
  have h2 := h1.resolve_left hyPos
  rw [e1, hl, β.2.order_const_mul hC.existence3 hC.valZero hlMem, hV.addLe _ _ _ (hValZpowOne _).le u1.le, hV.red_zpow x1,
    hC.existence3 _ _ _ _ _ (zpow_ne_zero _ hValProd) (β.2.ne_zero_of_close_one hC hu1Spec), β.2.order_zpow2 hC.existence3 hValProd,
    (hM.par β).2.1, β.2.order_eq_zero_of_close_one hC hu1Spec] at h2
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + j by omega)
  rw [hn, zpow_natCast] at e1
  refine ⟨_, ?_, e1.symm, fun hβ => ?_⟩
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.algebraMap_mem_ring_of_le_one hC hV β be.le)
      ((M.ring hC β).mul_mem (M.pow_mem_ring hC β (hM.par β).1 n) hu.mem_coordinateRing)
  · rw [hV.val_smul3, be, map_mul, hu.partner_valuation_eq_one, one_mul, mul_one, map_pow, pow_lt_one_iff (by omega)]
    exact (negLog_pos_iff ((map_ne_zero (M.v (S.other4 β).1)).mpr fun h => by simp [h] at x1)).mp (hValOne hβ).1

end ArithmeticCore.ValuedFunctionFields.LocalData
