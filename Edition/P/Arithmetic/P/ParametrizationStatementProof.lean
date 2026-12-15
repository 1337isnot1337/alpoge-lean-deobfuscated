/- Reading edition
Proves the parametrization statement for reduction models. It checks, node by node, that
integrally bounded coefficients give parametrizations compatible with the reduction.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem local_branch_result_of_factorization : ParametrizationStatement := by
  intro G hCAux hAuxFact hFa L Ω F _ _ _ _ _ _ t hB X b S M hM β w hw hO
  have key : ∀ γ : S.ComponentPlace, (∀ a ∈ M.CoordPolynomial γ, w a ≤ 1) → w (M.par γ) = 1 → w = M.v γ.1 := by
    intro γ hGammaMem hx
    obtain ⟨-, -, hCoordSpec, -⟩ := hCAux L Ω F t hB X b S M hM γ
    obtain ⟨hPlaceProp, -, -⟩ := hAuxFact L Ω F t hB X b S M hM γ
    apply Valuation.ext
    intro a
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
    obtain ⟨e, k, m, u, -, -, hm, hu, hau, -⟩ := hFa L Ω F t hB X b S M hM γ a ha
    have hw1 : w (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, hx, one_zpow, one_mul, hu.valuation_eq_one_of_bounded G.saturated_of_lift_base w hGammaMem, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, Valuation.map_sub_eq_of_lt_left, hx, one_zpow]
      rw [hw, hx]
      exact (hm ξ hξ).1
    have hv1 : M.v γ.1 (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, hCoordSpec, one_zpow, one_mul, (hu.2 γ (Set.mem_insert _ _)).1, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, (hPlaceProp ξ (hm ξ hξ)).1, one_zpow]
    rw [hau, Algebra.smul_def, map_mul w, map_mul (M.v γ.1), hw1, hv1, hw, hM.ext]
  by_cases hx : w (M.par β) = 1
  · exact Or.inl (key β hO hx)
  have hxl : w (M.par β) < 1 := lt_of_le_of_ne (hO _ (hM.par β).1) hx
  have hParMem : M.par (S.other4 β) ∈ M.CoordPolynomial β := by rw [← M.local_ring_swap_eq β]; exact (hM.par (S.other4 β)).1
  by_cases hy : w (M.par (S.other4 β)) = 1
  · refine Or.inr (Or.inl (key (S.other4 β) ?_ hy))
    rw [M.local_ring_swap_eq β]
    exact hO
  · exact Or.inr (Or.inr ⟨hxl, lt_of_le_of_ne (hO _ hParMem) hy⟩)

end ArithmeticCore.ValuedFunctionFields.LocalData
