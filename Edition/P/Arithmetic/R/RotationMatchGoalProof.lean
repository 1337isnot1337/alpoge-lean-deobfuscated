/- Reading edition
Proves the rotation match goal for scaled valued data, combining a standard filtration
hypothesis, transport entropy and an auxiliary input to match rotated derivation data.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem rotation_match_goal_holds : RotationMatchGoal := by
  intro hC hM hA L Ω F _ _ _ _ _ _ t hb hg X b S M hm j G k hr β hβ φ φ' c η h1 h2 h3 h4 hc hη
  have hV := hm.toIsReductionModel
  have one : ∀ β ∈ S.nodeSupport2, ∀ φ, (G.π ^ k) β = β → G.ActsLocallyBy k β.1 φ → (G.σ ^ k) (S.other4 β).1 = (S.other4 β).1 →
      ∀ x, M.Over x β → x.OrderAtLeast3 0 (j.σ (M.par β) / M.par β) ∧
        b.1 (x.val (j.σ (M.par β) / M.par β) - algebraMap L Ω (localMultiplier φ β.2)) < 1 := by
    intro β hβ φ h1 h3 h5
    obtain ⟨p1, p2, hParProp⟩ := hm.par β
    obtain ⟨c, c0, -, hc⟩ := hParProp hβ
    have hParProdNe : M.par β * M.par (S.other4 β) ≠ 0 := hc ▸ (_root_.map_ne_zero _).2 c0
    have x0 := left_ne_zero_of_mul hParProdNe
    have hParRightNe := right_ne_zero_of_mul hParProdNe
    have hSigmaParNe : j.σ (M.par β) ≠ 0 := (_root_.map_ne_zero _).2 x0
    have hValZero : ∀ x, M.Over x β → x.order3 (M.par β) = 0 := fun x hx => by
      have a1 := (x.upperTail_iff_of_ne_zero x0).1 (p1.1 x hx)
      have a2 := (x.upperTail_iff_of_ne_zero hParRightNe).1 ((hm.par (S.other4 β)).1.1 x (M.over_swap_iff.2 hx))
      have a3 := hC.existence3 Ω F x _ _ x0 hParRightNe
      rw [hc, hC.valZero Ω F x c c0] at a3
      omega
    have hRatioProp : ∀ x, M.Over x β → x.OrderAtLeast3 0 (j.σ (M.par β) / M.par β) := fun x hx => by
      right
      rw [x.order_div9 hC.existence3 hSigmaParNe x0, hValZero x hx]
      obtain ⟨x, rfl⟩ := (Place5.transport_bijective j).2 x
      rw [(hC.inertiaBase Ω F F j x _).1, hValZero x ((hr.cls β x).1 (by rwa [h1]))]
      rfl
    have v1 := (hM.coord L Ω F t hb X b S M hm.pre β).2.2.1
    have v2 := hr.v β.1 (M.par β)
    have v3 := hr.v (S.other4 β).1 (M.par β)
    rw [h3.1] at v2
    rw [h5] at v3
    have hO : j.σ (M.par β) / M.par β ∈ M.CoordPolynomial β :=
      ⟨hRatioProp, by rw [map_div₀, v2]; exact div_self_le_one _, by rw [map_div₀, v3]; exact div_self_le_one _⟩
    have r1 := hr.red β.1 β.1 (M.par β) (fun i => M.red i (M.par β)) h3.1 v1.le rfl
    rw [h3.2.1] at r1
    have ha : act2 φ β.2 = β.2 := by
      have := (h3.2.2 β.2).symm.trans h1
      obtain ⟨i, P⟩ := β
      simpa using this
    have r2 := ((((hA L _ (S.X β.1)).2.2 φ φ).2.2.2.2.2.2 β.2 ha).1 _ ((hV.val_eq_one_iff_reduce_ne_zero v1.le).1 v1)).2
    rw [p2, zpow_one, r1, ← hV.red_div (v2.trans v1).le v1] at r2
    exact fun x hx => ⟨hRatioProp x hx, r2 ▸ (hm.value β _ hO).2 x hx⟩
  obtain ⟨x, hx⟩ := hm.exists_gauss_norm_eq_weighted_coeff β
  obtain ⟨a1, a2⟩ := one β hβ φ h1 h3 h4.1 x hx
  obtain ⟨a3, ha3Spec⟩ := one _ (S.swap_mem_branches_iff.2 hβ) φ' h2 h4 (by rw [S.mapEq]; exact h3.1) x (M.over_swap_iff.2 hx)
  have hCombine := x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul a1 a3
  rw [div_mul_div_comm, ← map_mul, hc, j.comm, ← map_div₀,
    x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul] at hCombine
  rw [hCombine] at hη
  generalize x.val (j.σ (M.par β) / M.par β) = A at *
  generalize x.val (j.σ (M.par (S.other4 β)) / M.par (S.other4 β)) = A' at *
  generalize localMultiplier φ β.2 = r at *
  generalize localMultiplier φ' (S.other4 β).2 = r' at *
  by_contra h
  have e1 : algebraMap L Ω (r * r' - η) = (A * A' - algebraMap L Ω η) -
      ((A - algebraMap L Ω r) * (A' - algebraMap L Ω r') + algebraMap L Ω r * (A' - algebraMap L Ω r') +
        algebraMap L Ω r' * (A - algebraMap L Ω r)) := by
    rw [map_sub, map_mul]
    ring
  refine (b.valuation_algebra_map_eq_one15 (sub_ne_zero.2 h)).not_lt ?_
  rw [e1]
  refine b.1.map_sub_lt hη (b.1.map_add_lt (b.1.map_add_lt ?_ ?_) ?_) <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right a2.le zero_le ha3Spec
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.valuation_algebra_map_le_one12 _) zero_le ha3Spec
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.valuation_algebra_map_le_one12 _) zero_le a2

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
