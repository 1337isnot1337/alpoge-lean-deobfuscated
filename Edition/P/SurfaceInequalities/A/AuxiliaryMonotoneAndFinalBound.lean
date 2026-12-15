/- Reading edition
Shows that the auxiliary bound property is monotone in its error ε and constant A.
Combines an upper bound with growth parameters to deduce the final height inequality.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.W.WeightSetsBoxesAndHeightBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val NumberField
open scoped Classical NNReal

theorem auxiliary_mono (hp : TangentFrame.PlaceProperties) {K : Type} [Field K] [Algebra Qbar K] {g n₀ n₁ N₀ m s r : ℕ}
    {X : Frame Qbar K} {b : Fin s → Qbar} {e : ∀ w, Fin (dim g w) → K} {u : Fin r → Fin s → Qbar}
    {ε ε' A A' : ℝ} (h : Auxiliary5 g n₀ n₁ N₀ m X b e u ε A) (hε : ε ≤ ε') (hA : A ≤ A') :
    Auxiliary5 g n₀ n₁ N₀ m X b e u ε' A' := by
  intro f hf
  obtain ⟨Z, hBoundAux⟩ := h f hf
  refine ⟨Z, fun E _ _ _ T c q hh y l hlMem hc hq hu hy hl hpd hinf hfin => ?_⟩
  have h0 : 0 ≤ hh := (height_nonneg25 hp _).trans hq
  have hE : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  exact (hBoundAux E T c q hh y l hlMem hc hq hu hy hl hpd hinf hfin).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hA (mul_le_mul_of_nonneg_right hε h0)) hE))

theorem final_bound_of_upper_and_growth : ArithmeticSubgroupStep := by
  intro hp hpAux h2 g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h0, h1, hN1Bound, A, hA⟩ := h2 g n hg
  obtain ⟨extensionSystem, hTermNonneg, hCeilBound⟩ := hpAux g ((N₀ + 1) ^ 2)
  refine ⟨n₀, n₁, N₀, max A₀ 0 + extensionSystem * max A₀ 0 + 1, h0, h1, hN1Bound,
    fun m s n' p ε => extensionSystem + A m s n' p (min ε 1), ?_⟩
  intro F K _ _ _ _ _ _ C hCAux
  obtain ⟨X, s, b, e, V, hS, hH, hM⟩ := hA F K C hCAux
  have hHeightNonneg : 0 ≤ C.H + 1 := by have := height_nonneg25 hp (fun m : C.G.support => C.G.coeff m); unfold GaloisEquivariantPlaneModel.H; linarith
  have hB : 0 ≤ max A₀ 0 := le_max_right _ _
  have hBA : A₀ ≤ max A₀ 0 + extensionSystem * max A₀ 0 + 1 := by
    have := le_max_left A₀ 0; have := mul_nonneg hTermNonneg hB; linarith
  have hV : V ≤ extensionSystem * (ht b + 1) := hCeilBound K X s b V hS.branch ((vanishing_weights_of_index_le hS.card 1).2 _ le_rfl) hH
  have hb : ht b ≤ max A₀ 0 * (C.H + 1) :=
    hS.height.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hHeightNonneg)
  have hF : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  obtain ⟨M, hMBound, hBaseEq, hMAux⟩ := hS.controlled_approx_of_same_point
  refine ⟨X, s, b, e, ⟨hS.branch, hS.card, hS.ne, hS.stability_of_bounds, hS.rat,
    hS.height.trans (mul_le_mul_of_nonneg_right hBA hHeightNonneg),
    ⟨M, hMBound, hBaseEq.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBA hHeightNonneg) hF), hMAux⟩⟩,
    fun m hm r n' p u hu ε hε => ?_⟩
  have key : V + min ε 1 * (C.H + 1) + A m s n' p (min ε 1) ≤
      (max A₀ 0 + extensionSystem * max A₀ 0 + 1) * (C.H + 1) + (extensionSystem + A m s n' p (min ε 1)) := by
    have e1 := mul_le_mul_of_nonneg_left hb hTermNonneg
    have e2 := mul_le_mul_of_nonneg_right (min_le_right ε 1) hHeightNonneg
    have hProdNonneg := mul_nonneg hB hHeightNonneg
    nlinarith
  exact auxiliary_mono hp (hM m hm r n' p u hu (min ε 1) (lt_min hε one_pos)) (min_le_left _ _) key

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
