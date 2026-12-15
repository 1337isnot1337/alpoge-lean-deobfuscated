/- Reading edition
Combines tangent-frame facts, jet indices, point bounds and several auxiliary estimates
into an upper bound. The resulting constant is obtained by scaling an extracted constant
by the genus.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.F.FrameAndSpecializationLemmas
import P.SurfaceInequalities.T.TupleHeightFromComponents

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem upper_bound_of_auxiliary_estimates : BaseVolumeBoundStep := by
  intro hp isAscending polyOfCoeffs en isScalarSub hBound103 weightedGauss le g L
  obtain ⟨A, hA, hBound103⟩ := hBound103 L
  refine ⟨g * A, by positivity, fun K _ _ _ X s b V hb hL ⟨f, Z, h1, h2, h3⟩ => ?_⟩
  have hf : IsSectionBasis X 1 f := ⟨h1, h2⟩
  obtain ⟨M, Q, hQ⟩ := en Qbar K X s b hb L
  obtain ⟨Z', V', -, hV⟩ := (le K X s g L b hb hL).2 f hf
  obtain ⟨p1, -, p2⟩ := polyOfCoeffs Qbar K X s b hb L 1 M Q g f one_pos hL hQ (IsSectionBasis.mem_of_inputs hf)
  obtain ⟨r1, r2⟩ := isAscending Qbar (Fin M) g (evaluationMatrix3 Q f)
  obtain ⟨σ, hσ⟩ := r1.mp (p1 h1)
  obtain ⟨E, _, _, _, T, hE, hT⟩ := exists_ext_supporting_finset hp
    (insert ((evaluationMatrix3 Q f).submatrix id σ).det (Finset.univ.image b ∪ (Z ∪ Z')))
  obtain ⟨-, s1, s2, hThreeMore, hRest⟩ := isScalarSub E T
  have hr (j : Fin g) : HasFinitePlaceSupport T (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ∧
      T.total_layout_size_le (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ≤ finrank ℚ E * (A * (ht b + 1)) := by
    obtain ⟨-, h4, i, i', l, h5, hEq⟩ : Q (σ j) ∈ progressionPlaces X b L := hQ ▸ ⟨_, rfl⟩
    exact hBound103 E T s b i i' l _ (by unfold IsEvaluationBound at hL; omega) h5 (fun i => hT _ (by simp)) hEq h4
  obtain ⟨a1, a2⟩ := hRest _ (hT _ (Finset.mem_insert_self _ _))
  obtain ⟨hScaledLe, hTagCap⟩ := s2 _ (-1) a1
  obtain ⟨c1, c2⟩ := hThreeMore (Fin g) _ fun j => (hr j).1
  obtain ⟨d1, d2, -⟩ := s1 _ _ hScaledLe c1
  have key (v : AbsoluteValue Qbar ℝ) : -Real.log (evaluationDetSup v X b L 1 f) ≤ -1 * Real.log (v ((evaluationMatrix3 Q f).submatrix id σ).det) +
      ∑ j, -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l)) := by
    have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) 1 j := by
      obtain ⟨c, h, h'⟩ := (p2 v).1 j
      exact h' ▸ v.pos h
    have := Real.log_le_log (mul_pos (v.pos hσ) (Finset.prod_pos fun j _ => pos (σ j)))
      ((r2 v _ fun j => (pos j).le).2.1 σ)
    rw [Real.log_mul (v.pos hσ).ne' (Finset.prod_pos fun j _ => pos (σ j)).ne',
      Real.log_prod fun j _ => (pos (σ j)).ne', ← weightedGauss Qbar K X s b hb L 1 M Q g f one_pos hL hQ (IsSectionBasis.mem_of_inputs hf) v] at this
    simp only [wt, pow_one] at this
    rw [Finset.sum_neg_distrib]
    linarith
  have := (h3 E T fun a ha => hT a (by simp [ha])).trans ((s1 _ _ (hV E T fun a ha => hT a (by simp [ha])).1 d1).2.2 0
    (fun v => by simpa using key _) fun v => key _)
  rw [d2, hTagCap, a2, c2] at this
  have h7 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => (hr j).2
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  exact le_of_mul_le_mul_left (by linarith) hE

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
