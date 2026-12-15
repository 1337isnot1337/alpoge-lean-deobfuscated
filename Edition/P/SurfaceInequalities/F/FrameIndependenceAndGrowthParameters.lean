/- Reading edition
Shows that the frame independence property is preserved under an invertible matrix change
of basis. It then derives growth parameters from bounded-fibre estimates and matched
generation.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.F.FrameAndSpecializationLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem IsSectionBasis.mul {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {w r : ℕ} {f : Fin r → K}
    (h : IsSectionBasis X w f) {c : Matrix (Fin r) (Fin r) k} (hc : c.det ≠ 0) : IsSectionBasis X w fun i => ∑ j, c i j • f j := by
  have hi : LinearIndependent k fun i => ∑ j, c i j • f j := by
    have h1 := (Matrix.linearIndependent_rows_iff_isUnit (A := c)).mpr
      ((Matrix.isUnit_iff_isUnit_det c).mpr (Ne.isUnit hc))
    exact h1.map' (Fintype.linearCombination k f)
      (LinearMap.ker_eq_bot.mpr h.1.fintypeLinearCombination_injective)
  refine ⟨hi, ?_⟩
  rw [← h.2]
  have := FiniteDimensional.span_of_finite k (Set.finite_range f)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [finrank_span_eq_card hi, finrank_span_eq_card h.1]

theorem exists_auxiliary_frame_data : AuxiliaryFrameDataConstruction := by
  intro sp en no k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ A q c hc
  obtain ⟨M, Q, hQ⟩ := en k K X s b hf.branch L
  obtain ⟨M', Q', hQ'⟩ := en k K X s b hf.branch L'
  obtain ⟨M₁, Q₁, hQ₁⟩ := en k K X s b hf.branch L₁
  obtain ⟨⟨f₁, h₁⟩, h⟩ := exists_section_bases_of_genus_ge_two sp X hf.genus2 hf.low.1
  obtain ⟨f, h⟩ := h m hm
  obtain ⟨σ', f', a1, a2⟩ := (no k K X s b hf.branch L' m M' Q' _ f (by omega) hL' hQ' (IsSectionBasis.mem_of_inputs h) h).1
  obtain ⟨σ₁, f₁', hSigmaSpec, hF1Spec⟩ := (no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁ one_pos hL₁ hQ₁ (IsSectionBasis.mem_of_inputs h₁) h₁).1
  have hw := (mem_three_point_weights n₀ n₁).2.2.2.2
  have hBasisAux (f : Fin (dim g (2 * n₀ + n₁ + 1)) → K) (h : IsSectionBasis X _ f) :=
    no k K X s b hf.branch L _ M Q _ f (Nat.succ_pos _) hf.vanishing_weights.1 hQ (IsSectionBasis.mem_of_inputs h) h
  obtain ⟨σ, e', c1, c2⟩ := (hBasisAux _ (hf.basis _ hw).1).1
  have hb (ν w) (hw : w ∈ auxiliaryWeights n₀ n₁) := IsSectionBasis.mul (hf.basis w hw).1 ((hc ν).2 w hw)
  exact ⟨M, M', M₁, σ, σ', σ₁, f', f₁', Q, Q', Q₁, ⟨hf.low.1, hf.low.2.1, hf.low.2.2, hm⟩, hf.genus2, hf.branch,
    ⟨hQ, hQ', hQ₁⟩, ⟨hf.vanishing_weights.1, hL', hL₁⟩, fun ν => ⟨(hc ν).1, ((hBasisAux _ (hb ν _ hw)).2 σ e' c1 c2).1, hb ν⟩, ⟨a1, hSigmaSpec⟩,
    a2, hF1Spec⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
