/- Reading edition
Shows that a matrix equal to the identity has nonzero determinant. It also proves the
upper base-change input from counting, bounded-fibre and weighted-monomial hypotheses
using an ultrafilter argument.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.F.FrameAndSpecializationLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem det_ne_zero_of_eq_identity {k : Type} [Field k] {r : ℕ} {M : Fin r → Fin r → k} (h : ∀ i j, M i j = if i = j then 1 else 0) :
    (Matrix.of M).det ≠ 0 := by
  have : Matrix.of M = 1 := by
    ext i j
    rw [Matrix.of_apply, h, Matrix.one_apply]
  rw [this, Matrix.det_one]
  exact one_ne_zero

theorem upper_base_change_input_holds : NormalizedFrameDescentOfInterpolation := by
  intro cl sp hSetup I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl g n₀ n₁ N L z s b X e hf
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp (hf.mono fun _ h => h.x)
  obtain ⟨⟨l, l'⟩, hle, hx⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic (N, N))).mp
    (hj.mono fun i h => by
      obtain ⟨l, l', h1, h2, h3⟩ := h
      exact (⟨(l, l'), ⟨h1, h2⟩, h3⟩ : ∃ x ∈ Set.Iic (N, N), (X i).x = x.2 + (Φ i (z j) - x.1)⁻¹))
  have hX' : ∀ᶠ i in U, (X i).x = Φ i (l' + (z j - l)⁻¹) := by
    filter_upwards [hx, eventually_map_shifted_inv_sub hl (z j) l l'] with i h1 h2
    rw [h1, h2]
  obtain ⟨D, hD⟩ := cl.valMul2 k₀ F₀ (l' + (z j - l)⁻¹) fun c hc => by
    obtain ⟨i, h1, h2⟩ := (hX'.and (hl.comm c)).exists
    exact frame_coordinate_ne_algebraMap (X i) _ (by rw [h1, hc, h2])
  let X₀ : Frame k₀ F₀ := ⟨_, D, hD⟩
  have hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x := hX'
  obtain ⟨σ, hσ⟩ := sp.slot_optional_label_card_le I U k₀ F₀ k F φ Φ hl
  obtain ⟨i₀, a1, a2, a3, hCanonAt, hTailProp⟩ := (hf.and <| (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2.and <|
    (sp.selection4 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1.and <| (eventually_index_weight_eq sp hl hX).and hl.const.eventually_map_zero2).exists
  have hg : genus2 k₀ F₀ = g := a2.symm.trans a1.genus2
  have hb : GoodReductionData X₀ b := a3.mp a1.branch
  have mm := (sp.bounds10 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z
  have key (w : ℕ) : ∃ e₀ : Fin (dim g w) → F₀, w ∈ auxiliaryWeights n₀ n₁ → (IsSectionBasis X₀ w e₀ ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k₀) ∉ Set.range b) ∧
        ∀ i j, weightedFiberMoment X₀ z (J j) (e₀ i) = if i = j then 1 else 0) ∧ ∀ᶠ i in U, ∀ j, e i w j = Φ i (e₀ j) := by
    by_cases hw : w ∈ auxiliaryWeights n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    have h2 := (mem_weights_bounds a1.low.2.1 a1.low.2.2 hw).1
    have hSpecAt := sp.forms2 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w
    obtain ⟨J, hJMem, hJ'⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Set.finite_Iic fun _ : Fin (dim g w) => (N, N, N))).mp (hf.mono fun i h => by
        obtain ⟨J, h1, h2⟩ := (h.basis w hw).2
        exact (⟨J, fun j => (h1 j).1, fun j => (h1 j).2, h2⟩ : ∃ J ∈ Set.Iic fun _ : Fin (dim g w) => (N, N, N),
          (∀ j, ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
            ∀ a j, weightedFiberMoment (X i) (fun j => Φ i (z j)) (J j) (e i w a) = if a = j then 1 else 0))
    have hm := (hf.and hJ').mono fun i h => (hSetup k (F i) (X i) s _ h.1.branch (fun j => Φ i (z j)) w _ (e i w)
      (h.1.basis w hw).1).2 J h.2.1 (det_ne_zero_of_eq_identity h.2.2)
    obtain ⟨f, hf₀⟩ := (exists_section_bases_of_genus_ge_two sp X₀ hg a1.low.1).2 w h2
    obtain ⟨i₁, hScaledLe, hTagCapacity, hIndexCardLe, hCostLeSize, hSizeLe, hFirstBound, hSecondBound⟩ := (hJ'.and <| hm.and <|
      (eventually_all.mpr fun j => eventually_natCast_not_mem_range_iff hl.const b (J j).1).and <|
      (hSpecAt.2 (hg ▸ a1.low.1) (by omega) _ _ hf₀).and <| hl.const.eventually_map_zero2.and <|
      (hl.const.det (Matrix.of fun i j => weightedFiberMoment X₀ z (J j) (f i))).and
      (eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (f a))).exists
    have hoff (j) := (hIndexCardLe j).mp (hScaledLe.1 j)
    obtain ⟨⟨e₀, c1, c2⟩, -⟩ := (hSetup k₀ F₀ X₀ s b hb z w _ f hf₀).2 J hoff fun h0 => hTagCapacity.2.1 _ hCostLeSize (by
      rw [h0, hSizeLe] at hFirstBound
      simp only [hSecondBound]
      exact hFirstBound.symm)
    refine ⟨e₀, fun _ => ⟨⟨c1, J, fun j => ⟨hJMem j, hoff j⟩, c2⟩, ?_⟩⟩
    filter_upwards [hf, hJ', hm, eventually_map_ite_one_zero hl.const, eventually_all.mpr fun a => hSpecAt.1 _ (IsSectionBasis.mem_of_inputs c1 a),
      eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (e₀ a)] with i d1 d2 d3 hBasis29 hMem173 hEq82 a
    exact d3.2.2 _ (IsSectionBasis.mem_of_inputs (d1.basis w hw).1 a) _ (hMem173 a) fun j => by rw [d2.2, hEq82, c2, hBasis29]
  choose e₀ he using key
  refine ⟨X₀, e₀, ⟨a1.low, hg, ⟨j, l, l', hle.1, hle.2, rfl⟩, hb, fun i h => a1.ne i (by rw [h, hTailProp]), ⟨?_, a1.vanishing_weights.2⟩,
    fun w hw => (he w hw).1⟩, hX.and ((eventually_all_finset _).mpr fun w hw => (he w hw).2)⟩
  have := a1.vanishing_weights.1
  rwa [IsEvaluationBound, hCanonAt] at this

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
