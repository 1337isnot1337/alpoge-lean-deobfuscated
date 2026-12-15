/- Reading edition
Combines core inputs, box budgets, base companion data, weight bounds and chart energy
determinant bounds to prove that suitable frame expressions times Jacobian powers are
integral over finitely generated subalgebras.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.Varieties.L.LogTensorExpansionBasics

namespace ProjectiveVarieties2.K
open Matrix IntermediateField Set UniformBounds2 DerivationHeights.Frame2.J
open Coordinates4 (Qbar)

theorem LogTensorExpansion.mono {k K : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {Z Z' : Set K} (h : Z ⊆ Z') {p m : ℕ}
    {τ : Fin p → K} {π : (Fin m → Fin p) → K} (f : hasIntegralLogTensorExpansion k O Z τ π) : hasIntegralLogTensorExpansion k O Z' τ π := by
  obtain ⟨q, z, t, a, b⟩ := f
  exact ⟨q, z, t, fun i => ⟨(a i).1, h (a i).2⟩, b⟩

theorem integral_frame_bound_of_inputs : ImportedAssumptions → ControlImpliesUniformization → ControlFromVanishingBounds → RamificationWeightExistence → ChartEnergyDeterminantBound → AlgebraicityFromLocalExpansions → UniformIntegralityBound := by
  intro o scaledBoxBudget tb gammaOrbit finalCost lc K _ _ p m c A _ τ π fg hFamily13 ind hPiNeZero fr
  obtain ⟨E, τ, π, q, y, rfl, rfl, bas, top, ty, hRest⟩ :=
    LogTensorExpansion.base_proof τ π ind (lc Qbar K p m τ π fg ind fun O hO => LogTensorExpansion.mono (subset_univ _) (fr O hO))
  obtain ⟨r, hr⟩ := LogTensorExpansion.exists_trdeg_eq fg E
  have hp : Algebra.trdeg Qbar E = p := by rw [← bas.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hFiniteGeneration2 : FinitelyGeneratedExtension Qbar E := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range y))
  obtain ⟨D, F⟩ := (o.left_supplement_of_base Qbar E hFiniteGeneration2 (Fin p) τ bas).1.exists
  choose ℬ hFinite45 hBasisMem9 rowSchedule using fun ν => finalCost Qbar E K fg p r hp hr q τ D y (A ν) F (hFamily13 ν)
  obtain ⟨μ, hRankBounds, tm, hMuSpec⟩ := gammaOrbit Qbar E K fg p r hp hr m q τ π y (⋃ ν, ℬ ν) bas top ty hRest (finite_iUnion hFinite45)
    (fun O hO => by obtain ⟨ν, h⟩ := mem_iUnion.1 hO; exact (hBasisMem9 ν O h).2)
    (fun O hO => LogTensorExpansion.mono (fun z hz h => by obtain ⟨ν, h⟩ := mem_iUnion.1 h; exact hz ⟨ν, (hBasisMem9 ν O h).1⟩) (fr O hO))
  have alg := bas.isAlgebraic_field
  obtain ⟨M, M0, g, hGSpec, hg⟩ := scaledBoxBudget Qbar E p q τ D y μ F hRankBounds p τ alg
    (tb Qbar E p q τ D y μ F hRankBounds p m τ π LogTensorExpansion.top_fg_self alg (fun e => hPiNeZero (by rw [e]; funext I; exact map_zero _)) tm) p τ
  have one : ∀ i, SmoothHypersurfaces2.one2 (algebraMap E K ∘ τ) i = algebraMap E K (SmoothHypersurfaces2.one2 τ i) ∧ SmoothHypersurfaces2.one2 τ i ∈ insert 1 (range τ) ∧ SmoothHypersurfaces2.one2 τ i ≠ 0 :=
    fun i => Fin.cases ⟨(map_one _).symm, Or.inl rfl, one_ne_zero⟩ (fun j => ⟨rfl, Or.inr ⟨j, rfl⟩, bas.1.ne_zero j⟩) i
  refine ⟨M, algebraMap E K g, M0, (map_ne_zero _).2 hGSpec, fun O hO => ?_, fun ν δ hδ i => ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (SmoothHypersurfaces2.one2 (algebraMap E K ∘ τ) i)
    have s0 := mul_ne_zero hGSpec (one i).2.2
    obtain ⟨l, e, h, hEq, -, hs⟩ := o.localReduction Qbar E hFiniteGeneration2 (Fin p) τ D F M M0 _ s0 (hg _ (one i).2.1).2 (O.comap (algebraMap E K))
      fun a => hO a
    have h0 : ∏ c, h c ≠ 0 := fun z => s0 (by rw [hs, z, div_zero, zero_pow M0.ne', mul_zero])
    refine ⟨algebraMap E K ∘ h, of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b), fun b =>
      ⟨(map_ne_zero _).2 (Finset.prod_ne_zero_iff.1 h0 b (Finset.mem_univ b)), fun θ => ?_⟩, fun j => ?_⟩
    · have ch : θ (algebraMap E K (h b)) = ∑ a, θ (algebraMap E K (τ a)) * algebraMap E K (D a (h b)) := chain_of_normal F.dual E.val θ (h b)
      simp only [Function.comp_apply, of_apply]
      rw [ch, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    · have d : (of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b)).det = algebraMap E K (map_log_jacobian_det D h / ∏ c, h c) :=
        LogTensorExpansion.det_map_div_eq (algebraMap E K) (fun a b => D a (h b)) h
      have e1 : algebraMap E K (∏ j, e j) ∈ O := prod_mem (S := O.comap (algebraMap E K)) fun j _ => hEq j
      rw [d, map_mul]
      refine (mul_le_mul_right (hi j) _).trans ?_
      rw [← map_mul, (one i).1, ← map_mul, hs, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 e1)
  · rw [(one i).1, ← map_mul]
    exact rowSchedule ν μ M _ δ hRankBounds (fun O h => hMuSpec O (mem_iUnion_of_mem ν h)) (hg _ (one i).2.1).1 hδ
end ProjectiveVarieties2.K
