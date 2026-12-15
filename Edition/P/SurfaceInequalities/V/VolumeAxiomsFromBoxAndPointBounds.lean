/- Reading edition
Proves that the volume axioms hold, given box data, box estimates and point bounds. It
uses scaled transcendence-basis coordinates and an auxiliary weighted function to verify
each axiom.
-/

import P.SurfaceInequalities.F.FrameAndSpecializationLemmas
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem volume_axioms_of_box_and_points : FirstMomentFormulaOfBranchNormAgreement := by
  intro ad boxData2 hBoxAux boxBound L Ω F _ _ _ _ _ _ t hB hg C s N w M r b Q f hb hw hf hQ hTransBasis hA ψ hψ
  have hMean := ad.mean L Ω t hB
  obtain ⟨d1, d2, -⟩ := (ad.degree L Ω t hB F F F).basis (C.ν w) r f (hTransBasis.2 ▸ hA) hTransBasis.1
  have key : ψ = (-1 : ℝ) • fun β : NormalizedPlace L t => size2 (determinantNorm Ω (C.ν w β) f) := by
    funext β
    obtain ⟨r', e, he, hon⟩ := hA.1 β
    obtain rfl : r' = r := by
      rw [← HasOrthogonalBasis.finrank_eq_of_span_eq hon he, ← hTransBasis.2, finrank_span_eq_card hTransBasis.1, Fintype.card_fin]
    have hmem (i) : e i ∈ C.X.R w 0 := he ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg' using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (he ▸ IsSectionBasis.mem_of_inputs hTransBasis i)
    have := hB.char
    have hu : valuationToAbsoluteValue β.1 (N.factorial : Ω) = 1 := by
      have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
      rw [map_natCast] at this
      simp [mollify_apply, this]
    obtain ⟨-, p2, hBound107⟩ := boxBound Ω F C.X s b hb N w M Q r' e hw hf hQ hmem
    obtain ⟨hBound107, hMollify⟩ := hBound107 (valuationToAbsoluteValue β.1)
    have h1 : weightedMaxMinor (valuationToAbsoluteValue β.1) (evaluationMatrix3 Q e) (wt (valuationToAbsoluteValue β.1) b (fun j => (Q j).val C.X.x) w) = 1 := by
      refine ((hBoxAux.coeff_bounds Ω _ r' (valuationToAbsoluteValue β.1) _ _ (mollify_isNonarchimedean _) fun j => (hBound107 j).imp fun _ h => h.2).2 fun a => ?_).1
      rw [← hMollify (mollify_isNonarchimedean _) hu a, mollify_apply, boxData2 L Ω F t hB C.X β hg s b hb w hw _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i))]
      have := hon a
      rw [WeightedCopyFamily.ν] at this
      rw [this, Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]
    have h2 : f = fun i => ∑ j, Matrix.of g i j • e j := funext fun i => (hg' i).symm
    have h3 := ((hBoxAux.augmentedJacobian4 Ω _ r' (evaluationMatrix3 Q e)).2 (valuationToAbsoluteValue β.1) (wt (valuationToAbsoluteValue β.1) b (fun j => (Q j).val C.X.x) w) fun j => by
      obtain ⟨c, -, hc⟩ := hBound107 j
      rw [hc]
      exact (valuationToAbsoluteValue β.1).nonneg c).1 (Matrix.of g)
    rw [hψ, Pi.smul_apply, h2, (p2 r' _).1, h3, h1, (ad.norm Ω F F β.1).change2 _ r' e _ hon]
    simp [size2, mollify_apply]
  rw [key, hMean.linear2.smul _ _ d1, ← d2, hTransBasis.2]
  exact ⟨hMean.map₂ (fun a _ => -1 * a) _ _ (by simp) d1 d1, by ring⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
