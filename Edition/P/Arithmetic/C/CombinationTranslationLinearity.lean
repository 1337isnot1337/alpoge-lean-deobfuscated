/- Reading edition
Pull a common shift through the interpolation of independent data. An opposite
filtration built from the complementary digit sum allows the shift to pass
through each term. The resulting multiple is k times the original shift.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

theorem extract_constant_term : InterpolationConstantSplit := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have hNondegComp : Uniform2 (reduce2 p j ∘ E) := hE.comp (balanced_reduce hj)
  have hi' : Indep (reduce2 p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (reduce2 p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := hNondegComp.exists_representative_of_blocks hi'
  have hG := L.good j
  have symmetric2 : EquivariantPolarFamily (complementDigitSum D η l j) := weighted_digit_sum_symmetric fun _ =>
      (isAdmissibleWeight.const 1).sub2 (window_indicator_admissible (p := p) η l).1
  obtain ⟨commonOpp, inFixedPolar, on, -⟩ := opposite_of_box_eq_top ⟨hG.symmetric2.inFixedPolar _ hNondegComp,
      (hG.symmetric2.eqv.invariant_of_uniform hNondegComp).on hB.ge⟩
    ⟨symmetric2.inFixedPolar _ hNondegComp, (symmetric2.eqv.invariant_of_uniform hNondegComp).on hB.ge⟩
        ((hG.box_complement_and_gram_zero h hNondegComp).1.trans hB.top.symm)
  have keep := eval_int_add_common_opposite p hc' commonOpp (fun v => (cancellation_and_gram_of_adapted commonOpp
      ⟨hG.symmetric2.inFixedPolar _ hNondegComp, (hG.symmetric2.eqv.invariant_of_uniform hNondegComp).on hB.ge⟩
    ⟨inFixedPolar, on⟩ ((hy v).isAdapted_of_localOffBlock hZ')).1) α s
  simp only [LevelFunction.up, box_comm (α • _), box_comm (((k : ℝ≥0) * α) • _)]
  exact keep

end ArithmeticCore.E.PreliminaryApproximation
