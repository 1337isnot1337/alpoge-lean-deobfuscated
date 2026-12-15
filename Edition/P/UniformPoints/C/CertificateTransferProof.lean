/- Reading edition
Proves a transfer statement by unpacking a packaged certificate of bounds, nonvanishing
and rational data, then applying classical choice to construct the required witnesses.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.E.EventualRingHomomorphisms

set_option autoImplicit false
namespace UniformPoints2.ComputablePointCovers
open Filter SmoothHypersurfaces2.Vojta

theorem homogeneous_height_comparison2 : UniformPoints2.LangDescends := by
  intro E K _ _ Ω _ _ h dim b m p c τ u f ⟨p0, p1, p2, hTwoPowLeAck, fr, hIsometryId, t0, v, r, hIntCastMulVec⟩
  classical
  obtain ⟨ψ, a⟩ := exists_eventual_ring_hom h
  obtain ⟨S, ⟨hBoundedPreds, hExistsScalars, hEvalAdNeg, fourCoordTensor, hJacobianDef, hBoundedEquiv⟩, z, o, hMulBound, hFormulaApprox⟩ := (((a.eventually_grid_boundary fr).and ((a.eventually_ne_zero hIsometryId).and ((eventually_all.2 fun i => a.eventually_ne_zero (t0 i)).and
    ((eventually_all.2 fun j => (a.eventually_ne_zero (r j).1).and (a.base_scale_input (u j) (v j))).and ((eventually_all.2 fun j => eventually_all.2 fun i => a.eventually_bounded_implicit_derivative ((r j).2 i)).and
      (a.cast_val_of_dvd hIntCastMulVec)))))).and (a.eventually_map_zero.and (a.one2.and ((eventually_all.2 fun j => (a.eventually_map_div (base_scale_input (u j) (v j) ^ m) f).and (a.pow (base_scale_input (u j) (v j)) m)).and
        (eventually_all.2 fun j => eventually_all.2 fun k => a.hundred_le_lam (base_scale_input (u j) (v j) ^ m / f) τ (u j) 1 k))))).exists
  refine dim b m p c (fun i => ψ S (τ i)) (fun j i => ψ S (u j i)) (ψ S f) ⟨p0, p1, p2, hTwoPowLeAck, hBoundedPreds, hExistsScalars, hEvalAdNeg, fun j i i' => ψ S (v j i i'),
    fun j => ⟨(fourCoordTensor j).2 ▸ (fourCoordTensor j).1, hJacobianDef j⟩, ?_⟩
  simp only [hFormulaApprox, z, o, fun j => (hMulBound j).1, fun j => (hMulBound j).2, fun j => (fourCoordTensor j).2] at hBoundedEquiv
  exact hBoundedEquiv

end UniformPoints2.ComputablePointCovers
