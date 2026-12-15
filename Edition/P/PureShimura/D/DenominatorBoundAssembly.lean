/- Reading edition
Combines three bounding hypotheses on projectors, orders, and heights to establish the
denominator bound property for every weight structure.
-/

import P.PureShimura.A.AdjointProjectorAndBoundAssembly
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.F.FrobeniusLiftStripStatements
import P.PureShimura.L.LargePrimeNormalizationBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction25
open Matrix TriBits MvPowerSeries
theorem denominator_bound_of_inputs (hP : FrobeniusPairIterationProperties) (hO : PairAdmitsTriangularCorrection) (hH : AlgebraicElementsInFiltration) : PairChartExponentBound := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨hHs, -, h3⟩ := hH s
  obtain ⟨constC, c0, h4⟩ := normalized_inputs_for_large_primes s.hH.1
  refine ⟨c1 + c2 + hHs + constC + s.s.N * (s.s.N * (3 * c₀)), by omega, ?_⟩
  rintro p e rfl hc r Λ N b h h' G G' Γ ⟨G₀, G₀', γ, -, -, -, pr, ar, u, u'⟩
  have hp := e.v.hp.1
  have w := abs_weight_dotProduct_le_one e.toTaggedSlotIndex
  have W := r.scale2.1.1
  obtain ⟨O, hOMem, hOPrime, sat⟩ := r.of_boundedStrip
  replace h1 := h1 Λ p e.μ hp (by omega) w
  have a := ((h1 _ _ N G₀ G₀' γ W pr).2.2 1 r.φ₁ G G' Γ r.scale2.1 ar).1
  have a' : Pair p e.H e.μ Λ r.φ N (G.map r.ι) (G'.map r.ι) (Γ.map r.ι) := ⟨⟨gateInput_map2 a.wn.1 _, gateInput_map2 a.wn.2 _⟩, upper_map a.up _, commutesWithCalc_map a.stabilizer_proj_eq_of_cond_indep _ r.scale2.2.1⟩
  have un : ∀ G : SquareMatrix _ (FormalCoordinateData 1 e.W), ¬ (p : FormalCoordinateData 1 e.W) ∣ weightOneMinor e.H e.μ G → IsUnit (weightOneMinor e.H e.μ (G.map r.ι)) := fun G u =>
    isUnit_of_not_mem_maximal hOPrime ((Ideal.span_singleton_le_iff_mem _).2 (base_scale_input O)) fun t => u (sat _ ((Ideal.mem_span_singleton.1 t).trans (r.ι.map_det _).symm.dvd))
  obtain ⟨Z, z, F⟩ := h2 Λ p e.μ hp (by omega) w r.O r.φ N _ _ _ O hOMem
    (fun a h => Ideal.mem_span_singleton.1 (hOPrime.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) a' (un G u) (un G' u')
  have up := (h1 _ _ N _ _ _ O a').1.up
  rw [frobTwist_map_eq_map_frobTwist r.scale2.2.1] at F up
  obtain ⟨⟨k, hDefinable⟩, hScalars⟩ := adjugate_det_dvd_pow_and_mul_mem_range r.ι (((h4 p e.μ hp (by omega) w).2 _ _ W.2 (Ideal.mem_span_singleton_self _)).map C) O.1
    (fun i e => z i (right_ne_zero_of_mul e)) F up
  obtain ⟨a, s, e1, e2, hVal⟩ := val r.ι sat O.1 (fun t => hOPrime.ne_top (Ideal.span_singleton_eq_top.2 t)) hDefinable
  obtain ⟨j, hj⟩ := not_forall.1 fun t => e2 ((map_natCast C p).symm.dvd.trans (C_dvd_iff_forall_coeff_dvd.2 t))
  refine ⟨j, ⟨Z, z, F, fun i => (h3 p e rfl (by omega) r).2 s j (Z i) hj (hVal _ (hScalars i)) j le_rfl⟩, fun d1 d2 => ?_⟩
  have := projected_det_isPolynomialOfDegreeLE (adjointProjector e.H e.μ e.W) (adjoint_projector_map e.H e.μ (C : e.W →+* FormalCoordinateData 1 e.W)) (extended_degree_adjugate (extended_degree_frobenius_iterate (frobenius_comp_poly_to_series r.scale2.1.2.2.1 r.scale2.1.2.2.2) hp.two_le (iterate_shifted_ack_le r.φ₁ G) rfl (fun _ => rfl)
    (fun i j => isPolynomialOfDegreeLE_iff_coeff_eq_zero.2 (d1 i j)) (fun i j => isPolynomialOfDegreeLE_iff_coeff_eq_zero.2 (d2 i j)) N))
  refine (le_of_not_dvd_coeff_of_pow_mul W.1 (Eq.mp (congrArg (IsPolynomialOfDegreeLE2 _) e1) this) hj).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_assoc e.s.N]
  exact Nat.mul_le_mul_right _ le_add_self
end PureShimura2.LatticeModel.Reduction25
