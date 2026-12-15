/- Reading edition
Shows from basic Hessian and Hermitian facts that the logarithm of a weighted squared
modulus along analytic algebra homomorphisms satisfies local subharmonic-type estimates on
small balls.
-/

import P.Varieties.A.AlgebraicOrLogFormsAlternative
import P.Hypersurfaces.C.ComplexLineHessianEstimates

set_option autoImplicit false
open Topology Filter
open scoped Matrix
open MvPolynomial Metric ArithmeticCore ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2

namespace ProjectiveVarieties2

theorem local_consequence_of_neighborhoods : leviFormCalculus → LogWeightLocalEstimates := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o hAnalytic hContPair h
  obtain ⟨hWProp, hP⟩ := hW.2 U Φ V o hAnalytic fun y m => ⟨(h y m).2.1, (h y m).2.2⟩
  have hContLog : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m =>
    ((hWProp.continuousAt (o.mem_nhds m)).mul ((hContPair y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (hContLog y m).continuousWithinAt,
    fun y m => ⟨_, (hContLog y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨c, c0, c2⟩ := hP y m
  obtain ⟨c', c1, hcBound⟩ := SmoothHypersurfaces2.ComplexLineHessianBounds.hDep2 (V := fun _ : ComplexVec p => (1 : Matrix (Fin p) (Fin p) ℂ)) (y := y)
    continuousAt_const (by simp) c0
  obtain ⟨r, hrPos, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (hcBound.and (o.mem_nhds m)))
  refine ⟨r, hrPos, c', c1, fun z hz ψ hψ hPsiProp M hM => ?_⟩
  obtain ⟨s1, s2, hzProp⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (M j)
  have e : M j ᵥ* (1 : Matrix (Fin p) (Fin p) ℂ) = M j := Matrix.vecMul_one _
  beta_reduce
  rw [e]
  exact SmoothHypersurfaces2.ComplexLineHessianBounds.sup2 (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (hContPair z hzProp) (h z hzProp).1 a1 a2 a3 hPsiProp

end ProjectiveVarieties2
