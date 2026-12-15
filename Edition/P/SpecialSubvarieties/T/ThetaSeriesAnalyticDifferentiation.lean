/- Reading edition
Bounds the operator norm of the linear functional in the theta exponent and proves
analyticity with an explicit directional derivative formula.
-/

import P.SpecialSubvarieties.T.ThetaParametrizationAndCountingInputs
import P.AdditionalResults.E.ExponentialGrowthLatticeThetaSeries
import P.Siegel.A.AnalyticityOfExponentialSums

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.C.ThetaSeriesAnalyticDerivative
open Siegel2 Matrix Complex Siegel2.AnalyticUniformization.SymCoords GrowthBounds.P.M
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule)
open GrowthBounds.P (sameValueAt HasExpGrowthOnReals scaleChain expDot)
variable {g : ℕ}

def quadraticLinearFunctional (u : sameValueAt g) : Point3 g × sameValueAt g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun p => quadraticExponentFunctional u p.1 + u ⬝ᵥ p.2
    map_add' := fun e e' => by simp only [Prod.fst_add, Prod.snd_add, map_add, dotProduct_add]; ring
    map_smul' := fun c e => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem theta_exponent_apply (u : sameValueAt g) (p : Point3 g × sameValueAt g) : quadraticLinearFunctional u p = quadraticExponentFunctional u p.1 + u ⬝ᵥ p.2 := rfl
theorem norm_theta_exponent_le (u : sameValueAt g) : ‖quadraticLinearFunctional u‖ ≤ ‖quadraticExponentFunctional u‖ + g * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [theta_exponent_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (((quadraticExponentFunctional u).le_opNorm _).trans (by gcongr; exact norm_fst_le p))
    ((norm_dotProduct_le3 _ _).trans ?_))
  rw [mul_assoc]; gcongr; exact norm_snd_le p

theorem theta_series_analytic_derivative : ThetaSeriesAnalyticDerivative := by
  intro g Λ a b F p hΛ hF hp
  have hExpWeight : HasExpGrowthOnReals fun u : sameValueAt g => ((Real.exp (g * ‖u‖) : ℝ) : ℂ) :=
    exp_growth_of_bound (A := 1) (B := g) zero_le_one (by positivity) fun u => by
      rw [one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr; exact norm_real_vector_cast_le u
  obtain ⟨r, hr, s⟩ := twistedKillingForm a b hΛ (exp_growth_mul (exp_growth_mul hF (exp_growth_exp_of_le_dot p.2 fun _ => le_rfl)) hExpWeight) hp
  have m0 := lt_min hr one_pos
  obtain ⟨hSummable, hSumEq⟩ := Siegel2.AnalyticUniformization.exp_series_analyticity_proof _ _ (fun n => F (ofRealVec (shiftedLattice Λ a n)) * ex (ofRealVec (shiftedLattice Λ a n) ⬝ᵥ ofRealVec b))
    (fun n => quadraticLinearFunctional (ofRealVec (shiftedLattice Λ a n))) p (min r 1) m0 (Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
      generalize ofRealVec (shiftedLattice Λ a n) = u
      have k : min r 1 * ‖quadraticLinearFunctional u‖ ≤ r * ‖quadraticExponentFunctional u‖ + g * ‖u‖ :=
        calc _ ≤ min r 1 * (‖quadraticExponentFunctional u‖ + g * ‖u‖) := by gcongr; exact norm_theta_exponent_le u
          _ ≤ _ := by
            rw [mul_add]
            exact add_le_add (by gcongr; exact min_le_left _ _) (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
      simp only [Pi.mul_apply, norm_mul, norm_exp, norm_real, Real.norm_eq_abs, Real.abs_exp, theta_exponent_apply, add_re]
      calc _ ≤ ‖F u‖ * ‖ex (u ⬝ᵥ ofRealVec b)‖ * Real.exp ((quadraticExponentFunctional u p.1).re + (u ⬝ᵥ p.2).re + (r * ‖quadraticExponentFunctional u‖ + g * ‖u‖)) := by gcongr
        _ = _ := by simp only [Real.exp_add]; ring) s)
  have e : (fun p : Point3 g × sameValueAt g => scaleChain Λ a b (fun u => F u * expDot p.2 u) p.1) =
      fun y => ∑' n, F (ofRealVec (shiftedLattice Λ a n)) * ex (ofRealVec (shiftedLattice Λ a n) ⬝ᵥ ofRealVec b) * exp (quadraticLinearFunctional (ofRealVec (shiftedLattice Λ a n)) y) := funext fun y => by
    rw [lattice_theta_sum_eq]; exact tsum_congr fun n => by simp only [expDot, theta_exponent_apply, exp_add]; ring
  rw [e]
  refine ⟨hSummable, fun ξ => ?_⟩
  rw [← (hSumEq ξ).tsum_eq, lattice_theta_sum_eq]
  exact tsum_congr fun n => by simp only [expDot, theta_exponent_apply, exp_add, apply2 _ ξ.1]; ring

end ZilberPink3.C.ThetaSeriesAnalyticDerivative
