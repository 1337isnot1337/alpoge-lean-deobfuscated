/- Reading edition
Uses an auxiliary estimate to prove nonvanishing of the theta function when the imaginary
shift has bounded coordinates relative to the imaginary period matrix.
-/

import P.SpecialSubvarieties.T.ThetaParametrizationAndCountingInputs
import P.AdditionalResults.E.ExponentialGrowthLatticeThetaSeries

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.C.arithmeticSubgroup
open Siegel2 Matrix Complex Siegel2.AnalyticUniformization.SymCoords GrowthBounds GrowthBounds.P GrowthBounds.P.M
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule)

theorem nz (hNonvanishing11 : ThetaTruncationEstimates) : arithmeticSubgroup := by
  intro g M hM v hV z α hα hz h
  have hΛ : slotDegree 2 (g + 8) ≤ M / 2 := by
    have : 2 * slotDegree 2 (g + 8) ≤ M := (Nat.mul_le_pow (a := 2) (by norm_num) _).trans hM.1
    omega
  have h2 : (2 : ℝ) ≤ (M / 2 : ℕ) := by exact_mod_cast le_trans (by omega) ((exponent_le_slotDegree 2 (g + 8)).trans hΛ)
  obtain ⟨b, rfl⟩ : ∃ b : Fin g → ℝ, z = sym v *ᵥ ofRealVec α + ofRealVec b :=
    ⟨fun j => (z j).re - ((sym v).map re *ᵥ α) j, funext fun j => Complex.ext (by simp [mulVec, dotProduct])
      (by simpa [mulVec, dotProduct] using congrFun hz j)⟩
  have k := (hNonvanishing11 g (M / 2) α b [] hΛ hα (by simp) v hV).2.1
  have t : ∀ F, thetaChar M 0 0 F v = scaleChain (M / 2) 0 0 F v := fun F => by
    unfold thetaChar; congr <;> funext j <;> simp
  have e : scaleChain (M / 2) α b (fun _ => 1) v = ex (ofRealVec α ⬝ᵥ sym v *ᵥ ofRealVec α / 2 + ofRealVec α ⬝ᵥ ofRealVec b) *
      thetaChar M 0 0 (expDot ((2 * Real.pi * I) • (sym v *ᵥ ofRealVec α + ofRealVec b))) v := by
    rw [t, lattice_theta_sum_eq, lattice_theta_sum_eq, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have c0 : ofRealVec (0 : Fin g → ℝ) = 0 := funext fun _ => ofReal_zero
    rw [show ofRealVec (shiftedLattice (M / 2) α n) = ofRealVec α + ofRealVec (shiftedLattice (M / 2) 0 n) from funext fun j => by simp [ofRealVec, shiftedLattice], c0]
    generalize ofRealVec (shiftedLattice (M / 2) 0 n) = w
    simp only [expDot, ex, apply2, one_mul, ← exp_add, dotProduct_zero, dotProduct_smul, smul_eq_mul, add_dotProduct,
      dotProduct_add, mulVec_add, dotProduct_mulVec_symm_comm (sym_isSymm2 v) (ofRealVec α) w]
    congr 1; ring
  simp only [List.map_nil, List.prod_nil, if_true, e, h, mul_zero, zero_div, zero_sub, norm_neg, norm_one] at k
  rw [le_div_iff₀ (by linarith)] at k
  linarith

end ZilberPink3.C.arithmeticSubgroup
