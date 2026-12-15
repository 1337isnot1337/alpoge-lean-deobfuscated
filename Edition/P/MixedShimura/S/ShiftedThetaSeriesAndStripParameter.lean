/- Reading edition
Defines shifted theta summands and the parameter z = x − τy, proves additivity and
scaling, computes its real and imaginary parts, and shows it is a bijection onto ℂ^g for τ
in Siegel space.
-/

import P.MixedShimura.T.ThetaUnlikelyIntersectionInputs
import P.Siegel.R.RiemannThetaSeriesConvergence

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.B
open Matrix Complex Siegel2

variable {g : ℕ}

def pre_finiteness_statement_holds (y : SymplecticIndex g → ℝ) : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
def finiteness_statement_holds (y : SymplecticIndex g → ℝ) : Fin g → ℂ := fun j => (y (.inr j) : ℂ)
def intVecToComplex (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)
def periodMap2 (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) : Fin g → ℂ := pre_finiteness_statement_holds y - τ *ᵥ finiteness_statement_holds y
def shiftedThetaSummand (τ : CoordinateFamily g) (x : SymplecticIndex g → ℝ) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((intVecToComplex n - finiteness_statement_holds x) ⬝ᵥ τ *ᵥ (intVecToComplex n - finiteness_statement_holds x) / 2 + (intVecToComplex n - finiteness_statement_holds x) ⬝ᵥ (pre_finiteness_statement_holds x + z) + finiteness_statement_holds x ⬝ᵥ pre_finiteness_statement_holds x / 2)
def shiftedTeich (τ : CoordinateFamily g) (x : SymplecticIndex g → ℝ) (z : Fin g → ℂ) : ℂ := ∑' n, shiftedThetaSummand τ x z n

theorem ex_add (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, mul_add, exp_add]; rfl
theorem ex_ne_zero (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem ex_intCast (n : ℤ) : ex n = 1 := by rw [ex, exp_eq_one_iff]; exact ⟨n, by ring⟩
theorem ex_zero : ex 0 = 1 := by simp [ex]
theorem norm_ex2 (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by simp [ex, norm_exp]
theorem norm_ex_real2 (a : ℝ) : ‖ex a‖ = 1 := by simp [norm_ex2]

theorem topCoords_add (x y : SymplecticIndex g → ℝ) : pre_finiteness_statement_holds (x + y) = pre_finiteness_statement_holds x + pre_finiteness_statement_holds y := funext fun j => by simp [pre_finiteness_statement_holds]
theorem bottomCoords_add (x y : SymplecticIndex g → ℝ) : finiteness_statement_holds (x + y) = finiteness_statement_holds x + finiteness_statement_holds y := funext fun j => by simp [finiteness_statement_holds]
theorem topCoords_smul (t : ℝ) (y : SymplecticIndex g → ℝ) : pre_finiteness_statement_holds (t • y) = (t : ℂ) • pre_finiteness_statement_holds y := funext fun j => by simp [pre_finiteness_statement_holds]
theorem bottomCoords_smul (t : ℝ) (y : SymplecticIndex g → ℝ) : finiteness_statement_holds (t • y) = (t : ℂ) • finiteness_statement_holds y := funext fun j => by simp [finiteness_statement_holds]
theorem stripParam_add (τ : CoordinateFamily g) (x y : SymplecticIndex g → ℝ) : periodMap2 τ (x + y) = periodMap2 τ x + periodMap2 τ y := by
  rw [periodMap2, periodMap2, periodMap2, topCoords_add, bottomCoords_add, mulVec_add]; abel
theorem stripParam_smul (τ : CoordinateFamily g) (t : ℝ) (y : SymplecticIndex g → ℝ) : periodMap2 τ (t • y) = (t : ℂ) • periodMap2 τ y := by
  rw [periodMap2, periodMap2, topCoords_smul, bottomCoords_smul, mulVec_smul, smul_sub]

theorem symplectic_pairing_cast_eq (x y : SymplecticIndex g → ℝ) : ((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) = -(pre_finiteness_statement_holds x ⬝ᵥ finiteness_statement_holds y) + finiteness_statement_holds x ⬝ᵥ pre_finiteness_statement_holds y := by
  simp [J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, pre_finiteness_statement_holds, finiteness_statement_holds]

theorem theta_eq_shifted_theta_zero (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) : realOrder τ y = shiftedTeich τ y 0 := by
  refine tsum_congr fun n => ?_
  show ex ((intVecToComplex n + -finiteness_statement_holds y) ⬝ᵥ τ *ᵥ (intVecToComplex n + -finiteness_statement_holds y) / 2 + (intVecToComplex n + -finiteness_statement_holds y) ⬝ᵥ pre_finiteness_statement_holds y - (-finiteness_statement_holds y) ⬝ᵥ pre_finiteness_statement_holds y / 2) = _
  rw [shiftedThetaSummand, ← sub_eq_add_neg, add_zero, neg_dotProduct]
  congr 1; ring

theorem theta_eq_classicalTheta (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) : realOrder τ y = GaloisActionOnDomainPoints.complexEquality τ fun i => (y i : ℂ) := by
  rw [theta_eq_shifted_theta_zero]
  refine tsum_congr fun n => ?_
  rw [shiftedThetaSummand, add_zero]; rfl

theorem lower_tail_eq_ex_mul {τ : CoordinateFamily g} (hτ : τ.IsSymm) (x y : SymplecticIndex g → ℝ) :
    lowerTail τ x y = ex (-(finiteness_statement_holds y ⬝ᵥ periodMap2 τ y) / 2) * shiftedTeich τ x (periodMap2 τ y) := by
  rw [lowerTail, theta_eq_shifted_theta_zero, shiftedTeich, shiftedTeich, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [shiftedThetaSummand, shiftedThetaSummand, ← ex_add, ← ex_add, symplectic_pairing_cast_eq, topCoords_add, bottomCoords_add, periodMap2, ← sub_sub]
  generalize intVecToComplex n - finiteness_statement_holds x = u
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub, add_zero]
  linear_combination (1 / 2 : ℂ) * GaloisActionOnDomainPoints.dotProduct_mulVec_symm2 hτ u (finiteness_statement_holds y) + (1 / 2 : ℂ) * dotProduct_comm (pre_finiteness_statement_holds x) (finiteness_statement_holds y)

theorem norm_twistedTheta_eq (τ : CoordinateFamily g) (x y : SymplecticIndex g → ℝ) : ‖lowerTail τ x y‖ = ‖realOrder τ (x + y)‖ := by
  rw [lowerTail, norm_mul, norm_ex2]; simp

theorem stripParam_im (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) : (fun j => (periodMap2 τ y j).im) = -(τ.map im *ᵥ fun j => y (.inr j)) := by
  ext j; simp [periodMap2, pre_finiteness_statement_holds, finiteness_statement_holds, mulVec, dotProduct, im_sum]

theorem stripParam_re (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) :
    (fun j => (periodMap2 τ y j).re) = (fun j => y (.inl j)) - τ.map re *ᵥ fun j => y (.inr j) := by
  ext j; simp [periodMap2, pre_finiteness_statement_holds, finiteness_statement_holds, mulVec, dotProduct, re_sum]

theorem eq_zero_of_stripParam_eq_zero {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) {y : SymplecticIndex g → ℝ} (h : periodMap2 τ y = 0) : y = 0 := by
  have h1 := stripParam_im τ y
  have h2 := stripParam_re τ y
  rw [h] at h1 h2
  have h3 : (fun j => y (.inr j)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hτ.2.det_pos.ne' (neg_eq_zero.1 (h1.symm.trans (funext fun _ => rfl)))
  rw [h3, mulVec_zero, sub_zero] at h2
  ext (j | j)
  exacts [(congrFun h2 j).symm, congrFun h3 j]

theorem period_map_injective3 {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) {y y' : SymplecticIndex g → ℝ} (h : periodMap2 τ y = periodMap2 τ y') : y = y' := by
  refine sub_eq_zero.1 (eq_zero_of_stripParam_eq_zero hτ ?_)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y', stripParam_add, stripParam_smul, h]; simp

theorem stripParam_surjective {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (z : Fin g → ℂ) : ∃ y, periodMap2 τ y = z := by
  let w : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun j => (z j).im)
  refine ⟨Sum.elim ((fun j => (z j).re) + τ.map re *ᵥ w) w, funext fun j => Complex.ext ?_ ?_⟩
  · exact (congrFun (stripParam_re τ _) j).trans (add_sub_cancel_right _ _)
  · refine (congrFun (stripParam_im τ _) j).trans ?_
    show (-(τ.map im *ᵥ w)) j = _
    rw [mulVec_neg, neg_neg, mulVec_mulVec, mul_nonsing_inv _ hτ.2.det_pos.ne'.isUnit, one_mulVec]

end MixedShimura2.B
