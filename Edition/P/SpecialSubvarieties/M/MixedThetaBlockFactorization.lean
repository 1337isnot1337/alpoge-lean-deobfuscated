/- Reading edition
Splits the quadratic exponent of a symmetric block matrix to express each mixed theta
coordinate as an exponential factor times a shifted theta sum.
-/

import P.SpecialSubvarieties.T.ThetaParametrizationAndCountingInputs
import P.AdditionalResults.E.ExponentialGrowthLatticeThetaSeries
import P.AdditionalResults.D.DirectionalDerivativeCalculus

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.C.PeriodDomainCompatibility
open Siegel2 Matrix Complex
open Siegel2.AnalyticUniformization (thetaTerm7)
open GrowthBounds.P (sameValueAt expDot)
open MixedShimura2 (tau2 traceOrthogonalCenter)
variable {g r : ℕ}

theorem term {T : CoordinateFamily (g + r)} (h : T.IsSymm) {u a b : sameValueAt (g + r)} {x y y' : sameValueAt g} {m : sameValueAt r}
    (hx : ∀ i, u (Fin.castAdd r i) = x i) (hm : ∀ j, u (Fin.natAdd g j) = m j) (ha : ∀ i, a (Fin.castAdd r i) = -y' i)
    (hb : ∀ i, b (Fin.castAdd r i) = y i) (h0 : ∀ j, b (Fin.natAdd g j) = 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (m ⬝ᵥ lowerRightBlock T *ᵥ m / 2) *
      (expDot ((2 * Real.pi * I) • traceOrthogonalCenter T *ᵥ m) x * ex (x ⬝ᵥ tau2 T *ᵥ x / 2 + x ⬝ᵥ y + y' ⬝ᵥ y / 2)) := by
  have : ∑ j, m j * ∑ i, T (Fin.natAdd g j) (Fin.castAdd r i) * x i =
      ∑ i, x i * ∑ j, T (Fin.castAdd r i) (Fin.natAdd g j) * m j := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.apply]; ring
  simp only [expDot, ex, ← exp_add, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, mulVec, Fin.sum_univ_add, hx, hm, ha, hb, h0, mul_add, Finset.sum_add_distrib, this, tau2, traceOrthogonalCenter, lowerRightBlock,
    submatrix_apply, mul_zero, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib]
  ring

theorem coe : PeriodDomainCompatibility := by
  intro g r M T k h
  rw [GrowthBounds.P.M.shifted_theta_sum_eq, ← tsum_mul_left, GrowthBounds.P.sym_of_transpose_eq (show (tau2 T)ᵀ = tau2 T from h.submatrix _), MixedShimura2.co, MixedShimura2.rankStructure]
  refine tsum_congr fun n => ?_
  dsimp only [thetaTerm7]
  refine term h (fun i => ?_) (fun j => ?_) (fun i => ?_) (fun i => ?_) fun j => ?_
  · simp [sub_eq_add_neg]
  · rcases k with ⟨_ | p, c⟩
    · simp [pairIndicator2]
    · simp only [pairIndicator2, Sum.elim_inr, Fin.addCases_right, Option.elim]
      split_ifs <;> simp
  all_goals simp

end ZilberPink3.C.PeriodDomainCompatibility
