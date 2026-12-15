/- Reading edition
Shows theta coefficient functions are theta-type series, bounds reduced mixed points into
explicit Siegel-region constants, and derives the counting statement from analytic and
counting hypotheses.
-/

import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements
import P.MixedShimura.T.ThetaCountingOnSiegelSlices

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.scaleFactor5
open Matrix Complex Siegel2

variable {g r : ℕ}

theorem coeff_is_theta_series (M : ℕ) (k : PreservesUpper g r M) : isThetaCharSeries M fun T => co M T k := by
  let a : Fin g → ℚ := fun j => -(((k.2 (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((k.2 (.inl j) : ℕ) : ℚ) / M
  refine ⟨fun j => ((k.2 (.inr j) : ℕ) : ℤ), fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0,
    fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ), fun j => ?_, fun n => ?_,
    fun T => tsum_congr fun n => ?_⟩
  · rcases k with ⟨_ | p, c⟩
    · exact Or.inl rfl
    · simp only [Option.elim]
      split_ifs <;> simp
  · dsimp only
    generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
    rw [ex, Complex.norm_exp]
    simp
  · have key : ∀ u u' : Fin (g + r) → ℂ, u = u' → ∀ x y z : ℂ, x - y = z →
        ex (u ⬝ᵥ T *ᵥ u / 2 + x - y) = ex z * exp (2 * Real.pi * I * (u' ⬝ᵥ T *ᵥ u' / 2)) := by
      rintro u _ rfl x y _ rfl
      rw [ex, ex, ← Complex.exp_add]
      congr 1
      ring
    refine key _ _ (funext fun j => ?_) _ _ _ ?_
    · induction j using Fin.addCases with
      | left i => simp [latticePoint, sub_eq_add_neg]
      | right j =>
        rcases k with ⟨_ | p, c⟩
        · simp [latticePoint]
        · simp only [latticePoint, Fin.addCases_right, Sum.elim_inr, Option.elim]
          split_ifs <;> simp
    · simp [a, b, dotProduct, Fin.sum_univ_add]

theorem reduced_point_bounds {c : ℝ} {T : CoordinateFamily (g + r)} (h : IsReducedMixedPoint c T) : ReducedSiegelBounds c (1 + g * (1 + g) + g) T := by
  obtain ⟨h0, ⟨h1, h2, h3, h4, h5⟩, hAux, h7⟩ := h
  have hgNonneg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have g1 : (0 : ℝ) ≤ g * (1 + g) := by positivity
  have hV : ∀ a j, |(((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im) a j| ≤ 1 := fun a j => by
    simpa [lowerUnit] using hAux (.inr a) j
  have hAbsSumLe : ∀ (x y : Fin g → ℝ) (B : ℝ), (∀ a, |x a| ≤ 1) → (∀ a, |y a| ≤ B) → |∑ a, x a * y a| ≤ g * B := by
    intro x y B hx hy
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => (abs_mul (x a) (y a)).le.trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hx a)).trans (hy a))
  have hz : ∀ a j, |(traceOrthogonalCenter T a j).re| ≤ 1 + g := fun a j => by
    have b1 : |(traceOrthogonalCenter T a j).re - ∑ b, (tau2 T a b).re * (((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im) b j| ≤ 1 :=
      hAux (.inl a) j
    have b2 := abs_le.1 (hAbsSumLe _ _ 1 (fun b => (h5 a b).trans (by norm_num)) fun b => hV b j)
    rw [abs_le] at b1 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  refine ⟨h0.1, fun a b => ?_, h2, h3, h4, _, hV, fun a j => ?_⟩
  · induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b => exact (h5 a b).trans (by linarith)
      | right j => exact (hz a j).trans (by linarith)
    | right i =>
      induction b using Fin.addCases with
      | left b =>
        rw [h0.1.apply]
        exact (hz b i).trans (by linarith)
      | right j =>
        have e : (hSignSq T i j).re = (T (Fin.natAdd g i) (Fin.natAdd g j)).re +
            2⁻¹ * (∑ a, lowerUnit T (.inr a) i * (traceOrthogonalCenter T a j).re + ∑ a, lowerUnit T (.inr a) j * (traceOrthogonalCenter T a i).re) := by
          simp [hSignSq, local_rules, Matrix.mul_apply, toRows₂, mul_comm, mul_add]
        have b1 := abs_le.1 (h7 i j)
        have b2 := abs_le.1 (hAbsSumLe _ _ _ (fun a => hAux (.inr a) i) fun a => hz a j)
        have hAbsBound := abs_le.1 (hAbsSumLe _ _ _ (fun a => hAux (.inr a) j) fun a => hz a i)
        rw [abs_le]
        constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, hAbsBound.1, hAbsBound.2]
  · have := mul_nonsing_inv_cancel_left ((tau2 T).map im) ((traceOrthogonalCenter T).map im)
      ((isUnit_iff_isUnit_det _).1 h1.2.isUnit)
    exact (congrFun (congrFun this a) j).symm

theorem counting_statement_from_axioms (h0 : Siegel2.Count2.GermCountingHypothesis) (hch : Siegel2.Count2.heightBound24) (ha : Siegel2.Count2.WronskianJacobianBound) : IntegerPointCurveStatement := by
  intro g r M δ c ε ι L κ β _ _ _ _ hM hc hε
  obtain ⟨C, hC⟩ := counting_on_reduced_region h0 hch ha M hM δ ι L κ β (co M) (coeff_is_theta_series M) hε hc
    (show (0 : ℝ) ≤ 1 + g * (1 + g) + g by positivity)
  refine ⟨C, fun X S v f R hX h1 h2 hS hA hcard => ?_⟩
  obtain ⟨p, hp, p', hp', hG⟩ := hC X S v f R hX h1 h2 (fun p hp => ⟨reduced_point_bounds (hS p hp).1, (hS p hp).2⟩) hA hcard
  obtain ⟨T, d, a1, a2, a3, hTBound, hDBound, hTailEst, a7⟩ := germ_extends_to_disk hG (show 0 < c * c / (g + 1) by positivity)
  refine ⟨p, hp, p', hp', T, d, ⟨fun q => a1 q.1 q.2, fun t ht => ⟨(a7 t ht).1, (a7 t ht).1.submatrix _, ?_⟩⟩,
    a2, a3, hTBound, hDBound, hTailEst, fun t ht => (a7 t ht).2.2⟩
  obtain ⟨-, b2, -, hTauBound, -⟩ := (hS p hp).1.2.1
  refine Siegel2.Count2.posDef_im_of_close_perturbation (τ := tau2 p) (mul_pos hc hc) (fun m => le_trans ?_ (hTauBound m))
    ((a7 t ht).1.submatrix _) fun a b => (a7 t ht).2.1 _ _
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (b2 a) (sq_nonneg _)) hc.le

end MixedShimura2.scaleFactor5
