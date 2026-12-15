/- Reading edition
Bounds the deviations ‖UᴴU − 1‖² of nearly unitary factors and shows a matrix family equal
to the identity with cubically small deviation is continuous at that point, feeding a
structural assembly.
-/

import P.Varieties.S.Sl2WeightsAndHiggsCurvature

noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
namespace TraceMatrix
variable {r : ℕ}

theorem unitary_defect_bound (hFrobenius4 : FrobeniusMatrixProperties) {T U V : Matrix (Fin r) (Fin r) ℂ} {ε : ℝ} (h : IsApproximateDualMatrixPair T U V ε) :
    ‖exists_bounded_bezout_coefficients (Uᴴ * U - 1)‖ ^ 2 ≤ 2 * r * ε * (2 * r * (1 + ε)) ∧ ‖exists_bounded_bezout_coefficients (Vᴴ * V - 1)‖ ^ 2 ≤ 2 * r * ε * (2 * r * (1 + ε)) := by
  have l := (hFrobenius4 r).2
  have one : ∀ j, normSq2 (fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j) = 1 := fun j => by simp [normSq2, one_apply, apply_ite (‖·‖ : ℂ → ℝ)]
  have a : ‖exists_bounded_bezout_coefficients U‖ ^ 2 + ‖exists_bounded_bezout_coefficients V‖ ^ 2 ≤ 2 * r * (1 + ε) := by
    have p := (l U 1).2.2.2.1
    have q := (l V 1).2.2.2.1
    rw [mul_one] at p q
    rw [p, q, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_card_nsmul _ _ (2 * (1 + ε)) fun j _ => ?_).trans_eq (by simp; ring)
    have p := h.2.1 fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j
    have q := h.2.2 fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j
    rw [one] at p q
    linarith
  have b : ‖exists_bounded_bezout_coefficients (V - U)‖ ^ 2 ≤ 2 * r * ε := by
    rw [map_sub, norm_sub_sq (𝕜 := ℂ), (l V U).1, h.1]
    simp only [trace_one, Fintype.card_fin, RCLike.natCast_re]
    linarith
  have c : ∀ X Z : Matrix (Fin r) (Fin r) ℂ, ‖exists_bounded_bezout_coefficients X‖ ≤ ‖exists_bounded_bezout_coefficients (V - U)‖ * ‖exists_bounded_bezout_coefficients Z‖ → ‖exists_bounded_bezout_coefficients Z‖ ^ 2 ≤ 2 * r * (1 + ε) → ‖exists_bounded_bezout_coefficients X‖ ^ 2 ≤ 2 * r * ε * (2 * r * (1 + ε)) := fun X Z p q =>
    (pow_le_pow_left₀ (norm_nonneg _) p 2).trans ((mul_pow _ _ _).trans_le (mul_le_mul b q (sq_nonneg _) ((sq_nonneg _).trans b)))
  refine ⟨c _ U ?_ (by linarith [sq_nonneg ‖exists_bounded_bezout_coefficients V‖]), c _ V ?_ (by linarith [sq_nonneg ‖exists_bounded_bezout_coefficients U‖])⟩
  · rw [← neg_sub, map_neg, norm_neg, ← h.1, ← Matrix.sub_mul, ← conjTranspose_sub, ← (l (V - U) 1).2.2.1]
    exact (l _ _).2.1
  · rw [← h.1, ← Matrix.mul_sub, mul_comm ‖exists_bounded_bezout_coefficients (V - U)‖, ← (l V 1).2.2.1]
    exact (l _ _).2.1

variable {B : Type} [NormedAddCommGroup B]
theorem continuousAt_of_dist_one_bound {G : B → Matrix (Fin r) (Fin r) ℂ} {s : B} {C : ℝ} (e : G s = 1)
    (h : ∀ᶠ t in 𝓝 s, ‖exists_bounded_bezout_coefficients (G t - 1)‖ ^ 2 ≤ 2 * r * (C * ‖t - s‖ ^ 3) * (2 * r * (1 + C * ‖t - s‖ ^ 3))) : ContinuousAt G s := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  show Tendsto (fun t => ‖G t i j - G s i j‖) (𝓝 s) (𝓝 0)
  rw [e]
  have c : Continuous fun t : B => √(2 * r * (C * ‖t - s‖ ^ 3) * (2 * r * (1 + C * ‖t - s‖ ^ 3))) := by fun_prop
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (h.mono fun t p => (PiLp.norm_apply_le (exists_bounded_bezout_coefficients (G t - 1)) (i, j)).trans (Real.le_sqrt_of_sq_le p))
    (c.tendsto' s 0 (by simp))
end TraceMatrix

theorem word_polynomial_bounds : FrobeniusMatrixProperties → GeneratedSheafContinuity := by
  intro hFrobenius4 B _ _ _ n r O θ 𝓗 h
  refine ⟨⟨h.isOpen, h.comm, h.nil, h.hasSl2Weights_sumNumberOp, fun s m => ?_⟩, fun s m => ?_⟩
  all_goals
    obtain ⟨C, A, Y, c0, a1, hYInit, d, f, g⟩ := h.frame s m
    have hAYEventuallyOne : ∀ᶠ t in 𝓝 s, A t * (Y t)ᴴ = 1 := d.mono fun t p => mul_eq_one_comm.1 p.1
  · refine ⟨C, A, Y, c0, a1, hYInit, d, f, fun x p => ?_⟩
    change GeneralPosition2 θ 𝓗 s x at p
    induction p with
    | base Ω p => exact g Ω p
    | field x v _ ih =>
      filter_upwards [ih, eventually_all.2 fun i => eventually_all.2 (f v i), hAYEventuallyOne.eventually_nhds] with t p q e
      refine DifferentiableAt.congr_of_eventuallyEq (f := fun t => ((Y t)ᴴ * θ t v * A t) *ᵥ ((Y t)ᴴ *ᵥ x t))
        (differentiableAt_pi.2 fun i => DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => (q i j).mul (differentiableAt_pi.1 p j)) (e.mono fun u e => ?_)
      simp only [mulVec_mulVec, Matrix.mul_assoc, e, Matrix.mul_one]
    | add x y _ _ p q =>
      filter_upwards [p, q] with t p q
      simpa only [Pi.add_apply, mulVec_add] using p.fun_add q
    | smul x u o _ p =>
      filter_upwards [o, p] with t o p
      simpa only [mulVec_smul] using o.fun_smul p
  · have hAGram := TraceMatrix.continuousAt_of_dist_one_bound (G := fun t => (A t)ᴴ * A t) (by simp [a1]) (d.mono fun t p => (TraceMatrix.unitary_defect_bound hFrobenius4 p).1)
    have hYGram := TraceMatrix.continuousAt_of_dist_one_bound (G := fun t => (Y t)ᴴ * Y t) (by simp [hYInit]) (d.mono fun t p => (TraceMatrix.unitary_defect_bound hFrobenius4 p).2)
    have hConjContinuous : ∀ v, ContinuousAt (fun t => (Y t)ᴴ * θ t v * A t) s := fun v =>
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (f v i j).self_of_nhds.continuousAt
    refine ⟨fun v w => ?_, fun x p y q => ?_⟩
    · refine ((continuous_id (X := Matrix (Fin r) (Fin r) ℂ)).matrix_trace.continuousAt.comp ((((hConjContinuous v).star.mul hAGram).mul (hConjContinuous w)).mul hYGram)).congr (hAYEventuallyOne.mono fun t e => ?_)
      have e' : Y t * (A t)ᴴ = 1 := by simpa using congrArg conjTranspose e
      show trace (((Y t)ᴴ * θ t v * A t)ᴴ * ((A t)ᴴ * A t) * ((Y t)ᴴ * θ t w * A t) * ((Y t)ᴴ * Y t)) = ⟪exists_bounded_bezout_coefficients (θ t v), exists_bounded_bezout_coefficients (θ t w)⟫_ℂ
      rw [((hFrobenius4 r).2 _ _).1, ← Matrix.mul_assoc _ _ (Y t), trace_mul_comm]
      have k : ∀ Z : Matrix (Fin r) (Fin r) ℂ, A t * ((Y t)ᴴ * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
      have k' : ∀ Z : Matrix (Fin r) (Fin r) ℂ, Y t * ((A t)ᴴ * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e', Matrix.one_mul]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, e, Matrix.mul_one, k, k']
    · have c : Continuous fun p : (Fin r → ℂ) × Matrix (Fin r) (Fin r) ℂ × (Fin r → ℂ) => star p.1 ⬝ᵥ p.2.1 *ᵥ p.2.2 :=
        continuous_fst.star.dotProduct (continuous_snd.fst.matrix_mulVec continuous_snd.snd)
      refine (c.continuousAt.comp ((g x p).self_of_nhds.continuousAt.prodMk (hAGram.prodMk (g y q).self_of_nhds.continuousAt))).congr (hAYEventuallyOne.mono fun t e => ?_)
      show star ((Y t)ᴴ *ᵥ x t) ⬝ᵥ ((A t)ᴴ * A t) *ᵥ ((Y t)ᴴ *ᵥ y t) = ⟪ev (x t), ev (y t)⟫_ℂ
      rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, mulVec_mulVec, mulVec_mulVec, e, one_mulVec, one_mulVec, dotProduct_comm]
      exact (EuclideanSpace.inner_toLp_toLp _ _).symm
end ProjectiveVarieties2.OperatorModel
