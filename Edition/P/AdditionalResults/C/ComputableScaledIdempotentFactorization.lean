/- Reading edition
Defines a computable bound and factors a factorial multiple of e satisfying e² = ce
through adjoint products of elements satisfying xe = cx.
-/

import P.AdditionalResults.B.BoundedIdempotentAdjointSums
import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace ExplicitArithmeticBounds

open RealInnerProductSpace Module Matrix

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : weightedRootTraceStatement R V} {t c : ℕ}

def combinedBoundWithExtraFactor (t : ℕ) : ℕ := t.factorial *
  (primitiveRepBound t * (t * (factorialPowerFactorial t * t * (primitiveRepBound t * (t + 2) ^ t) * (t + 2) ^ t)) + 1) ^ t

private theorem le_of_sq_le_mul {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  by_contra! c
  nlinarith

theorem computable_coordinate_bound : Computable primitiveRepBound := by
  unfold primitiveRepBound towerBound5
  fun_prop

theorem computable_scaled_idempotent_bound : Computable combinedBoundWithExtraFactor := by
  have h := computable_coordinate_bound
  unfold combinedBoundWithExtraFactor factorialPowerFactorial
  fun_prop

theorem weightedRootTraceStatement.IsPolarizedBound.exists_adjoint_sum_of_scaled_idem (h : F.IsPolarizedBound t) (ht : finrank ℝ V ≤ t) (c₀ : c ≠ 0) (hc : c ≤ t)
    {e : R} (he : e * e = c • e) : ∃ (r : ℕ) (x : Fin r → R) (w : R), (∀ k, x k * e = c • x k) ∧
      w * ∑ k, F.adjoint (x k) * x k = (combinedBoundWithExtraFactor t).factorial • e := by
  let M : Submodule R R := LinearMap.eqLocus (LinearMap.toSpanSingleton R R e) (c • LinearMap.id)
  let u : M := ⟨e, he⟩
  have hu : ∀ m : M, (m : R) • u = c • m := fun m => Subtype.ext m.2
  obtain ⟨r, n, x, y, hr, n₀, hy, one_le_y, y2⟩ := h.exists_pair_det_eq_vanishingProduct ht M
  choose χ hχ using fun l => h.exists_dual_derivations ht
    (((Pi.evalAddMonoidHom _ l).comp y).comp (LinearMap.toSpanSingleton R M u).toAddMonoidHom)
  replace hχ : ∀ l (m : M), ⟪F.embed m, F.embed (χ l)⟫ = factorialPowerFactorial t * c * y m l := fun l m =>
    (hχ l m).trans ((congrArg (fun z => (factorialPowerFactorial t : ℝ) * y z l) (hu m)).trans (by simp [mul_assoc]))
  set s : M := ∑ k, F.adjoint (x k) • x k with hs
  have expand : ∀ a : R, a • s = ∑ k, (a * F.adjoint (x k)) • x k := fun a => by
    simp only [hs, Finset.smul_sum, mul_smul]
  have linear : ∀ z : Fin r → ℤ, y ((∑ l, z l • χ l) • s) = z ᵥ* of fun l => y (χ l • s) := fun z => by
    simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have short : ∀ l k, ‖F.embed (χ l * F.adjoint (x k))‖ ≤ factorialPowerFactorial t * t * (primitiveRepBound t * (t + 2) ^ t) :=
    fun l k => by
      refine le_of_sq_le_mul (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, ← F.innerEmbedMul, mul_assoc (factorialPowerFactorial t * t : ℝ)]
      exact (hχ l (_ • x k)).trans_le ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (y2 _ k l))
        (by positivity)).trans (by gcongr))
  obtain ⟨G, hG⟩ := exists_left_inverse_mul_scalar (G := of fun l => y (χ l • s))
    (X := primitiveRepBound t * (t * (factorialPowerFactorial t * t * (primitiveRepBound t * (t + 2) ^ t) * (t + 2) ^ t))) (t := t)
    (fun e => by
      obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
      have pair : ∀ m : M, ⟪F.embed m, F.embed (∑ l, z l • χ l)⟫ = factorialPowerFactorial t * c * (z ⬝ᵥ y m : ℤ) := fun m => by
        rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul, mul_left_comm]
      have p := pair ((∑ l, z l • χ l) • s)
      rw [linear, hz, dotProduct_zero, Int.cast_zero, mul_zero, expand, Submodule.coe_sum, map_sum, sum_inner] at p
      simp only [Submodule.coe_smul, smul_eq_mul, F.innerEmbedMul (_ * _)] at p
      refine z₀ (funext fun k => ?_)
      have q := pair (x k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at p
      rw [← one_mul (x k : R), F.innerEmbedMul, inner_self_eq_zero.1 (p k (Finset.mem_univ k)), inner_zero_right, one_le_y,
        dotProduct_single] at q
      simpa [factorialPowerFactorial, Nat.factorial_ne_zero, n₀, c₀] using q)
    (fun l k => by
      rw [← Int.cast_le (R := ℝ), of_apply, expand, map_sum, Finset.sum_apply]
      push_cast
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (y2 _ i k).trans (mul_le_mul_of_nonneg_left (short l i) (by positivity)))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)).trans_eq ?_
      ring)
    ((Fintype.card_fin r).trans_le hr)
  refine ⟨r, fun k => x k, ∑ l, (y u ᵥ* G) l • χ l, fun k => (x k).2, ?_⟩
  have key : (∑ l, (y u ᵥ* G) l • χ l) • s = (combinedBoundWithExtraFactor t).factorial • u := hy <| by
    rw [linear, vecMul_vecMul, hG, vecMul_smul, vecMul_one, map_nsmul, combinedBoundWithExtraFactor]
  simpa only [hs, Submodule.coe_smul, Submodule.coe_sum, smul_eq_mul, AddSubmonoidClass.coe_nsmul]
    using congrArg Subtype.val key

end ExplicitArithmeticBounds
