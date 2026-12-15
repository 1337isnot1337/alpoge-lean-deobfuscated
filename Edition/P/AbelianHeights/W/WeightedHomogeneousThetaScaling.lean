/- Reading edition
Uses the scaling rule for weighted homogeneous polynomials to derive a theta polynomial
transformation statement from a symplectic bound with permutation and root of unity
factors.
-/

module

public import P.AbelianHeights.T.ThetaModularFormVanishingRoadmap

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private theorem aeval_scale_of_is_weighted_homogeneous2 {ι : Type*} (w : ι → ℕ) {G : MvPolynomial ι ℂ} {k : ℕ}
    (hG : G.IsWeightedHomogeneous w k) (h : ℂ) (x : ι → ℂ) :
    aeval (fun i => h ^ w i * x i) G = h ^ k * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = k := hG (mem_support_iff.mp hd)
  rw [← hw, Finsupp.weight_apply]
  unfold Finsupp.prod Finsupp.sum
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    smul_eq_mul]
  simp only [mul_comm (w _)]
  ring

theorem theta_polynomial_transformation : polynomialTransformationReduction := by
  intro hTauExists g M hM hMProp γ hγ σ ζ hζ
  obtain ⟨sigmaPerm, zetaFactor, hTauSpec7, -, hτ⟩ := hTauExists g M hM hMProp γ hγ
  refine ⟨σ.trans sigmaPerm, fun c => ζ c * zetaFactor (σ c),
    fun c => by rw [mul_pow, hζ, hTauSpec7, one_mul], fun τ hTau => ?_⟩
  obtain ⟨h, hh, hθ, hW⟩ := hτ τ hTau
  refine ⟨h, hh, fun k G hG => ?_⟩
  have hEvalEq : twistedFrameCoordinates σ ζ (symplecticAction2 γ τ) = fun i => h ^ thetaFrameWeight g M i *
      twistedFrameCoordinates (σ.trans sigmaPerm) (fun c => ζ c * zetaFactor (σ c)) τ i := by
    funext i
    rcases i with c | f
    · simp only [twistedFrameCoordinates, thetaFrameWeight, Sum.elim_inl, hθ, Equiv.trans_apply, pow_one]
      ring
    · simp only [twistedFrameCoordinates, thetaFrameWeight, Sum.elim_inr, hW, Equiv.trans_apply,
        Finset.prod_mul_distrib]
      ring
  rw [hEvalEq, aeval_scale_of_is_weighted_homogeneous2 _ hG]

end ArithmeticCore.AbelianHeights2
