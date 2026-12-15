/- Reading edition
Takes logarithms of the product of absolute values over all complex embeddings to express
their sum of logarithms as the logarithm of the absolute field norm.
-/

module
public import P.AbelianHeights.H.HeightAndThetaIdealStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField

private theorem prod_embedding_norm_eq_abs_norm3 (L : Type) [Field L] [NumberField L] (c : L) :
    ∏ s : L →+* ℂ, ‖s c‖ = |(Algebra.norm ℚ c : ℝ)| := by
  classical
  have h : ‖algebraMap ℚ ℂ (Algebra.norm ℚ c)‖ = ∏ σ : L →ₐ[ℚ] ℂ, ‖σ c‖ := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ c, norm_prod]
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom L ℂ) (fun s => ‖s c‖)
      (fun σ => ‖σ c‖) fun _ => by simp [RingHom.equivRatAlgHom_apply], ← h,
    eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem arch_product_formula : archProductFormula := by
  intro L _ _ c hc
  rw [← prod_embedding_norm_eq_abs_norm3, Real.log_prod]
  intro s _
  rw [norm_ne_zero_iff]
  exact (map_ne_zero s).mpr hc

end ArithmeticCore.AbelianHeights2
