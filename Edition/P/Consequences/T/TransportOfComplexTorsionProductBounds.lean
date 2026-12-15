/- Reading edition
Extends number field embeddings to the algebraic closure and uses compatibility of
normalized torsion products to transfer the complex lower bound to every embedding.
-/

module

public import P.Consequences.E.EllipticImageReductionStatements

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open WeierstrassCurve

theorem embedded_product_bound_of_complex : EmbeddedProductBoundFromComplex := by
  classical
  intro hPairNondeg C hC F _ _ W p T ρ hΔ hp hp3 hT hρ σ
  let := σ.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hT' : addOrderOf (Affine.Point.map (W' := W) ι T) = p := by
    rw [addOrderOf_injective _ (Affine.Point.map_injective (W' := W) (f := ι)), hT]
  have hDeltaNeZero : (W.baseChange ℂ).Δ ≠ 0 := by
    rw [baseChange, map_Δ]
    exact (map_ne_zero_iff _ σ.injective).2 hΔ
  have hRhoEq : normalizedTorsionProduct (W.baseChange ℂ) p (Affine.Point.map (W' := W) ι T) = σ ρ := by
    rw [hPairNondeg F (AlgebraicClosure F) ℂ W ι p T, ← hρ, ι.commutes]
    rfl
  have hj : (W.baseChange ℂ).c₄ ^ 3 / (W.baseChange ℂ).Δ = σ (jInv2 W) := by
    rw [baseChange, map_c₄, map_Δ, jInv2, map_div₀, map_pow]
    rfl
  have := hC (W.baseChange ℂ) p _ hDeltaNeZero hp hp3 hT'
  rwa [hj, hRhoEq] at this

end ArithmeticResults.EllipticArithmetic
