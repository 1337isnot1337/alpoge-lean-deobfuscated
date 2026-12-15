/- Reading edition
Transfers a complex torsion product lower bound to number field embeddings using the
algebra structure induced by each embedding and the assumed evaluation compatibility.
-/

module

public import P.Consequences.T.TorsionDescentAndDenominatorInputs

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

theorem embedded_torsion_bound_of_complex : ComplexBoundImpliesEmbeddedBound := by
  classical
  rintro hMapEq12 ⟨C, hC⟩
  refine ⟨C, fun F _ _ W p T ρ hΔ hp hp3 hT hρ σ => ?_⟩
  let := σ.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hT' : addOrderOf (Affine.Point.map (W' := W) ι T) = p := by
    rw [addOrderOf_injective _ (Affine.Point.map_injective (W' := W) (f := ι)), hT]
  have hDeltaAux : (W.baseChange ℂ).Δ ≠ 0 := by
    rw [baseChange, map_Δ]
    exact (map_ne_zero_iff _ σ.injective).2 hΔ
  have hDivBound : normalizedTorsionProduct (W.baseChange ℂ) p (Affine.Point.map (W' := W) ι T) = σ ρ := by
    rw [hMapEq12 F (AlgebraicClosure F) ℂ W ι p T, ← hρ, ι.commutes]
    rfl
  have hj : (W.baseChange ℂ).c₄ ^ 3 / (W.baseChange ℂ).Δ = σ (jInv2 W) := by
    rw [baseChange, map_c₄, map_Δ, jInv2, map_div₀, map_pow]
    rfl
  have := hC (W.baseChange ℂ) p _ hDeltaAux hp hp3 hT'
  rwa [hj, hDivBound] at this

end ArithmeticResults
