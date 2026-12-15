/- Reading edition
Shows Galois automorphisms act on geometric points as a monoid action preserving a
p-torsion basis image, yielding a homomorphism into GL2(𝔽ₚ) describing the action on that
basis.
-/

module

public import P.Consequences.T.TorsionDescentAndDenominatorInputs

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

variable {F : Type} [Field F] {W : WeierstrassCurve F}

open Classical in
private theorem galois_action_one (T : GeometricPoints W) : galoisAction W 1 T = T := by
  cases T <;> rfl

open Classical in
private theorem galois_action_mul (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : GeometricPoints W) : galoisAction W (σ * τ) T = galoisAction W σ (galoisAction W τ T) := by
  cases T <;> rfl

open Classical in
private theorem galois_action_mem_range {p : ℕ} {e : (Fin 2 → ZMod p) →+ GeometricPoints W}
    (he : IsTorsionBasis W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : galoisAction W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have hWitness : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, hWitness, map_zero, map_zero]

theorem exists_galois_representation : TorsionBasisGaloisRepresentation := by
  classical
  intro F _ _ W p _ e he
  choose a ha using galois_action_mem_range he
  have hmul (σ τ) (v) : a (σ * τ) v = a σ (a τ v) :=
    he.1 (by rw [ha, galois_action_mul, ← ha τ, ← ha σ])
  have hBase4 (v) : a 1 v = v := he.1 (by rw [ha, galois_action_one])
  have hAdd2 (σ) (v w) : a σ (v + w) = a σ v + a σ w :=
    he.1 (by rw [map_add, ha, ha, ha, map_add, map_add])
  let l σ : (Fin 2 → ZMod p) →ₗ[ZMod p] Fin 2 → ZMod p :=
    (AddMonoidHom.mk' (a σ) (hAdd2 σ)).toZModLinearMap p
  let m : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    { toFun σ := LinearMap.toMatrix' (l σ)
      map_one' := by
        rw [← LinearMap.toMatrix'_id]
        exact congrArg _ (LinearMap.ext hBase4)
      map_mul' σ τ := by
        rw [← LinearMap.toMatrix'_comp]
        exact congrArg _ (LinearMap.ext (hmul σ τ)) }
  refine ⟨m.toHomUnits, fun σ v => ?_⟩
  change _ = e ((LinearMap.toMatrix' (l σ)).mulVec v)
  rw [LinearMap.toMatrix'_mulVec]
  exact (ha σ v).symm

end ArithmeticResults
