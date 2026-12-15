import Statements.SerreUniformityQuestion

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TorsionOrbit

open scoped Classical

open NumberField Module WeierstrassCurve SerreUniformityQuestion

/-! ## Scalar matrices in `GL₂(𝔽_p)`

A nonzero `a : ZMod p` gives the scalar matrix `diag(a, a)`. In any basis of `E[p]`
it acts as multiplication by `a`. -/

/-- The scalar matrix `diag(a, a)` as an element of `GL₂(𝔽_p)`, for `a ≠ 0`. -/
def scalarGL {p : ℕ} [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : GL (Fin 2) (ZMod p) :=
  Units.map (Matrix.scalar (Fin 2) : ZMod p →+* Matrix (Fin 2) (Fin 2) (ZMod p)).toMonoidHom
    (Units.mk0 a ha)

/-- A scalar matrix acts on coordinate vectors by scalar multiplication. -/
theorem scalarGL_mulVec {p : ℕ} [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0)
    (v : Fin 2 → ZMod p) :
    (scalarGL a ha : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = a • v := by
  -- The underlying matrix of `scalarGL a ha` is definitionally `Matrix.scalar (Fin 2) a`.
  show (Matrix.scalar (Fin 2) a).mulVec v = a • v
  funext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

/-! ## The Galois orbit contains every nonzero scalar multiple

Use `hmain` to get a basis `e : 𝔽_p² → E[p]` with full `GL₂` image. Write `T = e v`. Pick
`σ` realising the scalar matrix `diag(a, a)`. Then
`σ T = e (a • v) = e (a.val • v) = a.val • T`.
The calculation works even when `T = 0`. -/

theorem exists_galois_smul (hmain : SerreUniformity)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) {p : ℕ}
    (hΔ : W.Δ ≠ 0) (hCM : GaloisImages.WithoutComplexMultiplication W) (hp : p.Prime)
    (hbound : 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) *
      (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p)
    (hdisc : ¬ (p : ℤ) ∣ discr F)
    (T : (W.baseChange (AlgebraicClosure F)).toAffine.Point) (hT : p • T = 0)
    (a : ZMod p) (ha : a ≠ 0) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) T =
        a.val • T := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  -- A coordinate system on `E[p]` in which Galois realises all of `GL₂(𝔽_p)`.
  obtain ⟨e, ⟨-, hsurj⟩, hgal⟩ := hmain F W p hΔ hCM hp hbound hdisc
  -- Write `T` in coordinates.
  obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp (hsurj T hT)
  -- A Galois element acting as the scalar matrix `diag(a, a)`.
  obtain ⟨σ, hσ⟩ := hgal (scalarGL a ha)
  -- In `𝔽_p`-coordinates, `a` acts as its natural representative `a.val`.
  have hcast : a • v = a.val • v := by
    calc a • v = ((a.val : ℕ) : ZMod p) • v := by rw [ZMod.natCast_zmod_val]
      _ = a.val • v := Nat.cast_smul_eq_nsmul (ZMod p) a.val v
  refine ⟨σ, ?_⟩
  calc Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v)
      = e ((scalarGL a ha : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := hσ v
    _ = e (a • v) := congrArg e (scalarGL_mulVec a ha v)
    _ = e (a.val • v) := congrArg e hcast
    _ = a.val • e v := map_nsmul e a.val v

/-! ## The only fixed point is zero for `p > 2`

Take `a = 2`, which is nonzero mod `p` because `p > 2`. If every `σ` fixed `T`, then
`T = 2 • T = T + T`, so `T = 0`. -/

theorem eq_zero_of_galois_fixed (hmain : SerreUniformity)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) {p : ℕ}
    (hΔ : W.Δ ≠ 0) (hCM : GaloisImages.WithoutComplexMultiplication W) (hp : p.Prime)
    (hp2 : 2 < p)
    (hbound : 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) *
      (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p)
    (hdisc : ¬ (p : ℤ) ∣ discr F)
    (T : (W.baseChange (AlgebraicClosure F)).toAffine.Point) (hT : p • T = 0)
    (hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) T = T) :
    T = 0 := by
  -- The natural representative of `2 mod p` is `2` itself.
  have hval : ((2 : ℕ) : ZMod p).val = 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp2]
  have hne : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hval
    simp at hval
  obtain ⟨σ, hσ⟩ :=
    exists_galois_smul hmain W hΔ hCM hp hbound hdisc T hT _ hne
  -- `hσ : T = T + T` once `σ` is known to fix `T`.
  rw [hfix σ, hval, two_nsmul] at hσ
  have hcancel : T + 0 = T + T := by
    rw [add_zero]
    exact hσ
  exact (add_left_cancel hcancel).symm

end TorsionOrbit

end
