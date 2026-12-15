/- Reading edition
An endomorphism given by multiplication by an imaginary quadratic ω generating the
multiplier ring acts on p-torsion through a matrix that is never a scalar multiple of the
identity.
-/

module
public import P.Consequences.I.IsogenyMultipliersAndTorsionMatricesPart3
public import P.Consequences.T.TorsionHomomorphismMatricesPart3

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

theorem cm_endomorphism_matrix_not_scalar (hF : WeierstrassPFiberDescription) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : IsCompatiblePeriodPair W L) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} (he : IsFullTorsionBasis W p e) {ω : ℂ}
    {t n : ℤ} (hOmega8 : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (hOmegaMem9 : ∀ γ ∈ multiplierSubgroup L L, ∃ a b : ℤ, γ = a + b * ω)
    {Ψ : W.toAffine.Point →+ W.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrassPoint W L z) = weierstrassPoint W L (ω * z)) (c : ZMod p) :
    torsionHomMatrix e e Ψ ≠ c • 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ZMod p) = c := ⟨(c.val : ℤ), by simp⟩
  intro h
  set auxMap : W.toAffine.Point →+ W.toAffine.Point := Ψ - m • AddMonoidHom.id _ with endomorphism_apply
  have hTransform2 : ∀ z, auxMap (weierstrassPoint W L z) = weierstrassPoint W L ((ω - m) * z) := by
    intro z
    have hmul : m • weierstrassPoint W L z = weierstrassPoint W L (m * z) := by
      rw [← zsmul_eq_mul]
      exact (map_zsmul (weierstrassUniformizationHom hF hL) m z).symm
    have hsub : weierstrassPoint W L (ω * z - m * z) =
        weierstrassPoint W L (ω * z) - weierstrassPoint W L (m * z) :=
      map_sub (weierstrassUniformizationHom hF hL) _ _
    rw [sub_mul, hsub, ← hmul, ← hΨ]
    rfl
  have hVanish2 : ∀ a, auxMap (e a) = 0 := by
    intro a
    have h1 := torsion_matrix_apply2 (e₁ := e) he Ψ a
    rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, ← hm, Int.cast_smul_eq_zsmul] at h1
    rw [endomorphism_apply, AddMonoidHom.sub_apply, ← h1, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      map_zsmul, sub_self]
  obtain ⟨a, b, hab⟩ := hOmegaMem9 _ ((kernel_contains_torsion_iff_div_mem_multipliers hF hL hL he hTransform2).1 hVanish2)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hExpandEq : ω - m = p * (a + b * ω) := by
    rw [← hab, mul_div_cancel₀ _ hp0]
  have hMapAux4 : ω.im * (1 - p * b) = 0 := by
    have := congrArg Complex.im hExpandEq
    simp only [Complex.sub_im, Complex.intCast_im, sub_zero, Complex.mul_im, Complex.natCast_re,
      Complex.add_im, Complex.intCast_re, zero_mul, add_zero, zero_add, Complex.natCast_im,
      Complex.add_re, Complex.mul_re] at this
    linear_combination this
  rcases mul_eq_zero.1 hMapAux4 with h0 | h0
  ·
    have hTailBound := congrArg Complex.re hOmega8
    simp only [pow_two, Complex.mul_re, h0, mul_zero, sub_zero, Complex.sub_re,
      Complex.intCast_re, Complex.intCast_im] at hTailBound
    have ht' : (t : ℝ) ^ 2 < 4 * n := by exact_mod_cast ht
    nlinarith [sq_nonneg (2 * ω.re - t)]
  ·
    have h1 : (p : ℤ) * b = 1 := by
      have : (p : ℝ) * b = 1 := by linarith
      exact_mod_cast this
    have := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) h1
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast this)

end ArithmeticResults
