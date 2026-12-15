/- Reading edition
Excludes affine compatibility between period ratios when all lattice multipliers vanish
and deduces nonvanishing of good approximations at pairs admitting no compatible integer
matrix.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma period_omega_two_ne_zero (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma affine_compatible_denom_ne_zero {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}
    (hX : IsMobiusTransform X τ₁ τ₂) : (X 0 0 : ℂ) - X 1 0 * τ₂ ≠ 0 := by
  intro h0
  have hMapAux4 := congrArg Complex.im h0
  have hTailBound := congrArg Complex.re h0
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.zero_im, Complex.zero_re, UpperHalfPlane.coe_im,
    UpperHalfPlane.coe_re] at hMapAux4 hTailBound
  have hc : (X 1 0 : ℝ) = 0 := by
    have : (X 1 0 : ℝ) * τ₂.im = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right τ₂.im_pos.ne'
  have ha : (X 0 0 : ℝ) = 0 := by rw [hc] at hTailBound; linarith
  have hc' : X 1 0 = 0 := by exact_mod_cast hc
  have ha' : X 0 0 = 0 := by exact_mod_cast ha
  have hDetAux4 := hX.1
  rw [Matrix.det_fin_two, hc', ha'] at hDetAux4
  simp at hDetAux4
theorem not_affine_compatible_of_zero_mult {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (σ₀ : F →+* ℂ)
    (h : HasNoNonzeroLatticeMap W₁ W₂) (Λ₁ Λ₂ : PeriodPair) (h₁ : IsCompatiblePeriodPair (W₁.map σ₀) Λ₁)
    (h₂ : IsCompatiblePeriodPair (W₂.map σ₀) Λ₂) (τ₁ τ₂ : ℍ) (hτ₁ : (τ₁ : ℂ) = Λ₁.ω₁ / Λ₁.ω₂)
    (hτ₂ : (τ₂ : ℂ) = Λ₂.ω₁ / Λ₂.ω₂) (X : Matrix (Fin 2) (Fin 2) ℤ) : ¬ IsMobiusTransform X τ₁ τ₂ := by
  intro hX
  have hω₁ : Λ₁.ω₂ ≠ 0 := period_omega_two_ne_zero Λ₁
  have hω₂ : Λ₂.ω₂ ≠ 0 := period_omega_two_ne_zero Λ₂
  have hμ := affine_compatible_denom_ne_zero hX
  obtain ⟨-, hc⟩ := hX
  have e₁ : Λ₁.ω₁ = τ₁ * Λ₁.ω₂ := by rw [hτ₁, div_mul_cancel₀ _ hω₁]
  have e₂ : Λ₂.ω₁ = τ₂ * Λ₂.ω₂ := by rw [hτ₂, div_mul_cancel₀ _ hω₂]
  refine div_ne_zero (mul_ne_zero hμ hω₂) hω₁ (h σ₀ Λ₁ Λ₂ h₁ h₂ _ fun ω hω => ?_)
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  refine PeriodPair.mem_lattice.mpr ⟨m * X 1 1 - n * X 1 0, n * X 0 0 - m * X 0 1, ?_⟩
  have key : ((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ / Λ₁.ω₂ * (m * Λ₁.ω₁ + n * Λ₁.ω₂) =
      ((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ * (m * τ₁ + n) := by
    rw [e₁]
    field_simp
  rw [key, e₂]
  push_cast
  linear_combination (-(Λ₂.ω₂ * m)) * hc

theorem good_approx_ne_zero_of_no_compat {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₁ τ₂ : ℍ)
    (h : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsMobiusTransform X τ₁ τ₂) : R ψ τ₁ τ₂ ≠ 0 := by
  exact hR.ne_zero ψ τ₁ τ₂ hψ fun X hX _ => absurd hX (h X)

end ArithmeticResults
