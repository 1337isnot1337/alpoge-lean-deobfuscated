/- Reading edition
Under compatible torsion bases and a fixed endomorphism multiplier, a field automorphism
scaling every isogeny multiplier by a twelfth root of unity must actually fix every such
multiplier.
-/

module
public import P.Consequences.I.IsogenyMultipliersAndTorsionMatricesPart2
public import P.Consequences.C.CentralizersOfTwoByTwoMatricesPart2
public import P.Consequences.R.RigidityOfLatticeMultipliersPart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem galois_fixes_isogeny_multipliers (hF : WeierstrassPFiberDescription) (hL₁ : IsCompatiblePeriodPair W₁ L₁)
    (hL₂ : IsCompatiblePeriodPair W₂ L₂) (hp : 3 ≤ p) (he₁ : IsFullTorsionBasis W₁ p e₁)
    (he₂ : IsFullTorsionBasis W₂ p e₂) {ω : ℂ} (hRootSpec6 : ω ∈ multiplierSubgroup L₁ L₁)
    {omegaEnd : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (hMultiplierSpec : ∀ z, omegaEnd (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₁ L₁ (ω * z))
    (hV : ∀ β ∈ multiplierSubgroup L₁ L₂, ∀ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      (∀ z, Ψ (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₂ L₂ (β * z)) →
        ∃ a b : ZMod p, torsionHomMatrix e₁ e₂ Ψ = a • 1 + b • torsionHomMatrix e₁ e₁ omegaEnd)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      mapAffinePointTo (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (hFixOmega : τ ω = ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ multiplierSubgroup L₁ L₂) (hBetaZeroNe : β₀ ≠ 0) {u : ℂ} (hu : u ^ 12 = 1)
    (huH : ∀ β ∈ multiplierSubgroup L₁ L₂, τ β = u * β) : ∀ β ∈ multiplierSubgroup L₁ L₂, τ β = β := by
  classical
  set R := torsionHomMatrix e₁ e₁ (mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁)
  set N := torsionHomMatrix e₁ e₁ omegaEnd
  have hRatio : Commute R N := by
    have h := torsion_matrix_conj_commutes hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h ↦ h) hRootSpec6 hMultiplierSpec
      (auxMap := omegaEnd) (by simpa [hFixOmega] using hMultiplierSpec)
    exact h.symm
  have hEachNondegenerate : IsUnit R := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun a b hab ↦ he₁.1 ?_
    apply map_affine_point_to_injective (τ : ℂ →+* ℂ) hτ₁
    rw [← torsion_matrix_apply2 he₁, ← torsion_matrix_apply2 he₁, hab]
  have key : ∀ β ∈ multiplierSubgroup L₁ L₂, (τ β - β) / p ∈ multiplierSubgroup L₁ L₂ := by
    intro β hβ
    have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
    obtain ⟨Ψ, hΨ⟩ := exists_weierstrass_point_hom_of_mul hF hL₁ hL₂ hβ'
    obtain ⟨auxMap, hTransform2⟩ := exists_weierstrass_point_hom_of_mul hF hL₁ hL₂
      (map_lattice_multiplier_of_curves_fixed (τ := τ) hF hτ₁ hτ₂ hL₁ hL₂ hβ')
    have hconj := torsion_matrix_conj_commutes hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ hΨ hTransform2
    obtain ⟨a, b, hab⟩ := hV β hβ Ψ hΨ
    have hcomm : Commute R (torsionHomMatrix e₁ e₂ Ψ) := by
      rw [hab]
      exact ((Commute.one_right R).smul_right a).add_right (hRatio.smul_right b)
    have hM : torsionHomMatrix e₁ e₂ auxMap = torsionHomMatrix e₁ e₂ Ψ :=
      hEachNondegenerate.mul_right_cancel (hconj.trans hcomm.eq)
    have hD : ∀ z, (auxMap - Ψ) (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₂ L₂ ((τ β - β) * z) := by
      intro z
      rw [AddMonoidHom.sub_apply, hΨ, hTransform2, sub_mul]
      exact (map_sub (weierstrassUniformizationHom hF hL₂) _ _).symm
    refine (kernel_contains_torsion_iff_div_mem_multipliers hF hL₁ hL₂ he₁ hD).1 fun a ↦ ?_
    rw [AddMonoidHom.sub_apply, ← torsion_matrix_apply2 he₂, ← torsion_matrix_apply2 he₂, hM,
      sub_self]
  have hu1 : u = 1 := root_eq_one_of_multiplier_divisibility hp hu
    (fun β hβ ↦ by simpa [huH β hβ] using key β hβ) hβ₀ hBetaZeroNe
  intro β hβ
  rw [huH β hβ, hu1, one_mul]

end ArithmeticResults
