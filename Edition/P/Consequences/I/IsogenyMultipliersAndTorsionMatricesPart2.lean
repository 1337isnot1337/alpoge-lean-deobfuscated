/- Reading edition
For complex curves uniformised by period lattices, an isogeny given by multiplication by β
kills the p-torsion basis exactly when β/p is a lattice multiplier, and its torsion matrix
intertwines Galois conjugation.
-/

module
public import P.Consequences.T.TorsionHomomorphismMatricesPart2
public import P.Consequences.G.GaloisConjugateIsogenyUniformizationPart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem kernel_contains_torsion_iff_div_mem_multipliers (hF : WeierstrassPFiberDescription) (hL₁ : IsCompatiblePeriodPair W₁ L₁)
    (hL₂ : IsCompatiblePeriodPair W₂ L₂) (he₁ : IsFullTorsionBasis W₁ p e₁) {β : ℂ}
    {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₂ L₂ (β * z)) :
    (∀ a, Ψ (e₁ a) = 0) ↔ β / p ∈ multiplierSubgroup L₁ L₂ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hSmulCompat : ∀ z, p • weierstrassPoint W₁ L₁ z = weierstrassPoint W₁ L₁ (p * z) := fun z ↦ by
    rw [← nsmul_eq_mul]
    exact (map_nsmul (weierstrassUniformizationHom hF hL₁) p z).symm
  constructor
  · intro h
    change ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice
    intro ω hω
    have hT : p • weierstrassPoint W₁ L₁ (ω / p) = 0 := by
      rw [hSmulCompat, mul_div_cancel₀ _ hp0]
      exact (weierstrassPoint_eq_zero_iff hF hL₁ _).2 hω
    obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.1 (he₁.2 _ hT)
    have h0 := h a
    rw [ha, hΨ, weierstrassPoint_eq_zero_iff hF hL₂] at h0
    rwa [div_mul_eq_mul_div, mul_div_assoc]
  · intro hm a
    have hm' : ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice := hm
    have hT : p • e₁ a = 0 := by
      rw [← map_nsmul]
      convert map_zero e₁
      funext i
      simp [nsmul_eq_mul]
    obtain ⟨z, hz⟩ := weierstrassPoint_surjective hF hL₁ (e₁ a)
    rw [← hz, hSmulCompat, weierstrassPoint_eq_zero_iff hF hL₁] at hT
    rw [← hz, hΨ, weierstrassPoint_eq_zero_iff hF hL₂]
    have h1 := hm' _ hT
    rwa [← mul_assoc, div_mul_cancel₀ β hp0] at h1

theorem torsion_matrix_conj_commutes (hF : WeierstrassPFiberDescription) (τ : ℂ ≃+* ℂ)
    (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hL₁ : IsCompatiblePeriodPair W₁ L₁) (hL₂ : IsCompatiblePeriodPair W₂ L₂)
    (he₁ : IsFullTorsionBasis W₁ p e₁) (he₂ : IsFullTorsionBasis W₂ p e₂)
    (hcong : ∀ a b, mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      mapAffinePointTo (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) {β : ℂ} (hβ : β ∈ multiplierSubgroup L₁ L₂)
    {Ψ auxMap : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₂ L₂ (β * z))
    (hTransform2 : ∀ z, auxMap (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₂ L₂ (τ β * z)) :
    torsionHomMatrix e₁ e₂ auxMap * torsionHomMatrix e₁ e₁ (mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁) =
      torsionHomMatrix e₁ e₁ (mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁) * torsionHomMatrix e₁ e₂ Ψ := by
  have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
  have hR : torsionHomMatrix e₂ e₂ (mapAffinePointTo (τ : ℂ →+* ℂ) hτ₂) =
      torsionHomMatrix e₁ e₁ (mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁) := by
    ext i j
    have h₁ := (torsion_matrix_apply2 (e₁ := e₁) he₁
      (mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁) (Pi.single j 1)).symm
    have h₂ := torsion_matrix_apply2 (e₁ := e₂) he₂ (mapAffinePointTo (τ : ℂ →+* ℂ) hτ₂) (Pi.single j 1)
    rw [hcong _ _ h₁] at h₂
    simpa [Matrix.mulVec_single] using congrFun (he₂.1 h₂) i
  have hcomp : (mapAffinePointTo (τ : ℂ →+* ℂ) hτ₂).comp Ψ = auxMap.comp (mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁) :=
    AddMonoidHom.ext (isogeny_commutes_with_conj hF τ hτ₁ hτ₂ hL₁ hL₂ hβ' hΨ hTransform2)
  rw [← torsion_matrix_comp he₁ he₂, ← hcomp, torsion_matrix_comp he₂ he₂, hR]

end ArithmeticResults
