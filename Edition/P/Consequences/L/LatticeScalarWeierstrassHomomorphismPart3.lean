/- Reading edition
Uses the Weierstrass ℘ fiber description to induce a homomorphism of complex curve point
groups from multiplication carrying one period lattice into another.
-/

module
public import P.Consequences.W.WeierstrassUniformizationHomPart3

@[expose] public section

namespace ArithmeticResults

theorem exists_weierstrass_point_hom_of_mul (hF : WeierstrassPFiberDescription) {W₁ W₂ : WeierstrassCurve ℂ}
    {L₁ L₂ : PeriodPair} (hL₁ : IsCompatiblePeriodPair W₁ L₁) (hL₂ : IsCompatiblePeriodPair W₂ L₂) {a : ℂ}
    (ha : ∀ ω ∈ L₁.lattice, a * ω ∈ L₂.lattice) :
    ∃ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      ∀ z, Ψ (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₂ L₂ (a * z) := by
  classical
  have hs := weierstrassPoint_surjective hF hL₁
  have key : ∀ z w, weierstrassPoint W₁ L₁ z = weierstrassPoint W₁ L₁ w →
      weierstrassPoint W₂ L₂ (a * z) = weierstrassPoint W₂ L₂ (a * w) := by
    intro z w h
    have hzw : z - w ∈ L₁.lattice := by
      rw [← weierstrassPoint_eq_zero_iff hF hL₁]
      have e := weierstrass_point_add hF hL₁ (z - w) w
      rw [sub_add_cancel, h] at e
      exact add_right_cancel (e.symm.trans (zero_add _).symm)
    have h0 := (weierstrassPoint_eq_zero_iff hF hL₂ (a * (z - w))).2 (ha _ hzw)
    have e := weierstrass_point_add hF hL₂ (a * (z - w)) (a * w)
    rwa [← mul_add, sub_add_cancel, h0, zero_add] at e
  have hΨ : ∀ z, weierstrassPoint W₂ L₂ (a * Function.surjInv hs (weierstrassPoint W₁ L₁ z)) =
      weierstrassPoint W₂ L₂ (a * z) := fun z ↦ key _ _ (Function.surjInv_eq hs _)
  refine ⟨{ toFun := fun P ↦ weierstrassPoint W₂ L₂ (a * Function.surjInv hs P),
            map_zero' := ?_, map_add' := ?_ }, hΨ⟩
  · have e := hΨ 0
    rwa [(weierstrassPoint_eq_zero_iff hF hL₁ 0).2 (zero_mem _), mul_zero,
      (weierstrassPoint_eq_zero_iff hF hL₂ 0).2 (zero_mem _)] at e
  · intro P Q
    obtain ⟨z, rfl⟩ := hs P
    obtain ⟨w, rfl⟩ := hs Q
    rw [← weierstrass_point_add hF hL₁, hΨ, hΨ, hΨ, mul_add, weierstrass_point_add hF hL₂]

end ArithmeticResults
