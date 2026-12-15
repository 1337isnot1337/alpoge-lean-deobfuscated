/- Reading edition
Shows that the zeroth coefficient of a Witt-vector polynomial evaluation equals the
reduced evaluation, and uses this to obtain a Witt lift whenever second Witt coefficients
give p-derivations.
-/

module
public import P.AbelianHeights.C.ConeWittPresentationReductions

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {σ A : Type} [CommRing A] [Algebra k A]

private theorem constant_coeff_aeval_witt (y : σ → WittVector p A) (G : MvPolynomial σ ℤ) :
    aeval (fun l => (y l).coeff 0) (map (Int.castRingHom k) G) =
      WittVector.constantCoeff (aeval y G) := by
  have : ((aeval fun l => (y l).coeff 0 : MvPolynomial σ k →ₐ[k] A) : _ →+* A).comp
      (map (Int.castRingHom k)) = WittVector.constantCoeff.comp (aeval y).toRingHom :=
    ringHom_ext (fun r => by simp) fun i => by simp [WittVector.constantCoeff_apply]
  exact RingHom.congr_fun this G

theorem witt_lift_of_second_coeff_derivation : derivationImpliesWittLift := by
  intro hW p _ k _ _ 𝒞 J 𝒮 𝒜 ρ A _ _ y hy hyProp
  let ξ : 𝒮.Base →+* WittVector p A := ρ.toBase.liftOfSurjective ρ.quotientSurjective
    ⟨(aeval y).toRingHom, fun G hG => by
      rw [ρ.kerProjection] at hG
      exact hy G hG⟩
  have hξ (G) : ξ (ρ.toBase G) = aeval y G := RingHom.liftOfSurjective_comp_apply _ _ _ G
  have hKerLe : RingHom.ker ρ.projection2 ≤
      RingHom.ker (aeval fun l => (y l).coeff 0 : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] A) := by
    rw [ρ.mapBot2]
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) fun G hG => hyProp G hG
    simp [RingHom.mem_ker, constant_coeff_aeval_witt, hy F hF]
  let x : 𝒮.Red →ₐ[k] A := ρ.projection2.liftOfSurjective ρ.projectionSurjective
    (aeval fun l => (y l).coeff 0) fun G hG => hKerLe hG
  have hx (G) : x (ρ.projection2 G) = aeval (fun l => (y l).coeff 0) G :=
    AlgHom.liftOfSurjective_apply _ _ _ _ G
  have hRedEq (G) : x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0 := by
    rw [ρ.redToBase, hx, constant_coeff_aeval_witt, WittVector.constantCoeff_apply]
  have hcomp : WittVector.constantCoeff.comp ξ = (x : 𝒮.Red →+* A).comp 𝒮.red := by
    ext a
    obtain ⟨G, rfl⟩ := ρ.quotientSurjective a
    rw [RingHom.comp_apply, RingHom.comp_apply, hξ, WittVector.constantCoeff_apply]
    exact (hRedEq G).symm
  refine ⟨x, fun a => (ξ a).coeff 1, ?_, fun l => by simp [hx], hRedEq, fun G => by simp only [hξ]⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have : CharP A p := charP_of_injective_algebraMap' k p
  rw [← hcomp]
  exact (hW p A).comp ξ

end ArithmeticCore.AbelianHeights2.SlotRelation
