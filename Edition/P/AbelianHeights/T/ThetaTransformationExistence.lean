/- Reading edition
Proves that for level M divisible by four every symplectic-type transformation admits a
characteristic map, a permutation of even characteristics and a matrix realizing the theta
transformation data.
-/

import P.AbelianHeights.T.ThetaCharacteristicTransformation

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open Transcendence.K PeriodLatticeRealization Matrix Complex MvPolynomial ArithmeticCore.AbelianHeights2 ThetaTransformationExists

theorem thetaTransformationExists_holds : ThetaTransformationExists := by
  intro g M hM h₄ T
  obtain ⟨s, l, hs, heven⟩ := exists_char_permutation_lift T hM.ne' h₄
  have h₂ : 2 ∣ M := dvd_trans (by norm_num) h₄
  let f : EvenChar g M → EvenChar g M := fun e =>
    ⟨s.map e.1, (even_iff_reducesTo_half hM h₂ _).2 (heven _ ((even_iff_reducesTo_half hM h₂ _).1 e.2))⟩
  have hinj : Function.Injective s.map := Finite.injective_iff_surjective.2 s.surjective
  have hf : Function.Bijective f :=
    Finite.injective_iff_bijective.1 fun e e' k => Subtype.ext (hinj (congrArg Subtype.val k))
  refine ⟨s, Equiv.ofBijective f hf, fun e => rfl, fun Ω W κ hKappa hW h => ?_⟩
  obtain ⟨A, hASpec, hA⟩ := h.2.1
  exact ⟨A, hASpec, funext fun b => by rw [Pi.smul_apply, smul_eq_mul]; exact thetaConstant_transform hs h hKappa hW b,
    fun e j => thetaGrad_transform hs h hKappa hW hA e j,
    fun c P => harmonicPairing_transform hKappa hW c (s.map c.1, s.map c.2) A _ (theta_pair_product_transform hs h hKappa hW hA c) P⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
