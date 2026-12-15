/- Reading edition
Shows that an order-one expansion element is transcendental and, over number fields, a
separating parameter, then assembles the expansion statement from the listed inputs.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



namespace expansion_assembly_proof
open MilnorWood2 KaehlerDifferential IntermediateField
open scoped LaurentSeries

theorem transcendental_of_order_one2 {F : Type} [Field F] (C : SmoothCurveData F) (hc : AlgebraicFunctionsAreConstant)
    (j : C.field →ₐ[F] F⸨X⸩) (t : C.field) (ht : (j t).order = 1) : Transcendental F t := by
  intro halg
  obtain ⟨c, hc'⟩ := hc F C t halg
  have hC : algebraMap F F⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [← hc', AlgHom.commutes, hC, HahnSeries.order_C] at ht
  exact zero_ne_one ht

theorem separating_of_transcendental {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) (g : ArithmeticPrerequisites)
    (t : C.field) (ht : Transcendental F t) : IsSeparatingTranscendental F t := by
  have hw := (g.words' F C).1.1
  have : FiniteDimensional F⟮t⟯ C.field := (g.hExtension12 F C.field hw).1 t ht
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  exact ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩

theorem expansion_assembly (g : ArithmeticPrerequisites) (hCompat78 : MassChangeOfParameter) (mp : CurveMassEqEmbeddingMass) (scale2 : PluriformBasis)
    (hInput62 : ExpansionParameterAndValueCriteria) : ParameterAndMassInvariance := by
  intro F _ _ C m
  have hw := (g.words' F C).1
  refine ⟨fun x => ?_, fun t ht => ?_⟩
  · obtain ⟨j, hj⟩ := (g.hSectionAux3 F C).1 x
    obtain ⟨t, ht⟩ := hj.1
    exact ⟨t, ((hInput62 F C x j hj).1 t).2 ht, transcendental_of_order_one2 C g.hScalarAux2 j t ht⟩
  have hsep := separating_of_transcendental C g t ht
  have hp := scale2 F C.field hw.1 t m hsep
  refine ⟨hp.1, fun σ s s' t' hm he => ?_⟩
  obtain ⟨d, hd⟩ := ((g.hExtension12 F C.field hw.1).2.2 t hsep).2 (D F C.field t')
  have hScaleEq : power2 F m (D F C.field t') = d ^ m • power2 F m (D F C.field t) := by
    have h2 := hp.2 fun _ => d
    rw [Fin.prod_const] at h2
    rw [← h2, ← hd]
    rfl
  rw [hScaleEq, smul_smul] at he
  have hs : s = s' * d ^ m := hp.1.1 he
  rw [mp F C σ m s t, mp F C σ m s' t', hs, hCompat78 F C.field hw σ m t t' s' d hm ht hd.symm]

end expansion_assembly_proof

theorem expansion_assembly_proof : ParameterAndMassOfIntegralChange := expansion_assembly_proof.expansion_assembly

end ArithmeticCore.SmoothCurveData
