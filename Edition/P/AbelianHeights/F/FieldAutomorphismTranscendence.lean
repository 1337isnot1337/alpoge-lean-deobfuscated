/- Reading edition
Shows applying a ring automorphism of ℂ to the coefficients of an ideal preserves the
existence of n algebraically independent elements in the quotient, via the induced
quotient ring isomorphism.
-/

module
public import P.AbelianHeights.T.ThetaAutomorphismReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private def mvPolynomialMapEquiv {ι : Type} (φ : ℂ ≃+* ℂ) :
    MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ :=
  RingEquiv.ofRingHom (MvPolynomial.map (φ : ℂ →+* ℂ)) (MvPolynomial.map (φ.symm : ℂ →+* ℂ))
    (by ext <;> simp) (by ext <;> simp)

private def quotientMapEquiv {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) :
    MvPolynomial ι ℂ ⧸ I ≃+* MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
  Ideal.quotientEquiv I _ (mvPolynomialMapEquiv φ) (by congr 1)

private lemma aeval_quotientMapEquiv {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ))
    {n : ℕ} (v : Fin n → MvPolynomial ι ℂ ⧸ I) (F : MvPolynomial (Fin n) ℂ) :
    aeval (quotientMapEquiv φ I ∘ v) F =
      quotientMapEquiv φ I (aeval v (F.map (φ.symm : ℂ →+* ℂ))) := by
  have key : (aeval (quotientMapEquiv φ I ∘ v)).toRingHom =
      ((quotientMapEquiv φ I).toRingHom.comp
        ((aeval v).toRingHom.comp (MvPolynomial.map (φ.symm : ℂ →+* ℂ)))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.coe_comp,
        Function.comp_apply, map_C, RingEquiv.toRingHom_eq_coe]
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ ⧸ I),
        IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ)
          (MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, quotientMapEquiv,
        Ideal.quotientEquiv_mk]
      simp [mvPolynomialMapEquiv]
    · intro i
      simp
  exact congrArg (fun f => f F) key

theorem algebraicIndependent_map_automorphism : AlgIndepUnderCoeffAutomorphism := by
  intro ι _ φ I n ⟨v, hv⟩
  refine ⟨quotientMapEquiv φ I ∘ v, ?_⟩
  rw [algebraicIndependent_iff]
  intro F hF
  rw [aeval_quotientMapEquiv, map_eq_zero_iff _ (quotientMapEquiv φ I).injective] at hF
  have h0 := hv.eq_zero_of_aeval_eq_zero _ hF
  exact MvPolynomial.map_injective _ φ.symm.injective (by simpa using h0)

end ArithmeticCore.AbelianHeights2
