/- Reading edition
Shows that the kernel of partial specialisation of integer polynomials equals the image,
under renaming into the right summand, of the kernel of the evaluation map.
-/

module
public import P.AbelianHeights.E.ExplicitPresentationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open MvPolynomial

private theorem specialise_eq_map_comp_sum_equiv (c : Type) {ι B : Type} [CommRing B] (w : ι → B) :
    specializeRight3 c w =
      ((mapAlgHom (aeval w)).comp (sumAlgEquiv ℤ c ι).toAlgHom : _ →ₐ[ℤ] MvPolynomial c B) := by
  refine MvPolynomial.ringHom_ext (fun n => by simp) ?_
  rintro (i | i) <;> simp [specializeRight3]

theorem kernel_specialise_holds : kernelSpecialiseStatement := by
  intro c ι B _ w
  rw [specialise_eq_map_comp_sum_equiv]
  change RingHom.ker ((mapAlgHom (aeval w)).comp (sumAlgEquiv ℤ c ι).toAlgHom) = _
  rw [← AlgHom.comap_ker, MvPolynomial.ker_mapAlgHom]
  change Ideal.comap _ (Ideal.map (IsScalarTower.toAlgHom ℤ (MvPolynomial ι ℤ) _) _) = _
  rw [← sumAlgEquiv_comp_rename_inr, ← Ideal.map_mapₐ, Ideal.comap_map_of_bijective]
  simpa using AlgEquiv.bijective (sumAlgEquiv ℤ c ι)

end ArithmeticCore.AbelianHeights2.WittVectors2
