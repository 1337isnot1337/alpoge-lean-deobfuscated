/- Reading edition
Derives generic descent for nice polynomial forms from the form laws, using bounded
related representatives of coefficient data and a criterion that vanishing is equivalent
under two determining conditions.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.G.GenericSpanRankAndSymmetry

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties2

theorem nice_form_generic_descent : FormLaws → NiceFormGenericDescent := by
  intro hBoundedRep s N n d a b A E _ _ _ _ _ _ F mu
  obtain ⟨⟨e, -, he⟩, tb⟩ := hBoundedRep.components3 s N d
  have hMapComm : ∀ (L : Type) [Field L] (φ : A →+* L), components3 d (map φ F) = quarterMin φ (components3 d F) := fun L _ φ => funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [he, quarterMin, coeff_map, coeff_map, he]
  have ms := (hBoundedRep.linearSubst4 s N A F).2.2.2.2.2.1
  have dt : ∀ (L : Type) [Field L] (φ : A →+* L) I, (jacobianCoeffMatrix I (map φ F)).det = φ (jacobianCoeffMatrix I F).det := fun L _ φ I => by
    rw [(ms L φ).2.2.1, φ.map_det]
    rfl
  obtain ⟨u₁, n₁, h₁⟩ := Determinants.exists_nonzero_symmetry_specialization F (fun π : Equiv.Perm (Fin (s + 1)) => Prod.map π id) fun π => Equiv.Perm.sign π
  obtain ⟨firstIndex, n₂, h₂⟩ := Determinants.exists_nonzero_finrank_span_le E (components3 d F)
  obtain ⟨u₃, n₃, h₃⟩ := hBoundedRep.hNiceAux N n d a b A E _ (components3 d F) (tb A F mu).1
  refine ⟨u₁ * firstIndex * u₃, mul_ne_zero (mul_ne_zero n₁ n₂) n₃, fun L _ φ u0 h => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at u0
  have r := h.rank
  have c := h.nice
  rw [hMapComm] at r c
  refine ⟨h.pos, (map_ne_zero_iff _ (map_injective _ (IsFractionRing.injective A E))).2 fun z => h.ne (by rw [z, map_zero]),
    (ms E _).2.2.2.2 d mu, h₁ L φ u0.1.1 h.alt E _, ?_, ?_, h.trans.imp fun I hI => ?_⟩
  · rw [hMapComm]
    exact (h₂ L φ u0.1.2).trans r
  · rw [hMapComm]
    exact h₃ L φ u0.2 c
  · rw [dt] at hI ⊢
    exact (map_ne_zero_iff _ (IsFractionRing.injective A E)).2 fun z => hI (by rw [z, map_zero])

end ProjectiveVarieties2
