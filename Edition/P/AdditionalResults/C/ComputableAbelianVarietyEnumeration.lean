/- Reading edition
Derives conditional computable enumerations of abelian variety presentations and transfers
group isomorphisms and coordinate realizations to the associated geometric models.
-/

import P.AdditionalResults.A.AbelianVarietyEnumerationTransfer
import P.AdditionalResults.U.UniqueAbelianVarietyEncodings
import P.Periods.C.CanonicalPeriodEncodingEnumeration
import P.Periods.C.ComputableIrredundantPeriodEnumerations

namespace AbelianVarietyEnumeration

open CategoryTheory MonObj NumberField Module AbelianVarietyGalois PeriodLatticeRealization PeriodEncodingEnumeration

theorem computable_enumerations_of_bounds [Primcodable Algebraic2] (add : Computable₂ fun a b : Algebraic2 => a + b)
    (mul : Computable₂ fun a b : Algebraic2 => a * b) : (HeightFunctions.CenteredGaussianCombinations → ∀ b, ∃ L, Computable L ∧ IsIrredundantEnumeration L b) ∧
      (HeightFunctions.IsEffective → ∃ L, Computable L ∧ ∀ b, IsIrredundantEnumeration L b) :=
  (computable_irredundant_enumerations ⟨add, mul⟩).imp (fun k h b => (k h b).imp fun _ => And.imp_right irredundant_of_period_enumeration)
    fun k h => (k h).imp fun _ => And.imp_right fun l b => irredundant_of_period_enumeration (l b)

variable {K : Ground2} {A B : AbelianVariety2 K} {n : ℕ} {β : Basis (Fin n) ℚ K} {x : RawEncoding n}

theorem model_iso_of_group_iso (f : A.toGrp ≅ B.toGrp) : Isomorphic2 A.toAbelianVarietyData B.toAbelianVarietyData :=
  ⟨(Grp.forget _).mapIso f, .mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    fun P Q => mul_comp P.hom Q.hom f.hom.hom.hom, fun _ => rfl⟩

theorem QuotientRepresentation.realize2 (h : QuotientRepresentation (basisCombination2 β) x A) : PeriodLatticeRealization.QuotientRepresentation (x.realize2 β) A.toAbelianVarietyData := by
  refine ⟨fun a ha => ?_, fun Q hQ t ht => ?_, (tangent_realization_iff_enumeration.1 h).imp fun _ => And.imp_right fun k y =>
    (k y).trans (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm)⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

theorem search_property_of_effective_bounds (h : PeriodEnumerationCorrectness) {e C} (auxiliaryValue2 : HeightFunctions.EliminationBound e C) :
    IsUniqueEncodingEnumeration fun T δ b => enumeratePeriodEncodings T δ e C b := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic2)) = basisCombination2 β := funext fun v => by
    rw [basisCombination2, Basis.equivFun_symm_apply]
  have e₂ : basisCombination2 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨sound, complete, once⟩ := h e C auxiliaryValue2 K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  obtain ⟨p, q⟩ := quotient_enumeration_of_period_realizations (fun x hx => (sound x hx).imp fun _ => And.imp_right .of_period_encoding)
    fun A k => (complete A k).imp fun _ => And.imp_right .of_period_encoding
  exact ⟨fun x hx => ⟨p x hx, fun A k => ⟨(q A).2 ⟨x, hx, k⟩, fun B f =>
    .of_period_encoding (k.realize2.of_isomorphic (model_iso_of_group_iso f))⟩⟩, fun A good => ((q A).1 good).imp fun x k =>
      ⟨k, fun y l => once y l.1 x k.1 _ _ l.2.realize2 k.2.realize2 (model_iso_of_group_iso (.refl _))⟩⟩

end AbelianVarietyEnumeration
