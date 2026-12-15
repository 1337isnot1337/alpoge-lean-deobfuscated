/- Reading edition
Shows that the solution-set property of forms is preserved under a field homomorphism, and
that solutions lying inside the image of a valuation subring yield the local integrality
condition for the original form.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.S.SpecializationAndBaseChangeLemmas

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties2.E
open SpecializedFormCriteria
theorem field_embedding_transfer_forms : DirectionsIncluded → ArithmeticToolkit → GoodDataTransferAndReduction := by
  intro _ _ s N c d e K L _ _ φ F mu
  refine ⟨fun Z ⟨h1, z, m, h2, h3, h4⟩ => ⟨fun α => ⟨_, h1 α, (coeff_map φ F α).symm⟩, fun t => φ ∘ z t, fun u t => φ (m u t),
    fun t => ⟨fun q => ⟨_, (h2 t).1 q, rfl⟩, fun u => ⟨_, (h2 t).2 u, rfl⟩⟩, reconstruction_iff_dual_basis.2 fun u r => (dual_basis_map_iff φ u r).2 (congrArg φ (reconstruction_iff_dual_basis.1 h3 u r)), fun l => ?_⟩,
    fun O Z sub ⟨h1, z, m, h2, h3, h4⟩ => ?_⟩
  · obtain ⟨q, a, b⟩ := h4 l
    exact ⟨fun j => map φ (q j), fun j => ⟨(Finset.sup_mono (support_map_subset φ (q j))).trans (a j).1, fun α => ⟨_, (a j).2 α, (coeff_map φ _ α).symm⟩⟩,
      (pow_representation_map_iff φ l e q).2 (congrArg (map φ) b)⟩
  let ψ : O →+* L := φ.comp O.subtype
  have inj : Function.Injective ψ := φ.injective.comp O.subtype_injective
  have hZRange : Z ⊆ Set.range ψ := fun x a => (sub a).elim fun y b => ⟨⟨y, b.1⟩, b.2⟩
  obtain ⟨F₀, e0⟩ := exists_map_eq_of_coeff_mem_range6 ψ fun α => hZRange (h1 α)
  have e1 : map O.subtype F₀ = F := map_injective φ φ.injective ((map_map _ _ _).trans e0)
  choose z₀ hSplit5 using fun t q => hZRange ((h2 t).1 q)
  choose m₀ em using fun u t => hZRange ((h2 t).2 u)
  obtain rfl : (fun t => ψ ∘ z₀ t) = z := funext₂ hSplit5
  obtain rfl : (fun u t => ψ (m₀ u t)) = m := funext₂ em
  rw [← e0] at h3 h4
  refine ⟨F₀, e1, isLocalCompleteIntersection_of_pow_mem (z := z₀) (e := e) (fun α a => mu (e1 ▸ (support_map_of_injective F₀ O.subtype_injective).ge a)) fun l => ?_,
    exists_unit_det_of_dual_basis (z := z₀) (m := m₀) fun u r => inj ((dual_basis_map_iff ψ u r).1 (reconstruction_iff_dual_basis.1 h3 u r))⟩
  obtain ⟨q, a, b⟩ := h4 l
  choose q₀ eq using fun j => exists_map_eq_of_coeff_mem_range6 ψ fun α => hZRange ((a j).2 α)
  obtain rfl : (fun j => map ψ (q₀ j)) = q := funext eq
  exact ⟨q₀, map_injective ψ inj ((pow_representation_map_iff ψ l e q₀).1 b)⟩
end ProjectiveVarieties2.E
