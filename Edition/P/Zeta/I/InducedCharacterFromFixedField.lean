/- Reading edition
Identifies the Galois group over the fixed field of a subgroup with that subgroup,
transports characters, and expresses the induced character as an induced pullback class
function.
-/

module

public import P.Zeta.A.ArtinLogSeriesData

@[expose] public section

namespace ZetaTheory.LocalFactors.CharacterMap

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

open IntermediateField

noncomputable def fixedFieldGalEquiv (H : Subgroup Gal(M/ℚ)) : Gal(M/fixedField H) ≃* H :=
  (fixingSubgroupEquiv (fixedField H)).symm.trans
    (MulEquiv.subgroupCongr (fixingSubgroup_fixedField H))

noncomputable def transportedCharacter (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) : Gal(M/fixedField H) →* ℂˣ :=
  ψ.comp (fixedFieldGalEquiv H).toMonoidHom

theorem fixingSubgroup_fixedField_eq (H : Subgroup Gal(M/ℚ)) : fixingSubgroup3 (fixedField H) M = H := by
  refine Eq.trans ?_ (fixingSubgroup_fixedField H)
  ext σ
  show (∀ x : fixedField H, σ (algebraMap (fixedField H) M x) = algebraMap (fixedField H) M x) ↔
    (∀ x : (fixedField H : Set M), σ • (x : M) = x)
  exact ⟨fun h x => h ⟨x, x.2⟩, fun h x => h ⟨x, x.2⟩⟩

theorem inducedCharacter_eq_inducedFunction_pullback (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    inducedCharacter H ψ = inducedFunction2 (fixingSubgroup3 (fixedField H) M) (pullbackClassFunction (fun g => (transportedCharacter H ψ g : ℂ))) := by
  have e := fixingSubgroup_fixedField_eq H
  funext g
  unfold inducedCharacter inducedFunction2
  have hc : Nat.card (fixingSubgroup3 (fixedField H) M) = Nat.card H := by rw [e]
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hm : x⁻¹ * g * x ∈ H
  · have hm' : x⁻¹ * g * x ∈ fixingSubgroup3 (fixedField H) M := by rw [e]; exact hm
    rw [dif_pos hm, dif_pos hm']
    unfold pullbackClassFunction transportedCharacter
    simp only [MonoidHom.comp_apply]
    congr 2
  · have hm' : x⁻¹ * g * x ∉ fixingSubgroup3 (fixedField H) M := by rw [e]; exact hm
    rw [dif_neg hm, dif_neg hm']

end ZetaTheory.LocalFactors.CharacterMap
