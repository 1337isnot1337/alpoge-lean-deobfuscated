/- Reading edition
Lifts derivations through an embedding generating a field and shows, using general type of
the source, that no intermediate field adjoined one transcendental element fills the whole
field.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType

set_option autoImplicit false
namespace UniformBounds2.AssemblyBounds
open IntermediateField Set
variable {k F L K : Type} [Field k] [CharZero k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K] (j : K →ₐ[k] L)

theorem exists_derivation_lift2 [Algebra.IsAlgebraic k F] (fr : adjoin F (range j) = ⊤) (δ : Derivation k K K) : ∃ d : Derivation k L L, ∀ a, d (j a) = j (δ a) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let _ : Algebra K L := (j : K →+* L).toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c => (j.commutes c).symm
  have : Algebra.IsAlgebraic K L := ⟨fun a => by
    have ha : a ∈ adjoin F (range j) := fr.ge mem_top
    induction ha using adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact isAlgebraic_algebraMap y
    | algebraMap c => exact (Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap.tower_top K
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact hx.inv
    | mul x y _ _ hx hy => exact hx.mul hy⟩
  exact DerivationHeights.Frame2.J.exists_derivation_extension6 δ

theorem adjoin_transcendental_ne_top (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (rat : UniformBounds2.RationalCurveNotGeneralType) (gt : GT.GeneralType2 k K) (fr : adjoin F (range j) = ⊤) (K₀ : IntermediateField F L) (t : L) (tr : Transcendental K₀ t) :
    adjoin K₀ {t} ≠ ⊤ := fun hTop => by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : IsScalarTower k K₀ L := .of_algebraMap_eq fun _ => rfl
  refine rat K₀ L t tr hTop (sub k K₀ L K j gt ⟨{t}, by rw [Finset.coe_singleton, hTop]⟩ ?_)
  rw [adjoin_eq_top_of_adjoin_eq_top F fr]
  exact ⟨fun a => isAlgebraic_algebraMap (⟨a, mem_top⟩ : (⊤ : IntermediateField K₀ L))⟩

end UniformBounds2.AssemblyBounds
