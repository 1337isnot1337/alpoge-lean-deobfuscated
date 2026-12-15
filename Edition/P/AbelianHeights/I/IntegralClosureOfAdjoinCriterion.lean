/- Reading edition
Proves that an adjoined ℚ-algebra is integrally closed when it contains the base
parameters and contains every integral element of the generated field that it covers.
-/

module

public import P.AbelianHeights.I.IntegralPresentationIngredients

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone.IntegralPresentationExists

open ArithmeticCore.V.Vojta ArithmeticCore.Specialization12

public theorem adjoin_integrally_closed_criterion : AdjoinIntegrallyClosedCriterion := by
  intro K _ _ ι μ w v _ hv hRest
  have hAdjoinLe : rationalAdjoin v ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (hv k).1)
  have hAC : rationalAdjoin v ≤ (integralClosure (rationalAdjoin w) K).restrictScalars ℚ :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (hv k).2)
  let toC : rationalAdjoin v →+* integralClosure (rationalAdjoin w) K :=
    { toFun := fun a => ⟨a, hAC a.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra (rationalAdjoin v) (gen w) := (Subalgebra.inclusion hAdjoinLe).toAlgebra
  haveI : FaithfulSMul (rationalAdjoin v) (gen w) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective hAdjoinLe)
  haveI : IsIntegrallyClosedIn (rationalAdjoin v) (gen w) := by
    refine isIntegrallyClosedIn_iff.mpr ⟨Subalgebra.inclusion_injective hAdjoinLe, fun {x} hx => ?_⟩
    have hxC : IsIntegral (integralClosure (rationalAdjoin w) K) (x : K) :=
      IsIntegral.map_of_comp_eq toC (algebraMap (gen w) K) (RingHom.ext fun _ => rfl) hx
    have hxB : IsIntegral (rationalAdjoin w) (x : K) :=
      isIntegral_trans (A := integralClosure (rationalAdjoin w) K) _ hxC
    exact ⟨⟨x, hRest x x.2 hxB⟩, Subtype.ext rfl⟩
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn (rationalAdjoin v) (gen w)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone.IntegralPresentationExists
