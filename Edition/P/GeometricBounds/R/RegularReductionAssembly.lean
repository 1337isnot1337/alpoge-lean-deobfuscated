/- Reading edition
Characterizes integrality over the adjoined valuation ring, establishes finiteness of its
integral closure, and combines the residue-field and valuation lemmas to prove the
regularity package.
-/

import P.GeometricBounds.R.ReductionBasisAndMinpoly
import P.GeometricBounds.F.FinitePlaceValuationRing
import P.GeometricBounds.C.CharZeroIntegralClosureFiniteness

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : FrobeniusPointReduction F K g)

theorem FrobeniusPointReduction.is_integral_iff_mem_and_is_integral (f : K) :
    IsIntegral (Algebra.adjoin D.O {D.φ.1}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {D.φ.1}) f := by
  have le : Algebra.adjoin D.O {D.φ.1} ≤ (Algebra.adjoin F {D.φ.1}).restrictScalars D.O :=
    Algebra.adjoin_le Algebra.subset_adjoin
  refine ⟨fun h => ⟨D.mem_valuation_subring_of_is_integral9 h, h.map_of_comp_eq
    ((Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict (Algebra.adjoin F {D.φ.1}) fun x => le x.2)
    (RingHom.id K) (RingHom.ext fun _ => rfl)⟩, fun ⟨hV, h⟩ => ?_⟩
  have := D.phi_transcendental_and_finite.2
  obtain ⟨p, hp, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap (Algebra.adjoin D.O {D.φ.1}) K) (p := (minpoly F⟮D.φ.1⟯ f).map (algebraMap _ K))
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, D.mem_adjoin_of_mem_adjoin_and_valuation
      (minpoly_coeff_mem_adjoin D.phi_transcendental_and_finite.1 h i) (D.minpoly_coeff_mem_valuationSubring hV i)⟩,
        by rw [Polynomial.coeff_map]; rfl⟩)
    ((minpoly.monic (Algebra.IsIntegral.isIntegral f)).map _)
  exact ⟨p, hm, by rw [← Polynomial.eval_map, hp, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩

theorem FrobeniusPointReduction.finite_integral_closure :
    Module.Finite (Algebra.adjoin D.O {D.φ.1}) (integralClosure (Algebra.adjoin D.O {D.φ.1}) K) :=
  have := D.phi_transcendental_and_finite.2
  have := isDiscreteValuationRing_of_place fun a => (D.mem a).1
  have := isFractionRing_of_place fun a => (D.mem a).1
  finite_integralClosure_adjoin_dvr D.phi_transcendental_and_finite.1 D.O

theorem regular_reduction : LocalAlgebraProperties := by
  intro F K _ _ _ _ g D
  obtain ⟨τ, hτ, -⟩ := D.exists_surjective_constant_reduction
  refine ⟨finite_residueField_of_surjective (fun a => (D.mem a).1) τ hτ, D.reduce_eq_zero_iff_valuation_lt_one, D.exists_valuation_eq_constant, ?_⟩
  rintro ψ (rfl | rfl)
  exacts [⟨D.finite_integral_closure, D.is_integral_iff_mem_and_is_integral⟩, ⟨D.swap.finite_integral_closure, D.swap.is_integral_iff_mem_and_is_integral⟩]

end ArithmeticCore.MilnorWood2.Field
