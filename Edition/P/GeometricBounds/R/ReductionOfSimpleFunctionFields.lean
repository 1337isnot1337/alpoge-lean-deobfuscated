/- Reading edition
Uses linear independence of reduced powers to control valuations and denominators and show
that reduction preserves membership in the simple function field.
-/

import P.GeometricBounds.F.FrobeniusPointReductionBasics
import P.GeometricBounds.V.ValuationsOfIndependentResidueLifts

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field

namespace FrobeniusPointReduction
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : FrobeniusPointReduction F K g)

private theorem mem_adjoin_iff_mem_span_powers (R : Type) [CommRing R] [Algebra R K] (f : K) :
    f ∈ Algebra.adjoin R {D.φ.1} ↔ f ∈ Submodule.span R (Set.range fun i : ℕ => (D.φ ^ i).1) := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]
  simp

private theorem linearIndependent_reduced_powers : LinearIndependent D.κ fun i : ℕ => D.ρ (D.φ ^ i) := by
  have := (Polynomial.basisMonomials D.κ).linearIndependent.map' (Polynomial.aeval (D.ρ D.φ)).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 D.reduce_phi_transcendental_and_finite.1))
  simpa [Function.comp_def] using this

theorem mem_adjoin_of_mem_adjoin_and_valuation {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) (hV : f ∈ D.V) :
    f ∈ Algebra.adjoin D.O {D.φ.1} := by
  exact (D.mem_adjoin_iff_mem_span_powers _ _).2 (mem_subring_span_of_mem_valuationRing D.reduce_eq_zero_iff_valuation_lt_one D.reduce_mem_range_of_mem_range D.linearIndependent_reduced_powers
    (fun a h => (D.algebra_map_mem_iff2 a).1 h) ((D.mem_adjoin_iff_mem_span_powers _ _).1 hf) hV)

theorem exists_base_valuation_of_mem_adjoin {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) :
    ∃ a : F, D.V.valuation f = D.V.valuation (algebraMap F K a) := by
  exact exists_valuation_eq_of_mem_span D.reduce_eq_zero_iff_valuation_lt_one D.reduce_mem_range_of_mem_range D.linearIndependent_reduced_powers ((D.mem_adjoin_iff_mem_span_powers _ _).1 hf)

theorem exists_denominator_valuation_one {f : K} (hf : f ∈ F⟮D.φ.1⟯) : ∃ q ∈ Algebra.adjoin D.O {D.φ.1},
    D.V.valuation q = 1 ∧ q * f ∈ Algebra.adjoin F {D.φ.1} := by
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  obtain rfl | h0 := eq_or_ne q 0
  · exact ⟨1, one_mem _, map_one _, by simp⟩
  obtain ⟨a, ha⟩ := D.exists_base_valuation_of_mem_adjoin hq
  have hWitness : D.V.valuation (algebraMap F K a⁻¹ * q) = 1 := by
    rw [map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ ((map_ne_zero _).2 h0)]
  refine ⟨_, D.mem_adjoin_of_mem_adjoin_and_valuation (mul_mem (algebraMap_mem _ _) hq) ((D.V.valuation_le_one_iff _).1 hWitness.le), hWitness, ?_⟩
  rw [mul_assoc, mul_div_cancel₀ _ h0]
  exact mul_mem (algebraMap_mem _ _) hp

theorem reduce_mem_simpleField_of_mem (f : D.V) (hf : f.1 ∈ (algebraMap F⟮D.φ.1⟯ K).range) :
    D.ρ f ∈ (algebraMap D.κ⟮D.ρ D.φ⟯ D.L).range := by
  obtain ⟨⟨x, hx⟩, e⟩ := hf
  obtain rfl : x = f.1 := e
  obtain ⟨q, hq, hWitness, hp⟩ := D.exists_denominator_valuation_one hx
  let Q : D.V := ⟨q, D.mem_valuation_subring_of_mem_adjoin2 hq⟩
  have h0 : D.ρ Q ≠ 0 := fun h => ((D.reduce_eq_zero_iff_valuation_lt_one Q).1 h).ne hWitness
  refine ⟨⟨D.ρ f, IntermediateField.mem_adjoin_iff_div.2 ⟨_, D.reduce_mem_adjoin (Q * f)
    (D.mem_adjoin_of_mem_adjoin_and_valuation hp (Q * f).2), _, D.reduce_mem_adjoin Q hq, ?_⟩⟩, rfl⟩
  rw [map_mul, mul_div_cancel_left₀ _ h0]

end FrobeniusPointReduction

end ArithmeticCore.MilnorWood2.Field
