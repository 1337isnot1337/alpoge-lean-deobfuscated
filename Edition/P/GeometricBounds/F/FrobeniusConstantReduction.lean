/- Reading edition
Constructs the surjective reduction map on the base valuation ring and proves its
compatibility with reduction of constants in the extension field.
-/

import P.GeometricBounds.F.FinitePlaceValuationRing
import P.GeometricBounds.F.FrobeniusPointReductionBasics

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations

theorem map_ne_zero_iff_isUnit {O κ : Type} [CommRing O] [IsLocalRing O] [Field κ] {τ : O →+* κ}
    (hτ : Function.Surjective τ) (a : O) : τ a ≠ 0 ↔ IsUnit a := by
  rw [Ne, ← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal τ hτ, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not]

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace FrobeniusPointReduction
variable (D : FrobeniusPointReduction F K g)

instance instIsDiscreteValuationRing : IsDiscreteValuationRing D.O := isDiscreteValuationRing_of_place fun a => (D.mem a).1

instance instIsFractionRing2 : IsFractionRing D.O F := isFractionRing_of_place fun a => (D.mem a).1

theorem is_unit_iff_valuation_eq_one5 (a : D.O) : IsUnit a ↔ D.w a = 1 := by
  have ha := (D.mem a).1.1 a.2
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have h1 : D.w a * D.w b = 1 := by rw [← map_mul, ← Subring.coe_mul, hb, Subring.coe_one, map_one]
    have hb1 := (D.mem b).1.1 b.2
    nlinarith [apply_nonneg D.w (a : F), apply_nonneg D.w (b : F)]
  · intro h
    have h0 : (a : F) ≠ 0 := fun h0 => by simp [h0] at h
    exact IsUnit.of_mul_eq_one ⟨(a : F)⁻¹, (D.mem _).1.2 (by rw [map_inv₀, h, inv_one])⟩
      (Subtype.ext (mul_inv_cancel₀ h0))

def const : D.O →+* D.V :=
  ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (D.algebra_map_mem_iff2 a).2 a.2

@[simp] theorem coe_const (a : D.O) : (D.const a : K) = algebraMap F K a := rfl

def τ : D.O →+* D.κ := D.exists_surjective_constant_reduction.choose

theorem tau_surjective : Function.Surjective D.τ := D.exists_surjective_constant_reduction.choose_spec.1

theorem algebraMap_tau_eq_reduce_const (a : D.O) : algebraMap D.κ D.L (D.τ a) = D.ρ (D.const a) :=
  (D.exists_surjective_constant_reduction.choose_spec.2 a _ rfl).symm

end FrobeniusPointReduction

end ArithmeticCore.MilnorWood2.Field
