/- Reading edition
Establishes valuation, residue-map, transcendence, integrality, and inversion properties
for function-field reduction data and constructs the reciprocal parameter swap.
-/

import P.GeometricBounds.F.FunctionFieldReductionChain

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field

namespace FrobeniusPointReduction
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : FrobeniusPointReduction F K g)

theorem reduce_eq_zero_iff_valuation_lt_one (f : D.V) : D.ρ f = 0 ↔ D.V.valuation f.1 < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff,
    ← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective D.ρ D.surjective_to_field), RingHom.mem_ker]

theorem algebra_map_mem_iff2 (a : F) : algebraMap F K a ∈ D.V ↔ a ∈ D.O := (D.mem a).2.trans (D.mem a).1.symm

theorem reduce_mem_range_of_mem_range (f : D.V) (hf : f.1 ∈ (algebraMap F K).range) : D.ρ f ∈ (algebraMap D.κ D.L).range := by
  have h : D.ρ f ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨f, hf, rfl⟩
  rwa [D.constants] at h

theorem exists_surjective_constant_reduction : ∃ τ : D.O →+* D.κ, Function.Surjective τ ∧
    ∀ (a : D.O) (f : D.V), f.1 = algebraMap F K a → D.ρ f = algebraMap D.κ D.L (τ a) := by
  let c : D.O →+* D.V := ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (D.algebra_map_mem_iff2 a).2 a.2
  have inj := (algebraMap D.κ D.L).injective
  choose t ht using fun a : D.O => D.reduce_mem_range_of_mem_range (c a) ⟨a, rfl⟩
  refine ⟨⟨⟨⟨t, inj ?_⟩, fun a b => inj ?_⟩, inj ?_, fun a b => inj ?_⟩, fun x => ?_, fun a f hf => ?_⟩
  · simp only [ht, map_one]
  · simp only [ht, map_mul]
  · simp only [ht, map_zero]
  · simp only [ht, map_add]
  · obtain ⟨f, ⟨a, ha⟩, hf⟩ : algebraMap D.κ D.L x ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [D.constants]; exact ⟨x, rfl⟩
    refine ⟨⟨a, (D.algebra_map_mem_iff2 a).1 (ha ▸ f.2)⟩, inj ((ht _).trans ?_)⟩
    rw [← hf]
    exact congrArg D.ρ (Subtype.ext ha)
  · exact (congrArg D.ρ (Subtype.ext hf)).trans (ht a).symm

theorem reduce_phi_ne_zero : D.ρ D.φ ≠ 0 := fun h => D.regular.1 (h ▸ zero_mem _)

theorem valuation_phi_eq_one : D.V.valuation D.φ.1 = 1 :=
  (D.V.valuation_le_one D.φ).antisymm (not_lt.1 fun h => D.reduce_phi_ne_zero ((D.reduce_eq_zero_iff_valuation_lt_one _).2 h))

theorem phi_transcendental_and_finite : Transcendental F D.φ.1 ∧ FiniteDimensional F⟮D.φ.1⟯ K :=
  (D.genus2.1.2 _ fun h => D.regular.1 (D.reduce_mem_range_of_mem_range _ h)).imp_right And.left

theorem reduce_phi_transcendental_and_finite : Transcendental D.κ (D.ρ D.φ) ∧ FiniteDimensional D.κ⟮D.ρ D.φ⟯ D.L :=
  (D.genus2.2.2 _ D.regular.1).imp_right And.left

theorem mem_valuation_subring_of_mem_adjoin2 {f : K} (hf : f ∈ Algebra.adjoin D.O {D.φ.1}) : f ∈ D.V := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ D.φ.2
  | algebraMap a => exact (D.algebra_map_mem_iff2 a).2 a.2
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem reduce_mem_adjoin (f : D.V) (hf : f.1 ∈ Algebra.adjoin D.O {D.φ.1}) :
    D.ρ f ∈ Algebra.adjoin D.κ {D.ρ D.φ} := by
  obtain ⟨f, hV⟩ := f
  change f ∈ _ at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (congrArg D.ρ (Subtype.ext hx))
  | algebraMap a =>
    obtain ⟨b, hb⟩ := D.reduce_mem_range_of_mem_range ⟨_, hV⟩ ⟨a, rfl⟩
    exact hb ▸ Subalgebra.algebraMap_mem _ b
  | add x y hx' hy' hx hy =>
    exact (map_add D.ρ ⟨x, D.mem_valuation_subring_of_mem_adjoin2 hx'⟩ ⟨y, D.mem_valuation_subring_of_mem_adjoin2 hy'⟩).symm ▸ add_mem (hx _) (hy _)
  | mul x y hx' hy' hx hy =>
    exact (map_mul D.ρ ⟨x, D.mem_valuation_subring_of_mem_adjoin2 hx'⟩ ⟨y, D.mem_valuation_subring_of_mem_adjoin2 hy'⟩).symm ▸ mul_mem (hx _) (hy _)

def adjoinToValuationSubring : Algebra.adjoin D.O {D.φ.1} →+* D.V :=
  (Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict D.V fun f => D.mem_valuation_subring_of_mem_adjoin2 f.2

theorem mem_valuation_subring_of_is_integral9 {f : K} (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f) : f ∈ D.V := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (hf.map_of_comp_eq D.adjoinToValuationSubring (RingHom.id K) (RingHom.ext fun _ => rfl) : IsIntegral D.V f)
  exact (show y.1 = f from hy) ▸ y.2

theorem is_integral_reduce (f : D.V) (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1) :
    IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) (D.ρ f) := by
  let := D.adjoinToValuationSubring.toAlgebra
  have : IsScalarTower (Algebra.adjoin D.O {D.φ.1}) D.V K := .of_algebraMap_eq fun _ => rfl
  have h : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f :=
    (isIntegral_algebraMap_iff (B := K)).1 hf
  exact h.map_of_comp_eq ((D.ρ.comp D.adjoinToValuationSubring).codRestrict (Algebra.adjoin D.κ {D.ρ D.φ})
    fun x => D.reduce_mem_adjoin _ x.2) D.ρ (RingHom.ext fun _ => rfl)

def inv2 : D.V := ⟨D.φ.1⁻¹, (D.V.valuation_le_one_iff _).1 (by rw [map_inv₀, D.valuation_phi_eq_one, inv_one])⟩

theorem reduce_inv_eq_inv_reduce : D.ρ D.inv2 = (D.ρ D.φ)⁻¹ := by
  have h : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.valuation_phi_eq_one
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← map_one D.ρ]
  exact congrArg D.ρ (Subtype.ext (inv_mul_cancel₀ h))

theorem _root_.ArithmeticCore.MilnorWood2.Field.adjoin_inv_eq_adjoin {k E : Type} [Field k] [Field E] [Algebra k E] (x : E) :
    k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k x⁻¹)))

def swap : FrobeniusPointReduction F K g := { D with
  φ := D.inv2
  regular := by
    rw [D.reduce_inv_eq_inv_reduce, adjoin_inv_eq_adjoin, show D.inv2.1 = D.φ.1⁻¹ from rfl, adjoin_inv_eq_adjoin]
    exact ⟨fun ⟨a, ha⟩ => D.regular.1 ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩, D.regular.2⟩ }

end FrobeniusPointReduction

end ArithmeticCore.MilnorWood2.Field
