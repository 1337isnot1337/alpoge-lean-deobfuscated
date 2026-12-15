/- Reading edition
Uses mean value axioms to show cofinitely many scaled points send each listed nonzero
constant to value one, then derives the main statement.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem cofinite_unit_scaled_points {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hM : MeanValueAxioms L t) :
    ∀ s : Finset Ω, (∀ c ∈ s, c ≠ 0) → AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ c ∈ s, b.1 c = 1 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨1, one_ne_zero, fun b _ c hc => by simp at hc⟩
  | @insert c s hcs ih =>
    intro h
    have h1 : AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => b.1 c = 1 := ⟨c, h c (Finset.mem_insert_self c s), fun b hb => hb⟩
    have h2 := ih fun d hd => h d (Finset.mem_insert_of_mem hd)
    obtain ⟨a, ha, hab⟩ := hM.both _ _ h1 h2
    refine ⟨a, ha, fun b hb d hd => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact (hab b hb).1
    · exact (hab b hb).2 d hd

theorem mean_value_statement_holds : CofinitePairGaussStep := by
  intro hA hG hS L Ω F _ _ _ _ _ _ t ht x B
  have hM := hA.mean L Ω t ht
  obtain ⟨a0, ha0, hab⟩ := cofinite_unit_scaled_points hM ((B.offDiag.image fun π => π.2 - π.1) ∪ B.filter (· ≠ 0)) (by
    intro c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.1 hc
      exact sub_ne_zero.2 (Finset.mem_offDiag.1 hπ).2.2.symm
    · exact (Finset.mem_filter.1 hc).2)
  refine ⟨a0, ha0, fun b hb π hπ w => ?_⟩
  have hS2 := hS L Ω t ht b
  have hab2 := hab b hb
  obtain ⟨h1, h2, hNe⟩ := Finset.mem_offDiag.1 hπ
  have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hNe)
  have hbc : b.1 (π.2 - π.1) = 1 := hab2 _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨π, hπ, rfl⟩))
  have hba : b.1 π.1 ≤ 1 := by
    by_cases h0 : π.1 = 0
    · simp [h0]
    · exact (hab2 _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h0⟩))).le
  have hc' : algebraMap Ω F (π.2 - π.1) ≠ 0 := (_root_.map_ne_zero _).2 hc
  constructor
  · intro hw
    have := ((hG L Ω F b.1 hS2 w (normalizedCoordinate2 x π.1 π.2)).2 hw).2.2.2 (π.2 - π.1) π.1 hbc hba
    have e : algebraMap Ω F (π.2 - π.1) * normalizedCoordinate2 x π.1 π.2 + algebraMap Ω F π.1 = x := by
      simp only [normalizedCoordinate2]
      field_simp
      ring
    rwa [e] at this
  · intro hw
    have := ((hG L Ω F b.1 hS2 w x).2 hw).2.2.2 (π.2 - π.1)⁻¹ (-π.1 / (π.2 - π.1))
      (by rw [map_inv₀, hbc, inv_one]) (by rw [map_div₀, Valuation.map_neg, hbc, div_one]; exact hba)
    have e : algebraMap Ω F (π.2 - π.1)⁻¹ * x + algebraMap Ω F (-π.1 / (π.2 - π.1)) = normalizedCoordinate2 x π.1 π.2 := by
      simp only [normalizedCoordinate2, map_inv₀, map_div₀, map_neg]
      field_simp
      ring
    rwa [e] at this

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
