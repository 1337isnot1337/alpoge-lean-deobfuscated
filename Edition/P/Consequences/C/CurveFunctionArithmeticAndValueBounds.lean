/- Reading edition
Uses point evaluation properties and comparisons between iterates of growth functions to
establish arithmetic and value bounds for functions on curve models.
-/

module
public import P.Consequences.E.ExceptionalPointsForHeightComparison

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData CurveHeightComparison

theorem function_arithmetic_and_value_bounds : PoleHeightBoundAssembly := by
  intro hV G G' hL F K _ _ _ _ P t y D g H hM hD hP hPointMem2
  obtain ⟨hG, hGG'⟩ := hL
  have mono : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    ((growth_closure_properties_hold G hG).2.2.2.1 i 99 g g hi le_rfl).trans (hGG' g)
  have monomialSeries : ∀ i, i ≤ 99 → (G^[i] g : ℝ) ≤ G' g := fun i hi => by exact_mod_cast mono i hi
  have hH : 0 ≤ H := (height_nonneg_and_coeff_ht_le P 0 0).1.trans hPointMem2
  refine ⟨(encard_irregular_places_le hV hG hM hP hD).trans (by exact_mod_cast mono 6 (by norm_num)), ?_⟩
  intro a b ha hb
  refine ⟨fun f hf => ?_, fun ha0 => ?_, fun hEvalNe => ?_⟩
  · rcases hf with rfl | rfl | rfl | rfl
    · exact degree_compatible_mono (represents_add hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact degree_compatible_mono (represents_real_smul hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact degree_compatible_mono (degree_compatible_inv2 hG hM hP hPointMem2 ha) (mono 4 (by norm_num))
        (by gcongr; simpa using mono 4 (by norm_num))
    · exact degree_compatible_mono (degree_compatible_derivation hG hM hP hPointMem2 hD ha) (mono 12 (by norm_num))
        (by gcongr; simpa using mono 12 (by norm_num))
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((encard_zero_or_large_height_le hV hG hM hP hPointMem2 ha ha0).trans (by exact_mod_cast mono 6 (by norm_num)))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      have : 0 ≤ 1 + H + ht (residueValue O t) + ht (residueValue O y) := by
        have := ht_nonneg4 (residueValue O t); have := ht_nonneg4 (residueValue O y); linarith
      exact mul_le_mul_of_nonneg_right (monomialSeries 6 (by norm_num)) this
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((encard_height_exceptions_le hV hG hM hP hPointMem2 ha hb hEvalNe).trans (by exact_mod_cast mono 20 (by norm_num)))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    have : 0 ≤ 1 + H + ht (residueValue O a) := by have := ht_nonneg4 (residueValue O a); linarith
    exact mul_le_mul_of_nonneg_right (monomialSeries 20 (by norm_num)) this

end ArithmeticResults.Curves2
