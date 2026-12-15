/- Reading edition
Chooses representatives with bounded coordinate heights and applies finiteness for bounded
number field elements to prove finiteness of bounded map height values.
-/

module
public import P.Arithmetic.M.MinimalConjugateExistence

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height Module

namespace FiniteBoundedMapHeightValues

variable {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]

theorem exists_rep_with_coord_height_le (v : ι → F) :
    ∃ w : ι → F, logHeight w = logHeight v ∧ ∀ q, logHeight₁ (w q) ≤ logHeight v := by
  by_cases hWitness : v = 0
  · subst hWitness
    refine ⟨0, rfl, fun q => ?_⟩
    simp [logHeight_zero]
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp hWitness
    refine ⟨(v p)⁻¹ • v, logHeight_smul_eq_logHeight v (inv_ne_zero hp), fun q => ?_⟩
    have hcomp : ![v q, v p] = v ∘ ![q, p] := by
      funext i
      fin_cases i <;> rfl
    calc logHeight₁ (((v p)⁻¹ • v) q) = logHeight₁ (v q / v p) := by
          simp [div_eq_inv_mul]
      _ = logHeight ![v q, v p] := logHeight₁_div_eq_logHeight _ _
      _ ≤ logHeight v := hcomp ▸ logHeight_comp_le _ v

theorem finite_log_height_values_le (B : ℝ) : {s : ℝ | s ≤ B ∧ ∃ v : ι → F, logHeight v = s}.Finite := by
  refine ((Set.Finite.pi' (t := fun _ : ι => {t : F | logHeight₁ t ≤ B})
    fun _ => finite_setOfPred_logHeight₁_le F B).image logHeight).subset ?_
  rintro s ⟨hs, v, rfl⟩
  obtain ⟨w, hw, hwq⟩ := exists_rep_with_coord_height_le v
  exact ⟨w, fun q => (hwq q).trans hs, hw⟩

end FiniteBoundedMapHeightValues

theorem finite_map_height_values_le : FiniteBoundedMapHeightValues := by
  intro F _ _ δ X
  refine ((FiniteBoundedMapHeightValues.finite_log_height_values_le (F := F) (ι := Fin 2 × Fin (δ + 1))
    (X - finrank ℚ F)).image (· + (finrank ℚ F : ℝ))).subset ?_
  rintro s ⟨hs, g, rfl⟩
  exact ⟨g.size - finrank ℚ F, ⟨by linarith, _, by unfold HomogeneousMap2.size; ring⟩, by ring⟩

end ArithmeticCore.UniformDegreeBound2
