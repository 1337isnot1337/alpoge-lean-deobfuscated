/- Reading edition
Derives a height inequality outside a proper closed subset from the uniform atlas
inequality, with error proportional to one plus the logarithmic absolute discriminant.
-/

module
public import P.Arithmetic.F.FiniteDegreeSetHeightEstimate

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasMainInequalityReduction
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 Variety2

theorem uniform_height_bound_of_atlas (hL : ProductFormulaProperties) (hApprox : FiniteAtlasExistence) (hGrowth3 : BigDivisorIsBigBy) (hDual3 : DualBasisAndAlgebraicRelations)
    (hLinearSolution : KaehlerRankEqDim) (formHeight2 : DetPairingExists) (hHeight6 : AdjoinBoundedValues) (hWeil : LocalWeilEquationBound)
    (hBase8 : GenericProperClosedFacts) {G₀ : ℕ → ℕ} (hIteratedEstimate : AtlasCoordinateBound G₀) {G : ℕ → ℕ} (h : UniformAtlasInequality G) : uniformExceptionalLocalHeightBound := by
  intro k _ _ V K A p D hK hA hD ε hε
  obtain ⟨g, hg⟩ := finite_bddAbove hL hApprox hGrowth3 hDual3 hLinearSolution formHeight2 hHeight6 hWeil hBase8 hIteratedEstimate h k V K A p D hK hA hD ε hε
  obtain ⟨Z, hDataZ, hFamilyAux⟩ := hg {G g}
  refine ⟨Z, hDataZ, fun lK2 lA2 onePlusLogAbsDiscriminant hLMem2 hlAux hLD r => ?_⟩
  obtain ⟨C, hC⟩ := hFamilyAux lK2 lA2 onePlusLogAbsDiscriminant hLMem2 hlAux hLD
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j => ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have hDetNe6 : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have hGM : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d => G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le hDetNe6))
  have hLBound : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have key := hC F P hP (Finset.mem_singleton_self _) T j
  have hX : 0 ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) := by positivity
  have hSumLe : (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F ≤ M * (1 + L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hGM (by linarith))
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact hX
    · exact div_le_self hX (by exact_mod_cast h0)
  have hCBound2 : C ≤ max C 0 * (1 + L) :=
    (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (by linarith))
  calc _ ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F + ε * lA2.height2 P + C := key
    _ ≤ ε * lA2.height2 P + ((M : ℝ) + max C 0) * (1 + L) := by rw [add_mul]; linarith

end ArithmeticCore.Complete2.AtlasMainInequalityReduction
