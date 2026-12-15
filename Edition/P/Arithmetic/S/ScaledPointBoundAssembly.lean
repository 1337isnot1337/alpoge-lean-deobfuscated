/- Reading edition
Records nonnegativity of field constants and heights and monotonicity of auxiliary
polynomial bounds, then combines several estimates into the scaled point bound statement.
-/

import P.Arithmetic.S.ScaledLevelEstimateComponents

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformExplicitBoundsForm (FieldInequalityAt height2 HasBoundedMatchedGenerators)
open StatementData (ht)
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative (add_two_le_growth growth_le_forward_growth size_mono25)

private theorem fieldHeightConst_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ ArithmeticCore.NumberFields.fieldConstant2 F := by
  unfold ArithmeticCore.NumberFields.fieldConstant2 ArithmeticCore.NumberFields.logRootDiscriminant
  have hd : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hn : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  linarith [Real.log_nonneg hn, div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))]

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (u : F) : 0 ≤ ht u :=
  div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)

private theorem has_small_aux_polynomial_mono4 {ι F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {t : ι → F}
    (he : e ≤ e') (hR : R ≤ R') (h : HasBoundedRelation e R t) : HasBoundedRelation e' R' t := by
  obtain ⟨P, hP, hd, hc, hz⟩ := h
  exact ⟨P, hP, hd.trans he, fun α => (hc α).trans hR, hz⟩

private theorem one_le_height2 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤ height2 c := by
  unfold ArithmeticCore.UniformExplicitBoundsForm.height2
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg (c k)]

theorem rounding_balance_identity : ScaledLevelEstimates := by
  intro hRefinement hSE hSLe7 hBAux7 _ hT hSBasic hApproximation a G G' hStep17 hDichotomy hGinW hScale hSumAux2 F _ _ σ _ _ r 𝓛 c₀ g x V A ha hρ hsize hApprox
  choose ρ hρ using hρ
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hOneLeH : 1 ≤ height2 c₀ := one_le_height2 c₀
  have he₀ : 0 ≤ ArithmeticCore.NumberFields.fieldConstant2 F := fieldHeightConst_nonneg F
  have hgg : G g ≤ G' g := growth_le_forward_growth hStep17 g
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hGRealNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  rcases hDichotomy F σ r 𝓛 c₀ g x V A ρ ha' hρ hsize hApprox with hrel | ⟨γ, _, 𝒮, c, ϑ, hSizeAux5, hc, hValEq14, hreg, hCoord,
    hq, hCoordAux7, hlast⟩
  · refine Or.inr (Or.inl (has_small_aux_polynomial_mono4 hgg ?_ hrel))
    exact (hBAux7 a G G' hStep17 g (card σ) r 𝓛.s (height2 c₀) _ 0 hs ha hOneLeH he₀ le_rfl
      (mul_nonneg hGRealNonneg (mul_nonneg hGRealNonneg (by linarith)))).2.2
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  have h1 : G g ≤ G (G g) := by have := add_two_le_growth hStep17.1 (G g); omega
  obtain ⟨ι, κ, _, _, Y, hι, hTotalBound, hY⟩ := hScale γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl
    (size_mono25 𝒮 ρ h1 hSizeAux5)
  rcases hSE hT a G G' hStep17 hGinW hSumAux2 F γ σ ι κ 𝓛.s r g 𝓛.e 𝒮 ρ c ϑ x Y ha' hSizeAux5 hValEq14 hreg hCoord hι hTotalBound
      (fun S _ _ c z q t₀ hRatePos hw => (hY S c).1 z q t₀ hRatePos hw) with hErrorBound3 | hSolution
  · exact Or.inl hErrorBound3
  obtain ⟨E, _, _, _, wittVarsMapped, z, q, t₀, hRatePos, hw, hdeg, hcard, hESize, hzy, hEvalY⟩ :=
    hSLe7 hSBasic F γ σ ι κ 𝓛.s r (G (G g)) (G (G (G g))) 𝒮 ρ c Y hι hTotalBound (fun S _ _ c y hy => (hY S c).2 y hy) hSolution
  set S : ℝ := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ht_nonneg (c j)
  have hSumBound2 : S ≤ G g * (G g * height2 c₀) := by
    calc S ≤ ∑ _j : γ, (G g * height2 c₀) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * height2 c₀) := by simp
      _ ≤ G g * (G g * height2 c₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hSizeAux5.1) (mul_nonneg hGRealNonneg (by linarith))
  obtain ⟨auxWitness, hWitnessSpec7, hCardLe18⟩ := hBAux7 a G G' hStep17 g (card σ) r 𝓛.s (height2 c₀) _ S hs ha hOneLeH he₀ hS0 hSumBound2
  have hEraseSumLe : 1 ≤ Nullstellensatz2.certificateBound (G (G (G g))) (G (G (G g))) := by
    unfold Nullstellensatz2.certificateBound
    exact Nat.one_le_pow _ _ (by omega)
  have hh : (1 : ℝ) ≤ (Nullstellensatz2.certificateBound (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) := by
    have : (1 : ℝ) ≤ (Nullstellensatz2.certificateBound (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast hEraseSumLe)
    nlinarith
  obtain ⟨z', hApproxPoint, hDSpanBot, hApproxReg⟩ := hApproximation F γ σ E 𝓛.s r (G (G g)) (scaledLevelDegreeBound G g (card σ) r 𝓛.s) 𝒮 ρ c _ wittVarsMapped
    z q t₀ hRatePos hw (hdeg.trans (by unfold scaledLevelDegreeBound; omega)) (hcard.trans (by unfold scaledLevelDegreeBound; omega))
    (by unfold scaledLevelDegreeBound; omega) hh hESize hzy hEvalY
  have hLambdaLe : 0 ≤ scaledLevelHeightBound G g (card σ) r 𝓛.s S (ArithmeticCore.NumberFields.fieldConstant2 F) := by
    unfold scaledLevelHeightBound
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (by linarith)) he₀)
  rcases hlast E z' t₀ hRatePos (scaledLevelHeightBound G g (card σ) r 𝓛.s S (ArithmeticCore.NumberFields.fieldConstant2 F)) hApproxPoint hw.2.1
      hDSpanBot with hrel | hSpan
  · exact Or.inr (Or.inl (has_small_aux_polynomial_mono4 hgg hWitnessSpec7 hrel))
  refine Or.inr (Or.inr ?_)
  exact hRefinement a G G' hStep17 F γ σ r g 𝓛 c₀ x V A ha hApprox ρ hρ 𝒮 c t ϑ _ _ rfl hSizeAux5 hLambdaLe auxWitness
    (fun k => (hc k).trans hCardLe18) hreg hCoord hq hCoordAux7 z' hApproxPoint hSpan (hApproxReg t ϑ hreg)

end ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
