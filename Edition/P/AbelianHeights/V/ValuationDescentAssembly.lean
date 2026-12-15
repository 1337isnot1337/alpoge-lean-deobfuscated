/- Reading edition
Combines adjoining a root of a uniformizer, descent of valuation values to the base, a
Hensel approximation polynomial and compositum base change to prove the main valuation
descent statement.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions
public import P.AbelianHeights.A.AdjoinUniformizerRootExtension
public import P.AbelianHeights.V.ValuesFromBaseFieldAssembly
public import P.AbelianHeights.H.HenselApproximatingPolynomial
public import P.AbelianHeights.C.CompositumPreservesTranscendenceBasis

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.SmoothFrameFromGaussValuation
open NumberField IsDedekindDomain Module
open scoped Nat

theorem of_sufficient_conditions2 (h1 : adjoinUniformizerRoot) (h2 : valuesFromBaseField) (h3 : henselApproxPolynomial)
    (h4 : compositumPreservesTranscBasis) : SmoothFrameFromGaussValuation := by
  intro hG hC
  unfold EventualSmoothFrameOfDegreeLtPrime EventualScaledSmoothFrame
  intro L K _ _ _ _ g δ l w u hl hLogAux hDeltaSpec halg hind hfin hHomogenize hProjStar
  obtain ⟨L', K', _, _, _, _, _, _, w', π, t, hcomp, hLiesOver, hPiNeZero, hPiValue, hValLePi, ht, hgen⟩ :=
    h1 L K w δ ! (Nat.factorial_pos δ) halg
  obtain ⟨hIndep, hFinite, hDegBound⟩ := h4 L K L' K' g δ u hcomp hind hfin hHomogenize
  haveI := hFinite
  obtain ⟨O, hOSpec, hres, hrank⟩ :=
    hG L' K' g (algebraMap K K' ∘ u) w' hIndep (Algebra.IsAlgebraic.of_finite _ _)
  have hStep := h2 L K L' K' g δ l w w' u π t O hl hLogAux hDeltaSpec hfin hHomogenize hcomp hLiesOver hPiNeZero hPiValue hValLePi ht hgen
    hOSpec hres hrank
  have hValLLtOne : O.valuation (l : K') < 1 := by
    have hw : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 hLogAux
    have hw' : w'.valuation L' (l : L') < 1 := by
      simpa using (hLiesOver (l : L)).2 hw
    have hmem : (l : K') ∈ O := by
      simpa using (hres (l : L')).2 hw'.le
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hmem) fun h1 => ?_
    have hLNeZero : (l : L') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    have hinv : algebraMap L' K' (l : L')⁻¹ ∈ O := by
      rw [map_inv₀, ← O.valuation_le_one_iff, map_inv₀, map_natCast, h1, inv_one]
    have h2 := (hres _).1 hinv
    rw [map_inv₀] at h2
    have h3 :=
      one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hLNeZero, hw'⟩
    exact absurd h2 (not_le.2 h3)
  have hsep := h3 L' K' (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) O δ l hl hDeltaSpec hValLLtOne hFinite
    hDegBound
  obtain ⟨O', hOExt, hOProp⟩ := hC L' K' g w' O (algebraMap K K' ∘ u) hIndep hFinite hOSpec hStep hsep
  refine hProjStar L' K' w' hcomp hLiesOver ⟨0, O', fun _ => by simp, ?_⟩
  simp only [Pi.zero_apply, map_zero, sub_zero, Nat.cast_one, div_one]
  exact hOProp

end ArithmeticCore.AbelianHeights2.Neron2.SmoothFrameFromGaussValuation

namespace ArithmeticCore.AbelianHeights2.Neron2

public theorem valuation_descent_assembly_holds : SmoothFrameFromGaussValuation :=
  SmoothFrameFromGaussValuation.of_sufficient_conditions2 SmoothFrameFromGaussValuation.adjoin_uniformizer_root_holds SmoothFrameFromGaussValuation.values_from_base_field_holds SmoothFrameFromGaussValuation.hensel_approx_polynomial_holds
    SmoothFrameFromGaussValuation.compositum_preserves_transcendence_degree

end ArithmeticCore.AbelianHeights2.Neron2
