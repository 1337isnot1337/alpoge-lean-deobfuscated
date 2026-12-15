/- Reading edition
Shows that the auxiliary cell bound holds for all sufficiently large parameters, obtaining
the threshold from a height lower bound in the truncation lemmas.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.E.EventualBoxDefectLowerBound
public import P.AuxiliaryBounds.G.GeneratedApproximantsAndPolarCorrections
public import P.AuxiliaryBounds.S.SupportedLocalFixedDecomposition
public import P.ZeroEstimates.P.PenalizedApproximateMinimizer
public import P.AuxiliaryBounds.D.DyadicTruncationHeightDescent

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem exists_auxCellBound : ∃ c : ℝ, ∀ supportedSet ≥ c, h.auxCellBound supportedSet := by
  obtain ⟨C, hC⟩ := TruncationLemmas.exists_height_lower_bound h
  refine ⟨C, fun supportedSet hWeight => ?_⟩
  intro S₀ R B κ δ J I' hSZero hOneLeMul hBound hB hUnionDisjoint hR hB0 hκ hKappaLe hδ hDeltaLeKappa
  have hs : 0 < (B + 3) / κ := div_pos (by linarith) hκ
  have hThreeLeDiv : 3 ≤ (B + 3) / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have hκs : κ * ((B + 3) / κ) = B + 3 := by field_simp
  have hinv : κ / (B + 3) = 1 / ((B + 3) / κ) := by rw [one_div_div]
  have hRadiusCondition : GridBounded S₀ δ (R + 1) := by
    obtain ⟨h1, h2, h3⟩ := hOneLeMul
    refine ⟨h1, ?_, fun a ha => h3 a (by linarith)⟩
    exact top_le_iff.1 (h2 ▸ S₀.anti (by linarith))
  obtain ⟨cellAssignment, ⟨hJPrime, hIPrime, K, hK, hKI⟩, hCellCover, hCellBound, hMin⟩ :=
    TruncationLemmas.exists_penalized_approx_minimizer
      {u : h.W.M.F | h.isFiniteBasic u ∧ GridBounded u δ (R + 1) ∧ ∃ K : Finset CoordSlot, PrimeCoordinates.SupportedOn K u ∧ Disjoint K I'}
      h.negativeDegreeIntegral (fun u hu => h.height_nonneg30 hu.1) ⟨hSZero, hRadiusCondition, J, hBound, hUnionDisjoint.symm⟩ hB hs
  refine ⟨cellAssignment, hJPrime, hIPrime, ⟨K, hK, hKI⟩, ?_, hCellCover, fun x hx hxm hxI hx0 => ?_⟩
  · have hd : dist cellAssignment S₀ * ((B + 3) / κ) ≤ κ * ((B + 3) / κ) := by
      rw [hκs]
      nlinarith [dist_nonneg (x := cellAssignment) (y := S₀)]
    exact le_of_mul_le_mul_right hd hs
  · have := hC cellAssignment R ((B + 3) / κ) δ K I' hJPrime hIPrime hK hKI hR hThreeLeDiv hδ (hinv ▸ hDeltaLeKappa)
      (fun u hu1 hu2 hu3 => hMin u ⟨hu1, hu2, hu3⟩) x hx hxm hxI (hinv ▸ hx0)
    have hl : 0 ≤ R * Real.log (2 * R / δ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_right hWeight hl
    nlinarith

end LocalExpansionData

end ZeroEstimates.Field
