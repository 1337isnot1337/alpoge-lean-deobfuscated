/- Reading edition
Derives from reduction error bounds a threshold constant beyond which the node reduction
bound holds at every larger parameter value.
-/

module
public import P.AuxiliaryBounds.G.GenericFiberFiniteness
public import P.AuxiliaryBounds.G.GenericFiberHeightAsStepSum
public import P.AuxiliaryBounds.G.GenericFiberReductionDistance
public import P.AuxiliaryBounds.R.ReductionErrorBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem exists_nodeReductionBound : ∃ c : ℝ, ∀ supportedSet ≥ c, h.nodeReductionBound supportedSet := by
  obtain ⟨c1, hc1, hConstBound⟩ := ReductionErrorBounds.exists_reduction_error_bound h
  refine ⟨2 * c1, fun supportedSet hParameterBound => ?_⟩
  intro k E p Hp hp hHp h1 h2
  obtain ⟨ε, hε⟩ := hConstBound E p Hp hp hHp h1 h2
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hTotalRadiusNonneg : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hSumNonneg : 0 ≤ ∑ v, h.negativeDegreeIntegral (E.z v) + ((E.degree2 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) +
      ((E.degree2 : ℝ) + 1) * Real.log Hp := by
    have a : 0 ≤ ∑ v, h.negativeDegreeIntegral (E.z v) := Finset.sum_nonneg fun v _ => h.height_nonneg30 (E.fin v)
    have b : 0 ≤ Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have c : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
    have : 0 ≤ ((E.degree2 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) := mul_nonneg (by positivity) b
    have : 0 ≤ ((E.degree2 : ℝ) + 1) * Real.log Hp := mul_nonneg (by positivity) c
    linarith
  have hTwiceRadiusMulLe : ((2 * E.degree2 : ℕ) : ℝ) * ReductionErrorBounds.scaledExpansionHeightBound h c1 E Hp ≤ h.nodeHeightBudget supportedSet E Hp := by
    unfold ReductionErrorBounds.scaledExpansionHeightBound LocalExpansionData.nodeHeightBudget
    set X := ∑ v, h.negativeDegreeIntegral (E.z v) + ((E.degree2 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) +
      ((E.degree2 : ℝ) + 1) * Real.log Hp
    have hc : 2 * c1 ≤ supportedSet := hParameterBound
    have hn : (0 : ℝ) ≤ ((E.degree2 : ℝ) + 1) ^ 2 * X := mul_nonneg (by positivity) hSumNonneg
    have hcast : ((2 * E.degree2 : ℕ) : ℝ) = 2 * (E.degree2 : ℝ) := by push_cast; ring
    rw [hcast]
    have h3 : 2 * (E.degree2 : ℝ) * (c1 * ((E.degree2 : ℝ) + 1) * X) ≤ 2 * c1 * (((E.degree2 : ℝ) + 1) ^ 2 * X) := by
      have := mul_nonneg (mul_nonneg hc1 (by positivity : (0 : ℝ) ≤ (E.degree2 : ℝ) + 1)) hSumNonneg
      nlinarith
    calc 2 * (E.degree2 : ℝ) * (c1 * ((E.degree2 : ℝ) + 1) * X) ≤ 2 * c1 * (((E.degree2 : ℝ) + 1) ^ 2 * X) := h3
      _ ≤ supportedSet * (((E.degree2 : ℝ) + 1) ^ 2 * X) := mul_le_mul_of_nonneg_right hc hn
      _ = supportedSet * ((E.degree2 : ℝ) + 1) ^ 2 * X := by ring
  have hP : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have e1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have e2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  refine ⟨ReductionErrorBounds.genericFiber_fin_of_ne_zero h E p hp, ?_, ?_⟩
  · rw [ReductionErrorBounds.height_generic_fiber_eq_step_sum h E hP]
    refine le_trans ?_ hTwiceRadiusMulLe
    calc ∑ j ∈ Finset.range (2 * E.degree2), -h.normalizedDegreeScore ((E.supportFiltration.eval2 ((p.1 : L), (p.2 : L))).step (E.degree2 - j))
        ≤ ∑ _j ∈ Finset.range (2 * E.degree2), ReductionErrorBounds.scaledExpansionHeightBound h c1 E Hp :=
          Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.1
      _ = ((2 * E.degree2 : ℕ) : ℝ) * ReductionErrorBounds.scaledExpansionHeightBound h c1 E Hp := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · refine ⟨fun q => ∑ j ∈ Finset.range (2 * E.degree2), ε j q,
      fun q => Finset.sum_nonneg fun j hj => (hε j (Finset.mem_range.1 hj)).1 q, fun s => ?_,
      fun q E' hE hq => ?_⟩
    · refine le_trans ?_ hTwiceRadiusMulLe
      calc ∑ q ∈ s, (∑ j ∈ Finset.range (2 * E.degree2), ε j q) * h.logPrimeWeight q
          = ∑ j ∈ Finset.range (2 * E.degree2), ∑ q ∈ s, ε j q * h.logPrimeWeight q := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
        _ ≤ ∑ _j ∈ Finset.range (2 * E.degree2), ReductionErrorBounds.scaledExpansionHeightBound h c1 E Hp :=
            Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.1 s
        _ = ((2 * E.degree2 : ℕ) : ℝ) * ReductionErrorBounds.scaledExpansionHeightBound h c1 E Hp := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · refine le_trans (ReductionErrorBounds.reduction_genericFiber_dist_sq_le h E p q E' hE hq) ?_
      have hFourRadiusNonneg : (0 : ℝ) ≤ 4 * E.degree2 := by positivity
      refine mul_le_mul_of_nonneg_left ?_ hFourRadiusNonneg
      exact Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.2 q E' hE hq

end LocalExpansionData

end ZeroEstimates.Field
