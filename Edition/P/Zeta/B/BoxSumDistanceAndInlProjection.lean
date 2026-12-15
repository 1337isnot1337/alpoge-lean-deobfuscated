/- Reading edition
Bounds the distance between iterated box sums by the sum of termwise distances in a
complete CAT(0) cone space, and shows nondegeneracy passes to the left-summand component
of a random input.
-/

module

public import P.Zeta.S.SeedAndBlockOutputSplit
public import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ReflectedProfiles

theorem dist_foldr_box_le_sum_dist4 {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_finset_box_sum_le_sum_dist16 {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (s : Finset σ) (u v : σ → X) :
    dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  exact dist_foldr_box_le_sum_dist4 u v s.toList

theorem nondegenerate_sum_inl_component {α β Γ Φ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Γ]
    [Fintype Φ] (Z : SampleDomain → (α ⊕ β → Γ) × Φ) (hDataZ : Uniform2 Z) : Uniform2 fun o a => (Z o).1 (Sum.inl a) := by
  have h₁ := ZetaTheory.TransferCertificate.nondegenerate_comp_balanced ZetaTheory.TransferCertificate.fst_isBalanced Z hDataZ
  have h₂ := ZetaTheory.TransferCertificate.nondegenerate_comp_balanced (ZetaTheory.TransferCertificate.uniform_fibers_equiv (Equiv.sumArrowEquivProdArrow α β Γ)) _ h₁
  exact ZetaTheory.TransferCertificate.nondegenerate_comp_balanced ZetaTheory.TransferCertificate.fst_isBalanced _ h₂

end ReflectedProfiles

end ZetaTheory
