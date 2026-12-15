/- Reading edition
Shows that partition elements and their weighted box sums have zero first moment, computes
entropy for nondegenerate variables, and proves Gram orthogonality across independent
coordinates.
-/

module
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.AuxiliaryBounds.B.BalancedMapsAndIndependence
public import P.AuxiliaryBounds.C.ConeHeightCenteringLemmas
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.C.ConeLiftIntersectionDimension
public import P.AuxiliaryBounds.T.ThreePointChartDataAtSix

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem center_eq_self_of_firstMoment_zero {A : ArithmeticModel} {y : A.M.F} (h : y.mean2 = 0) : y.center2 = y := by
  have h1 := ZeroEstimates.dist_centered_self y
  rw [h, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem firstMoment_partitionElement {K : Type} [Field K] (W : EquivariantModel K) {Γ : Type} {Z : SampleDomain → Γ} (h : Loc Z) :
    (partitionValue W Z).mean2 = 0 :=
  (W.degree_norm_embed (partitionPath_isAdapted h)).1

theorem firstMoment_mixRows {A : ArithmeticModel} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, SampleDomain → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (mixRows A.toEquivariantModel Z t).mean2 = 0 := by
  unfold mixRows
  rw [ZeroEstimates.firstMoment_finsetBoxSum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Filtration2.degree_smul, firstMoment_partitionElement A.toEquivariantModel (hL j), mul_zero]

theorem entropy_eq_log_card_of_uniform {Γ : Type} [Fintype Γ] {Z : SampleDomain → Γ} (h : Uniform2 Z) : H Z = Real.log (Fintype.card Γ) := by
  unfold H
  rw [finsum_eq_sum_of_fintype]
  simp only [h.2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | hpos
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hpos
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp

theorem gram_partition_comp_indep_eq_zero {K : Type} [Field K] (W : EquivariantModel K) {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, SampleDomain → Γ α} (hDataZ : mutuallyIndep Z) {β α : σ} (hNonzero : β ≠ α) {Δ : Type} (f : Γ β → Δ) :
    pairing2 (partitionValue W (f ∘ Z β)) (partitionValue W (Z α)) = 0 := by
  obtain ⟨g, I, hd, hLocalSpec⟩ := hDataZ.exists_injective_variable_code
  have hL : Loc (f ∘ Z β) := (hDataZ.1 β).comp f
  rw [← inner_smul_smul2 g, smul_partitionElement g hL, smul_partitionElement g (hDataZ.1 α)]
  have h1 : DependsOn (rename2 g (f ∘ Z β)) (I β : Set CoordSlot) := fun _ _ hxy => congrArg f (hLocalSpec β hxy)
  exact (partitionElement_pair_of_indep (indep_of_disjoint_supports h1 (hLocalSpec α) (hd hNonzero))).2

end ZeroEstimates
