/- Reading edition
Uses partner-in-slice inclusions and measure bounds to prove UniformForSmallEpsilon
C*ε*relativeMass bounds on dist2 between blockRelationSpace and partner on
GoodDegreeBlock for nonempty coordinatesOverSlots and weights ω ≤ 1 with an entry ≥ 1/2.
-/

module

public import P.CoordinateModels.A.AffineSliceDimensionEstimates
import P.CoordinateModels.R.RegionMassVersusLatticeCount

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem dep)
theorem shift_constraint_bounds (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.exceptionalCell S.P ≤ S.translatedThresholdSub z T θ ∧ S.translatedThresholdSub z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.exceptional_le_main⟩
theorem weight_constraint_bounds (ω : ι → ℝ≥0) (γ : ℝ) : S.X.exceptionalCell S.P ≤ S.weightedThresholdSub ω γ ∧ S.weightedThresholdSub ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.exceptional_le_main⟩
theorem mapVector_le_slice_of_image_le {t C₀} (h : S.GoodDegreeBlock t C₀) (φ : WittPolynomials.CoordPolynomial (PrimeFieldClosure2 S.p) dep) {Z : S.Ω.Sub Unit} (hDataZ : S.X.exceptionalCell S.P ≤ Z)
    (hφ : (S.degreeBlockSubspace t).mapEnd (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.degreeBlockSubspace t).mapVector (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.blockRelationSpace t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have hProjectionSumEq : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.basisMonomial]
    exact S.h.bas.sum_equivFun _
  have hResidualMapsToExceptional : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ WeightedRegionComparison.polysMappingInto S t (S.m.lift (S.X.exceptionalCell S.P)) := by
    refine WeightedRegionComparison.high_weight_le_maps_into_exceptional h ((S.h.dist.ker _ S.size_le_prime).le ?_)
    rw [LinearMap.mem_ker, map_sub, hProjectionSumEq, sub_self]
  have hSubSumMem : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ WeightedRegionComparison.polysMappingInto S t (S.m.lift Z) := le_trans hResidualMapsToExceptional (S.m.mono hDataZ)
  exact WeightedRegionComparison.map_vector_le_of_mem (((WeightedRegionComparison.polysMappingInto S t (S.m.lift Z)).sub_mem_iff_right hφ).1 hSubSumMem)
private theorem partner_map_le_slice {t C₀} (h : S.GoodDegreeBlock t C₀) {U : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.CoordPolynomial (PrimeFieldClosure2 S.p) dep)}
    {Z : S.Ω.Sub Unit} (hDataZ : S.X.exceptionalCell S.P ≤ Z) (hU : U ≤ WeightedRegionComparison.polysMappingInto S t (S.m.lift Z)) :
    S.partner t (U.map (S.h.π S.P.N)) ≤ S.blockRelationSpace t Z := by
  refine tensorSpan2_le_iff.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.mapVector_le_slice_of_image_le h φ hDataZ (hU hφ)
theorem shifted_partner_le_slice {t C₀} (h : S.GoodDegreeBlock t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.partner t (S.translatedWeightAnnihilator z T (θ - 3 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)) ≤ S.blockRelationSpace t (S.translatedThresholdSub z T θ) := by
  rw [translatedWeightAnnihilator, ← S.h.dist.map_mul_dualWeightLE_eq_annihilator _ S.size_le_prime]
  exact S.partner_map_le_slice h (S.shift_constraint_bounds z T θ).1 (WeightedRegionComparison.shifted_low_weight_le_maps_into h z T θ)
theorem weighted_partner_le_slice {t C₀} (h : S.GoodDegreeBlock t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.partner t (S.lowerWeightAnnihilator ω γ) ≤ S.blockRelationSpace t (S.weightedThresholdSub ω γ) := by
  rw [lowerWeightAnnihilator, ← S.h.dist.map_dualWeightGE_eq_annihilator _ S.size_le_prime _ fun l => (ω l).coe_nonneg]
  exact S.partner_map_le_slice h (S.weight_constraint_bounds ω γ).1 (WeightedRegionComparison.high_weight_le_maps_into h ω γ)
theorem shift_dim_gain_le_measure (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : relativeDimension (S.translatedThresholdSub z T θ) - relativeDimension (S.X.exceptionalCell S.P) ≤ (gaussianProductMeasure (coordLevel dep) S.κ).real
    (S.P.secondCoordSlice (weightedSimplex (fun β => finsetIndicator (coordinatesOverSlots dep T) β) (θ + Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) S.P.N)) :=
  WeightedRegionComparison.dim_indicator_level_gap_le S.X S.P (by linarith [S.eight_le_delta]) _ _ θ
theorem weight_dim_gain_le_sub_measure (ω : ι → ℝ≥0) (γ : ℝ) : relativeDimension (S.weightedThresholdSub ω γ) - relativeDimension (S.X.exceptionalCell S.P) ≤
    S.X.relativeMass S.P - (gaussianProductMeasure (coordLevel dep) S.κ).real (S.P.secondCoordSlice (weightedSimplex (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  WeightedRegionComparison.dim_second_level_gap_le S.X S.P _ γ
end AffineWeightedSystem
theorem uniform_shift_partner_dist (dep : ι → ℕ) (C₀ : ℝ) : UniformForSmallEpsilon dep fun S C => ∀ t, S.GoodDegreeBlock t C₀ → ∀ z T θ, (coordinatesOverSlots dep T).Nonempty →
    ValuedLattice.dist2 (S.blockRelationSpace t (S.translatedThresholdSub z T θ)) (S.partner t (S.translatedWeightAnnihilator z T θ)) ≤ C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, hSliceDimErr⟩ := uniform_slice_dim_error dep C₀
  obtain ⟨C₂, hC₂, hCTwoBound⟩ := WeightedRegionComparison.exists_enlarged_region_mass_le dep
  obtain ⟨C₃, hCThreePos, count⟩ := WeightedRegionComparison.exists_count_mul_dim_le_mass dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittPolynomials.CoordIndex dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := WeightedRegionComparison.admissible_indicator_of_nonempty hT
  have wide : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ with hThetaCondition
  have below := S.shifted_partner_le_slice h z T θ
  have hPartnerMono := WeightedRegionComparison.partner_mono S t (WeightedRegionComparison.weighted_dual_mono S z T (show θ' ≤ θ by linarith))
  have hDistTriangle := ValuedLattice.valDist_triangle (S.blockRelationSpace t (S.translatedThresholdSub z T θ)) (S.partner t (S.translatedWeightAnnihilator z T θ')) (S.partner t (S.translatedWeightAnnihilator z T θ))
  rw [ValuedLattice.valDist_comm _ (S.partner t (S.translatedWeightAnnihilator z T θ')), ValuedLattice.valDist_of_le below, ValuedLattice.valDist_of_le hPartnerMono] at hDistTriangle
  simp only [val_eq_dim, WeightedRegionComparison.dim_tensor_eq_finrank_mul, WeightedRegionComparison.finrank_weighted_dual_eq_count] at hDistTriangle
  have len := (abs_le.1 (hSliceDimErr S hε t h _ (S.shift_constraint_bounds z T θ).1 (S.shift_constraint_bounds z T θ).2)).2
  have hShiftDimGain := S.shift_dim_gain_le_measure z T θ
  have flat := (abs_le.1 (WeightedRegionComparison.measure_real_near_const_density S (fun β => finsetIndicator (coordinatesOverSlots dep T) β) (θ + Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ))).2
  have cut := (WeightedRegionComparison.region_mass_mono S _ (c := θ + Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (hCTwoBound S _ θ' hτ)
  have low := WeightedRegionComparison.region_mass_le_count_mul_dim h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
theorem uniform_weight_partner_dist (dep : ι → ℕ) (C₀ : ℝ) : UniformForSmallEpsilon dep fun S C => ∀ t, S.GoodDegreeBlock t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WittPolynomials.CoordIndex dep, 1 / 2 ≤ ω β.1.1) →
    ValuedLattice.dist2 (S.blockRelationSpace t (S.weightedThresholdSub ω γ)) (S.partner t (S.lowerWeightAnnihilator ω γ)) ≤ C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hSliceDimErr⟩ := uniform_slice_dim_error dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := uniform_total_block_dim_error dep C₀
  obtain ⟨C₃, hCThreePos, count⟩ := WeightedRegionComparison.exists_count_mul_dim_le_mass dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittPolynomials.CoordIndex dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω hExistsHalfWeight => ?_⟩
  have hτ : WeightedRegionComparison.IsAdmissibleWeight fun β : WittPolynomials.CoordIndex dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, hExistsHalfWeight.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨hExistsHalfWeight.choose⟩)
  rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (S.weighted_partner_le_slice h ω γ), val_eq_dim, val_eq_dim, WeightedRegionComparison.dim_tensor_eq_finrank_mul]
  have len := (abs_le.1 (hSliceDimErr S (hε.trans (min_le_left _ _)) t h _ (S.weight_constraint_bounds ω γ).1 (S.weight_constraint_bounds ω γ).2)).2
  have hWeightDimGain := S.weight_dim_gain_le_sub_measure ω γ
  have flat := (abs_le.1 (WeightedRegionComparison.measure_real_near_const_density S (fun β => ω β.1.1) (γ - 1))).1
  have hLowerBound := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (WeightedRegionComparison.card_le_finrank_add_count S ω γ) (CompleteValuedLattice.val_nonneg (S.degreeBlockSubspace t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [val_eq_dim] at dim
  linarith

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
