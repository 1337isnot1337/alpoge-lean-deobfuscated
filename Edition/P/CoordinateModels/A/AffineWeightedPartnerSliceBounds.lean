/- Reading edition
For affine weighted systems, places shifted and weighted threshold subspaces between base
and main subspaces, compares partner maps with slice spaces, and bounds dimension gains by
Gaussian slice measures, uniformly for small ε.
-/

module

public import P.CoordinateModels.T.TruncatedSliceDimensionEstimates
import P.CoordinateModels.W.WeightedRegionComparison

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}


namespace AffineWeightedSystem
variable (S : AffineWeightedSystem dep)
theorem shift_constraint_bounds (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.X.CoordPolynomial S.P ≤ S.translatedThresholdSub z T θ ∧ S.translatedThresholdSub z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.exceptional_le_main⟩
theorem weight_constraint_bounds (ω : ι → ℝ≥0) (γ : ℝ) : S.X.CoordPolynomial S.P ≤ S.weightedThresholdSub ω γ ∧ S.weightedThresholdSub ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.exceptional_le_main⟩
theorem mapVector_le_slice_of_image_le {t C₀} (h : S.GeneralPosition2 t C₀) (φ : WittPolynomials.CoordPolynomial (PrimeFieldClosure2 S.p) dep)
    {Z : S.Ω.Sub Unit} (hDataZ : S.X.CoordPolynomial S.P ≤ Z)
    (hφ : (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.leadingCoefficientSpace t).mapVector (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.blockRelationSpace t Z := by
  have hk : φ - ∑ a, S.h.bas.equivFun (S.h.π S.P.N φ) a • MvPolynomial.monomial a.1 1 ∈
      LinearMap.ker (S.h.π S.P.N) := by
    simp only [LinearMap.mem_ker, map_sub, map_sum, map_smul, ← S.h.bas_eq_proj_monomial,
      S.h.bas.sum_equivFun, sub_self]
  rw [S.h.dist.ker _ S.size_le_prime] at hk
  exact WeightedRegionComparison.map_vector_le_of_mem ((Submodule.sub_mem_iff_right _
    (show φ ∈ WeightedRegionComparison.polysMappingInto S t (S.m.lift Z) from hφ)).1
    ((show (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ _) ≤ _ from WeightedRegionComparison.low_degree_le_maps_into_core h hk).trans
      (S.m.mono hDataZ)))
private theorem partner_map_le_slice {t C₀} (h : S.GeneralPosition2 t C₀)
    {U : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.CoordPolynomial (PrimeFieldClosure2 S.p) dep)}
    {Z : S.Ω.Sub Unit} (hDataZ : S.X.CoordPolynomial S.P ≤ Z) (hU : U ≤ WeightedRegionComparison.polysMappingInto S t (S.m.lift Z)) :
    S.partner t (U.map (S.h.π S.P.N)) ≤ S.blockRelationSpace t Z :=
  vectorTimesRow_le_iff.2 <| by rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩; exact S.mapVector_le_slice_of_image_le h φ hDataZ (hU hφ)
theorem shifted_partner_le_slice {t C₀} (h : S.GeneralPosition2 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.partner t (S.translatedWeightAnnihilator z T (θ - 3 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)) ≤
      S.blockRelationSpace t (S.translatedThresholdSub z T θ) := by
  rw [AffineWeightedSystem.translatedWeightAnnihilator, ← S.h.dist.projMap2 _ S.size_le_prime]
  exact S.partner_map_le_slice h (S.shift_constraint_bounds z T θ).1 (WeightedRegionComparison.shifted_low_weight_le_maps_into h z T θ)
theorem weighted_partner_le_slice {t C₀} (h : S.GeneralPosition2 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    S.partner t (S.lowerWeightAnnihilator ω γ) ≤ S.blockRelationSpace t (S.weightedThresholdSub ω γ) := by
  rw [AffineWeightedSystem.lowerWeightAnnihilator, ← S.h.dist.eventually_low_gap_top _ S.size_le_prime (fun l => ω l) fun l => (ω l).coe_nonneg]
  exact S.partner_map_le_slice h (S.weight_constraint_bounds ω γ).1 (WeightedRegionComparison.high_weight_le_maps_into h ω γ)
theorem shift_dim_gain_le_measure (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    size2 (S.translatedThresholdSub z T θ) - size2 (S.X.CoordPolynomial S.P) ≤ (coordinateFamily (coordLevel dep) S.κ).real
      (S.P.secondCoordSlice (weightedSimplex (fun β => ratIndicator (four_point_height_bound dep T) β)
        (θ + Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) S.P.N)) :=
  WeightedRegionComparison.dim_indicator_level_gap_le S.X S.P (by linarith [S.eight_le_delta]) (fun β => z β.1.1) (four_point_height_bound dep T) θ
theorem weight_dim_gain_le_sub_measure (ω : ι → ℝ≥0) (γ : ℝ) : size2 (S.weightedThresholdSub ω γ) - size2 (S.X.CoordPolynomial S.P) ≤
    S.X.relativeMass S.P - (coordinateFamily (coordLevel dep) S.κ).real (S.P.secondCoordSlice (weightedSimplex (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  WeightedRegionComparison.dim_second_level_gap_le S.X S.P (fun β => ω β.1.1) γ
end AffineWeightedSystem
theorem uniform_shift_partner_dist (dep : ι → ℕ) (C₀ : ℝ) : UniformForSmallEpsilon dep fun S C => ∀ t, S.GeneralPosition2 t C₀ → ∀ z T θ,
    (four_point_height_bound dep T).Nonempty →
    ValuedLattice.dist2 (S.blockRelationSpace t (S.translatedThresholdSub z T θ)) (S.partner t (S.translatedWeightAnnihilator z T θ)) ≤ C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hc⟩ := uniform_slice_dim_error dep C₀
  obtain ⟨C₂, hC₂, hCTwoBound⟩ := WeightedRegionComparison.exists_enlarged_region_mass_le dep
  obtain ⟨C₃, hCPos8, count⟩ := WeightedRegionComparison.exists_count_mul_dim_le_mass dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittPolynomials.CoordIndex dep) + C₂ + C₃ + 4 * |C₀|, ε₁, by positivity,
    hε₁, fun S hS t ht z T θ hT => ?_⟩
  have h0 := Nat.cast_nonneg (α := ℝ) (Fintype.card (WittPolynomials.CoordIndex dep))
  have hb := le_mul_of_one_le_right h0 (show 1 ≤ S.P.Δ by linarith [S.eight_le_delta])
  have wt := WeightedRegionComparison.admissible_indicator_of_nonempty hT
  obtain ⟨θ', hThetaEq⟩ : ∃ θ', θ' = θ - 3 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ := ⟨_, rfl⟩
  have low := S.shifted_partner_le_slice ht z T θ
  rw [← hThetaEq] at low
  have e1 := valDist_of_le low
  have e2 := (ValuedLattice.valDist_comm _ _).trans (valDist_of_le (WeightedRegionComparison.partner_mono S t
    (WeightedRegionComparison.weighted_dual_mono S z T (show θ' ≤ θ by linarith))))
  rw [WeightedRegionComparison.dim_tensor_eq_finrank_mul, WeightedRegionComparison.finrank_weighted_dual_eq_count] at e1
  rw [WeightedRegionComparison.dim_tensor_eq_finrank_mul, WeightedRegionComparison.dim_tensor_eq_finrank_mul, WeightedRegionComparison.finrank_weighted_dual_eq_count,
    WeightedRegionComparison.finrank_weighted_dual_eq_count] at e2
  have m : WeightedRegionComparison.weightedVolume S (fun β => ratIndicator (four_point_height_bound dep T) β)
      (θ + Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) S.P.N ≤ _ :=
    (WeightedRegionComparison.region_mass_mono S _ (by linarith) (by linarith)).trans (hCTwoBound S _ θ' wt)
  linarith [ValuedLattice.valDist_triangle (S.blockRelationSpace t (S.translatedThresholdSub z T θ)) (S.partner t (S.translatedWeightAnnihilator z T θ'))
      (S.partner t (S.translatedWeightAnnihilator z T θ)),
    abs_le.1 (hc S hS t ht _ (S.shift_constraint_bounds z T θ).1 (S.shift_constraint_bounds z T θ).2), S.shift_dim_gain_le_measure z T θ,
    abs_le.1 (WeightedRegionComparison.measure_real_near_const_density S (fun β => ratIndicator (four_point_height_bound dep T) β)
      (θ + Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)),
    WeightedRegionComparison.region_mass_le_count_mul_dim ht wt θ', count S t ht _ θ θ' wt (by linarith)]
theorem uniform_weight_partner_dist (dep : ι → ℕ) (C₀ : ℝ) : UniformForSmallEpsilon dep fun S C => ∀ t, S.GeneralPosition2 t C₀ →
    ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WittPolynomials.CoordIndex dep, 1 / 2 ≤ ω β.1.1) →
    ValuedLattice.dist2 (S.blockRelationSpace t (S.weightedThresholdSub ω γ)) (S.partner t (S.lowerWeightAnnihilator ω γ)) ≤ C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hc⟩ := uniform_slice_dim_error dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, tot⟩ := total_layout_size_le dep C₀
  obtain ⟨C₃, hCPos8, count⟩ := WeightedRegionComparison.exists_count_mul_dim_le_mass dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittPolynomials.CoordIndex dep) + C₂ + C₃, min ε₁ ε₂, by positivity,
    lt_min hε₁ hε₂, fun S hS t ht ω γ hω hβ => ?_⟩
  obtain ⟨β, hβ⟩ := hβ
  have h1 : (1 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) :=
    Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨β⟩)
  have hb := le_mul_of_one_le_right (zero_le_one.trans h1) (show 1 ≤ S.P.Δ by linarith [S.eight_le_delta])
  have wt : WeightedRegionComparison.LaurentPoly fun β : WittPolynomials.CoordIndex dep => (ω β.1.1 : ℝ) :=
    ⟨fun _ => ⟨(ω _).coe_nonneg, by exact_mod_cast hω _⟩, β, by exact_mod_cast hβ⟩
  rw [valDist_of_le (S.weighted_partner_le_slice ht ω γ), WeightedRegionComparison.dim_tensor_eq_finrank_mul]
  linarith [abs_le.1 (hc S (hS.trans (min_le_left ..)) t ht _ (S.weight_constraint_bounds ω γ).1
      (S.weight_constraint_bounds ω γ).2), S.weight_dim_gain_le_sub_measure ω γ,
    abs_le.1 (WeightedRegionComparison.measure_real_near_const_density S (fun β => ω β.1.1) (γ - 1)),
    abs_le.1 (tot S (hS.trans (min_le_right ..)) t ht), count S t ht _ γ (γ - 1) wt (by linarith),
    mul_le_mul_of_nonneg_right (WeightedRegionComparison.card_le_finrank_add_count S ω γ) (dim_nonneg (S.leadingCoefficientSpace t))]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
