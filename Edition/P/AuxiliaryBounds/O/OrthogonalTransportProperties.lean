/- Reading edition
Shows that the orthogonal transport map is norm preserving and Gram nondecreasing, that
unit basis values have squared norm log p, and that transported lifts split into
cancelling components.
-/

module

public import P.AuxiliaryBounds.G.GrowthActionCompatibilityData
import P.AuxiliaryBounds.A.AdaptedExpansionsAndEventualGrowthGram

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (gram_eq_zero_of_on_adapted admissible_constant_translate)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}
variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}

namespace GrowthLiftData
variable (O : GrowthLiftData D η l G) (h : WindowBounds p η l) (hG : Good D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : isAdmissibleWeight p γ)
open DenseLattice

private theorem gram_box_left_self (x y : W.M.F) : pairing2 (x ⊞₂ y) x = norm2 x ^ 2 + pairing2 x y := by
  rw [inner_comm, pairing2, normOf_box_sq, dist_self_box]; ring
omit [W.IsDense] in
theorem norm_from_zero_map (u : W.M.F) : norm2 (O.inducedMap u) = norm2 u :=
  O.T.inducedMap.normOf_transfer u
omit [W.IsDense] in
theorem gram_le_gram_map_map (u u' : W.M.F) : pairing2 u u' ≤ pairing2 (O.inducedMap u) (O.inducedMap u') :=
  O.T.inducedMap.inner_add_inner_nonpos u u'
include h hG
theorem gram_map_f_one_nonneg_of_eventually_le {d : CoordSpace p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, pairing2 (initialLiftSum G n) u ≤ pairing2 (levelContribution G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ pairing2 (O.inducedMap u) (O.Z.F 1 d) := by
  rw [inner_comm, O.low_eq d hd]
  exact O.T.le_gram_low_transfer (admissible_extension_span_singleton h hG d) u (hu.mono fun n hn => sub_nonneg.2 hn)
theorem norm_from_zero_f_one_sq {d : CoordSpace p} (hd : d ≠ 0) : norm2 (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.low_eq d hd, O.T.norm_low_of_eventual_dist_eq (admissible_extension_span_singleton h hG d) (r := √(Real.log p)),
    Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [eventually_span_singleton_le_first_coords d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_norm_sq_sub_inner, norm_sq_subspace_lift_sum_span_singleton h hG hd hn, ← inner_self, gram_growth_sum_self h hG n, inner_comm,
    gram_subspace_lift_sum h hG hn]
  ring_nf
theorem measure_real_univ_eq_log : O.Z.m.real Set.univ = Real.log p := by
  have e := O.Z.gram_F_F_same (isAdmissibleWeight.const 1) (isAdmissibleWeight.const 1) (reduce_coeffs_survives_ne_zero (1 : LinearGroup p j) 0)
  erw [inner_self, O.norm_from_zero_f_one_sq h hG (reduce_coeffs_survives_ne_zero _ 0)] at e
  simp [e, Measure.real]
theorem is_cancelled_all_growth_of_reduction_ne_zero {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) : O.Z.isCancelledAll (O.G' a) := by
  refine O.Z.cancelled_of_gram_nonneg (fun d hd => O.gram_map_f_one_nonneg_of_eventually_le h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [eventually_gram_up h hG ha, eventually_span_singleton_le_first_coords d, eventually_support_subset_range a] with n e hn hs
    exact (e.trans (gram_subspace_lift_sum_up_even_linear_form h hG hn ha hs).symm).le
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hφ.2.and (eventually_support_subset_range a))
  have hs := (hn n le_rfl).2
  obtain ⟨of_equiv2, -, -, -, hWitnessSpec⟩ := opposite_lift_sum_properties h hG (MixedLift.one_supported_in_range n)
  have := (of_equiv2.compatible_iff_inner_add_eq_zero _).1 (hWitnessSpec a ha hs)
  rw [fullSubspaceLiftSum, inner_comm _ (levelContribution G _ n), gram_subspace_lift_sum_up_even_linear_form h hG le_rfl ha hs] at this
  rw [O.heightEq φ hφ, hyperplane_lift_eq_finite_of_vanish_above h hG hφ fun i hi => (hn i hi).1, finiteHyperplaneLift]
  refine le_trans ?_ ((inner_box_left_of_compatible _ _ _).trans (O.gram_le_gram_map_map _ _))
  rw [inner_comm, gram_subspace_lift_sum_up_even_linear_form h hG inf_le_right ha hs]
  linarith
theorem is_cancelled_all_map_of_disjoint_support {y : W.M.F} (hy : SupportedAwayFromDigits p j y) : O.Z.isCancelledAll (O.inducedMap y) := by
  obtain ⟨I, hI, hoff⟩ := hy
  have hDisjointI : ∀ n, Disjoint (initialCoordSet (p ^ (j + 1)) evenEmbedding n) I := fun n =>
    Finset.disjoint_left.2 (by simp [initialCoordSet, hoff])
  refine O.Z.cancelled_of_gram_nonneg (fun d hd => O.gram_map_f_one_nonneg_of_eventually_le h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [eventually_span_singleton_le_first_coords d] with n hn
    rw [← subspace_lift_sum_bot h hG,
      gram_eq_zero_of_disjoint_support (hDisjointI n) (subspace_lift_sum_polar_fixed_gram_nonneg h hG bot_le).1 (MixedLift.supported_on_subspace_lift_sum h hG bot_le) hI,
      gram_eq_zero_of_disjoint_support (hDisjointI n) (subspace_lift_sum_polar_fixed_gram_nonneg h hG hn).1 (MixedLift.supported_on_subspace_lift_sum h hG hn) hI]
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  rw [O.heightEq φ hφ, inner_comm]
  exact (gram_eq_zero_of_disjoint_support (hDisjointI d₀) (hyperplane_lift_in_fixed_polar_and_support h hG hφ).1 ((hyperplane_lift_in_fixed_polar_and_support h hG hφ).2 _ fun i hi =>
    hd₀ i (by simpa using hi)) hI).ge.trans (O.gram_le_gram_map_map _ _)
theorem is_opposite_growth_coordinate (g : LinearGroup p j) (i : ℕ) : Filtration2.IsOpposite (O.G' (basisImage g i)) (O.coordinateOpposite g i) := by
  have hV := eventually_eq_up_box_transformed_growth_sum h hG g i
  have hErasedRangeFamily : IsAdmissibleExtension (initialLiftSum G) fun n => basisLiftSum G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (evenForm (basisImage g i)) :=
    (admissible_constant_translate (initialLiftSum G) 0).congr (hV.mono fun n hn => by rw [zero_box, hn, box_comm])
  rw [Filtration2.IsOpposite, coordinateOpposite, box_comm, O.T.low_box_transfer (admissible_extension_growth_sum_erase h hG g i) hErasedRangeFamily (hV.mono fun n hn => by
    rw [box_comm, hn, inner_self, normOf_box_sq, gram_box_left_self, box_comm, gram_box_left_self, inner_comm]; ring),
    ← O.T.low_base]
  exact O.T.low_congr hErasedRangeFamily (hV.mono fun n hn => (box_comm _ _).trans hn.symm)
theorem le_gram_map_opposite_of_eventually (g : LinearGroup p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ pairing2 (basisLiftSum G g ((Finset.range n).erase i)) u - pairing2 (initialLiftSum G n) u) :
    r ≤ pairing2 (O.inducedMap u) (O.coordinateOpposite g i) := by
  rw [inner_comm, coordinateOpposite]
  exact O.T.le_gram_low_transfer (admissible_extension_growth_sum_erase h hG g i) u hu
theorem growth_coordinate_opposite_and_cancellation (g : LinearGroup p j) (i : ℕ) : Filtration2.IsOpposite (O.G' (basisImage g i)) (O.coordinateOpposite g i) ∧
    ∀ u, (coordinateExpansion evenEmbedding g i).IsAdapted W u →
      Filtration2.CancelsOnSteps (O.G' (basisImage g i)) (O.coordinateOpposite g i) (O.inducedMap u) ∧ pairing2 (O.G' (basisImage g i)) (O.inducedMap u) = 0 := by
  have of_equiv2 := O.is_opposite_growth_coordinate h hG g i
  refine ⟨of_equiv2, fun u hu => ?_⟩
  have hComponentSpec := up_in_fixed_polar_and_fixed h hG (reduce_coeffs_survives_ne_zero g i)
  have h₁ := (gram_eq_zero_of_on_adapted hComponentSpec.1 (on_of_fixed_by_generator hComponentSpec.2) hu).ge.trans (O.gram_le_gram_map_map _ u)
  have h₂ := O.le_gram_map_opposite_of_eventually h hG g i ((eventually_gram_lift_and_erase_of_adapted h hG hu).mono fun n hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := of_equiv2.inner_add_inner_nonpos (O.inducedMap u)
  rw [inner_comm] at h₃
  exact ⟨(of_equiv2.compatible_iff_inner_add_eq_zero _).2 (by rw [inner_comm]; linarith), by linarith⟩
theorem map_prepend_digit_even_linear_form {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) : O.inducedMap (prependDigit G (evenForm a)) = O.G' a ⊞₂ O.Z.F 1 (reduceCoeffs a) := by
  obtain ⟨g, rfl⟩ := exists_generator_with_first_vector ha
  have key : ∀ᶠ n in atTop, prependDigit G (evenForm (basisImage g 0)) ⊞₂ initialLiftSum G n =
      levelContribution G (Submodule.span (ZMod p) {reduceCoeffs (basisImage g 0)}) n ⊞₂ G.up (j + 1) (evenForm (basisImage g 0)) := by
    filter_upwards [eventually_fixed_and_eq_growth_sum h hG g, finitaryLinearGroup.eventually_supportedOn g, eventually_gt_atTop 0] with n hV hg h0
    have hMemRange := Finset.mem_range.2 h0
    erw [subspace_lift_sum_eq_mixed_basis_lift_sum h hG (g := g) (s := {0}) ⟨hg, by simpa using h0, by simp⟩, MixedLift.mixed_lift_sum_eq_box_sum_range,
      hV.2, basisLiftSum,
      box_comm, (MixedLift.finsetBoxSum_box_single_of_indep (MixedLift.independent_survives g _)
        (fun k _ => MixedLift.point_to_model_polar_and_fixed h hG (c := False) (MixedLift.nondegenerate_even_linear_form_survives2 g k)) hMemRange
        (MixedLift.polar_fixed_pair_point_to_model h hG (c' := True) (MixedLift.nondegenerate_even_linear_form_survives2 g 0))).2,
      (MixedLift.finsetBoxSum_box_single_of_indep (MixedLift.independent_survives g _)
        (fun k _ => MixedLift.point_to_model_polar_and_fixed h hG (c := k ∈ ({0} : Finset ℕ))
          (MixedLift.nondegenerate_even_linear_form_survives2 g k)) hMemRange
        (MixedLift.polar_fixed_pair_point_to_model h hG (c' := False) (MixedLift.nondegenerate_even_linear_form_survives2 g 0))).2]
    exact finsetBoxSum_congr fun k _ => by split_ifs <;> simp_all [MixedLift.point2, box_comm]
  have e := O.T.low_box_transfer (admissible_extension_span_singleton h hG (reduceCoeffs (basisImage g 0))) ((admissible_constant_translate _ _).congr key) (by
    filter_upwards [key, eventually_span_singleton_le_first_coords (reduceCoeffs (basisImage g 0)), eventually_gram_prepend_digit h hG ha, eventually_gram_up h hG ha]
      with n hk hB e₁ e₂
    rw [← hk, box_comm _ (initialLiftSum G n), inner_comm, gram_box_left_self, ← inner_self, gram_growth_sum_self h hG n, e₁,
      gram_subspace_lift_sum h hG hB, e₂])
  rw [O.low_eq _ ha, box_comm, e, ← O.T.low_congr (admissible_constant_translate _ _) key]
  exact O.T.filtration_eq_low _
end GrowthLiftData

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
