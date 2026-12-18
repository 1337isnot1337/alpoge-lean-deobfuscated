/- Reading edition
Shows that graph transport preserves norms and does not decrease gram pairings, and
computes the squared norm of basic values as log p. Proves cancellation properties for
transformed generators and lower partial sums.
-/

module

public import P.PrimeCoordinates.G.GrowthActionCompatibilityDataPart2
import P.PrimeCoordinates.D.DigitCoordinateGrowthSumsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}
variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

namespace GrowthActionCompatibility
variable (O : GrowthActionCompatibility D η l G) (h : WindowParameterBounds p η l) (hG : Good D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : isAdmissibleWeight p γ)
open NatPrimes

private theorem gram_box_left (x y : W.M.F) : pairing2 (x ⊞₂ y) x = norm2 x ^ 2 + pairing2 x y := by
  rw [inner_comm, pairing2, normOf_box_sq, dist_self_box]; ring
omit [W.IsDense] in
theorem norm_graph_map (u : W.M.F) : norm2 (O.inducedMap u) = norm2 u :=
  O.T.inducedMap.normOf_transfer u
omit [W.IsDense] in
theorem gram_le_gram_graph_map (u u' : W.M.F) : pairing2 u u' ≤ pairing2 (O.inducedMap u) (O.inducedMap u') :=
  O.T.inducedMap.inner_add_inner_nonpos u u'
include h hG
theorem gram_graph_F_nonneg_of_eventually {d : CoordSpace p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, pairing2 (truncatedSum G n) u ≤ pairing2 (subspaceLiftSum G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ pairing2 (O.inducedMap u) (O.Z.F 1 d) := by
  rw [inner_comm, O.low_eq d hd]
  exact O.T.le_gram_low_transfer (isAdmissibleExtension_span h hG d) u (hu.mono fun n hn => sub_nonneg.2 hn)
theorem sq_norm_F_one_eq_log {d : CoordSpace p} (hd : d ≠ 0) : norm2 (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.low_eq d hd, O.T.norm_low_of_eventual_dist_eq (isAdmissibleExtension_span h hG d) (r := √(Real.log p)),
    Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [eventually_span_le_prefix d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_norm_sq_sub_inner, norm_sq_spanLiftSum h hG hd hn, ← inner_self, gram_hasOppositePairs_self h hG n, inner_comm,
    gram_subspaceLiftSum h hG hn]
  ring_nf
theorem measure_univ_eq_log : O.Z.m.real Set.univ = Real.log p := by
  have e := O.Z.gram_F_F_same (isAdmissibleWeight.const 1) (isAdmissibleWeight.const 1) (reduce_basis_image_ne_zero (1 : LinearGroup p j) 0)
  erw [inner_self, O.sq_norm_F_one_eq_log h hG (reduce_basis_image_ne_zero _ 0)] at e
  simp [e, Measure.real]
theorem cancelled_growth_of_reduce_ne_zero {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : O.Z.isCancelledAll (O.G' a) := by
  refine O.Z.cancelled_of_gram_nonneg (fun d hd => O.gram_graph_F_nonneg_of_eventually h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [gram_up_eventually h hG ha, eventually_span_le_prefix d, eventually_support_subset_range a] with n e hn hs
    exact (e.trans (gram_submoduleValue_up h hG hn ha hs).symm).le
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hφ.2.and (eventually_support_subset_range a))
  have hs := (hn n le_rfl).2
  obtain ⟨of_equiv2, -, -, -, hWitnessSpec⟩ := lift_opposite_polar_supported_cancels h hG (MixedLift.one_supported_in_range n)
  have := (of_equiv2.compatible_iff_inner_add_eq_zero _).1 (hWitnessSpec a ha hs)
  rw [fullLiftSum, inner_comm _ (subspaceLiftSum G _ n), gram_submoduleValue_up h hG le_rfl ha hs] at this
  rw [O.hFirstLayer φ hφ, liftFunctional_eq_of_vanish h hG hφ fun i hi => (hn i hi).1, kernelLiftWithCorrection]
  refine le_trans ?_ ((inner_box_left_of_compatible _ _ _).trans (O.gram_le_gram_graph_map _ _))
  rw [inner_comm, gram_submoduleValue_up h hG inf_le_right ha hs]
  linarith
theorem cancelled_graph_of_avoids_level {y : W.M.F} (hy : AvoidsLevelCoordinates p j y) : O.Z.isCancelledAll (O.inducedMap y) := by
  obtain ⟨I, hI, hoff⟩ := hy
  have hDisjointI : ∀ n, Disjoint (initialCoordSet (p ^ (j + 1)) evenEmbedding n) I := fun n =>
    Finset.disjoint_left.2 (by simp [initialCoordSet, hoff])
  refine O.Z.cancelled_of_gram_nonneg (fun d hd => O.gram_graph_F_nonneg_of_eventually h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [eventually_span_le_prefix d] with n hn
    rw [← submoduleValue_bot h hG,
      gram_eq_zero_of_disjoint_support (hDisjointI n) (submoduleValue_polar_fixed_gram_nonneg h hG bot_le).1 (MixedLift.supportedOn_oppositeBase h hG bot_le) hI,
      gram_eq_zero_of_disjoint_support (hDisjointI n) (submoduleValue_polar_fixed_gram_nonneg h hG hn).1 (MixedLift.supportedOn_oppositeBase h hG hn) hI]
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  rw [O.hFirstLayer φ hφ, inner_comm]
  exact (gram_eq_zero_of_disjoint_support (hDisjointI d₀) (liftFunctional_polar_supported h hG hφ).1 ((liftFunctional_polar_supported h hG hφ).2 _ fun i hi =>
    hd₀ i (by simpa using hi)) hI).ge.trans (O.gram_le_gram_graph_map _ _)
theorem opposite_growth_lower_sum_except (g : LinearGroup p j) (i : ℕ) : Filtration2.IsOpposite (O.G' (survives g i)) (O.lowerSumExcept g i) := by
  have hV := hasOppositePairs_eventually_split h hG g i
  have hErasedRangeFamily : IsAdmissibleExtension (truncatedSum G) fun n => ExpansionWitness G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (evenLinearForm (survives g i)) :=
    (admissible_constant_translate (truncatedSum G) 0).congr (hV.mono fun n hn => by rw [zero_box, hn, box_comm])
  rw [Filtration2.IsOpposite, lowerSumExcept, box_comm, O.T.low_box_transfer (admissibleExtension_growthSum_erase h hG g i) hErasedRangeFamily (hV.mono fun n hn => by
    rw [box_comm, hn, inner_self, normOf_box_sq, gram_box_left, box_comm, gram_box_left, inner_comm]; ring),
    ← O.T.low_base]
  exact O.T.low_congr hErasedRangeFamily (hV.mono fun n hn => (box_comm _ _).trans hn.symm)
theorem le_gram_lower_sum_except (g : LinearGroup p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ pairing2 (ExpansionWitness G g ((Finset.range n).erase i)) u - pairing2 (truncatedSum G n) u) :
    r ≤ pairing2 (O.inducedMap u) (O.lowerSumExcept g i) := by
  rw [inner_comm, lowerSumExcept]
  exact O.T.le_gram_low_transfer (admissibleExtension_growthSum_erase h hG g i) u hu
theorem adapted_growth_cancellation_and_gram (g : LinearGroup p j) (i : ℕ) : Filtration2.IsOpposite (O.G' (survives g i)) (O.lowerSumExcept g i) ∧
    ∀ u, (coordinateExpansion evenEmbedding g i).IsAdapted W u →
      Filtration2.CancelsOnSteps (O.G' (survives g i)) (O.lowerSumExcept g i) (O.inducedMap u) ∧ pairing2 (O.G' (survives g i)) (O.inducedMap u) = 0 := by
  have of_equiv2 := O.opposite_growth_lower_sum_except h hG g i
  refine ⟨of_equiv2, fun u hu => ?_⟩
  have hComponentSpec := up_polar_fixed h hG (reduce_basis_image_ne_zero g i)
  have h₁ := (gram_eq_zero_of_on_adapted hComponentSpec.1 (adapted_of_fixed_coord hComponentSpec.2) hu).ge.trans (O.gram_le_gram_graph_map _ u)
  have h₂ := O.le_gram_lower_sum_except h hG g i ((gram_spanLiftSum_eventually_eq h hG hu).mono fun n hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := of_equiv2.inner_add_inner_nonpos (O.inducedMap u)
  rw [inner_comm] at h₃
  exact ⟨(of_equiv2.compatible_iff_inner_add_eq_zero _).2 (by rw [inner_comm]; linarith), by linarith⟩
theorem graph_prepend_digit_eq_growth_add_F {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : O.inducedMap (prependDigit G (evenLinearForm a)) = O.G' a ⊞₂ O.Z.F 1 (reduceCoeffs a) := by
  obtain ⟨g, rfl⟩ := exists_first_basis_image ha
  have key : ∀ᶠ n in atTop, prependDigit G (evenLinearForm (survives g 0)) ⊞₂ truncatedSum G n =
      subspaceLiftSum G (Submodule.span (ZMod p) {reduceCoeffs (survives g 0)}) n ⊞₂ G.up (j + 1) (evenLinearForm (survives g 0)) := by
    filter_upwards [eventually_fixed_and_eq_generatorSum h hG g, finitaryLinearGroup.eventually_supportedOn g, eventually_gt_atTop 0] with n hV hg h0
    have hMemRange := Finset.mem_range.2 h0
    erw [submodule_value_eq_generator_sum h hG (g := g) (s := {0}) ⟨hg, by simpa using h0, by simp⟩, MixedLift.generator_sum_eq_mixed_lift_sum,
      hV.2, ExpansionWitness,
      box_comm, (MixedLift.finsetBoxSum_box_single_of_indep (MixedLift.generator_forms_independent g _)
        (fun k _ => MixedLift.point_to_model_spec h hG (c := False) (MixedLift.generator_form_nondegenerate g k)) hMemRange
        (MixedLift.pointToModel_pair_compat h hG (c' := True) (MixedLift.generator_form_nondegenerate g 0))).2,
      (MixedLift.finsetBoxSum_box_single_of_indep (MixedLift.generator_forms_independent g _)
        (fun k _ => MixedLift.point_to_model_spec h hG (c := k ∈ ({0} : Finset ℕ))
          (MixedLift.generator_form_nondegenerate g k)) hMemRange
        (MixedLift.pointToModel_pair_compat h hG (c' := False) (MixedLift.generator_form_nondegenerate g 0))).2]
    exact finsetBoxSum_congr fun k _ => by split_ifs <;> simp_all [MixedLift.point2, box_comm]
  have e := O.T.low_box_transfer (isAdmissibleExtension_span h hG (reduceCoeffs (survives g 0))) ((admissible_constant_translate _ _).congr key) (by
    filter_upwards [key, eventually_span_le_prefix (reduceCoeffs (survives g 0)), gram_lift_eventually h hG ha, gram_up_eventually h hG ha]
      with n hk hB e₁ e₂
    rw [← hk, box_comm _ (truncatedSum G n), inner_comm, gram_box_left, ← inner_self, gram_hasOppositePairs_self h hG n, e₁,
      gram_subspaceLiftSum h hG hB, e₂])
  rw [O.low_eq _ ha, box_comm, e, ← O.T.low_congr (admissible_constant_translate _ _) key]
  exact O.T.filtration_eq_low _
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
