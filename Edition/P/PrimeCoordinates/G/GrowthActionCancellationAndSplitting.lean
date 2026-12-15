/- Reading edition
Transfers eventual Gram bounds to a growth action, proves cancellation and opposition
properties, and decomposes the image of a prepended digit using reduced coefficients.
-/

module

public import P.PrimeCoordinates.G.GrowthActionAndProjectiveCompatibility
import P.PrimeCoordinates.A.AdaptedLiftSumGramComputations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}
variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

namespace GrowthActionCompatibility
variable (O : GrowthActionCompatibility D η l G) (h : Orthogonal2 p η l) (hG : Good D η l j G) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
open SignedCoordinate

omit [W.IsDense] in
theorem norm_graph_map (u : W.M.F) : norm2 (O.inducedMap u) = norm2 u := (Filtration2.inner_le_map_and_norm_map _ _ _ u u).2
omit [W.IsDense] in
theorem gram_le_gram_graph_map (u u' : W.M.F) : pairing2 u u' ≤ pairing2 (O.inducedMap u) (O.inducedMap u') := (Filtration2.inner_le_map_and_norm_map _ _ _ u u').1

include h hG
theorem gram_graph_F_nonneg_of_eventually {d : CoordSpace p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, pairing2 (hasOppositePairs G n) u ≤ pairing2 (subspaceLiftSum G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ pairing2 (O.inducedMap u) (O.Z.F 1 d) := by
  rw [O.hFiberLow d hd, inner_comm]
  exact O.T.le_gram_low_transfer (isAdmissibleExtension_span h hG d) u (hu.mono fun _ => sub_nonneg.2)

theorem sq_norm_F_one_eq_log {d : CoordSpace p} (hd : d ≠ 0) : norm2 (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.hFiberLow d hd, O.T.norm_low_of_eventual_dist_eq (isAdmissibleExtension_span h hG d) (r := √(Real.log p)), Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [eventually_span_le_prefix d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_norm_sq_sub_inner, norm_sq_spanLiftSum h hG hd hn, ← inner_self, gram_hasOppositePairs_self h hG, inner_comm, gram_subspaceLiftSum h hG hn]
  congr 1
  ring

theorem measure_univ_eq_log : O.Z.m.real Set.univ = Real.log p := by
  have hd : (Finsupp.single 0 1 : CoordSpace p) ≠ 0 := by simp
  have := O.Z.gram_F_F_same (γ := 1) (γ' := 1) (isAdmissibleWeight.const 1) (isAdmissibleWeight.const 1) hd
  rw [inner_self, O.sq_norm_F_one_eq_log h hG hd] at this
  simp [this]

theorem cancelled_growth_of_reduce_ne_zero {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : O.Z.isCancelledAll (O.G' a) := by
  refine O.Z.cancelled_of_gram_nonneg (fun d hd => O.gram_graph_F_nonneg_of_eventually h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [eventually_span_le_prefix d, eventually_support_subset_range a, gram_up_eventually h hG ha] with n hn ha' e
    rw [e, gram_submoduleValue_up h hG hn ha ha']
  · obtain ⟨n, hn, ha'⟩ := ((IsAdmissibleForm.eventually_vanishes_on_tail hφ).and (eventually_support_subset_range a)).exists
    have one : finitaryLinearGroup.Support2 (1 : LinearGroup p j) n :=
      ⟨fun _ _ => rfl, fun k hk => Finsupp.support_single_subset.trans (by simpa using hk)⟩
    obtain ⟨of_equiv2, -, -, -, eval_pairing_cancels⟩ := lift_opposite_polar_supported_cancels h hG one
    have e := (of_equiv2.compatible_iff_inner_add_eq_zero _).1 (eval_pairing_cancels a ha ha')
    have e₁ : pairing2 (G.up (j + 1) (evenLinearForm a)) (fullLiftSum G n) = j * dyadicScale η := by rw [inner_comm, fullLiftSum, gram_submoduleValue_up h hG le_rfl ha ha']
    have e₂ : pairing2 (G.up (j + 1) (evenLinearForm a)) (subspaceLiftSum G (LinearMap.ker φ ⊓ firstCoordsSubmodule p n) n) = j * dyadicScale η := by
      rw [inner_comm, gram_submoduleValue_up h hG inf_le_right ha ha']
    rw [O.hGraphFiltration φ hφ, liftFunctional_eq_of_vanish h hG hφ hn]
    refine le_trans (le_trans ?_ (inner_box_left_of_compatible _ _ _)) (O.gram_le_gram_graph_map _ _)
    linarith

theorem cancelled_graph_of_avoids_level {y : W.M.F} (hy : AvoidsLevelCoordinates p j y) : O.Z.isCancelledAll (O.inducedMap y) := by
  obtain ⟨I, hI, hn⟩ := hy
  have hDisjoint7 : ∀ s : Finset ℕ, Disjoint (s.image fun i => digitIndex (p ^ (j + 1)) (evenEmbedding i)) I := fun s => by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hn _
  have zero : ∀ n, ∀ ExpansionTermIndex ≤ firstCoordsSubmodule p n, pairing2 (subspaceLiftSum G ExpansionTermIndex n) y = 0 := fun n ExpansionTermIndex hB =>
    gram_eq_zero_of_disjoint_support (hDisjoint7 _) (submoduleValue_polar_fixed_gram_nonneg h hG hB).1 ((submoduleValue_polar_fixed_gram_nonneg h hG hB).2.1.supported_on_of_depends_on (restrict_dependsOn _)) hI
  refine O.Z.cancelled_of_gram_nonneg (fun d hd => O.gram_graph_F_nonneg_of_eventually h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [eventually_span_le_prefix d] with n hn
    rw [← submoduleValue_bot h hG, zero n _ hn, zero n _ bot_le]
  · obtain ⟨n, hn⟩ := (IsAdmissibleForm.eventually_vanishes_on_tail hφ).exists
    have on := (liftFunctional_polar_supported h hG hφ).2 (Finset.range n) fun i hi => hn i (by simpa using hi)
    rw [O.hGraphFiltration φ hφ, inner_comm]
    exact (gram_eq_zero_of_disjoint_support (hDisjoint7 _) (liftFunctional_polar_supported h hG hφ).1 on hI).ge.trans (O.gram_le_gram_graph_map _ _)

theorem opposite_growth_lower_sum_except (g : LinearGroup p j) (i : ℕ) : Filtration2.IsOpposite (O.G' (survives g i)) (O.lowerSumExcept g i) := by
  have hG' := up_polar_fixed h hG (reduce_basis_image_ne_zero g i)
  have hZeroBoxSelf : IsAdmissibleExtension (hasOppositePairs G) (hasOppositePairs G) := (admissible_constant_translate (hasOppositePairs G) 0).congr (Eventually.of_forall fun _ => zero_box _)
  have e : ∀ᶠ n in atTop, hasOppositePairs G n = transformedGrowthSum G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (evenLinearForm (survives g i)) :=
    (hasOppositePairs_eventually_split h hG g i).mono fun _ hn => hn.trans (box_comm _ _)
  rw [Filtration2.IsOpposite, box_comm, lowerSumExcept, O.T.low_box_transfer (admissibleExtension_growthSum_erase h hG g i) (hZeroBoxSelf.congr e), ← O.T.low_congr hZeroBoxSelf e,
    O.T.low_base]
  refine e.mono fun n hn => ?_
  rw [hn]
  exact (flat_subcone_two_generators (transformedGrowthSum G g ((Finset.range n).erase i)) (G.up (j + 1) (evenLinearForm (survives g i)))).add _ ⟨1, 0, by simp⟩ _
    ⟨0, 1, by simp⟩ _ ⟨1, 1, by simp⟩

theorem le_gram_lower_sum_except (g : LinearGroup p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ pairing2 (transformedGrowthSum G g ((Finset.range n).erase i)) u - pairing2 (hasOppositePairs G n) u) :
    r ≤ pairing2 (O.inducedMap u) (O.lowerSumExcept g i) := by
  rw [inner_comm]
  exact O.T.le_gram_low_transfer (admissibleExtension_growthSum_erase h hG g i) u hu

theorem adapted_growth_cancellation_and_gram (g : LinearGroup p j) (i : ℕ) : Filtration2.IsOpposite (O.G' (survives g i)) (O.lowerSumExcept g i) ∧
    ∀ u, (coordinateExpansion evenEmbedding g i).IsAdapted W u → Filtration2.CancelsOnSteps (O.G' (survives g i)) (O.lowerSumExcept g i) (O.inducedMap u) ∧ pairing2 (O.G' (survives g i)) (O.inducedMap u) = 0 := by
  have of_equiv2 := O.opposite_growth_lower_sum_except h hG g i
  refine ⟨of_equiv2, fun u hu => ?_⟩
  have hG' := up_polar_fixed h hG (reduce_basis_image_ne_zero g i)
  have h₁ : 0 ≤ pairing2 (O.G' (survives g i)) (O.inducedMap u) := (gram_eq_zero_of_on_adapted hG'.1 (adapted_of_fixed_coord hG'.2) hu).ge.trans (O.gram_le_gram_graph_map _ _)
  have h₂ := O.le_gram_lower_sum_except h hG g i ((gram_spanLiftSum_eventually_eq h hG hu).mono fun _ hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := of_equiv2.inner_add_inner_nonpos (O.inducedMap u)
  rw [of_equiv2.compatible_iff_inner_add_eq_zero, inner_comm (O.G' _)] at *
  constructor <;> linarith

theorem graph_prepend_digit_eq_growth_add_F {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : O.inducedMap (prependDigit G (evenLinearForm a)) = O.G' a ⊞₂ O.Z.F 1 (reduceCoeffs a) := by
  have e : ∀ᶠ n in atTop, prependDigit G (evenLinearForm a) ⊞₂ hasOppositePairs G n =
      subspaceLiftSum G (Submodule.span (ZMod p) {reduceCoeffs a}) n ⊞₂ G.up (j + 1) (evenLinearForm a) :=
    (eventually_support_subset_range a).mono fun _ => prepend_add_opposite_eq_span h hG ha
  rw [box_comm, O.hFiberLow _ ha, O.T.low_box_transfer (isAdmissibleExtension_span h hG _) ((admissible_constant_translate _ _).congr e), ← O.T.low_congr (admissible_constant_translate _ _) e,
    ← O.T.graph_eq_low]
  filter_upwards [e, gram_lift_eventually h hG ha, gram_up_eventually h hG ha, eventually_span_le_prefix (reduceCoeffs a)] with n hn hf hG' hB
  rw [← hn, hG', gram_subspaceLiftSum h hG hB, (flat_subcone_two_generators (prependDigit G (evenLinearForm a)) (hasOppositePairs G n)).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
    ⟨0, 1, by simp⟩, hf, gram_hasOppositePairs_self h hG, add_comm]
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
