/- Reading edition
Under a suitable embedding, shows images shifted by a fixed element have distance equal to
asymptotic distance and law given by the difference measure. Also bounds tails and lifts
subgroup actions through ultralimits.
-/

module

public import P.PrimeCoordinates.D.DifferenceMeasureTailBounds
public import P.Auxiliary.A.AsymptoticCompatibilityViaUltralimits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.LimitRepresentation

open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}

private theorem law_eq_map_joint_sub {L : Type} [CompleteValuedLattice L] (z : Filtration2 L) :
    z.extendedGroupLaw = (Filtration2.jointMeasure z 0).map fun q => q.1 - q.2 := by
  have e := congrArg (Measure.map fun q : ℝ × ℝ => 2 * q.1 - q.2) (Filtration2.distribution_sum_eq_convolution z 0)
  rw [box_zero, Filtration2.jointMeasure_self, Measure.map_map, Measure.map_map] at e
  · simpa only [Function.comp_def, two_mul, add_sub_cancel_right, add_sub_add_left_eq_sub,
      Measure.map_id'] using e
  all_goals fun_prop

section SupportingResults

variable {d : FiniteRankModel.DimensionPreservingMap M N} {V : M.F} {V' : N.F} (h : FiniteRankModel.AsymptoticCompatibility d V V')
include h

theorem law_map_box_opposite (x : M.F) : (d.toFiltration3 x ⊞₂ V').extendedGroupLaw = differenceMeasure x V := by
  have e := difference_measure_of_additivity V' (d.toFiltration3 x) (d.toFiltration3 V)
    (h.of_equiv2.symm.inner_box_of_compatible (h.eval_pairing_cancels x).symm (h.eval_pairing_cancels V).symm)
  rw [h.of_equiv2] at e
  rw [law_eq_map_joint_sub, ← differenceMeasure, e, differenceMeasure, differenceMeasure]
  exact congrArg _ (Filtration2.joint_measure_map_of_inner_le _ _ _ (h.inner_eq_integral_mul x).le)

theorem dist_low_eq_of_additivity (x y : M.F) : dist (d.toFiltration3 x ⊞₂ V') (d.toFiltration3 y ⊞₂ V') = asymptoticDist V x y := by
  rw [h.of_equiv2.symm.dist_box_eq_of_compatible (h.eval_pairing_cancels x).symm (h.eval_pairing_cancels y).symm, h.dist_transfer_eq_iInf]
  rfl

theorem low_box_of_eventual_box_eq (u : M.F) : d.toFiltration3 (u ⊞₂ V) ⊞₂ V' = d.toFiltration3 u := by
  rw [d.transfer_add_of_inner_eq (h.inner_eq_integral_mul u), h.of_equiv2.box_opposite_cancel (h.eval_pairing_cancels u)]

theorem dist_sq_map_box_opposite_truncate_le (x : M.F) (A : ℝ) : dist (d.toFiltration3 x ⊞₂ V') ((d.toFiltration3 x ⊞₂ V').truncate2 A.toNNReal) ^ 2
    ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂differenceMeasure x V := by
  rw [Filtration2.dist_truncate_sq, law_map_box_opposite h]
  exact integral_mono (integrable_sq_pos_part_abs_sub (memLp_id_differenceMeasure _ _) _)
    (integrable_sq_pos_part_abs_sub (memLp_id_differenceMeasure _ _) A) fun t => by gcongr; exact Real.le_coe_toNNReal A

end SupportingResults

theorem exists_ultralimit_group_action {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteRankModel.{0} K}
    (U : FiniteRankModel.UltraLimit 𝒰 P N) {Γ : Type} [Group Γ] (H : I → Subgroup Γ)
    (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i) (b : ∀ i, FiniteRankModel.GroupAction2 (H i) (P i)) :
    ∃ (B : FiniteRankModel.GroupAction2 Γ N) (π : Γ → ∀ i, H i), (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.weightLevelSet S) =
        U.weightLevelSet fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨c, hc⟩ := U.exists_lifted_group_action b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i h => by simp [π, h]
  have mul : ∀ g h, c.hom (π (g * h)) = c.hom (π g * π h) := fun g h => SubmoduleModel.Hom.ext fun ι _ A => by
    obtain ⟨S, rfl⟩ := U.quotient_map_surjective A
    rw [hc, hc]
    refine U.class_eq_of_eventually_eq ((((hπ g).and (hπ h)).and (hπ (g * h))).mono fun i e => ?_)
    rw [(Subtype.ext (by rw [e.2, Pi.mul_apply, Subgroup.coe_mul, e.1.1, e.1.2]) :
      π (g * h) i = (π g * π h) i)]
  refine ⟨⟨⟨fun g => c.hom (π g), fun ι _ A => ?_,
    fun g h ι _ A => by rw [mul]; exact c.mul _ _ ι A⟩, fun g => c.size2 (π g)⟩, π, hπ,
    fun g ι _ S => hc (π g) ι S⟩
  rw [show π 1 = 1 from funext fun i => Subtype.ext (by simp [π])]; exact c.one ι A

end AuxiliaryTheory.PrimeCoordinates.LimitRepresentation
