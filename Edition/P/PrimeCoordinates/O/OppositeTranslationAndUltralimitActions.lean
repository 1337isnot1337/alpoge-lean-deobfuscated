/- Reading edition
Under AsymptoticCompatibility d V V', gives the law, distances, V-cancellation, and
truncation bound for d.toFiltration3 x ⊞₂ V' via differenceMeasure and asymptoticDist.
Lifts actions of subgroups H i eventually containing each g ∈ Γ to UltraLimit.
-/

module

public import P.PrimeCoordinates.D.DifferenceMeasureAndAsymptoticDistance
public import P.Auxiliary.E.EquivariantAsymptoticFiltrationLimits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AsymptoticFiltrationGeometry
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}

section DimensionComparison
variable {d : FiniteRankModel.DimensionPreservingMap M N} {V : M.F} {V' : N.F} (h : FiniteRankModel.AsymptoticCompatibility d V V')
include h

theorem law_map_box_opposite (x : M.F) : (d.toFiltration3 x ⊞₂ V').marginalMeasure = differenceMeasure x V := by
  have pair : Filtration2.jointMeasure (d.toFiltration3 x) (d.toFiltration3 V) = Filtration2.jointMeasure x V := Filtration2.joint_measure_map_of_inner_le _ _ _ (h.pairing_preserved x).le
  have back : d.toFiltration3 V ⊞₂ (d.toFiltration3 x ⊞₂ V') = d.toFiltration3 x := by
    rw [box_comm]; exact h.isOpposite.symm.box_opposite_cancel (h.eval_pairing_cancels x).symm
  have sum := Filtration2.jointMeasure_box_right (d.toFiltration3 V) (d.toFiltration3 x ⊞₂ V')
  rw [back] at sum
  rw [differenceMeasure, ← pair, Filtration2.jointMeasure_swap, sum, ← Filtration2.map_snd_jointMeasure (d.toFiltration3 V), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext q
  simp

theorem dist_map_box_opposite (x y : M.F) : dist (d.toFiltration3 x ⊞₂ V') (d.toFiltration3 y ⊞₂ V') = asymptoticDist V x y := by
  rw [h.isOpposite.symm.dist_box_right_eq_of_cancellation (h.eval_pairing_cancels x).symm (h.eval_pairing_cancels y).symm, asymptotic_dist_eq_map_dist h]

theorem map_box_opposite_cancel (u : M.F) : d.toFiltration3 (u ⊞₂ V) ⊞₂ V' = d.toFiltration3 u := by
  rw [d.transfer_add_of_inner_eq (h.pairing_preserved u), h.isOpposite.box_opposite_cancel (h.eval_pairing_cancels u)]

theorem dist_sq_map_box_opposite_truncate_le (x : M.F) (A : ℝ) :
    dist (d.toFiltration3 x ⊞₂ V') ((d.toFiltration3 x ⊞₂ V').truncate2 A.toNNReal) ^ 2 ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂differenceMeasure x V := by
  rw [Filtration2.dist_truncate_sq, law_map_box_opposite h]
  refine integral_mono (integrable_sq_pos_part_abs_sub (memLp_id_differenceMeasure x V) _) (integrable_sq_pos_part_abs_sub (memLp_id_differenceMeasure x V) _) fun t => ?_
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (by linarith [Real.le_coe_toNNReal A])) 2
end DimensionComparison

theorem exists_ultralimit_group_action {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteRankModel.{0} K} (U : FiniteRankModel.UltraLimit 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, FiniteRankModel.GroupAction2 (H i) (P i)) : ∃ (B : FiniteRankModel.GroupAction2 Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.submoduleClass S) = U.submoduleClass fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.exists_lifted_group_action b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.quotient_map_surjective S
    rw [hB, hB]
    exact U.class_eq_of_eventually_eq (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.preservesDimension (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

end AuxiliaryTheory.PrimeCoordinates.AsymptoticFiltrationGeometry
