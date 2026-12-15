/- Reading edition
Bounds changes in column span dimension and saturated growth by sums of component changes,
and establishes monotonicity of normalized shift overlap.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportI
public import P.Auxiliary.I.IntegratedStepDimension
public import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.SchemeComparison
open SubmoduleModel SubmoduleModel.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem mapVector_le_columnSpan (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).mapVector (fun j => v j i) ≤ span_bounded_elements_eq_top v U :=
  Finset.le_sup (f := fun i => (U i).mapVector fun j => v j i) (Finset.mem_univ i)

theorem shift_span_mono (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : span_bounded_elements_eq_top v U ≤ span_bounded_elements_eq_top v V :=
  Finset.sup_mono_fun fun i _ => vectorImage_mono _ (h i)

theorem mapVector_le_pow (v : ρ → R) (U : M.Sub Unit) : U.mapVector v ≤ U.pow ρ :=
  (Sub.map_mono2 _ (pow_unit U).ge).trans (map_pow_le _ U)

theorem columnSpan_le_pow (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    span_bounded_elements_eq_top v U ≤ V.pow ρ := Finset.sup_le fun i _ => (vectorImage_mono _ (h i)).trans (mapVector_le_pow _ V)

theorem columnSpan_fromCols_one [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : span_bounded_elements_eq_top (Matrix.fromCols v 1) U = span_bounded_elements_eq_top v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (Finset.sup_le fun i _ => ?_) fun x hx => ?_)
  · rintro (i | j) -
    · exact (mapVector_le_columnSpan v (fun i => U (.inl i)) i).trans le_sup_left
    · exact h j ▸ (mapVector_le_pow _ _).trans le_sup_right
  · exact mapVector_le_columnSpan (Matrix.fromCols v 1) U (.inl i)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => mapVector_le_columnSpan (Matrix.fromCols v 1) U (.inr j)
      (mem_vectorImage.2 ⟨x j, h j ▸ mem_step_iff_fixed.1 hx j, funext fun j' => ?_⟩)
    simp [Matrix.one_apply, Pi.single_apply]
end PP

theorem rel_columnSpan_le_sum {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toSubmoduleModel.Sub Unit) {V : κ → M.toSubmoduleModel.Sub Unit} {B : M.toSubmoduleModel.Sub ρ}
    (h : ∀ i, (V i).mapVector (fun j => v j i) ≤ B) : M.rel (span_bounded_elements_eq_top v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  unfold span_bounded_elements_eq_top
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (le_self_add.trans (M.rel_submodular _ _ B)).trans
      (add_le_add ((M.rel_anti_right _ (h i)).trans (M.rel_map_le _ _ _)) ih)

theorem dim_columnSpan_sub_le_sum_sub2 {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    FiniteRankModel.size2 (M := M) (span_bounded_elements_eq_top v U) - FiniteRankModel.size2 (M := M) (span_bounded_elements_eq_top v V) ≤ ∑ i, (FiniteRankModel.size2 (U i) - FiniteRankModel.size2 (V i)) := by
  simp only [← FiniteRankModel.rel_toReal_eq_dim_sub (h _), ← FiniteRankModel.rel_toReal_eq_dim_sub (shift_span_mono v h)]
  rw [← ENNReal.toReal_sum fun i _ => FiniteRankModel.rel_ne_top _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => FiniteRankModel.rel_ne_top _ _)
    (rel_columnSpan_le_sum M.toMeasuredSystem v U (mapVector_le_columnSpan v V))

section Closed
variable {T : Closed2} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem rel_shifted_base_ne_top (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.scale2 φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed2.shift_mem_lattice φ (T.base_mem_closed ρ))).2 (T.rel_mono_left ho _)

theorem shiftOverlap_mono (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.shiftOverlap S φ ≤ T.shiftOverlap S' φ :=
  ENNReal.toReal_mono (rel_shifted_base_ne_top ho φ) (T.rel_mono_left le _)

theorem growthRate_saturation_mono (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.growthRate (T.hom_isSaturated S) ≤ T.growthRate (T.hom_isSaturated S') := by
  refine le_of_tendsto_of_tendsto (Closed2.saturation_and_growth_limit hS (le.trans ho)).2.2 (Closed2.saturation_and_growth_limit hS' ho).2.2 ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ using div_le_div_of_nonneg_right (shiftOverlap_mono ho le φ) hφ

theorem growthRate_saturation_base : T.growthRate (T.hom_isSaturated (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (Closed2.saturation_le_of_le_saturated Closed2.base_pow_mem_closed Closed2.saturated_origin_pow_growth_rate.1 le_rfl) (Closed2.saturation_and_growth_limit Closed2.base_pow_mem_closed le_rfl).2.1,
    Closed2.saturated_origin_pow_growth_rate.2]

theorem shiftOverlap_div_monotoneOn (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.shiftOverlap S φ / φ) (Set.Ioi 0) := fun φ hφ φ' hφ' h => by
  have zero : T.shiftOverlap S 0 = 0 := by
    rw [Closed2.shiftOverlap, Closed2.shift_zero Closed2.base_pow_mem_closed, T.rel_eq_zero_of_le ho, ENNReal.toReal_zero]
  simpa only [zero, sub_zero] using (Closed2.convexOn_growth hS ho).secant_mono Set.self_mem_Ici (le_of_lt hφ)
    (le_of_lt hφ') (ne_of_gt hφ) (ne_of_gt hφ') h

theorem growth_columnSpan_sub_le_sum_sub (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.isIntegralSaturated (U i)) (hV : ∀ i, T.isIntegralSaturated (V i))
    (h : ∀ i, V i ≤ U i) :
    T.growthRate (T.hom_isSaturated (span_bounded_elements_eq_top v U)) - T.growthRate (T.hom_isSaturated (span_bounded_elements_eq_top v V)) ≤ ∑ i, (T.growthRate (U i) - T.growthRate (V i)) := by
  have o : ∀ {U : κ → T.Sub Unit}, (∀ i, T.isIntegralSaturated (U i)) → span_bounded_elements_eq_top v U ≤ T.o.pow ρ :=
    fun hU => columnSpan_le_pow v fun i => (hU i).2.1.trans (pow_unit _).le
  have lim : ∀ {U : κ → T.Sub Unit}, (∀ i, T.isIntegralSaturated (U i)) →
      Tendsto (fun φ => T.shiftOverlap (span_bounded_elements_eq_top v U) φ / φ) atTop (𝓝 (T.growthRate (T.hom_isSaturated (span_bounded_elements_eq_top v U)))) :=
    fun hU => (Closed2.saturation_and_growth_limit (Closed2.matrixSpan_mem_closed v fun i => (hU i).1) (o hU)).2.2
  refine le_of_tendsto ((lim hU).sub (lim hV)) ?_
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  have nonneg : ∀ i, 0 ≤ φ * (T.growthRate (U i) - T.growthRate (V i)) := fun i => mul_nonneg hφ.le (sub_nonneg.2
    (ENNReal.toReal_mono (rel_shifted_base_ne_top (hU i).2.1 1) (T.rel_mono_left (h i) _)))
  have joinShiftedUnit : T.rel (span_bounded_elements_eq_top v U) (T.joinShiftedUnit φ (span_bounded_elements_eq_top v V)) ≤ ENNReal.ofReal (∑ i, φ * (T.growthRate (U i) - T.growthRate (V i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i]
    refine (rel_columnSpan_le_sum T.toMeasuredSystem v U (V := fun i => T.joinShiftedUnit φ (V i)) fun i => ?_).trans
      (Finset.sum_le_sum fun i _ => ?_)
    · have hC : T.o ∈ T.C Unit := pow_unit T.o ▸ Closed2.base_pow_mem_closed
      simp only [Closed2.joinShiftedUnit, Closed2.shift_pow φ hC, pow_unit]
      exact (SubmoduleModel.Sub.map_sup2 _ _ _).trans_le (sup_le_sup (mapVector_le_columnSpan v V i) (mapVector_le_pow _ _))
    · simpa only [inf_eq_right.2 (h i)] using (hU i).rel_le_mul_growth_rate_sub_inf (hV i) hφ.le
  have degree_blockSum_ge := T.rel_triangle (span_bounded_elements_eq_top v U) (T.joinShiftedUnit φ (span_bounded_elements_eq_top v V)) (T.scale2 φ (T.o.pow ρ))
  rw [Closed2.joinShiftedUnit, T.rel_sup_left] at degree_blockSum_ge
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, rel_shifted_base_ne_top (o hV) φ⟩)
    (degree_blockSum_ge.trans (add_le_add joinShiftedUnit le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (rel_shifted_base_ne_top (o hV) φ),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nonneg i), ← Finset.mul_sum] at real
  rw [← sub_div, div_le_iff₀' hφ, sub_le_iff_le_add]
  exact real
end Closed

end AuxiliaryTheory.SchemeComparison
