/- Reading edition
Defines saturated submodules with linear shift overlap growth, proves closure under meets
and block sums, constructs saturations as limits, and shows their growth rates are
additive and modular.
-/

module
public import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects
import P.Auxiliary.L.LatticeVolumeViaLeastUpperBounds
import P.Auxiliary.L.LatticeGrowthRateViaShifts

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace RelShift
set_option warn.classDefReducibility false
universe u

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convexOn_growth (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.shiftOverlap S) :=
  RelShift.convexOn_growth hS ho
private theorem real_measure_nonneg (S : T.Sub ι) : 0 ≤ T.growthRate S := ENNReal.toReal_nonneg
private theorem isIntegralSaturated.rel_tensor_origin_eq_mul_growth_rate (h : T.isIntegralSaturated S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.scale2 φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.growthRate S) := by
  rw [rel_shift_unit_eq_self_of_saturated h hφ, rel_self_shift_eq_mul_growthRate h hφ]

private theorem saturated_of_linear_growth (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ}
    (h : ∀ φ, 0 ≤ φ → T.shiftOverlap S φ = φ * r) : T.isIntegralSaturated S := by
  have hr : rho2 T S = r := tendsto_nhds_unique (tendsto_shiftOverlap_div hS ho)
    (tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => le_antisymm ?_ (le_inf (T.pow_le_pow_of_le t ht S hS) ((shift_le_shift_iff t hS base_pow_mem_closed).2 ho))⟩
  refine T.strict ?_
  have e := T.rel_add (le_inf (T.pow_le_pow_of_le t ht S hS) ((shift_le_shift_iff t hS base_pow_mem_closed).2 ho)) inf_le_left
  rw [T.rel_refl, rel_self_shift_eq_mul_rho hS ho ht, hr, ← ofReal_shiftOverlap ho ht, h t ht] at e
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (add_zero _).symm))

theorem saturated_iff_growth_eq_mul (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.isIntegralSaturated S ↔ ∀ φ, 0 ≤ φ → T.shiftOverlap S φ = φ * T.growthRate S :=
  ⟨fun h φ hφ => by rw [shiftOverlap, h.rel_tensor_origin_eq_mul_growth_rate hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (real_measure_nonneg S))],
    saturated_of_linear_growth hS ho⟩
theorem saturated_origin_pow_growth_rate : T.isIntegralSaturated (T.o.pow ι) ∧ T.growthRate (T.o.pow ι) = Fintype.card ι := by
  refine ⟨⟨base_pow_mem_closed, le_rfl, fun t ht => inf_eq_right.2 (T.pow_le_pow_of_le t ht _ base_pow_mem_closed)⟩, ?_⟩
  rw [growthRate, rel_unit_shift_unit zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem saturated_bot_growth_rate : T.isIntegralSaturated (⊥ : T.Sub ι) ∧ T.growthRate (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun _ _ => by rw [bot_inf_eq, shift_bot]⟩, by rw [growthRate, T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]⟩
theorem isIntegralSaturated.inf2 (h : T.isIntegralSaturated S) (h' : T.isIntegralSaturated S') : T.isIntegralSaturated (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [inf_inf_distrib_right, h.2.2 t ht, h'.2.2 t ht, shift_inf t h.1 h'.1]⟩
theorem isIntegralSaturated.inf_comap (h : T.isIntegralSaturated S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.isIntegralSaturated B) :
    T.isIntegralSaturated (S ⊓ B.comap2 g) := by
  refine ⟨T.inf_comap g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.scale2 t (T.o.pow ι) ≤ (T.scale2 t (T.o.pow κ)).comap2 g := SubmoduleModel.Sub.map_le_iff_le_comap3.1 <| by
    rw [← shift_map t g base_pow_mem_closed]
    exact (shift_le_shift_iff t (T.mapMem g _ base_pow_mem_closed) base_pow_mem_closed).2 (map_le_pow_of_le g le_rfl)
  rw [shift_inf_comap t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, SubmoduleModel.Sub.comap_inf2]
  exact le_antisymm (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans le)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))
theorem isIntegralSaturated.blockSum (h : T.isIntegralSaturated S) {B : T.Sub κ} (hB : T.isIntegralSaturated B) :
    T.isIntegralSaturated (S.blockSum B) ∧ T.growthRate (S.blockSum B) = T.growthRate S + T.growthRate B := by
  refine ⟨⟨T.sumMem S h.1 B hB.1, by rw [SubmoduleModel.Sub.pow_sum_eq_block_sum]; exact SubmoduleModel.Sub.prod_mono2 h.2.1 hB.2.1, fun t ht => ?_⟩, ?_⟩
  · rw [SubmoduleModel.Sub.pow_sum_eq_block_sum, shift_blockSum t base_pow_mem_closed base_pow_mem_closed, SubmoduleModel.Sub.prod_inf_prod, h.2.2 t ht, hB.2.2 t ht, shift_blockSum t h.1 hB.1]
  · rw [growthRate, SubmoduleModel.Sub.pow_sum_eq_block_sum, shift_blockSum 1 base_pow_mem_closed base_pow_mem_closed, T.rel_blockSum, ENNReal.toReal_add
      (rel_tensor_pow_ne_top h.2.1 zero_le_one) (rel_tensor_pow_ne_top hB.2.1 zero_le_one), growthRate, growthRate]
theorem isIntegralSaturated.eq_of_bound (h : T.isIntegralSaturated S) (h' : T.isIntegralSaturated S') (le : S ≤ S') (e : T.growthRate S' ≤ T.growthRate S) : S = S' := by
  refine le_antisymm le (le_of_le_joinShiftedUnit h'.1 h.1 fun φ => T.strict ?_)
  have := rel_shift_unit_split le φ
  rw [h'.rel_tensor_origin_eq_mul_growth_rate φ.cast_nonneg, h.rel_tensor_origin_eq_mul_growth_rate φ.cast_nonneg] at this
  have key : T.rel S' (T.joinShiftedUnit φ S) + ENNReal.ofReal (φ * T.growthRate S) ≤ 0 + ENNReal.ofReal (φ * T.growthRate S) := by
    rw [zero_add, ← this]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e φ.cast_nonneg)
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top key)
theorem isIntegralSaturated.rel_tensor_self (h : T.isIntegralSaturated S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale2 t S) = ENNReal.ofReal (t * T.growthRate S) := rel_self_shift_eq_mul_growthRate h ht
private theorem isIntegralSaturated.rel_eq_mul_growth_rate_sub_of_le (h : T.isIntegralSaturated S) (h' : T.isIntegralSaturated S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.joinShiftedUnit φ S') = ENNReal.ofReal (φ * (T.growthRate S - T.growthRate S')) := by
  have := rel_shift_unit_split le φ
  rw [h.rel_tensor_origin_eq_mul_growth_rate hφ, h'.rel_tensor_origin_eq_mul_growth_rate hφ] at this
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (real_measure_nonneg _)), this,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem isIntegralSaturated.rel_le_mul_growth_rate_sub_inf (h : T.isIntegralSaturated S) (h' : T.isIntegralSaturated S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.joinShiftedUnit φ S') ≤ ENNReal.ofReal (φ * (T.growthRate S - T.growthRate (S ⊓ S'))) :=
  (T.rel_anti_right S (sup_le_sup_right inf_le_right _)).trans_eq (h.rel_eq_mul_growth_rate_sub_of_le (h.inf2 h') inf_le_left hφ)

private theorem saturation_lub_and_rel_tendsto (hS : S ∈ T.C ι) :
    T.isClosedLUB (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.scale2 (-t) S) (T.hom_isSaturated S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.hom_isSaturated S) (T.joinShiftedUnit φ (T.o.pow ι ⊓ T.scale2 (-t) S))) atTop (𝓝 0) :=
  closedSup_monotone_tendsto (fun _ => (T.C ι).inf_mem base_pow_mem_closed (T.tensorPow_mem _ S hS))
    (fun _ _ st => inf_le_inf_left _ (shift_antitone (neg_le_neg (NNReal.coe_le_coe.2 st)) hS)) base_pow_mem_closed
    fun _ => inf_le_left
private theorem rel_saturation_tensor_origin (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.hom_isSaturated S) (T.scale2 φ (T.o.pow ι)) = T.rel S (T.scale2 φ S) := by
  have lim := ((saturation_lub_and_rel_tendsto hS).2 φ).add ((tendsto_shiftIncrement hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  have e : Tendsto (fun _ : ℝ≥0 => T.rel (T.hom_isSaturated S) (T.scale2 φ (T.o.pow ι))) atTop (𝓝 (T.rel S (T.scale2 φ S))) :=
    lim.congr fun t => by
      simp only [Function.comp_apply, id, shiftIncrement_eq_rel_neg_shift hS]
      exact (rel_shift_unit_split ((saturation_lub_and_rel_tendsto hS).1.2.1 _ ⟨t, rfl⟩) φ).symm
  exact tendsto_nhds_unique tendsto_const_nhds e
private theorem growth_rate_saturation_eq_increment (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.growthRate (T.hom_isSaturated S) = rho2 T S := by
  rw [growthRate, rel_saturation_tensor_origin hS ho zero_le_one, rho2]
theorem saturation_and_growth_limit (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.isIntegralSaturated (T.hom_isSaturated S) ∧ S ≤ T.hom_isSaturated S ∧
    Tendsto (fun φ => T.shiftOverlap S φ / φ) atTop (𝓝 (T.growthRate (T.hom_isSaturated S))) := by
  have sp := (saturation_lub_and_rel_tendsto hS).1
  have le : S ≤ T.hom_isSaturated S := (sp.2.1 _ ⟨0, rfl⟩).trans' (le_inf ho (by rw [NNReal.coe_zero, neg_zero, shift_zero hS]))
  refine ⟨saturated_of_linear_growth sp.1 (sp.2.2 _ base_pow_mem_closed fun _ ⟨_, e⟩ => e ▸ inf_le_left) (r := rho2 T S) fun φ hφ => ?_, le, ?_⟩
  · rw [shiftOverlap, rel_saturation_tensor_origin hS ho hφ, rel_self_shift_eq_mul_rho hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (rho_nonneg S))]
  · rw [growth_rate_saturation_eq_increment hS ho]
    exact tendsto_shiftOverlap_div hS ho
theorem saturation_le_of_le_saturated (hS : S ∈ T.C ι) (h' : T.isIntegralSaturated S') (le : S ≤ S') : T.hom_isSaturated S ≤ S' := by
  refine (saturation_lub_and_rel_tendsto hS).1.2.2 _ h'.1 ?_
  rintro _ ⟨t, rfl⟩
  have hX := (T.C ι).inf_mem base_pow_mem_closed (T.tensorPow_mem (-t) S' h'.1)
  refine (inf_le_inf_left _ ((shift_le_shift_iff _ hS h'.1).2 le)).trans ((shift_le_shift_iff t hX h'.1).1 ?_)
  rw [shift_inf t base_pow_mem_closed (T.tensorPow_mem _ S' h'.1), ← shift_add5 _ _ h'.1, add_neg_cancel, shift_zero h'.1, inf_comm,
    h'.2.2 t t.2]
theorem saturation_inf (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.hom_isSaturated (S ⊓ S') = T.hom_isSaturated S ⊓ T.hom_isSaturated S' := by
  have hi := (T.C ι).inf_mem hS hS'
  have p := (saturation_and_growth_limit hS ho).1.inf2 (saturation_and_growth_limit hS' ho').1
  have hs : T.hom_isSaturated S ⊔ T.hom_isSaturated S' ∈ T.C ι := (T.C ι).sup_mem (saturation_and_growth_limit hS ho).1.1 (saturation_and_growth_limit hS' ho').1.1
  have hInfLeft := saturation_and_growth_limit hi (inf_le_left.trans ho)
  refine hInfLeft.1.eq_of_bound p ?_ ?_
  · exact le_inf (saturation_le_of_le_saturated hi (saturation_and_growth_limit hS ho).1 (inf_le_left.trans (saturation_and_growth_limit hS ho).2.1))
      (saturation_le_of_le_saturated hi (saturation_and_growth_limit hS' ho').1 (inf_le_right.trans (saturation_and_growth_limit hS' ho').2.1))
  · have := rho_sup_add_rho_inf (saturation_and_growth_limit hS ho).1.1 (saturation_and_growth_limit hS ho).1.2.1 (saturation_and_growth_limit hS' ho').1.1 (saturation_and_growth_limit hS' ho').1.2.1
    have m := rho_mono ((T.C ι).sup_mem hS hS') hs (sup_le (saturation_and_growth_limit hS ho).1.2.1 (saturation_and_growth_limit hS' ho').1.2.1)
      (sup_le_sup (saturation_and_growth_limit hS ho).2.1 (saturation_and_growth_limit hS' ho').2.1)
    have := rho_sup_add_rho_inf hS ho hS' ho'
    rw [← growthRate_eq_rho (saturation_and_growth_limit hS ho).1, ← growthRate_eq_rho (saturation_and_growth_limit hS' ho').1, growth_rate_saturation_eq_increment hS ho, growth_rate_saturation_eq_increment hS' ho'] at *
    rw [growthRate_eq_rho p, growth_rate_saturation_eq_increment hi (inf_le_left.trans ho)]
    linarith
theorem saturation_map_saturation (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.hom_isSaturated ((T.hom_isSaturated S).map g) = T.hom_isSaturated (S.map g) := by
  have p := saturation_and_growth_limit hS ho
  have hm := T.mapMem g _ p.1.1
  have hm' := saturation_and_growth_limit hm (map_le_pow_of_le g p.1.2.1)
  have hn := saturation_and_growth_limit (T.mapMem g S hS) (map_le_pow_of_le g ho)
  refine (hn.1.eq_of_bound hm'.1 (saturation_le_of_le_saturated (T.mapMem g S hS) hm'.1 ((SubmoduleModel.Sub.map_mono2 g p.2.1).trans hm'.2.1)) ?_).symm
  have k := inf_ker_mem g hS
  have k' := inf_ker_mem g p.1.1
  have a := rho_eq_map_add_inf_ker g hS ho
  have b := rho_eq_map_add_inf_ker g p.1.1 p.1.2.1
  have := rho_mono k k' (inf_le_left.trans p.1.2.1) (inf_le_inf_right _ p.2.1)
  rw [growth_rate_saturation_eq_increment hm (map_le_pow_of_le g p.1.2.1), growth_rate_saturation_eq_increment (T.mapMem g S hS) (map_le_pow_of_le g ho)]
  rw [← growthRate_eq_rho p.1, growth_rate_saturation_eq_increment hS ho] at b
  linarith
theorem growth_rate_saturation_rank_nullity (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.growthRate (T.hom_isSaturated S) = T.growthRate (T.hom_isSaturated (S.map g)) + T.growthRate (T.hom_isSaturated (S ⊓ SubmoduleModel.Sub.comap2 g ⊥)) := by
  rw [growth_rate_saturation_eq_increment hS ho, growth_rate_saturation_eq_increment (T.mapMem g S hS) (map_le_pow_of_le g ho), growth_rate_saturation_eq_increment (inf_ker_mem g hS) (inf_le_left.trans ho),
    rho_eq_map_add_inf_ker g hS ho]
theorem growth_rate_saturation_modular (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.growthRate (T.hom_isSaturated (S ⊔ S')) + T.growthRate (T.hom_isSaturated (S ⊓ S')) = T.growthRate (T.hom_isSaturated S) + T.growthRate (T.hom_isSaturated S') := by
  rw [growth_rate_saturation_eq_increment ((T.C ι).sup_mem hS hS') (sup_le ho ho'), growth_rate_saturation_eq_increment ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho),
    growth_rate_saturation_eq_increment hS ho, growth_rate_saturation_eq_increment hS' ho', rho_sup_add_rho_inf hS ho hS' ho']

theorem exists_lub_volume_eq_integral {A : ℝ → T.Sub ι} (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.growthRate (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.isClosedLUB (Set.range fun b => T.scale2 (-b) (A b)) n ∧
      T.toMeasuredLattice.volume3 n = ∫ b, (T.growthRate (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  RelShift.exists_lub_volume_eq_integral hA anti int
set_option linter.unusedVariables false in
theorem isLUB_of_tensor_lub_of_top {A : ℝ → T.Sub ι} (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.isClosedLUB (Set.range fun b => T.scale2 (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.scale2 (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := exists_lub_directed (G := Set.range fun b => T.scale2 (-b) (A b))
    (by rintro _ ⟨c, rfl⟩; exact T.tensorPow_mem _ _ (hA c).1) ⟨b, congrArg (fun X => T.scale2 (-b) X) hb⟩ hn h.2.1
  exact (le_antisymm (lub.2 h.2.1) (h.2.2 N (T.closure3 ι hN) lub.1)) ▸ lub
end Closed2

end AuxiliaryTheory
