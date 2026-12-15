/- Reading edition
Defines a limiting height of a saturated submodule relative to a lattice element and
proves monotonicity, additivity, shift rules, submodularity, invariance under invertible
maps, and distance estimates.
-/

module
public import P.Analytic.S.SingleModuleReexportI
import P.Auxiliary.L.LatticeMetricDropFunction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace BaseLattice
namespace Closed2
variable (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ]

def heightAt (S : T.toSubmoduleModel.Sub ι) (n : T.toSubmoduleModel.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) S) S

def Bounded2 (n : T.toSubmoduleModel.Sub Unit) (φ : ℝ) : Prop := T.scale2 φ T.o ≤ n ∧ n ≤ T.scale2 (-φ) T.o

variable {T} {S S' : T.toSubmoduleModel.Sub ι} {n n' : T.toSubmoduleModel.Sub Unit}

theorem height_aux_monotone (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) S) S := fun _ _ h =>
  stepIndex_mono (inf_le_inf_left _ (shift_antitone (neg_le_neg h) hS.1)) (rel_inf_shift_ne_top hS hn _)
    (rel_ne_top_of_le_shift hS inf_le_right)

theorem tendsto_heightAt (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) S) S) atTop (𝓝 (T.heightAt S n)) := by
  have mono := height_aux_monotone hS hn
  have h := tendsto_atTop_ciSup mono ⟨_, Set.forall_mem_range.2 fun φ =>
    (mono (le_max_left φ 0)).trans (stepIndex_inf_shift_le hS hn (le_max_right φ 0))⟩
  rwa [heightAt, h.limUnder_eq]

private theorem tendsto_heightAt_via_rel (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.growthRate S - (T.rel (T.scale2 (-φ) S) (n.pow ι)).toReal) atTop
      (𝓝 (T.heightAt S n)) :=
  (tendsto_heightAt hS hn).congr fun φ => stepIndex_inf_shift hS hn φ

theorem mem_and_eq_volume_diff (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.scale2 (-φ) S ∈ T.L ι ∧ T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) S) S =
      T.toMeasuredLattice.volume3 (n.pow ι) - T.toMeasuredLattice.volume3 (n.pow ι ⊔ T.scale2 (-φ) S) + φ * T.growthRate S := by
  have hN := pow_mem_lattice (ι := ι) hn
  have mem : n.pow ι ⊔ T.scale2 (-φ) S ∈ T.L ι :=
    (mem_lattice_iff_rel_ne_top ((T.C ι).sup_mem (T.closure3 ι hN) (T.tensorPow_mem _ S hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ hN).2 (T.toMeasuredSystem.rel_anti_right _ le_sup_left))
  have e := stepIndex_eq_volume_sub mem hN
  rw [stepIndex_of_ge le_sup_left, T.toMeasuredSystem.rel_sup_left_comm] at e
  exact ⟨mem, by rw [stepIndex_inf_shift hS hn]; linarith⟩

theorem heightAt_eq_of_le (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.scale2 (-φ) T.o) :
    T.heightAt S n = T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) S) S :=
  tendsto_nhds_unique (tendsto_heightAt hS hn) (tendsto_const_nhds.congr'
    ((eventually_ge_atTop φ).mono fun _ hψ => (congrArg (T.stepIndex · S) (signedStep_eq hS h hψ)).symm))

theorem le_heightAt (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.toSubmoduleModel.Sub ι}
    (h₁ : X ≤ n.pow ι) (h₂ : X ≤ T.scale2 (-φ) S) (hX : T.rel S X ≠ ∞) : T.stepIndex X S ≤ T.heightAt S n :=
  (stepIndex_mono (le_inf h₁ h₂) hX (rel_ne_top_of_le_shift hS inf_le_right)).trans
    ((height_aux_monotone hS hn).ge_of_tendsto (tendsto_heightAt hS hn) φ)

theorem heightAt_origin (hS : T.isIntegralSaturated S) : T.heightAt S T.o = 0 := by
  rw [heightAt_eq_of_le hS base_mem_unit (φ := 0) (le_of_eq (by rw [neg_zero, shift_zero (T.closure3 _ base_mem_unit)])),
    neg_zero, shift_zero hS.1, inf_eq_right.2 hS.2.1, stepIndex_self]

theorem heightAt_bot (hn : n ∈ T.L Unit) : T.heightAt (⊥ : T.toSubmoduleModel.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendsto_heightAt saturated_bot_growth_rate.1 hn)
    (tendsto_const_nhds.congr fun φ => by rw [shift_bot, inf_bot_eq, stepIndex_self])

theorem heightAt_origin_pow (hn : n ∈ T.L Unit) :
    T.heightAt (T.o.pow ι) n = Fintype.card ι * T.toMeasuredLattice.volume3 n := by
  have hN := pow_mem_lattice (ι := ι) hn
  have hO := saturated_origin_pow_growth_rate (T := T) (ι := ι)
  have e : T.toMeasuredLattice.volume3 (n.pow ι) = Fintype.card ι * T.toMeasuredLattice.volume3 n := by
    simp only [MeasuredLattice.volume3, T.toMeasuredSystem.rel_pow_eq_card_mul, pow_unit, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    ring
  have t := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN)
    (fun _ => zero_le) fun _ => le_self_add
  have t0 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t).const_sub
    (T.toMeasuredLattice.volume3 (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero, e] at t0
  refine tendsto_nhds_unique (tendsto_heightAt hO.1 hn) (t0.congr fun φ => ?_)
  obtain ⟨mem, h⟩ := mem_and_eq_volume_diff hO.1 hn φ
  have e2 := stepIndex_eq_volume_sub mem (shift_mem_lattice (-φ) (T.base_mem_closed ι))
  rw [stepIndex_of_ge le_sup_right, T.toMeasuredSystem.rel_sup_left, volume_shift _ (T.base_mem_closed ι), MeasuredLattice.height_origin] at e2
  rw [h, hO.2, Function.comp_apply]
  linarith

theorem heightAt_shift (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.heightAt S (T.scale2 (-ϑ) n) = T.heightAt S n + ϑ * T.growthRate S := by
  refine tendsto_nhds_unique (tendsto_heightAt_via_rel hS (shift_mem_lattice _ hn)) ((((tendsto_heightAt_via_rel hS hn).comp
    (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.growthRate S)).congr fun φ => ?_)
  rw [Function.comp_apply, id, ← shift_pow _ (T.closure3 _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring,
    shift_add5 _ _ hS.1, rel_tensor_self _ (T.tensorPow_mem _ _ hS.1) (pow_mem_scaled_span (T.closure3 _ hn))]
  ring

theorem heightAt_blockSum {S' : T.toSubmoduleModel.Sub κ} (hS : T.isIntegralSaturated S) (hS' : T.isIntegralSaturated S') (hn : n ∈ T.L Unit) :
    T.heightAt (S.blockSum S') n = T.heightAt S n + T.heightAt S' n :=
  tendsto_nhds_unique (tendsto_heightAt_via_rel (hS.blockSum hS').1 hn)
    (((tendsto_heightAt_via_rel hS hn).add (tendsto_heightAt_via_rel hS' hn)).congr fun φ => by
      rw [(hS.blockSum hS').2, shift_blockSum _ hS.1 hS'.1, SubmoduleModel.Sub.pow_sum_eq_block_sum, T.toMeasuredSystem.rel_blockSum,
        ENNReal.toReal_add (rel_shift_pow_ne_top hS hn _) (rel_shift_pow_ne_top hS' hn _)]
      ring)

theorem heightAt_sub_le_rel (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.heightAt S n - T.heightAt S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((tendsto_heightAt_via_rel hS hn).sub (tendsto_heightAt_via_rel hS hn')) fun φ => ?_
  have ha := rel_shift_pow_ne_top hS hn (-φ)
  have hb := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card ι))
    (BaseLattice.rel_ne_top (T.closure3 _ hn) hn')
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, hb⟩)
    (T.toMeasuredSystem.rel_pow_eq_card_mul ι n n' ▸ T.toMeasuredSystem.rel_triangle (T.scale2 (-φ) S) (n.pow ι) (n'.pow ι))
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem abs_heightAt_sub_le (hS : T.isIntegralSaturated S) (hS' : T.isIntegralSaturated S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.Bounded2 n φ) : |T.heightAt S' n - T.heightAt S n| ≤ φ * (T.growthRate S' - T.growthRate S) := by
  have hφ := nonneg_of_shift_le_shift (hb.1.trans hb.2)
  have hr := growth_rate_mono_of_integral_saturated hS' h
  have ha := rel_shift_pow_ne_top hS hn (-φ)
  rw [heightAt_eq_of_le hS hn hb.2, heightAt_eq_of_le hS' hn hb.2, stepIndex_inf_shift hS hn, stepIndex_inf_shift hS' hn]
  have up := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ha⟩)
    (rel_shift_pow_le_growth_diff hS hS' h hφ hb.1)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ha,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg two_pos.le hφ) (sub_nonneg.2 hr))] at up
  have lo := ENNReal.toReal_mono (rel_shift_pow_ne_top hS' hn _)
    (T.toMeasuredSystem.rel_mono_left ((shift_le_shift_iff (-φ) hS.1 hS'.1).2 h) (n.pow ι))
  rw [abs_le]
  constructor <;> linarith

theorem heightAt_submodular {S'' : T.toSubmoduleModel.Sub ι} (hS : T.isIntegralSaturated S) (hS' : T.isIntegralSaturated S') (hS'' : T.isIntegralSaturated S'')
    (h : S ⊔ S' ≤ S'') (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.heightAt S n + T.heightAt S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.heightAt S'' n + T.heightAt (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendsto_heightAt_via_rel hS hn).add (tendsto_heightAt_via_rel hS' hn)).sub_const _)
    ((tendsto_heightAt_via_rel hS'' hn).add (tendsto_heightAt_via_rel (hS.inf2 hS') hn))
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have sub := T.toMeasuredSystem.rel_submodular (T.scale2 (-φ) S) (T.scale2 (-φ) S') (n.pow ι)
  rw [← shift_sup _ hS.1 hS'.1, ← shift_inf _ hS.1 hS'.1] at sub
  have degree_blockSum_ge := T.toMeasuredSystem.rel_triangle (T.scale2 (-φ) S'') (T.scale2 (-φ) (S ⊔ S')) (n.pow ι)
  rw [rel_tensor_self _ hS''.1 ((T.C ι).sup_mem hS.1 hS'.1)] at degree_blockSum_ge
  have ha := rel_shift_pow_ne_top hS hn (-φ)
  have hb := rel_shift_pow_ne_top hS' hn (-φ)
  have key := calc T.rel (T.scale2 (-φ) S'') (n.pow ι) + T.rel (T.scale2 (-φ) (S ⊓ S')) (n.pow ι)
      _ ≤ T.rel S'' (S ⊔ S') + T.rel (T.scale2 (-φ) (S ⊔ S')) (n.pow ι) +
          T.rel (T.scale2 (-φ) (S ⊓ S')) (n.pow ι) :=
        add_le_add degree_blockSum_ge le_rfl
      _ ≤ T.rel S'' (S ⊔ S') +
          (T.rel (T.scale2 (-φ) S) (n.pow ι) + T.rel (T.scale2 (-φ) S') (n.pow ι)) := by
        rw [add_assoc]
        exact add_le_add le_rfl sub
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.add_ne_top.2 ⟨ha, hb⟩⟩) key
  rw [ENNReal.toReal_add hfin (ENNReal.add_ne_top.2 ⟨ha, hb⟩), ENNReal.toReal_add ha hb,
    ENNReal.toReal_add (rel_shift_pow_ne_top hS'' hn _) (rel_shift_pow_ne_top (hS.inf2 hS') hn _)] at this
  beta_reduce
  nlinarith [rank_add_le hS hS' hS'' h]

theorem heightAt_le_kernel_add (t : Matrix κ ι ℤ) {S' : T.toSubmoduleModel.Sub κ} (hS : T.isIntegralSaturated S)
    (hK : T.isIntegralSaturated (S ⊓ SubmoduleModel.Sub.comap2 t ⊥))
    (hS' : T.isIntegralSaturated S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.heightAt S n ≤ T.heightAt (S ⊓ SubmoduleModel.Sub.comap2 t ⊥) n + T.heightAt S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendsto_heightAt_via_rel hS hn)
    (((tendsto_heightAt_via_rel hK hn).add (tendsto_heightAt_via_rel hS' hn)).add_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hTransfer := T.toMeasuredSystem.rel_map_add_kernel_le t (T.scale2 (-φ) S) (SubmoduleModel.Sub.map_pow_le t n)
  rw [← shift_map _ t hS.1, ← shift_bot (-φ), ← shift_inf_comap _ t hS.1 (T.bot_mem' κ)] at hTransfer
  have degree_blockSum_ge := T.toMeasuredSystem.rel_triangle (T.scale2 (-φ) S') (T.scale2 (-φ) (S.map t)) (n.pow κ)
  rw [rel_tensor_self _ hS'.1 (T.mapMem t S hS.1)] at degree_blockSum_ge
  have ha := rel_shift_pow_ne_top hS' hn (-φ)
  have hb := rel_shift_pow_ne_top hK hn (-φ)
  have key := calc T.rel (T.scale2 (-φ) S') (n.pow κ) + T.rel (T.scale2 (-φ) (S ⊓ SubmoduleModel.Sub.comap2 t ⊥)) (n.pow ι)
      _ ≤ T.rel S' (S.map t) + T.rel (T.scale2 (-φ) (S.map t)) (n.pow κ) +
          T.rel (T.scale2 (-φ) (S ⊓ SubmoduleModel.Sub.comap2 t ⊥)) (n.pow ι) := add_le_add degree_blockSum_ge le_rfl
      _ ≤ T.rel S' (S.map t) + T.rel (T.scale2 (-φ) S) (n.pow ι) := by
        rw [add_assoc]
        exact add_le_add le_rfl hTransfer
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, rel_shift_pow_ne_top hS hn _⟩) key
  rw [ENNReal.toReal_add hfin (rel_shift_pow_ne_top hS hn _), ENNReal.toReal_add ha hb] at this
  beta_reduce
  nlinarith [growthRate_le_ker_add_image t hS hK hS' h]

theorem heightAt_map_invertible [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) : T.heightAt (S.map t) n = T.heightAt S n := by
  unfold heightAt
  congr 1
  funext φ
  rw [shift_map _ t hS.1, inf_comm, ← SubmoduleModel.Sub.map_inf_comap, SubmoduleModel.Sub.comap_pow_of_left_inverse h, Closed2.stepIndex,
    Closed2.stepIndex, T.toMeasuredSystem.rel_map_eq h, T.toMeasuredSystem.rel_map_eq h, inf_comm (T.scale2 (-φ) S)]

theorem exists_truncation_tendsto (x : T.toMeasuredLattice.X) : ∃ tr : ℕ → T.toMeasuredLattice.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.scale2 (-(φ : ℝ)) T.o ⊔ T.scale2 φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨BaseLattice.trunc x, BaseLattice.trunc_val x, BaseLattice.tendsto_trunc x, BaseLattice.tendsto_rel_trunc x⟩

theorem exists_point_of_bounded (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.Bounded2 n φ) :
    ∃ x : T.toMeasuredLattice.X, x.pt.1 = n :=
  ⟨BaseLattice.trivialAbelianVariety hn hb.1 hb.2, rfl⟩

theorem rel_le_dist (x x' : T.toMeasuredLattice.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' :=
  BaseLattice.rel_le_dist x x'

theorem dist_sq_le_of_bounded (x x' : T.toMeasuredLattice.X) {φ : ℝ} (h : T.Bounded2 x.pt.1 φ)
    (h' : T.Bounded2 x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  BaseLattice.reduction_dist_sq_le_step_error_sum x x' h.1 h.2 h'.1 h'.2

end Closed2
end AuxiliaryTheory
