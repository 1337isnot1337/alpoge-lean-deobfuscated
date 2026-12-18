/- Reading edition
Defines heightAt S n as the monotone φ-limit of stepIndex (n.pow ι ⊓ scale2 (-φ) S)
S for integral saturated S and n ∈ T.L Unit. Proves shift, blockSum, submodularity,
kernel-image, left-inverse, Lipschitz, and Bounded2 dist-rel comparisons.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportI
import P.Auxiliary.L.LatticePointDistanceViaDrops

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace LatticeMetric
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
  refine tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup (height_aux_monotone hS hn)
    ⟨(T.rel (n.pow ι) (T.o.pow ι)).toReal, ?_⟩⟩
  rintro _ ⟨φ, rfl⟩
  exact (height_aux_monotone hS hn (le_max_left φ 0)).trans (stepIndex_inf_shift_le hS hn (le_max_right φ 0))

private theorem tendsto_heightAt_via_rel (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.growthRate S - (T.rel (T.scale2 (-φ) S) (n.pow ι)).toReal) atTop (𝓝 (T.heightAt S n)) :=
  (tendsto_heightAt hS hn).congr (stepIndex_inf_shift hS hn)

theorem mem_and_eq_volume_diff (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.scale2 (-φ) S ∈ T.L ι ∧ T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) S) S =
      T.toMeasuredLattice.relativeVolume (n.pow ι) - T.toMeasuredLattice.relativeVolume (n.pow ι ⊔ T.scale2 (-φ) S) + φ * T.growthRate S := by
  have hL : n.pow ι ⊔ T.scale2 (-φ) S ∈ T.L ι :=
    (mem_lattice_iff_rel_ne_top ((T.C ι).sup_mem (pow_mem_closed (T.lattice_le_closed _ hn)) (T.scale_mem _ _ hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ (pow_mem_lattice hn)).2 (T.rel_anti_right _ le_sup_left))
  refine ⟨hL, ?_⟩
  rw [← stepIndex_eq_volume_sub (pow_mem_lattice hn) hL, stepIndex_of_le le_sup_left, T.rel_sup_left_comm, stepIndex_inf_shift hS hn]
  ring

theorem heightAt_eq_of_le (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.scale2 (-φ) T.o) :
    T.heightAt S n = T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) S) S :=
  tendsto_nhds_unique (tendsto_heightAt hS hn) <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop φ).mono fun _ hψ => by simp only [inf_shift_neg_eq hS h hψ]

theorem le_heightAt (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.toSubmoduleModel.Sub ι} (h₁ : X ≤ n.pow ι)
    (h₂ : X ≤ T.scale2 (-φ) S) (hX : T.rel S X ≠ ∞) : T.stepIndex X S ≤ T.heightAt S n :=
  (stepIndex_mono (le_inf h₁ h₂) hX (rel_ne_top_of_le_shift hS inf_le_right)).trans
    ((height_aux_monotone hS hn).ge_of_tendsto (tendsto_heightAt hS hn) φ)

theorem heightAt_origin (hS : T.isIntegralSaturated S) : T.heightAt S T.o = 0 := by
  rw [heightAt_eq_of_le hS origin_mem_L2 (φ := 0) (by rw [neg_zero, shift_zero (T.lattice_le_closed _ origin_mem_L2)]), neg_zero, shift_zero hS.1,
    inf_eq_right.2 hS.2.1, stepIndex_self]

theorem heightAt_bot (hn : n ∈ T.L Unit) : T.heightAt (⊥ : T.toSubmoduleModel.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendsto_heightAt saturated_bot_growth_rate.1 hn) <| by
    simpa only [shift_bot, inf_bot_eq, stepIndex_self] using tendsto_const_nhds

theorem heightAt_origin_pow (hn : n ∈ T.L Unit) : T.heightAt (T.o.pow ι) n = Fintype.card ι * T.toMeasuredLattice.relativeVolume n := by
  have hN : n.pow ι ∈ T.L ι := pow_mem_lattice hn
  have hvol : T.toMeasuredLattice.relativeVolume (n.pow ι) = Fintype.card ι * T.toMeasuredLattice.relativeVolume n := by
    simp only [MeasuredLattice.relativeVolume, T.rel_pow_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, SubmoduleModel.Sub.pow_unit]
    ring
  have htail : Tendsto (fun φ : ℝ => T.rel (n.pow ι) (T.scale2 (-φ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN) (fun _ => zero_le)
      fun _ => le_self_add
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail).const_sub (T.toMeasuredLattice.relativeVolume (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero] at hlim
  refine tendsto_nhds_unique (tendsto_heightAt saturated_origin_pow_growth_rate.1 hn) (hvol ▸ hlim.congr fun φ => ?_)
  have hInfMem : n.pow ι ⊓ T.scale2 (-φ) (T.o.pow ι) ∈ T.L ι := (T.L ι).inf_mem hN (shift_mem_lattice _ (T.base_pow_mem ι))
  rw [stepIndex_eq_volume_sub hInfMem (T.base_pow_mem ι), MeasuredLattice.height_origin, Function.comp, ← T.rel_inf_right, ← stepIndex_of_ge inf_le_left,
    stepIndex_eq_volume_sub hN hInfMem]
  ring

theorem heightAt_shift (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.heightAt S (T.scale2 (-ϑ) n) = T.heightAt S n + ϑ * T.growthRate S := by
  have h := ((tendsto_heightAt_via_rel hS hn).comp (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.growthRate S)
  refine tendsto_nhds_unique (tendsto_heightAt_via_rel hS (shift_mem_lattice _ hn)) (h.congr fun φ => ?_)
  rw [← shift_pow _ (T.lattice_le_closed _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring, shift_add5 _ _ hS.1,
    rel_scale_scale _ (T.scale_mem _ _ hS.1) (pow_mem_closed (T.lattice_le_closed _ hn))]
  simp only [Function.comp, id]
  ring

theorem heightAt_blockSum {S' : T.toSubmoduleModel.Sub κ} (hS : T.isIntegralSaturated S) (hS' : T.isIntegralSaturated S') (hn : n ∈ T.L Unit) :
    T.heightAt (S.blockSum S') n = T.heightAt S n + T.heightAt S' n := by
  refine tendsto_nhds_unique (tendsto_heightAt_via_rel (hS.blockSum hS').1 hn)
    (((tendsto_heightAt_via_rel hS hn).add (tendsto_heightAt_via_rel hS' hn)).congr fun φ => ?_)
  rw [(hS.blockSum hS').2, shift_blockSum _ hS.1 hS'.1, SubmoduleModel.Sub.pow_sum_eq_block_sum, T.rel_blockSum,
    ENNReal.toReal_add (rel_shift_pow_ne_top hS hn _) (rel_shift_pow_ne_top hS' hn _)]
  ring

theorem heightAt_sub_le_rel (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.heightAt S n - T.heightAt S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((tendsto_heightAt_via_rel hS hn).sub (tendsto_heightAt_via_rel hS hn')) fun φ => ?_
  have h := ENNReal.toReal_le_add' (T.rel_triangle (T.scale2 (-φ) S) (n.pow ι) (n'.pow ι))
    (fun e => absurd e (rel_shift_pow_ne_top hS hn _))
    (fun e => absurd e (rel_ne_top (pow_mem_closed (T.lattice_le_closed _ hn)) (pow_mem_lattice hn')))
  rw [T.rel_pow_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem abs_heightAt_sub_le (hS : T.isIntegralSaturated S) (hS' : T.isIntegralSaturated S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.Bounded2 n φ) : |T.heightAt S' n - T.heightAt S n| ≤ φ * (T.growthRate S' - T.growthRate S) := by
  have hφ := nonneg_of_shift_le_shift (hb.1.trans hb.2)
  have h₁ : (T.rel (T.scale2 (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.scale2 (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (rel_shift_pow_ne_top hS' hn _) (T.rel_mono_left ((scale_le_scale_iff _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (rel_shift_pow_le_growth_diff hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (rel_shift_pow_ne_top hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (growth_rate_mono_of_integral_saturated hS' h)))] at h₂
  rw [heightAt_eq_of_le hS hn hb.2, heightAt_eq_of_le hS' hn hb.2, stepIndex_inf_shift hS hn, stepIndex_inf_shift hS' hn, abs_le]
  constructor <;> linarith

theorem heightAt_submodular {S'' : T.toSubmoduleModel.Sub ι} (hS : T.isIntegralSaturated S) (hS' : T.isIntegralSaturated S') (hS'' : T.isIntegralSaturated S'') (h : S ⊔ S' ≤ S'')
    (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.heightAt S n + T.heightAt S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.heightAt S'' n + T.heightAt (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendsto_heightAt_via_rel hS hn).add (tendsto_heightAt_via_rel hS' hn)).sub_const _)
    ((tendsto_heightAt_via_rel hS'' hn).add (tendsto_heightAt_via_rel (hS.inf2 hS') hn)) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hsup : S ⊔ S' ∈ T.C ι := (T.C ι).sup_mem hS.1 hS'.1
  have hRelNeTop4 := rel_ne_top (T.scale_mem (-φ) _ hsup) (pow_mem_lattice (ι := ι) hn)
  have h₁ := T.rel_triangle (T.scale2 (-φ) S'') (T.scale2 (-φ) (S ⊔ S')) (n.pow ι)
  rw [rel_scale_scale _ hS''.1 hsup] at h₁
  have h₂ := T.rel_submodular (T.scale2 (-φ) S) (T.scale2 (-φ) S') (n.pow ι)
  rw [← shift_sup _ hS.1 hS'.1, ← shift_inf _ hS.1 hS'.1] at h₂
  have h₃ := ENNReal.toReal_le_add h₂ (rel_shift_pow_ne_top hS hn _) (rel_shift_pow_ne_top hS' hn _)
  rw [ENNReal.toReal_add hRelNeTop4 (rel_shift_pow_ne_top (hS.inf2 hS') hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (rank_add_le hS hS' hS'' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin hRelNeTop4
  simp only
  linarith

theorem heightAt_le_kernel_add (t : Matrix κ ι ℤ) {S' : T.toSubmoduleModel.Sub κ} (hS : T.isIntegralSaturated S) (hK : T.isIntegralSaturated (S ⊓ SubmoduleModel.Sub.comap2 t ⊥))
    (hS' : T.isIntegralSaturated S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.heightAt S n ≤ T.heightAt (S ⊓ SubmoduleModel.Sub.comap2 t ⊥) n + T.heightAt S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendsto_heightAt_via_rel hS hn)
    (((tendsto_heightAt_via_rel hK hn).add (tendsto_heightAt_via_rel hS' hn)).add_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hMapMem : S.map t ∈ T.C κ := T.mapMem t S hS.1
  have hRelNeTop4 := rel_ne_top (T.scale_mem (-φ) _ hMapMem) (pow_mem_lattice (ι := κ) hn)
  have h₁ := T.rel_triangle (T.scale2 (-φ) S') (T.scale2 (-φ) (S.map t)) (n.pow κ)
  rw [rel_scale_scale _ hS'.1 hMapMem] at h₁
  have h₂ := T.rel_map_add_kernel_le t (T.scale2 (-φ) S) (SubmoduleModel.Sub.map_pow_le t n)
  rw [← shift_map _ _ hS.1, ← shift_bot (-φ), ← shift_inf_comap _ _ hS.1 (T.bot_mem' κ)] at h₂
  have h₃ := ENNReal.toReal_mono (rel_shift_pow_ne_top hS hn _) h₂
  rw [ENNReal.toReal_add hRelNeTop4 (rel_shift_pow_ne_top hK hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (growthRate_le_ker_add_image t hS hK hS' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin hRelNeTop4
  simp only
  linarith

theorem heightAt_map_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : T.isIntegralSaturated S)
    (hn : n ∈ T.L Unit) : T.heightAt (S.map t) n = T.heightAt S n := by
  refine ((tendsto_heightAt hS hn).congr fun φ => ?_).limUnder_eq
  rw [shift_map _ _ hS.1, inf_comm (n.pow κ), ← SubmoduleModel.Sub.map_inf_comap, SubmoduleModel.Sub.comap_pow_of_left_inverse h, stepIndex, stepIndex,
    T.rel_map_map_of_left_inverse h, T.rel_map_map_of_left_inverse h, inf_comm]

theorem exists_truncation_tendsto (x : T.toMeasuredLattice.X) : ∃ tr : ℕ → T.toMeasuredLattice.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.scale2 (-(φ : ℝ)) T.o ⊔ T.scale2 φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨trunc x, trunc_val x, tendsto_trunc x, tendsto_rel_trunc x⟩

theorem exists_point_of_bounded (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.Bounded2 n φ) : ∃ x : T.toMeasuredLattice.X, x.pt.1 = n :=
  ⟨pointOfBounds hn hb.1 hb.2, rfl⟩

theorem rel_le_dist (x x' : T.toMeasuredLattice.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := LatticeMetric.rel_le_dist x x'

theorem dist_sq_le_of_bounded (x x' : T.toMeasuredLattice.X) {φ : ℝ} (h : T.Bounded2 x.pt.1 φ) (h' : T.Bounded2 x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  dist_sq_le_of_bounds x x' h.1 h.2 h'.1 h'.2

end Closed2
end AuxiliaryTheory
