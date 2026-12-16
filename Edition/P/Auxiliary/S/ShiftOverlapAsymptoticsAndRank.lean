/- Reading edition
For closed S ≤ T.o.pow ι, proves shiftOverlap S convex on [0, ∞) with asymptotic slope rho2 T
S. Shows modularity, an image–kernel formula and growthRate = rho2 under integral saturation.
-/

module

public import P.Auxiliary.C.ClosedSubmoduleShiftsAndLimits
public import P.Auxiliary.R.RelativeMeasureModularity
public import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds
import P.Auxiliary.R.RealConvexityAndIntegralBounds

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.LatticeGrowth
open Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem shift_unit_mem (φ : ℝ) : T.scale2 φ (T.o.pow ι) ∈ T.C ι := T.scale_mem φ _ base_pow_mem_closed

theorem shift_shift_unit (s t : ℝ) : T.scale2 s (T.scale2 t (T.o.pow ι)) = T.scale2 (s + t) (T.o.pow ι) := (shift_add5 s t base_pow_mem_closed).symm

theorem rel_unit_shift_unit {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.scale2 φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← rel_scale_scale (-φ) base_pow_mem_closed (shift_unit_mem φ), shift_shift_unit, neg_add_cancel, shift_zero base_pow_mem_closed,
    T.scale_eq_neg_shift (-φ) ⟨_, T.base_pow_mem ι⟩, neg_neg]
  exact (T.shift_base_nonneg φ ι h).2

theorem rel_shift_unit_le (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.scale2 φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.rel_mono_left ho _).trans (rel_unit_shift_unit h).le

theorem rel_shift_unit_ne_top (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.scale2 φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rel_shift_unit_le ho h)

theorem ofReal_shiftOverlap (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.shiftOverlap S φ) = T.rel S (T.scale2 φ (T.o.pow ι)) := ENNReal.ofReal_toReal (rel_shift_unit_ne_top ho h)

theorem shiftOverlap_nonneg (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.shiftOverlap S φ := ENNReal.toReal_nonneg

theorem shiftOverlap_mono (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.shiftOverlap S φ ≤ T.shiftOverlap S' φ :=
  ENNReal.toReal_mono (rel_shift_unit_ne_top ho h) (T.rel_mono_left le _)

theorem rel_shift_unit_split (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.scale2 φ (T.o.pow ι)) = T.rel S (T.joinShiftedUnit φ B) + T.rel B (T.scale2 φ (T.o.pow ι)) := by
  rw [← T.rel_sup_left S, T.rel_add (le_sup_right : _ ≤ T.joinShiftedUnit φ B) (sup_le_sup_right le _), joinShiftedUnit, T.rel_sup_left,
    sup_comm S, T.rel_sup_eq_right_of_le le_sup_right]

def shiftIncrement (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.scale2 φ (T.o.pow ι)) (T.scale2 (φ + ϑ) (T.o.pow ι))

theorem rel_shift_add_eq_add_increment (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.scale2 (φ + ϑ) (T.o.pow ι)) = T.rel S (T.scale2 φ (T.o.pow ι)) + shiftIncrement S φ ϑ := by
  have le : T.scale2 (φ + ϑ) (T.o.pow ι) ≤ T.scale2 φ (T.o.pow ι) := shift_antitone (le_add_of_nonneg_right h) base_pow_mem_closed
  rw [← T.rel_inf_right, T.rel_add (inf_le_inf_left S le) inf_le_left, T.rel_inf_right, shiftIncrement]
  congr 1
  exact T.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_right_comm S _ S, inf_idem])

theorem shiftIncrement_le (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : shiftIncrement S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  refine (T.rel_mono_left inf_le_right _).trans_eq ?_
  rw [← shift_shift_unit, rel_scale_scale φ base_pow_mem_closed (shift_unit_mem ϑ), rel_unit_shift_unit h]

theorem shiftIncrement_ne_top (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : shiftIncrement S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (shiftIncrement_le S φ h)

theorem shiftOverlap_sub_eq_increment (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hTheta13 : 0 ≤ ϑ) :
    T.shiftOverlap S (φ + ϑ) - T.shiftOverlap S φ = (shiftIncrement S φ ϑ).toReal := by
  rw [shiftOverlap, rel_shift_add_eq_add_increment S φ hTheta13, ENNReal.toReal_add (rel_shift_unit_ne_top ho hφ) (shiftIncrement_ne_top S φ hTheta13), shiftOverlap,
    add_sub_cancel_left]

theorem shiftIncrement_le_translate (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : shiftIncrement S φ ϑ ≤ shiftIncrement S (δ + φ) ϑ := by
  rw [shiftIncrement, shiftIncrement, ← rel_scale_scale δ ((T.C ι).inf_mem hS (shift_unit_mem φ)) (shift_unit_mem _), shift_inf δ hS (shift_unit_mem φ),
    shift_shift_unit, shift_shift_unit, add_assoc]
  exact T.rel_mono_left (inf_le_inf_right _ (T.scale_le_self δ hδ S hS)) _

theorem shiftIncrement_eq_rel_neg_shift (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    shiftIncrement S φ ϑ = T.rel (T.o.pow ι ⊓ T.scale2 (-φ) S) (T.scale2 ϑ (T.o.pow ι)) := by
  have hφ := T.scale_mem (-φ) S hS
  rw [← rel_scale_scale φ ((T.C ι).inf_mem base_pow_mem_closed hφ) (shift_unit_mem _), shift_inf φ base_pow_mem_closed hφ, ← shift_add5 _ _ hS,
    add_neg_cancel, shift_zero hS, shift_shift_unit, inf_comm, shiftIncrement]

theorem continuousOn_shiftOverlap (ho : S ≤ T.o.pow ι) : ContinuousOn (T.shiftOverlap S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_le_add_mul (Fintype.card ι) fun x hx y hy => ?_).continuousOn
  rcases le_total x y with h | h
  · have := shiftOverlap_sub_eq_increment ho hx (sub_nonneg.2 h)
    rw [add_sub_cancel] at this
    have h₁ : 0 ≤ ((Fintype.card ι : NNReal) : ℝ) * dist x y := by positivity
    linarith [ENNReal.toReal_nonneg (a := shiftIncrement S x (y - x))]
  · have := shiftOverlap_sub_eq_increment ho hy (sub_nonneg.2 h)
    have h₁ := ENNReal.toReal_le_of_le_ofReal (by positivity [sub_nonneg.2 h]) (shiftIncrement_le S y (sub_nonneg.2 h))
    rw [add_sub_cancel] at this
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), NNReal.coe_natCast]
    linarith

theorem convexOn_shiftOverlap (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.shiftOverlap S) := by
  refine convexOn_Ici_of_midpoint_convex (continuousOn_shiftOverlap ho) fun c h h₀ hc => ?_
  have h₁ := shiftOverlap_sub_eq_increment ho hc h₀
  have h₂ := shiftOverlap_sub_eq_increment ho (show 0 ≤ c by linarith) h₀
  have h₃ := ENNReal.toReal_mono (shiftIncrement_ne_top S _ h₀) (shiftIncrement_le_translate hS (c - h) h h₀)
  rw [add_sub_cancel] at h₃
  rw [sub_add_cancel] at h₁
  linarith

theorem tendsto_shiftIncrement (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => shiftIncrement S φ t) atTop (𝓝 (T.rel S (T.scale2 t S))) := by
  have lim := (tendsto_rel_joinShiftedUnit hS (T.scale_mem t S hS)).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  refine lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have e := rel_shift_unit_split (T.scale_le_self t ht S hS) (φ + t)
  rw [rel_shift_add_eq_add_increment S φ ht, add_comm φ t, ← shift_shift_unit, rel_scale_scale t hS (shift_unit_mem φ), add_comm] at e
  change T.rel (T.joinShiftedUnit (φ + t) S) (T.joinShiftedUnit (φ + t) (T.scale2 t S)) = shiftIncrement S φ t
  rw [(ENNReal.add_left_inj (rel_shift_unit_ne_top ho hφ)).1 e, add_comm φ t, joinShiftedUnit, sup_comm, joinShiftedUnit,
    T.rel_sup_eq_right_of_le le_sup_right]

theorem rel_self_shift_ne_top (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale2 t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendsto_shiftIncrement hS ho ht) fun φ => shiftIncrement_le S φ ht)

variable (T) in
def rho2 (S : T.Sub ι) : ℝ := (T.rel S (T.scale2 1 S)).toReal

theorem rho_nonneg (S : T.Sub ι) : 0 ≤ rho2 T S := ENNReal.toReal_nonneg

theorem rel_self_shift_eq_mul_rho (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale2 t S) = ENNReal.ofReal (t * rho2 T S) := by
  have lin := additive_nonneg_eq_mul_one (l := fun a => (T.rel S (T.scale2 a S)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) ht
  · rw [rho2, ← lin, ENNReal.ofReal_toReal (rel_self_shift_ne_top hS ho ht)]
  · rw [← ENNReal.toReal_add (rel_self_shift_ne_top hS ho ha) (rel_self_shift_ne_top hS ho hb),
      T.rel_add (shift_antitone (le_add_of_nonneg_right hb) hS) (T.scale_le_self a ha S hS), shift_add5 a b hS,
      rel_scale_scale a hS (T.scale_mem b S hS)]

theorem tendsto_shiftOverlap_diff (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.shiftOverlap S (φ + t) - T.shiftOverlap S φ) atTop (𝓝 (t * rho2 T S)) := by
  have lim := (ENNReal.tendsto_toReal (rel_self_shift_ne_top hS ho ht)).comp (tendsto_shiftIncrement hS ho ht)
  rw [rel_self_shift_eq_mul_rho hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (rho_nonneg S))] at lim
  exact lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (shiftOverlap_sub_eq_increment ho hφ ht).symm)

theorem tendsto_shiftOverlap_div (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.shiftOverlap S φ / φ) atTop (𝓝 (rho2 T S)) := by
  refine tendsto_div_self_of_convexOn (convexOn_shiftOverlap hS ho) (shiftOverlap_nonneg S) (fun φ hφ => ?_)
    (by simpa using tendsto_shiftOverlap_diff hS ho zero_le_one)
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hφ (rho_nonneg S)) ?_
  rw [← rel_self_shift_eq_mul_rho hS ho hφ]
  exact T.rel_anti_right S ((scale_le_scale_iff φ hS base_pow_mem_closed).2 ho)

theorem rho_mono (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : rho2 T S ≤ rho2 T S' :=
  le_of_tendsto_of_tendsto (tendsto_shiftOverlap_div hS (le.trans ho)) (tendsto_shiftOverlap_div hS' ho)
    ((eventually_ge_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (shiftOverlap_mono ho le hφ) hφ)

theorem rho_sup_add_rho_inf (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    rho2 T (S ⊔ S') + rho2 T (S ⊓ S') = rho2 T S + rho2 T S' := by
  have e := T.rel_add_rel_eq_rel_sup_add_rel_inf (T.scale_le_self 1 zero_le_one S hS) (T.scale_le_self 1 zero_le_one S' hS')
  rw [← shift_sup 1 hS hS', ← shift_inf 1 hS hS'] at e
  rw [rho2, rho2, rho2, rho2, ← ENNReal.toReal_add (rel_self_shift_ne_top hS ho zero_le_one)
    (rel_self_shift_ne_top hS' ho' zero_le_one), e, ENNReal.toReal_add
    (rel_self_shift_ne_top ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (rel_self_shift_ne_top ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one)]

theorem map_le_pow_of_le (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (SubmoduleModel.Sub.map_mono2 g ho).trans (SubmoduleModel.Sub.map_pow_le g _)

theorem inf_ker_mem (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ SubmoduleModel.Sub.comap2 g ⊥ ∈ T.C ι :=
  T.inf_comap g S hS ⊥ (T.bot_mem' κ)

theorem rho_eq_map_add_inf_ker (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    rho2 T S = rho2 T (S.map g) + rho2 T (S ⊓ SubmoduleModel.Sub.comap2 g ⊥) := by
  have e : T.rel (S ⊓ SubmoduleModel.Sub.comap2 g ⊥) (T.scale2 1 S) =
      T.rel (S ⊓ SubmoduleModel.Sub.comap2 g ⊥) (T.scale2 1 (S ⊓ SubmoduleModel.Sub.comap2 g ⊥)) := by
    rw [shift_inf_comap 1 g hS (T.bot_mem' κ), shift_bot]
    exact T.rel_eq_of_inf_eq (by rw [inf_comm (T.scale2 1 S), ← inf_assoc, inf_right_idem])
  rw [rho2, T.rel_eq_rel_map_add_rel_kernel g (T.scale_le_self 1 zero_le_one S hS), e, ← shift_map 1 g hS, ENNReal.toReal_add
    (rel_self_shift_ne_top (T.mapMem g S hS) (map_le_pow_of_le g ho) zero_le_one)
    (rel_self_shift_ne_top (inf_ker_mem g hS) (inf_le_left.trans ho) zero_le_one), rho2, rho2]

theorem rel_shift_unit_eq_self_of_saturated (h : T.isIntegralSaturated S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale2 t (T.o.pow ι)) = T.rel S (T.scale2 t S) := by rw [← h.2.2 t ht, T.rel_inf_right]

theorem growthRate_eq_rho (h : T.isIntegralSaturated S) : T.growthRate S = rho2 T S := by rw [growthRate, rel_shift_unit_eq_self_of_saturated h zero_le_one, rho2]

theorem rel_self_shift_eq_mul_growthRate (h : T.isIntegralSaturated S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale2 t S) = ENNReal.ofReal (t * T.growthRate S) := by rw [rel_self_shift_eq_mul_rho h.1 h.2.1 ht, growthRate_eq_rho h]

end AuxiliaryTheory.LatticeGrowth
