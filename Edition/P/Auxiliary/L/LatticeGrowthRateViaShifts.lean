/- Reading edition
Studies the overlap of a subobject with shifted unit powers, proving Lipschitz, convexity
and increment limits. Defines the growth rate ρ and shows it is monotone, modular and
agrees with saturated growth.
-/

module
public import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects
public import P.Auxiliary.R.RelativeRankModularIdentity
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension
import P.Auxiliary.M.MidpointConvexityAndAntitoneIntegrals

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.RelShift
open Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem shift_unit_mem (φ : ℝ) : T.scale2 φ (T.o.pow ι) ∈ T.C ι := T.tensorPow_mem φ _ base_pow_mem_closed

theorem shift_shift_unit (s t : ℝ) : T.scale2 s (T.scale2 t (T.o.pow ι)) = T.scale2 (s + t) (T.o.pow ι) :=
  (shift_add5 s t base_pow_mem_closed).symm

theorem rel_unit_shift_unit {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.scale2 φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← rel_tensor_self (-φ) base_pow_mem_closed (shift_unit_mem φ), shift_shift_unit, neg_add_cancel, shift_zero base_pow_mem_closed,
    show T.scale2 (-φ) (T.o.pow ι) = _ from T.tensorPowEqShift (-φ) ⟨_, T.base_mem_closed ι⟩, neg_neg]; exact (T.shift_closed φ ι h).2

theorem rel_shift_unit_le (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.scale2 φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.rel_mono_left ho _).trans (rel_unit_shift_unit h).le

theorem rel_tensor_pow_ne_top (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.scale2 φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rel_shift_unit_le ho h)

theorem ofReal_shiftOverlap (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.shiftOverlap S φ) = T.rel S (T.scale2 φ (T.o.pow ι)) :=
  ENNReal.ofReal_toReal (rel_tensor_pow_ne_top ho h)

theorem shiftOverlap_nonneg (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.shiftOverlap S φ := ENNReal.toReal_nonneg

theorem shiftOverlap_mono (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.shiftOverlap S φ ≤ T.shiftOverlap S' φ :=
  ENNReal.toReal_mono (rel_tensor_pow_ne_top ho h) (T.rel_mono_left le _)

private theorem rel_chain (S : T.Sub ι) {Q Q' : T.Sub ι} (h : Q' ≤ Q) :
    T.rel S Q' = T.rel S Q + T.rel (S ⊓ Q) Q' := by
  rw [← T.rel_refl S Q', T.rel_add (inf_le_inf_left S h) inf_le_left, T.rel_refl]; congr 1
  exact T.rel_eq_of_inf_eq (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
    (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)))

theorem rel_shift_unit_split (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.scale2 φ (T.o.pow ι)) = T.rel S (T.joinShiftedUnit φ B) + T.rel B (T.scale2 φ (T.o.pow ι)) := by
  rw [rel_chain S (le_sup_right : T.scale2 φ (T.o.pow ι) ≤ T.joinShiftedUnit φ B)]; congr 1
  rw [inf_comm, sup_inf_assoc_of_le _ le, sup_comm, T.rel_sup_eq_right_of_le inf_le_left]

def shiftIncrement (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.scale2 φ (T.o.pow ι)) (T.scale2 (φ + ϑ) (T.o.pow ι))

theorem rel_shift_add_eq_add_increment (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.scale2 (φ + ϑ) (T.o.pow ι)) = T.rel S (T.scale2 φ (T.o.pow ι)) + shiftIncrement S φ ϑ :=
  rel_chain S (shift_antitone (le_add_of_nonneg_right h) base_pow_mem_closed)

theorem shiftIncrement_le (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : shiftIncrement S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  unfold shiftIncrement; refine (T.rel_mono_left inf_le_right _).trans (le_of_eq ?_)
  rw [← shift_shift_unit, rel_tensor_self φ base_pow_mem_closed (shift_unit_mem ϑ), rel_unit_shift_unit h]

theorem shiftIncrement_ne_top (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : shiftIncrement S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (shiftIncrement_le S φ h)

theorem shiftOverlap_sub_eq_increment (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hTheta13 : 0 ≤ ϑ) :
    T.shiftOverlap S (φ + ϑ) - T.shiftOverlap S φ = (shiftIncrement S φ ϑ).toReal := by
  unfold Closed2.shiftOverlap
  rw [rel_shift_add_eq_add_increment S φ hTheta13, ENNReal.toReal_add (rel_tensor_pow_ne_top ho hφ) (shiftIncrement_ne_top S φ hTheta13), add_sub_cancel_left]

theorem shiftIncrement_le_translate (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : shiftIncrement S φ ϑ ≤ shiftIncrement S (δ + φ) ϑ := by
  unfold shiftIncrement
  rw [← rel_tensor_self δ ((T.C ι).inf_mem hS (shift_unit_mem φ)) (shift_unit_mem _), shift_shift_unit, shift_inf δ hS (shift_unit_mem φ),
    shift_shift_unit, ← add_assoc]; exact T.rel_mono_left (inf_le_inf_right _ (T.pow_le_pow_of_le δ hδ S hS)) _

theorem shiftIncrement_eq_rel_neg_shift (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    shiftIncrement S φ ϑ = T.rel (T.o.pow ι ⊓ T.scale2 (-φ) S) (T.scale2 ϑ (T.o.pow ι)) := by
  unfold shiftIncrement
  rw [← rel_tensor_self (-φ) ((T.C ι).inf_mem hS (shift_unit_mem φ)) (shift_unit_mem _), shift_inf (-φ) hS (shift_unit_mem φ),
    shift_shift_unit, shift_shift_unit, neg_add_cancel, neg_add_cancel_left, shift_zero base_pow_mem_closed, inf_comm]

private theorem shiftOverlap_sub_bounds (ho : S ≤ T.o.pow ι) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ T.shiftOverlap S y - T.shiftOverlap S x ∧ T.shiftOverlap S y - T.shiftOverlap S x ≤ (y - x) * Fintype.card ι := by
  have e := shiftOverlap_sub_eq_increment ho hx (sub_nonneg.2 hxy)
  rw [add_sub_cancel] at e
  rw [e]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sub_nonneg.2 hxy) (Nat.cast_nonneg _))
    (shiftIncrement_le S x (sub_nonneg.2 hxy))⟩

theorem continuousOn_shiftOverlap (ho : S ≤ T.o.pow ι) : ContinuousOn (T.shiftOverlap S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (Fintype.card ι : NNReal)) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast]
  rcases le_total x y with h | h
  · have := shiftOverlap_sub_bounds ho hx h; rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith [this.1, this.2]
  · have := shiftOverlap_sub_bounds ho hy h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg this.1]
    linarith [this.2]

theorem convexOn_growth (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.shiftOverlap S) :=
  convexOn_Ici_of_midpoint_convex (continuousOn_shiftOverlap ho) fun c h h₀ h₁ => by
  have e₁ := shiftOverlap_sub_eq_increment ho h₁ h₀
  have e₂ := shiftOverlap_sub_eq_increment ho (h₁.trans (sub_le_self c h₀)) h₀
  have m := shiftIncrement_le_translate hS (c - h) h h₀
  rw [sub_add_cancel] at e₁
  rw [add_sub_cancel] at m
  linarith [ENNReal.toReal_mono (shiftIncrement_ne_top S c h₀) m]

theorem tendsto_shiftIncrement (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => shiftIncrement S φ t) atTop (𝓝 (T.rel S (T.scale2 t S))) := by
  refine ((tendsto_rel_joinShiftedUnit hS (T.tensorPow_mem t S hS)).comp (tendsto_atTop_add_const_right _ t tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ
  have e := rel_shift_unit_split (T.pow_le_pow_of_le t ht S hS) (φ + t)
  rw [rel_shift_add_eq_add_increment S φ ht, add_comm φ t, ← shift_shift_unit, rel_tensor_self t hS (shift_unit_mem φ)] at e
  show T.rel (T.joinShiftedUnit (φ + t) S) (T.joinShiftedUnit (φ + t) (T.scale2 t S)) = _
  rw [(ENNReal.add_right_inj (rel_tensor_pow_ne_top ho hφ)).1 (e.trans (add_comm _ _)), add_comm]
  simp only [Closed2.joinShiftedUnit]; rw [sup_comm S, T.rel_sup_eq_right_of_le le_sup_right]

private theorem shiftIncrement_le_rel_shift_self (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) (φ : ℝ) :
    shiftIncrement S φ t ≤ T.rel S (T.scale2 t S) :=
  ge_of_tendsto ((tendsto_shiftIncrement hS ho ht).comp (tendsto_atTop_add_const_right _ φ tendsto_id))
    ((eventually_ge_atTop 0).mono fun _ hδ => shiftIncrement_le_translate hS φ t hδ)

theorem rel_self_shift_ne_top (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale2 t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendsto_shiftIncrement hS ho ht) fun φ => shiftIncrement_le S φ ht)

variable (T) in
def rho2 (S : T.Sub ι) : ℝ := (T.rel S (T.scale2 1 S)).toReal

theorem rho_nonneg (S : T.Sub ι) : 0 ≤ rho2 T S := ENNReal.toReal_nonneg

theorem rel_self_shift_eq_mul_rho (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale2 t S) = ENNReal.ofReal (t * rho2 T S) := by
  have add : ∀ a b, 0 ≤ a → 0 ≤ b → T.rel S (T.scale2 (a + b) S) = T.rel S (T.scale2 a S) + T.rel S (T.scale2 b S) :=
    fun a b ha hb => by
      rw [shift_add5 a b hS, T.rel_add ((shift_le_shift_iff a (T.tensorPow_mem b S hS) hS).2 (T.pow_le_pow_of_le b hb S hS)) (T.pow_le_pow_of_le a ha S hS),
        rel_tensor_self a hS (T.tensorPow_mem b S hS)]
  have := additive_nonneg_eq_mul_one (l := fun a => (T.rel S (T.scale2 a S)).toReal) (fun a b ha hb => by
    simp only [add a b ha hb, ENNReal.toReal_add (rel_self_shift_ne_top hS ho ha) (rel_self_shift_ne_top hS ho hb)])
    (fun _ _ => ENNReal.toReal_nonneg) ht
  rw [← ENNReal.ofReal_toReal (rel_self_shift_ne_top hS ho ht)]; exact congrArg ENNReal.ofReal this

theorem tendsto_shiftOverlap_diff (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.shiftOverlap S (φ + t) - T.shiftOverlap S φ) atTop (𝓝 (t * rho2 T S)) := by
  have h := (ENNReal.tendsto_toReal (rel_self_shift_ne_top hS ho ht)).comp (tendsto_shiftIncrement hS ho ht)
  rw [rel_self_shift_eq_mul_rho hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (rho_nonneg S))] at h
  exact h.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (shiftOverlap_sub_eq_increment ho hφ ht).symm)

theorem tendsto_shiftOverlap_div (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.shiftOverlap S φ / φ) atTop (𝓝 (rho2 T S)) := by
  refine tendsto_div_self_of_convexOn (convexOn_growth hS ho) (shiftOverlap_nonneg S) (fun x hx => ?_)
    (by simpa only [one_mul] using tendsto_shiftOverlap_diff hS ho zero_le_one)
  have z : T.shiftOverlap S 0 = 0 := by rw [Closed2.shiftOverlap, shift_zero base_pow_mem_closed, T.rel_eq_zero_of_le ho, ENNReal.toReal_zero]
  have e := shiftOverlap_sub_eq_increment ho le_rfl hx
  rw [zero_add, z, sub_zero] at e
  rw [e, ← ENNReal.toReal_ofReal (mul_nonneg hx (rho_nonneg S)), ← rel_self_shift_eq_mul_rho hS ho hx]
  exact ENNReal.toReal_mono (rel_self_shift_ne_top hS ho hx) (shiftIncrement_le_rel_shift_self hS ho hx 0)

theorem rho_mono (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : rho2 T S ≤ rho2 T S' :=
  le_of_tendsto_of_tendsto (tendsto_shiftOverlap_div hS (le.trans ho)) (tendsto_shiftOverlap_div hS' ho)
    ((eventually_gt_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (shiftOverlap_mono ho le hφ.le) hφ.le)

theorem rho_sup_add_rho_inf (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    rho2 T (S ⊔ S') + rho2 T (S ⊓ S') = rho2 T S + rho2 T S' := by
  have e := T.rel_add_rel_eq_rel_sup_add_rel_inf (T.pow_le_pow_of_le 1 zero_le_one S hS) (T.pow_le_pow_of_le 1 zero_le_one S' hS')
  rw [← shift_sup 1 hS hS', ← shift_inf 1 hS hS'] at e
  unfold rho2
  rw [← ENNReal.toReal_add (rel_self_shift_ne_top ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (rel_self_shift_ne_top ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one), ← e,
    ENNReal.toReal_add (rel_self_shift_ne_top hS ho zero_le_one) (rel_self_shift_ne_top hS' ho' zero_le_one)]

theorem map_le_pow_of_le (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (SubmoduleModel.Sub.map_mono2 g ho).trans (SubmoduleModel.Sub.map_pow_le g _)

theorem inf_ker_mem (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ SubmoduleModel.Sub.comap2 g ⊥ ∈ T.C ι :=
  T.inf_comap g S hS ⊥ (T.bot_mem' κ)

theorem rho_eq_map_add_inf_ker (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    rho2 T S = rho2 T (S.map g) + rho2 T (S ⊓ SubmoduleModel.Sub.comap2 g ⊥) := by
  have k : T.rel (S ⊓ SubmoduleModel.Sub.comap2 g ⊥) (T.scale2 1 S) = T.rel (S ⊓ SubmoduleModel.Sub.comap2 g ⊥) (T.scale2 1 (S ⊓ SubmoduleModel.Sub.comap2 g ⊥)) := by
    rw [shift_inf_comap 1 g hS (T.bot_mem' κ), shift_bot]
    exact T.rel_eq_of_inf_eq (le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left))
  unfold rho2
  rw [T.rel_eq_rel_map_add_rel_kernel g (T.pow_le_pow_of_le 1 zero_le_one S hS), ← shift_map 1 g hS, k,
    ENNReal.toReal_add (rel_self_shift_ne_top (T.mapMem g S hS) (map_le_pow_of_le g ho) zero_le_one)
      (rel_self_shift_ne_top (inf_ker_mem g hS) (inf_le_left.trans ho) zero_le_one)]

theorem rel_shift_unit_eq_self_of_saturated (h : T.isIntegralSaturated S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale2 t (T.o.pow ι)) = T.rel S (T.scale2 t S) := by rw [← T.rel_refl, h.2.2 t ht]

theorem growthRate_eq_rho (h : T.isIntegralSaturated S) : T.growthRate S = rho2 T S := by unfold rho2 Closed2.growthRate; rw [rel_shift_unit_eq_self_of_saturated h zero_le_one]

theorem rel_self_shift_eq_mul_growthRate (h : T.isIntegralSaturated S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale2 t S) = ENNReal.ofReal (t * T.growthRate S) := by rw [rel_self_shift_eq_mul_rho h.1 h.2.1 ht, growthRate_eq_rho h]

end AuxiliaryTheory.RelShift
