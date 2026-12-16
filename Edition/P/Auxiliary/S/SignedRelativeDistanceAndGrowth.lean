/- Reading edition
Develops the signed relative distance stepIndex and growthRate for integrally saturated
subobjects, proving shift identity stepIndex (scale2 (-φ) S) S = φ * growthRate S,
finiteness, submodularity, rank-nullity and shifted-power comparison bounds.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportI
public import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.LatticeMetric
open SubmoduleModel SubmoduleModel.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toSubmoduleModel.Sub ι} {n : T.toSubmoduleModel.Sub Unit}

theorem stepIndex_self (X : T.toSubmoduleModel.Sub ι) : T.stepIndex X X = 0 := sub_self _

theorem stepIndex_of_le (h : X ≤ Y) : T.stepIndex X Y = -(T.rel Y X).toReal := by
  rw [stepIndex, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, zero_sub]

theorem stepIndex_of_ge (h : Y ≤ X) : T.stepIndex X Y = (T.rel X Y).toReal := by
  rw [stepIndex, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]

theorem stepIndex_mono (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.stepIndex X S ≤ T.stepIndex Y S :=
  sub_le_sub (ENNReal.toReal_mono hY (T.rel_mono_left h S)) (ENNReal.toReal_mono hX (T.rel_anti_right S h))

theorem rel_ne_top_trans {Z : T.toSubmoduleModel.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle X Y Z)

theorem rel_ne_top (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
  rel_ne_top_trans (rel_base_pow_ne_top hX) (T.fin Y hY).2

theorem origin_mem_L2 : T.o ∈ T.L Unit := SubmoduleModel.Sub.pow_unit T.o ▸ T.base_pow_mem Unit

theorem rank_nonneg (S : T.toSubmoduleModel.Sub ι) : 0 ≤ T.growthRate S := ENNReal.toReal_nonneg

theorem growth_rate_mono_of_integral_saturated (hS' : T.isIntegralSaturated S') (h : S ≤ S') : T.growthRate S ≤ T.growthRate S' :=
  ENNReal.toReal_mono (rel_ne_top hS'.1 (shift_mem_lattice 1 (T.base_pow_mem ι))) (T.rel_mono_left h _)

theorem saturation_eq_self (hS : T.isIntegralSaturated S) : T.saturation S = S :=
  le_antisymm (saturation_le_of_le_saturated hS.1 hS le_rfl) (saturation_and_growth_limit hS.1 hS.2.1).2.1

theorem shift_inf_shift_origin (hS : T.isIntegralSaturated S) {r s : ℝ} (h : r ≤ s) : T.scale2 r S ⊓ T.scale2 s (T.o.pow ι) = T.scale2 s S := by
  have e : s = r + (s - r) := by ring
  rw [e, shift_add5 _ _ hS.1, shift_add5 _ _ base_pow_mem_closed, ← shift_inf r hS.1 (T.scale_mem _ _ base_pow_mem_closed), hS.2.2 _ (sub_nonneg.2 h)]

theorem rel_shift_shift2 (hS : T.isIntegralSaturated S) (r s : ℝ) :
    T.rel (T.scale2 r S) (T.scale2 s S) = ENNReal.ofReal ((s - r) * T.growthRate S) := by
  rcases le_total r s with h | h
  · have e : s = r + (s - r) := by ring
    rw [← hS.rel_self_scale_of_nonneg (sub_nonneg.2 h), ← rel_scale_scale r hS.1 (T.scale_mem _ _ hS.1), ← shift_add5 _ _ hS.1, ← e]
  · rw [T.rel_eq_zero_of_le (shift_antitone h hS.1), ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (rank_nonneg S))]

theorem rel_shift_self (hS : T.isIntegralSaturated S) (r : ℝ) : T.rel (T.scale2 r S) S = ENNReal.ofReal (-r * T.growthRate S) := by
  simpa only [shift_zero hS.1, zero_sub] using rel_shift_shift2 hS r 0

theorem rel_self_shift (hS : T.isIntegralSaturated S) (r : ℝ) : T.rel S (T.scale2 r S) = ENNReal.ofReal (r * T.growthRate S) := by
  simpa only [shift_zero hS.1, sub_zero] using rel_shift_shift2 hS 0 r

theorem stepIndex_shift_neg (hS : T.isIntegralSaturated S) (φ : ℝ) : T.stepIndex (T.scale2 (-φ) S) S = φ * T.growthRate S := by
  rw [stepIndex, rel_shift_self, rel_self_shift, neg_neg, neg_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  · exact max_zero_sub_max_neg_zero_eq_self _
  all_goals exact hS

theorem rank_add_le {S'' : T.toSubmoduleModel.Sub ι} (hS : T.isIntegralSaturated S) (hS' : T.isIntegralSaturated S') (hS'' : T.isIntegralSaturated S'') (h : S ⊔ S' ≤ S'') :
    T.growthRate S + T.growthRate S' ≤ T.growthRate S'' + T.growthRate (S ⊓ S') := by
  have e := growth_rate_saturation_modular hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [saturation_eq_self hS, saturation_eq_self hS', saturation_eq_self (hS.inf2 hS')] at e
  linarith [growth_rate_mono_of_integral_saturated hS'' (saturation_le_of_le_saturated ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem growthRate_le_ker_add_image (t : Matrix κ ι ℤ) {B : T.toSubmoduleModel.Sub κ} (hS : T.isIntegralSaturated S) (hK : T.isIntegralSaturated (S ⊓ comap2 t ⊥))
    (hB : T.isIntegralSaturated B) (h : S.map t ≤ B) : T.growthRate S ≤ T.growthRate (S ⊓ comap2 t ⊥) + T.growthRate B := by
  have e := growth_rate_saturation_rank_nullity t hS.1 hS.2.1
  rw [saturation_eq_self hS, saturation_eq_self hK] at e
  linarith [growth_rate_mono_of_integral_saturated hB (saturation_le_of_le_saturated (T.mapMem t S hS.1) hB h)]

theorem rel_shift_pow_ne_top (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.scale2 φ S) (n.pow ι) ≠ ∞ :=
  rel_ne_top (T.scale_mem φ S hS.1) (pow_mem_lattice hn)

theorem rel_shift_inf_ne_top (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.scale2 φ S) (n.pow ι ⊓ T.scale2 φ S) ≠ ∞ := by
  rw [inf_comm, T.rel_inf_right]
  exact rel_shift_pow_ne_top hS hn φ

theorem rel_ne_top_of_le_shift (hS : T.isIntegralSaturated S) {φ : ℝ} (h : X ≤ T.scale2 φ S) : T.rel X S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_mono_left h S).trans (rel_shift_self hS φ).le)

theorem rel_inf_shift_ne_top (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel S (n.pow ι ⊓ T.scale2 φ S) ≠ ∞ :=
  rel_ne_top_trans ((rel_self_shift hS φ).trans_ne ENNReal.ofReal_ne_top) (rel_shift_inf_ne_top hS hn φ)

theorem stepIndex_inf_shift (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) S) S =
    φ * T.growthRate S - (T.rel (T.scale2 (-φ) S) (n.pow ι)).toReal := by
  rw [stepIndex_add (S' := T.scale2 (-φ) S) ((T.rel_eq_zero_of_le inf_le_right).trans_ne ENNReal.zero_ne_top)
    (rel_shift_inf_ne_top hS hn _) (rel_ne_top_of_le_shift hS le_rfl)
    ((rel_self_shift hS _).trans_ne ENNReal.ofReal_ne_top), stepIndex_shift_neg hS, stepIndex_of_le inf_le_right, inf_comm, T.rel_inf_right]
  ring

theorem stepIndex_inf_shift_le (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (T.fin _ (pow_mem_lattice hn)).1 ?_)
  have e := shift_inf_shift_origin hS (neg_nonpos.2 h)
  rw [shift_zero base_pow_mem_closed, shift_zero hS.1] at e
  calc T.rel (n.pow ι ⊓ T.scale2 (-φ) S) S ≤ T.rel (n.pow ι ⊓ T.scale2 (-φ) S) (n.pow ι ⊓ T.scale2 (-φ) S ⊓ T.o.pow ι) :=
        T.rel_anti_right _ ((inf_le_inf_right _ inf_le_right).trans e.le)
    _ ≤ T.rel (n.pow ι) (T.o.pow ι) := (T.rel_inf_right _ _).trans_le (T.rel_mono_left inf_le_left _)

theorem inf_shift_neg_eq (hS : T.isIntegralSaturated S) {φ ψ : ℝ} (h : n ≤ T.scale2 (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.scale2 (-ψ) S = n.pow ι ⊓ T.scale2 (-φ) S := by
  have hn : n.pow ι ≤ T.scale2 (-φ) (T.o.pow ι) := by
    rw [shift_pow _ (T.lattice_le_closed _ origin_mem_L2)]
    exact pow_mono2 h
  rw [← shift_inf_shift_origin hS (neg_le_neg hψ), ← inf_assoc, inf_right_comm, inf_eq_left.2 hn]

theorem nonneg_of_shift_le_shift {φ : ℝ} (h : T.scale2 φ T.o ≤ T.scale2 (-φ) T.o) : 0 ≤ φ := by
  have := (T.toMeasuredLattice.strictMono_volume Unit).monotone
    (show (⟨_, shift_mem_lattice φ origin_mem_L2⟩ : T.L Unit) ≤ ⟨_, shift_mem_lattice (-φ) origin_mem_L2⟩ from h)
  simp only [volume_shift _ origin_mem_L2, Fintype.card_unit, Nat.cast_one] at this
  linarith

theorem rel_shift_pow_le_growth_diff (hS : T.isIntegralSaturated S) (hS' : T.isIntegralSaturated S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.scale2 φ T.o ≤ n) : T.rel (T.scale2 (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.growthRate S' - T.growthRate S)) + T.rel (T.scale2 (-φ) S) (n.pow ι) := by
  have ho : T.scale2 φ (T.o.pow ι) ≤ n.pow ι := by
    rw [shift_pow _ (T.lattice_le_closed _ origin_mem_L2)]
    exact pow_mono2 hn
  refine (T.rel_triangle _ (T.scale2 (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.rel_sup_left _ _).le)
  have hw := hS'.rel_le_mul_growth_rate_sub_inf hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, joinShiftedUnit, ← rel_scale_scale (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.scale_mem _ _ base_pow_mem_closed)),
    shift_sup _ hS.1 (T.scale_mem _ _ base_pow_mem_closed), ← shift_add5 _ _ base_pow_mem_closed, show -φ + 2 * φ = φ by ring] at hw
  exact (T.rel_anti_right _ (sup_le_sup_left ho _)).trans hw

end AuxiliaryTheory.LatticeMetric
