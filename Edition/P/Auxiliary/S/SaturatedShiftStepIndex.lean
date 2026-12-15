/- Reading edition
Develops the step index between subobjects and the growth rate of integrally saturated
ones. Computes relative distances between shifts linearly in the shift and bounds index
changes under meets with tensor powers.
-/

module
public import P.Analytic.S.SingleModuleReexportI
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.BaseLattice
open SubmoduleModel SubmoduleModel.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toSubmoduleModel.Sub ι}
    {n : T.toSubmoduleModel.Sub Unit}

theorem stepIndex_self (X : T.toSubmoduleModel.Sub ι) : T.stepIndex X X = 0 := sub_self _

theorem stepIndex_of_le (h : X ≤ Y) : T.stepIndex X Y = -(T.rel Y X).toReal := by
  simp [Closed2.stepIndex, T.rel_eq_zero_of_le h]

theorem stepIndex_of_ge (h : Y ≤ X) : T.stepIndex X Y = (T.rel X Y).toReal := by
  simp [Closed2.stepIndex, T.rel_eq_zero_of_le h]

theorem stepIndex_mono (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.stepIndex X S ≤ T.stepIndex Y S := by
  rw [Closed2.stepIndex, Closed2.stepIndex]
  linarith [ENNReal.toReal_mono hY (T.rel_mono_left h S),
    ENNReal.toReal_mono hX (T.rel_anti_right S h)]

theorem rel_ne_top_trans {Z : T.toSubmoduleModel.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠
    ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle X Y Z)

theorem rel_ne_top (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
    rel_ne_top_trans (rel_lowOne_ne_top hX) (T.fin Y hY).2

theorem base_mem_unit : T.o ∈ T.L Unit := by simpa only [Closed2.pow_unit] using T.base_mem_closed Unit

theorem growth_rate_nonneg2 (S : T.toSubmoduleModel.Sub ι) : 0 ≤ T.growthRate S := ENNReal.toReal_nonneg

theorem growth_rate_mono_of_integral_saturated (hS' : T.isIntegralSaturated S') (h : S ≤ S') : T.growthRate S ≤ T.growthRate S' :=
    ENNReal.toReal_mono (rel_ne_top hS'.1 (shift_mem_lattice 1 (T.base_mem_closed ι))) (T.rel_mono_left h _)

theorem saturation_eq_self (hS : T.isIntegralSaturated S) : T.hom_isSaturated S = S :=
    le_antisymm (saturation_le_of_le_saturated hS.1 hS le_rfl) (saturation_and_growth_limit hS.1 hS.2.1).2.1

theorem shift_inf_shift_origin (hS : T.isIntegralSaturated S) {r s : ℝ} (h : r ≤ s) : T.scale2 r S ⊓ T.scale2 s (T.o.pow ι) =
    T.scale2 s S := by
  rw [show s = r + (s - r) by ring, shift_add5 _ _ base_pow_mem_closed, shift_add5 _ _ hS.1,
    ← hS.2.2 (s - r) (sub_nonneg.2 h), shift_inf _ hS.1 (T.tensorPow_mem _ _ base_pow_mem_closed)]

theorem rel_shift_shift2 (hS : T.isIntegralSaturated S) (r s : ℝ) :
    T.rel (T.scale2 r S) (T.scale2 s S) = ENNReal.ofReal ((s - r) * T.growthRate S) := by
  rcases le_total r s with h | h
  · have e := Closed2.rel_tensor_self r hS.1 (T.tensorPow_mem (s - r) S hS.1)
    rw [← shift_add5 _ _ hS.1, show r + (s - r) = s by ring] at e
    rw [e, hS.rel_tensor_self (sub_nonneg.2 h)]
  · rw [T.rel_eq_zero_of_le (shift_antitone h hS.1), eq_comm, ENNReal.ofReal_eq_zero]
    nlinarith [growth_rate_nonneg2 S]

theorem rel_shift_self (hS : T.isIntegralSaturated S) (r : ℝ) : T.rel (T.scale2 r S) S = ENNReal.ofReal (-r * T.growthRate S) :=
    by
  simpa only [shift_zero hS.1, zero_sub] using rel_shift_shift2 hS r 0

theorem rel_self_shift (hS : T.isIntegralSaturated S) (r : ℝ) : T.rel S (T.scale2 r S) = ENNReal.ofReal (r * T.growthRate S) :=
    by
  simpa only [shift_zero hS.1, sub_zero] using rel_shift_shift2 hS 0 r

theorem stepIndex_shift_neg (hS : T.isIntegralSaturated S) (φ : ℝ) : T.stepIndex (T.scale2 (-φ) S) S = φ * T.growthRate S := by
  rw [Closed2.stepIndex, rel_shift_self hS, rel_self_shift hS, neg_neg, neg_mul, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

theorem rank_add_le {S'' : T.toSubmoduleModel.Sub ι} (hS : T.isIntegralSaturated S) (hS' : T.isIntegralSaturated S') (hS'' : T.isIntegralSaturated S'')
    (h : S ⊔ S' ≤ S'') :
    T.growthRate S + T.growthRate S' ≤ T.growthRate S'' + T.growthRate (S ⊓ S') := by
  have e := growth_rate_saturation_modular hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [saturation_eq_self hS, saturation_eq_self hS', saturation_eq_self (hS.inf2 hS')] at e
  linarith [growth_rate_mono_of_integral_saturated hS'' (saturation_le_of_le_saturated ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem growthRate_le_ker_add_image (t : Matrix κ ι ℤ) {B : T.toSubmoduleModel.Sub κ} (hS : T.isIntegralSaturated S)
    (hK : T.isIntegralSaturated (S ⊓ comap2 t ⊥))
    (hB : T.isIntegralSaturated B) (h : S.map t ≤ B) : T.growthRate S ≤ T.growthRate (S ⊓ comap2 t ⊥) + T.growthRate B := by
  have e := growth_rate_saturation_rank_nullity t hS.1 hS.2.1
  rw [saturation_eq_self hS, saturation_eq_self hK] at e
  linarith [growth_rate_mono_of_integral_saturated hB (saturation_le_of_le_saturated (T.mapMem t S hS.1) hB h)]

theorem rel_shift_pow_ne_top (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.scale2 φ S) (n.pow ι) ≠
    ∞ := rel_ne_top (T.tensorPow_mem φ S hS.1) (Closed2.pow_mem_lattice hn)

theorem rel_shift_inf_ne_top (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.scale2 φ S) (n.pow ι ⊓ T.scale2 φ S) ≠ ∞ := by
  rw [inf_comm, T.rel_refl]
  exact rel_shift_pow_ne_top hS hn φ

theorem rel_ne_top_of_le_shift (hS : T.isIntegralSaturated S) {φ : ℝ} (h : X ≤ T.scale2 φ S) : T.rel X S ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [rel_shift_self hS]) (T.rel_mono_left h S)

theorem rel_inf_shift_ne_top (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel S (n.pow ι ⊓ T.scale2 φ S) ≠ ∞ :=
    rel_ne_top_trans (by simp [rel_self_shift hS]) (rel_shift_inf_ne_top hS hn φ)

theorem stepIndex_inf_shift (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) S) S =
    φ * T.growthRate S - (T.rel (T.scale2 (-φ) S) (n.pow ι)).toReal := by
  have hQP : n.pow ι ⊓ T.scale2 (-φ) S ≤ T.scale2 (-φ) S := inf_le_right
  rw [stepIndex_add ((T.rel_eq_zero_of_le hQP).trans_ne ENNReal.zero_ne_top) (rel_shift_inf_ne_top hS hn _)
      (rel_ne_top_of_le_shift hS le_rfl) ((rel_self_shift hS _).trans_ne ENNReal.ofReal_ne_top),
    stepIndex_of_le hQP, stepIndex_shift_neg hS, inf_comm, T.rel_refl]
  ring

theorem stepIndex_inf_shift_le (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  have hP : T.scale2 (-φ) S ⊓ T.o.pow ι = S := by
    simpa only [shift_zero base_pow_mem_closed, shift_zero hS.1] using shift_inf_shift_origin hS (neg_nonpos.2 h)
  have e : T.rel (n.pow ι ⊓ T.scale2 (-φ) S) S = T.rel (n.pow ι ⊓ T.scale2 (-φ) S) (T.o.pow ι) :=
    T.rel_eq_of_inf_eq (by rw [inf_assoc, inf_assoc, hP, inf_eq_right.2 (hP.symm.le.trans inf_le_left)])
  rw [Closed2.stepIndex, e]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono (T.fin _ (Closed2.pow_mem_lattice hn)).1 (T.rel_mono_left inf_le_left _))

theorem signedStep_eq (hS : T.isIntegralSaturated S) {φ ψ : ℝ} (h : n ≤ T.scale2 (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.scale2 (-ψ) S = n.pow ι ⊓ T.scale2 (-φ) S := by
  have hn' : n.pow ι ≤ T.scale2 (-φ) (T.o.pow ι) :=
    (SubmoduleModel.Sub.pow_mono2 h).trans_eq (shift_pow _ (T.closure3 Unit base_mem_unit)).symm
  rw [← shift_inf_shift_origin hS (neg_le_neg hψ), inf_comm (T.scale2 (-ψ) S), ← inf_assoc, inf_eq_left.2 hn']

theorem nonneg_of_shift_le_shift {φ : ℝ} (h : T.scale2 φ T.o ≤ T.scale2 (-φ) T.o) : 0 ≤ φ := by
  obtain ⟨ho, hr⟩ := saturated_origin_pow_growth_rate (T := T) (ι := Unit)
  rw [Closed2.pow_unit] at ho hr
  have e := rel_shift_shift2 ho φ (-φ)
  rw [T.rel_eq_zero_of_le h, hr, Fintype.card_unit, Nat.cast_one, mul_one, eq_comm,
    ENNReal.ofReal_eq_zero] at e
  linarith

theorem rel_shift_pow_le_growth_diff (hS : T.isIntegralSaturated S) (hS' : T.isIntegralSaturated S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.scale2 φ T.o ≤ n) : T.rel (T.scale2 (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.growthRate S' - T.growthRate S)) + T.rel (T.scale2 (-φ) S) (n.pow ι) := by
  have hn' : T.scale2 φ (T.o.pow ι) ≤ n.pow ι :=
    (shift_pow _ (T.closure3 Unit base_mem_unit)).trans_le (SubmoduleModel.Sub.pow_mono2 hn)
  refine (T.rel_triangle _ (T.scale2 (-φ) S ⊔ n.pow ι) _).trans ?_
  rw [T.rel_sup_left]
  refine add_le_add_left ((T.rel_anti_right _ (sup_le_sup_left hn' _)).trans ?_) _
  rw [T.tensorPow_limit_sup_shiftedBase (-φ) φ S hS.1, show φ - -φ = 2 * φ by ring,
    Closed2.rel_tensor_self _ hS'.1 (T.closure3 ι (T.supShiftedOriginMem _ S hS.1))]
  simpa only [inf_eq_right.2 h, Closed2.joinShiftedUnit] using hS'.rel_le_mul_growth_rate_sub_inf hS (mul_nonneg zero_le_two hφ)

end AuxiliaryTheory.BaseLattice
