/- Reading edition
Introduces shifted powers of the unit object in a submodule growth theory and uses them to
characterize order and equality, compute relative heights, and show relative height
against shifts grows linearly with rate.
-/

module
public import P.Analytic.S.SingleModuleReexportI
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.SubmoduleGrowthTheory
open SubmoduleModel SubmoduleModel.Sub
variable (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev joinShiftedUnit (φ : ℝ) (ι : Type) [Fintype ι] : T.toSubmoduleModel.Sub ι := T.scale2 φ (T.o.pow ι)

theorem shift_zero2 (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
theorem base_pow_mem_closed : T.o.pow ι ∈ T.C ι := T.closure3 ι (T.base_mem_closed ι)
theorem shifted_unit_eq_shift_base (φ : ℝ) : joinShiftedUnit T φ ι = (T.shift (-φ) ι ⟨_, T.base_mem_closed ι⟩).1 := T.tensorPowEqShift φ ⟨_, T.base_mem_closed ι⟩
theorem tensor_pow_shifted_unit (ϑ φ : ℝ) : T.scale2 ϑ (joinShiftedUnit T φ ι) = joinShiftedUnit T (ϑ + φ) ι := (Closed2.shift_add5 ϑ φ (base_pow_mem_closed T)).symm
theorem joinShiftedUnit_antitone {φ φ' : ℝ} (h : φ ≤ φ') : joinShiftedUnit T φ' ι ≤ joinShiftedUnit T φ ι := Closed2.shift_antitone h (base_pow_mem_closed T)
theorem rel_base_shifted_unit {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (joinShiftedUnit T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have ho := base_pow_mem_closed T (ι := ι)
  rw [← Closed2.rel_tensor_self (-φ) ho (T.tensorPow_mem φ _ ho), ← Closed2.shift_add5 _ _ ho, neg_add_cancel,
    Closed2.shift_zero ho, T.tensorPowEqShift (-φ) ⟨_, T.base_mem_closed ι⟩, neg_neg]
  exact (T.shift_closed φ ι h).2

variable {T}
private theorem rel_sup_right_eq (X Y W : T.toSubmoduleModel.Sub ι) : T.rel (X ⊔ W) (Y ⊔ W) = T.rel X (Y ⊔ W) := by
  rw [← T.rel_sup_left (X ⊔ W), ← T.rel_sup_left X, sup_assoc, sup_eq_right.2 (le_sup_right : W ≤ Y ⊔ W)]
theorem rel_eq_iSup_join_shifted_unit {X Y : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ joinShiftedUnit T φ ι) (Y ⊔ joinShiftedUnit T φ ι) := by
  have mono : Monotone fun φ : ℝ => T.rel (X ⊔ joinShiftedUnit T φ ι) (Y ⊔ joinShiftedUnit T φ ι) := fun a b hab => by
    simp only [rel_sup_right_eq]
    exact T.rel_anti_right X (sup_le_sup_left (joinShiftedUnit_antitone T hab) Y)
  exact tendsto_nhds_unique (Closed2.tendsto_rel_joinShiftedUnit hX hY) (tendsto_atTop_iSup mono)
theorem le_of_le_joinShiftedUnit {X Y : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ joinShiftedUnit T φ ι) : X ≤ Y :=
  Closed2.le_of_le_joinShiftedUnit hX hY fun n => h n n.cast_nonneg
theorem eq_of_joinShiftedUnit_eq {X Y : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ joinShiftedUnit T φ ι = Y ⊔ joinShiftedUnit T φ ι) : X = Y :=
  le_antisymm (le_of_le_joinShiftedUnit hX hY fun φ _ => le_sup_left.trans (h φ).le)
    (le_of_le_joinShiftedUnit hY hX fun φ _ => le_sup_left.trans (h φ).ge)
theorem tensor_pow_sup_shifted_unit (ϑ φ : ℝ) {X : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) :
    T.scale2 ϑ X ⊔ joinShiftedUnit T φ ι = (T.shift (-ϑ) ι ⟨_, T.supShiftedOriginMem (φ - ϑ) X hX⟩).1 :=
  (T.tensorPow_limit_sup_shiftedBase ϑ φ X hX).trans (T.tensorPowEqShift ϑ ⟨_, T.supShiftedOriginMem (φ - ϑ) X hX⟩)
theorem rel_tensor_self (ϑ : ℝ) {X Y : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.scale2 ϑ X) (T.scale2 ϑ Y) = T.rel X Y := Closed2.rel_tensor_self ϑ hX hY
theorem tensor_pow_le_tensor_pow_iff (ϑ : ℝ) {X Y : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.scale2 ϑ X ≤ T.scale2 ϑ Y ↔ X ≤ Y := Closed2.shift_le_shift_iff ϑ hX hY
theorem shift_bot (ϑ : ℝ) : T.scale2 ϑ (⊥ : T.toSubmoduleModel.Sub ι) = ⊥ := Closed2.shift_bot ϑ
theorem tensor_pow_tensor_pow (ϑ outerShift : ℝ) {X : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) : T.scale2 ϑ (T.scale2 outerShift X) = T.scale2 (ϑ + outerShift) X :=
  (Closed2.shift_add5 ϑ outerShift hX).symm
theorem map_shifted_unit_le2 (t : Matrix κ ι ℤ) (φ : ℝ) : (joinShiftedUnit T φ ι).map t ≤ joinShiftedUnit T φ κ := by
  rw [← Closed2.shift_map φ t (base_pow_mem_closed T)]
  exact (Closed2.shift_le_shift_iff φ (T.mapMem t _ (base_pow_mem_closed T)) (base_pow_mem_closed T)).2 (map_pow_le t _)
theorem shift_map (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) :
    T.scale2 ϑ (X.map t) = (T.scale2 ϑ X).map t := Closed2.shift_map ϑ t hX

theorem rel_shifted_unit_ne_top {X : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (joinShiftedUnit T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_mono_left hX.2.1 _).trans_eq (rel_base_shifted_unit T h))
theorem rel_tensor_pow_eq_rel_shifted_unit {X : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.scale2 φ X) = T.rel X (joinShiftedUnit T φ ι) := by
  rw [← hX.2.2 φ h, T.rel_refl]
theorem tensor_pow_le_self_of_nonneg {X : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) {φ : ℝ} (h : 0 ≤ φ) : T.scale2 φ X ≤ X :=
  T.pow_le_pow_of_le φ h X hX.1
theorem nonneg_additive_eq_mul_one {l : ℝ → ℝ} (hAddRelation : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by
    have e := hAddRelation 0 0 le_rfl le_rfl
    rw [add_zero] at e
    linarith
  have mono : ∀ x y, 0 ≤ x → x ≤ y → l x ≤ l y := fun x y hx hxy => by
    have e := hAddRelation x (y - x) hx (sub_nonneg.2 hxy)
    rw [add_sub_cancel] at e
    linarith [hpos (y - x) (sub_nonneg.2 hxy)]
  have nsmul : ∀ (n : ℕ) x, 0 ≤ x → l (n * x) = n * l x := fun n x hx => by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hAddRelation _ _ (by positivity) hx, ih]; ring
  have c0 := hpos 1 zero_le_one
  have err : ∀ n : ℕ, 0 < n → |l a - a * l 1| * n ≤ l 1 := fun n hn => by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 : ((⌊(n : ℝ) * a⌋₊ : ℕ) : ℝ) ≤ n * a := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) * a < (⌊(n : ℝ) * a⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
    have e1 := mono _ _ (Nat.cast_nonneg _) h1
    have e2 := mono _ _ (by positivity) h2.le
    have f1 := nsmul ⌊(n : ℝ) * a⌋₊ 1 zero_le_one
    have f2 := nsmul (⌊(n : ℝ) * a⌋₊ + 1) 1 zero_le_one
    push_cast at f2
    rw [mul_one] at f1 f2
    rw [nsmul n a ha, f1] at e1
    rw [nsmul n a ha, f2] at e2
    rw [← abs_of_pos hn', ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 c0, mul_le_mul_of_nonneg_right h2.le c0]
  by_contra hNonzero
  have hd : 0 < |l a - a * l 1| := abs_pos.2 (sub_ne_zero.2 hNonzero)
  obtain ⟨n, hn⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  have hnPos : 0 < n := Nat.cast_pos.1 ((div_nonneg c0 hd.le).trans_lt hn)
  rw [div_lt_iff₀ hd] at hn
  nlinarith [err n hnPos]
theorem rel_shifted_unit_eq_mul_growth_rate {X : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (joinShiftedUnit T φ ι) = ENNReal.ofReal (φ * T.growthRate X) :=
  (rel_tensor_pow_eq_rel_shifted_unit hX h).symm.trans (hX.rel_tensor_self h)
theorem rel_self_shift_eq_mul_growthRate {X : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.scale2 φ X) = ENNReal.ofReal (φ * T.growthRate X) := hX.rel_tensor_self h
theorem eq_of_le_of_growth_rate_eq {X Y : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) (hY : T.isIntegralSaturated Y) (h : X ≤ Y) (hr : T.growthRate X = T.growthRate Y) :
    X = Y := hX.eq_of_bound hY h hr.ge
theorem saturated_bot_growth_rate : T.isIntegralSaturated (⊥ : T.toSubmoduleModel.Sub ι) := Closed2.saturated_bot_growth_rate.1
theorem val_bot3 : T.growthRate (⊥ : T.toSubmoduleModel.Sub ι) = 0 := Closed2.saturated_bot_growth_rate.2
theorem saturated_origin_pow_growth_rate : T.isIntegralSaturated (T.o.pow ι) := Closed2.saturated_origin_pow_growth_rate.1
theorem growth_rate_base_pow : T.growthRate (T.o.pow ι) = Fintype.card ι := Closed2.saturated_origin_pow_growth_rate.2
theorem rel_map_shift_add_kernel_growth (t : Matrix κ ι ℤ) {X : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) (hK : T.isIntegralSaturated (X ⊓ comap2 t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.scale2 ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.growthRate (X ⊓ comap2 t ⊥)) =
      ENNReal.ofReal (ϑ * T.growthRate X) := by
  have e := T.rel_eq_rel_map_add_rel_kernel t (T.pow_le_pow_of_le ϑ h X hX.1)
  have k : T.rel (X ⊓ comap2 t ⊥) (T.scale2 ϑ X) = T.rel (X ⊓ comap2 t ⊥) (T.scale2 ϑ (X ⊓ comap2 t ⊥)) := by
    refine T.rel_eq_of_inf_eq ?_
    rw [← hX.2.2 ϑ h, ← hK.2.2 ϑ h, inf_left_idem, inf_assoc, inf_left_comm _ X, inf_left_idem, inf_assoc]
  rw [Closed2.shift_map ϑ t hX.1, ← hX.rel_tensor_self h, ← hK.rel_tensor_self h, ← k, e]

end AuxiliaryTheory.SubmoduleGrowthTheory
