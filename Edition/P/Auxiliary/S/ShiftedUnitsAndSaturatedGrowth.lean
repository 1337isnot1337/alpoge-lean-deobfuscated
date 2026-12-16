/- Reading edition
Proves scaling laws for closed submodules, shows rel X (scale2 r X) = r * growthRate
X for saturated X (r >= 0), and splits it into matrix image and saturated kernel.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportI
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.SubmoduleGrowthTheory
open SubmoduleModel SubmoduleModel.Sub
variable (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev shiftedUnit (φ : ℝ) (ι : Type) [Fintype ι] : T.toSubmoduleModel.Sub ι := T.scale2 φ (T.o.pow ι)

theorem shift_zero2 (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
theorem base_pow_mem_closed : T.o.pow ι ∈ T.C ι := T.lattice_le_closed ι (T.base_pow_mem ι)
theorem shifted_unit_eq_shift_base (φ : ℝ) : shiftedUnit T φ ι = (T.shift (-φ) ι ⟨_, T.base_pow_mem ι⟩).1 := T.scale_eq_neg_shift φ ⟨_, T.base_pow_mem ι⟩
theorem scale_shiftedUnit (ϑ φ : ℝ) : T.scale2 ϑ (shiftedUnit T φ ι) = shiftedUnit T (ϑ + φ) ι := by
  rw [shifted_unit_eq_shift_base, shifted_unit_eq_shift_base, T.scale_eq_neg_shift, ← T.shift_add, neg_add]
theorem shiftedUnit_antitone {φ φ' : ℝ} (h : φ ≤ φ') : shiftedUnit T φ' ι ≤ shiftedUnit T φ ι := by
  have := (T.shift (-φ') ι).monotone (show (⟨_, T.base_pow_mem ι⟩ : T.L ι) ≤ T.shift (φ' - φ) ι ⟨_, T.base_pow_mem ι⟩ from
    (T.shift_base_nonneg (φ' - φ) ι (sub_nonneg.2 h)).1)
  rw [← T.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this
  rw [shifted_unit_eq_shift_base, shifted_unit_eq_shift_base]
  exact this
theorem rel_base_shifted_unit {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (shiftedUnit T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have := T.rel_shift φ ι ⟨_, T.base_pow_mem ι⟩ (T.shift (-φ) ι ⟨_, T.base_pow_mem ι⟩)
  rw [← T.shift_add, add_neg_cancel, shift_zero2, (T.shift_base_nonneg φ ι h).2] at this
  rw [shifted_unit_eq_shift_base, this]

variable {T}
theorem rel_eq_iSup_join_shifted_unit {X Y : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ shiftedUnit T φ ι) (Y ⊔ shiftedUnit T φ ι) := by
  refine le_antisymm ?_ (iSup_le fun φ => T.rel_sup_le _ _ _)
  rw [T.rel_span_sup_level_pow X hX Y hY]
  refine iSup_le fun n => le_iSup_of_le (n : ℝ) (le_of_eq ?_)
  rw [← T.rel_sup_left (X ⊔ _), sup_sup_distrib_right X Y]
theorem le_of_le_joinShiftedUnit {X Y : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ shiftedUnit T φ ι) : X ≤ Y := by
  refine T.strict ?_
  rw [T.rel_span_sup_level_pow X hX Y hY]
  exact le_zero_iff.1 (iSup_le fun n =>
    (T.rel_eq_zero_of_le (sup_le (sup_le (h n n.cast_nonneg) le_sup_left) le_sup_right)).le)
theorem eq_of_joinShiftedUnit_eq {X Y : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ shiftedUnit T φ ι = Y ⊔ shiftedUnit T φ ι) : X = Y :=
  le_antisymm (le_of_le_joinShiftedUnit hX hY fun φ _ => h φ ▸ le_sup_left) (le_of_le_joinShiftedUnit hY hX fun φ _ => h φ ▸ le_sup_left)
theorem scale_sup_shiftedUnit (ϑ φ : ℝ) {X : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) :
    T.scale2 ϑ X ⊔ shiftedUnit T φ ι = (T.shift (-ϑ) ι ⟨_, T.supShiftedOriginMem (φ - ϑ) X hX⟩).1 :=
  (T.scale_sup_shifted_origin ϑ φ X hX).trans (T.scale_eq_neg_shift ϑ ⟨_, T.supShiftedOriginMem (φ - ϑ) X hX⟩)
theorem rel_scale_scale (ϑ : ℝ) {X Y : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.scale2 ϑ X) (T.scale2 ϑ Y) = T.rel X Y := by
  rw [rel_eq_iSup_join_shifted_unit (T.scale_mem ϑ X hX) (T.scale_mem ϑ Y hY), rel_eq_iSup_join_shifted_unit hX hY,
    ← (Equiv.subRight ϑ).iSup_comp (g := fun φ => T.rel (X ⊔ shiftedUnit T φ ι) (Y ⊔ shiftedUnit T φ ι))]
  refine iSup_congr fun φ => ?_
  rw [scale_sup_shiftedUnit ϑ φ hX, scale_sup_shiftedUnit ϑ φ hY, T.rel_shift]
  rfl
theorem scale_le_scale_iff (ϑ : ℝ) {X Y : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.scale2 ϑ X ≤ T.scale2 ϑ Y ↔ X ≤ Y :=
  ⟨fun h => T.strict (by rw [← rel_scale_scale ϑ hX hY, T.rel_eq_zero_of_le h]),
    fun h => T.strict (by rw [rel_scale_scale ϑ hX hY, T.rel_eq_zero_of_le h])⟩
theorem shift_bot (ϑ : ℝ) : T.scale2 ϑ (⊥ : T.toSubmoduleModel.Sub ι) = ⊥ :=
  eq_of_joinShiftedUnit_eq (T.scale_mem ϑ _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [T.scale_sup_shifted_origin ϑ φ _ (T.bot_mem' ι), bot_sup_eq, bot_sup_eq, scale_shiftedUnit, add_sub_cancel]
theorem scale_scale (ϑ innerShift : ℝ) {X : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) : T.scale2 ϑ (T.scale2 innerShift X) = T.scale2 (ϑ + innerShift) X :=
  eq_of_joinShiftedUnit_eq (T.scale_mem _ _ (T.scale_mem _ _ hX)) (T.scale_mem _ _ hX) fun φ => by
    rw [T.scale_sup_shifted_origin ϑ φ _ (T.scale_mem _ _ hX), scale_sup_shiftedUnit innerShift _ hX, T.scale_eq_neg_shift, ← T.shift_add, scale_sup_shiftedUnit _ _ hX]
    simp only [neg_add, sub_sub]
theorem map_shifted_unit_le2 (t : Matrix κ ι ℤ) (φ : ℝ) : (shiftedUnit T φ ι).map t ≤ shiftedUnit T φ κ := by
  have := T.shift_preserves_map_sup (-φ) t ⟨_, T.base_pow_mem ι⟩ ⟨_, T.base_pow_mem κ⟩
  simp only [sup_eq_right.2 (map_pow_le t T.o)] at this
  rw [shifted_unit_eq_shift_base, shifted_unit_eq_shift_base]
  exact le_sup_left.trans this.ge
theorem shift_map (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.toSubmoduleModel.Sub ι} (hX : X ∈ T.C ι) :
    T.scale2 ϑ (X.map t) = (T.scale2 ϑ X).map t :=
  eq_of_joinShiftedUnit_eq (T.scale_mem _ _ (T.mapMem t X hX)) (T.mapMem t _ (T.scale_mem _ _ hX)) fun φ => by
    have e : ∀ (ψ : ℝ) (Z : T.toSubmoduleModel.Sub ι), (Z ⊔ shiftedUnit T ψ ι).map t ⊔ shiftedUnit T ψ κ = Z.map t ⊔ shiftedUnit T ψ κ := fun ψ Z => by
      rw [Sub.map_sup2, sup_assoc, sup_eq_right.2 (map_shifted_unit_le2 t ψ)]
    have := T.shift_preserves_map_sup (-ϑ) t ⟨_, T.supShiftedOriginMem (φ - ϑ) X hX⟩ (T.shift (-(φ - ϑ)) κ ⟨_, T.base_pow_mem κ⟩)
    rw [← scale_sup_shiftedUnit ϑ φ hX, ← T.shift_add, show -ϑ + -(φ - ϑ) = -φ by ring, ← shifted_unit_eq_shift_base T φ, e] at this
    rw [scale_sup_shiftedUnit ϑ φ (T.mapMem t X hX), ← this]
    simp only [← shifted_unit_eq_shift_base, e]

theorem rel_shifted_unit_ne_top {X : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (shiftedUnit T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_mono_left hX.2.1 _).trans (rel_base_shifted_unit T h).le)
theorem rel_self_scale_eq_rel_shiftedUnit {X : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.scale2 φ X) = T.rel X (shiftedUnit T φ ι) := by rw [← hX.2.2 φ h, T.rel_inf_right]
theorem scale_le_self_of_nonneg {X : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) {φ : ℝ} (h : 0 ≤ φ) : T.scale2 φ X ≤ X :=
  hX.2.2 φ h ▸ inf_le_left
theorem nonneg_additive_eq_mul_one {l : ℝ → ℝ} (hAddRelation : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by simpa using hAddRelation 0 0 le_rfl le_rfl
  have hn : ∀ (n : ℕ) b, 0 ≤ b → l (n * b) = n * l b := fun n b hb => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_one_mul, hAddRelation _ _ (by positivity) hb, ih, add_one_mul]
  have mono : ∀ b c, 0 ≤ b → b ≤ c → l b ≤ l c := fun b c hb hbc => by
    have := hAddRelation b (c - b) hb (sub_nonneg.2 hbc)
    rw [add_sub_cancel] at this
    linarith [hpos (c - b) (sub_nonneg.2 hbc)]
  have key : ∀ n : ℕ, n * |l a - a * l 1| ≤ l 1 := fun n => by
    have hna : 0 ≤ n * a := by positivity
    have h₁ := Nat.floor_le hna
    have h₂ := (Nat.lt_floor_add_one (n * a)).le
    have h₃ := mono _ _ (Nat.cast_nonneg _) h₁
    have h₄ := mono _ _ hna h₂
    have h₅ := hn ⌊n * a⌋₊ 1 zero_le_one
    have h₆ := hAddRelation (⌊n * a⌋₊ : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    have h₇ := hpos 1 zero_le_one
    rw [mul_one] at h₅
    rw [hn n a ha] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ h₇, mul_le_mul_of_nonneg_right h₂ h₇]
  by_contra hNonzero
  obtain ⟨n, hlt⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  exact (key n).not_gt ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 hNonzero))).1 hlt)
theorem rel_shifted_unit_eq_mul_growth_rate {X : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (shiftedUnit T φ ι) = ENNReal.ofReal (φ * T.growthRate X) := by
  have := nonneg_additive_eq_mul_one (l := fun a => (T.rel X (shiftedUnit T a ι)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) h
  · rw [Closed2.growthRate, ← this, ENNReal.ofReal_toReal (rel_shifted_unit_ne_top hX h)]
  · have hle : T.scale2 (a + b) X ≤ T.scale2 a X := by
      rw [← scale_scale a b hX.1]
      exact (scale_le_scale_iff a (T.scale_mem _ _ hX.1) hX.1).2 (scale_le_self_of_nonneg hX hb)
    rw [← ENNReal.toReal_add (rel_shifted_unit_ne_top hX ha) (rel_shifted_unit_ne_top hX hb), ← rel_self_scale_eq_rel_shiftedUnit hX ha,
      ← rel_self_scale_eq_rel_shiftedUnit hX hb, ← rel_self_scale_eq_rel_shiftedUnit hX (add_nonneg ha hb), T.rel_add hle (scale_le_self_of_nonneg hX ha),
      ← scale_scale a b hX.1, rel_scale_scale a hX.1 (T.scale_mem _ _ hX.1)]
theorem rel_self_shift_eq_mul_growthRate {X : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.scale2 φ X) = ENNReal.ofReal (φ * T.growthRate X) := by rw [rel_self_scale_eq_rel_shiftedUnit hX h, rel_shifted_unit_eq_mul_growth_rate hX h]
theorem eq_of_le_of_growth_rate_eq {X Y : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) (hY : T.isIntegralSaturated Y) (h : X ≤ Y) (hr : T.growthRate X = T.growthRate Y) :
    X = Y := by
  refine le_antisymm h (le_of_le_joinShiftedUnit hY.1 hX.1 fun φ hφ => T.strict ?_)
  have e := T.rel_add (le_sup_right : shiftedUnit T φ ι ≤ X ⊔ shiftedUnit T φ ι) (sup_le_sup_right h (shiftedUnit T φ ι))
  rw [T.rel_sup_left, T.rel_sup_left, rel_shifted_unit_eq_mul_growth_rate hX hφ, rel_shifted_unit_eq_mul_growth_rate hY hφ, hr] at e
  have e' : T.rel (Y ⊔ shiftedUnit T φ ι) (X ⊔ shiftedUnit T φ ι) = 0 :=
    (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [← e, zero_add])
  exact le_zero_iff.1 ((T.rel_mono_left le_sup_left _).trans e'.le)
theorem isIntegralSaturated_bot : T.isIntegralSaturated (⊥ : T.toSubmoduleModel.Sub ι) :=
  ⟨T.bot_mem' ι, bot_le, fun ϑ _ => by rw [bot_inf_eq, shift_bot]⟩
theorem growth_rate_bot : T.growthRate (⊥ : T.toSubmoduleModel.Sub ι) = 0 := by rw [Closed2.growthRate, T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]
theorem isIntegralSaturated_base_pow : T.isIntegralSaturated (T.o.pow ι) :=
  ⟨base_pow_mem_closed T, le_rfl, fun ϑ h => inf_eq_right.2 <| by
    have := shiftedUnit_antitone T (ι := ι) h
    rwa [shifted_unit_eq_shift_base T 0, neg_zero, shift_zero2] at this⟩
theorem growth_rate_base_pow : T.growthRate (T.o.pow ι) = Fintype.card ι := by
  rw [Closed2.growthRate, rel_base_shifted_unit T zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem rel_map_shift_add_kernel_growth (t : Matrix κ ι ℤ) {X : T.toSubmoduleModel.Sub ι} (hX : T.isIntegralSaturated X) (hK : T.isIntegralSaturated (X ⊓ comap2 t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.scale2 ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.growthRate (X ⊓ comap2 t ⊥)) =
      ENNReal.ofReal (ϑ * T.growthRate X) := by
  rw [shift_map ϑ t hX.1, ← rel_self_shift_eq_mul_growthRate hX h, T.rel_eq_rel_map_add_rel_kernel t (scale_le_self_of_nonneg hX h),
    ← rel_shifted_unit_eq_mul_growth_rate hK h, ← hX.2.2 ϑ h]
  congr 1
  exact T.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_right_comm X _ X, inf_idem])

end AuxiliaryTheory.SubmoduleGrowthTheory
