/- Reading edition
Factor paired shears via addMultiple with surjective shearAddHom. Prove wt
identities, W.K Z a = 0 → a = 0, the AdmissibleLogWidth budgets (0 < t < 2),
Small2 for c • X and the pair independence estimate for γ ≠ α.
-/

module

public import P.Auxiliary.S.SingleLevelElementsAndShearBounds
public import P.CoordinateModels.P.PrimeLatticeDistanceConstraints
public import P.Auxiliary.T.TransvectionCancellation
import P.Auxiliary.S.SmallPerturbationsAndCongruenceQuotients
import P.Auxiliary.A.AsymptoticBoxTransformations

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.CoordinateModels.PairedCoordinateShears2
open GrowthScaleModels GrowthScaleModels.GrowthScale

section Frames
variable {n : ℕ}

theorem zero_shear_eq_self (Z : SevenSlotBranch n → IntegerProcess) : pairedShear (0 : CoordinateFamily IntegerSequence) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [pairedShear]

def partialShear (s : Finset (SevenSlotIndex n)) (y : CoordinateFamily IntegerSequence) (Z : SevenSlotBranch n →
    IntegerProcess) : SevenSlotBranch n → IntegerProcess
  | (β, false) => if β ∈ s then Z (β, false) + y β.slot • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem partial_shear_empty (y : CoordinateFamily IntegerSequence) (Z : SevenSlotBranch n → IntegerProcess) : partialShear ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [partialShear]

theorem partial_shear_univ (y : CoordinateFamily IntegerSequence) (Z : SevenSlotBranch n → IntegerProcess) :
    partialShear Finset.univ y Z = pairedShear y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [partialShear, pairedShear]

theorem partial_shear_insert {s : Finset (SevenSlotIndex n)} {β : SevenSlotIndex n} (hβ : β ∉ s)
    (y : CoordinateFamily IntegerSequence) (Z : SevenSlotBranch n → IntegerProcess) :
    partialShear (insert β s) y Z = TransvectionCancel.addMultiple (β, false) (β, true) (y β.slot) (partialShear s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [partialShear, TransvectionCancel.addMultiple, hγ, hβ]
    · simp [partialShear, TransvectionCancel.addMultiple, hγ]
  · simp [partialShear, TransvectionCancel.addMultiple]

theorem shear_induction {P : (SevenSlotBranch n → IntegerProcess) → Prop} {y : CoordinateFamily IntegerSequence}
    {Z : SevenSlotBranch n → IntegerProcess} (base : P Z)
    (step : ∀ V β, P V → P (TransvectionCancel.addMultiple (β, false) (β, true) (y β.slot) V)) : P (pairedShear y Z) := by
  rw [← partial_shear_univ]
  induction (Finset.univ : Finset (SevenSlotIndex n)) using Finset.induction_on with
  | empty => rwa [partial_shear_empty]
  | insert β s hβ ih => exact partial_shear_insert hβ y Z ▸ step _ β ih

def shearAddHom {A : Type} [CommRing A] (y : CoordinateFamily A) : (SevenSlotBranch n → A) →+ (SevenSlotBranch n → A) where
  toFun := pairedShear y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [pairedShear]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [pairedShear, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem shear_add_hom_surjective {A : Type} [CommRing A] (y : CoordinateFamily A) : Function.Surjective (shearAddHom (n :=
    n) y) := fun v =>
  ⟨pairedShear (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [shearAddHom, pairedShear]⟩

end Frames

section Weights
variable {n : ℕ}

theorem slot_eq_six_iff_none {β : SevenSlotIndex n} : β.slot = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [SevenSlotIndex.slot]
  · simpa [SevenSlotIndex.slot] using (Fin.castSucc_lt_last l).ne

theorem level_lt_of_pos (hn : 0 < n) (β : SevenSlotIndex n) : β.depth3 < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]

def levelFin (hn : 0 < n) (β : SevenSlotIndex n) : Fin n := ⟨β.depth3, level_lt_of_pos hn β⟩

def branchWeight (s t : SevenSlotIndex n → ℝ≥0) (α : SevenSlotBranch n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem wt_eq_block_level_weights (hn : 0 < n) (s t : SevenSlotIndex n → ℝ≥0) : wt s t = blockLevelWeights (fun α =>
    levelFin hn α.1) (branchWeight s t) := by
  funext q
  simp [wt, blockLevelWeights, levelWeight, levelFin, branchWeight, Fin.ext_iff]

theorem wt_apply_false (hn : 0 < n) (s t : SevenSlotIndex n → ℝ≥0) (β : SevenSlotIndex n) (j : Fin n) :
    wt s t ((β, false), j) = levelWeight (levelFin hn β) (s β) j := by
  simp [wt_eq_block_level_weights hn, blockLevelWeights, branchWeight]

theorem wt_apply_true (hn : 0 < n) (s t : SevenSlotIndex n → ℝ≥0) (β : SevenSlotIndex n) (j : Fin n) :
    wt s t ((β, true), j) = levelWeight (levelFin hn β) (t β) j := by
  simp [wt_eq_block_level_weights hn, blockLevelWeights, branchWeight]

theorem wt_add (s s' t t' : SevenSlotIndex n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem wt_smul (ξ : ℝ≥0) (s t : SevenSlotIndex n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem wt_eq_zero_iff (hn : 0 < n) {s t : SevenSlotIndex n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [wt_apply_false hn, levelWeight] using congrFun h ((β, false), levelFin hn β)
  · simpa [wt_apply_true hn, levelWeight] using congrFun h ((β, true), levelFin hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem wt_of_slot_six_indicator (hn : 0 < n) {s : SevenSlotIndex n → ℝ≥0} (hs : ∀ β, s β =
    if SevenSlotIndex.slot β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then levelWeight (levelFin hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [wt_apply_false hn, hs, slot_eq_six_iff_none, hβ, levelWeight]
  · simp [wt]

end Weights

theorem eq_zero_of_K_eq_zero {R : GrowthScale} (W : HeightModel R) {σ : Type} [Fintype σ] {Z : σ →
    IntegerProcess} (h : HeightModel.BoxLawsWithUniformResidues R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.gram_combination_eq_sum h a a
  rw [e, GramCone.gram_zero_right, eq_comm] at sum
  have κ := W.kappa_pos
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄

variable {R : GrowthScale}

theorem tendsto_log_squared_div_scale : Tendsto (fun i => R.logSquaredScale i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_scale_atTop

theorem tendsto_mul_scale_div_scale2 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_scale_atTop.eventually_gt_atTop 0] with i hIndexJ
  rw [mul_div_cancel_right₀ _ hIndexJ.ne']

theorem log_squared_admissible_budget_zero : R.AdmissibleLogWidth R.logSquaredScale ∧ R.budget R.logSquaredScale = 0 :=
  admissible_of_tendsto_div_scale (Eventually.of_forall fun _ => le_rfl) two_pos tendsto_log_squared_div_scale

theorem mul_scale_admissible_budget {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.AdmissibleLogWidth (fun i => t * R.J i) ∧ R.budget (fun i => t * R.J i) = t := by
  refine admissible_of_tendsto_div_scale ?_ h2 (tendsto_mul_scale_div_scale2 t)
  filter_upwards [tendsto_log_squared_div_scale.eventually_le_const h0, tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
  rwa [div_le_iff₀ hIndexJ] at hi

theorem tendsto_log_size_div_scale {u : IntegerSequence} (h : R.ExpBounded u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.budget fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (ExpBounded.tendsto_log_div ⟨C, hC.mono fun i hi => by simpa using hi⟩).1

theorem tendsto_const_log_size_div_scale (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_scale_atTop

theorem eventually_scaled_size_le_exp {u : IntegerSequence} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logSquaredScale i) ≤ Real.exp (t * R.J i) := by
  have lim := (BoxDistributions.tendsto_log_J_div_J.add h).add tendsto_log_squared_div_scale
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hJPos
  rw [← add_div, ← add_div, div_le_iff₀ hJPos] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hJPos, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _

theorem small_const_smul_of_log_squared_box {X : IntegerProcess} (h : R.BoxLaw X R.logSquaredScale) (c : ℤ) :
    R.Small2 ((c : IntegerSequence) • X) := fun ε hε => by
  refine TransvectionCancel.bounded_with_inverse_scale_error_smul h.bounded_by_exp _ ?_
  filter_upwards [eventually_scaled_size_le_exp (u := c) (tendsto_const_log_size_div_scale c) hε,
      tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hJGeOne
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJGeOne

theorem pair_smul_independence_error {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z)
    {α γ : σ} (hNe : γ ≠ α)
    (u : IntegerSequence) : R.IsInverseScaleError fun i => totalVariationDistance (uniformProductMeasure.map fun ω =>
        (Z α i ω, (u • Z γ) i ω))
      ((uniformProductMeasure.map (Z α i)).prod (uniformProductMeasure.map ((u • Z γ) i))) :=
  AuxiliarySummandComparison.approx_indep_coord (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.approx_indep_of_other_coords α (fun _ : Unit => γ) fun _ => hNe).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()

end AuxiliaryTheory.CoordinateModels.PairedCoordinateShears2
