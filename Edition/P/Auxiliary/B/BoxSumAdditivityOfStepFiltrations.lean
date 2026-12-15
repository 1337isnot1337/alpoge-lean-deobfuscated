/- Reading edition
Shows that step sums, degree functionals and Laurent volume corrections are additive under
box sums of comparable integer step filtrations, with supporting facts on truncation,
scaling and indicator filtrations.
-/

module

public import P.Filtrations.U.UltralimitCenteredSubspaceIndicators
import P.Auxiliary.G.GridFiltrationConvolution
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxAdditivity
open MetricCone

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem sum_le_sum_conv (hY : LatticeConvolution.BoundedFiltration r Y) (hDataZ : LatticeConvolution.BoundedFiltration r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (LatticeConvolution.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => hDataZ.anti h) fun h => hDataZ.anti h
  have main := LatticeConvolution.sum_conv_dyadic_bound hY hDataZ (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]

private theorem sum_conv_eq (hY : LatticeConvolution.BoundedFiltration r Y) (hDataZ : LatticeConvolution.BoundedFiltration r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (LatticeConvolution.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (sum_le_sum_conv hY hDataZ h0 hc χ h₀)
  have neg := sum_le_sum_conv hY hDataZ h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order

section AdmissibleFamily
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem sum_steps_enlarged_range (h : LocalModels.IsIntegerStep y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring

theorem sum_steps_box_eq (h : LocalModels.IsIntegerStep y ρ) (h' : LocalModels.IsIntegerStep y' ρ') (hc : StepsComparable y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := grid_bounded_one_iff_integer_step.2 (h.mono (Nat.le_add_right ρ ρ'))
  have hMono := grid_bounded_one_iff_integer_step.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.sample_bounds_and_top one_pos floor.le
  obtain ⟨hDataZ, top'⟩ := hMono.sample_bounds_and_top one_pos floor.le
  have merge := sum_conv_eq hY hDataZ (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.box_step_eq_iSup_int one_pos hMono i
  simp only [floor] at conv
  simp only [LatticeConvolution.conv, ← conv] at merge
  have wide := sum_steps_enlarged_range h φ ρ'
  have hBox3 := sum_steps_enlarged_range h' φ ρ
  have hBoxAdd := sum_steps_enlarged_range (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at hBox3
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at hBoxAdd
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc,
    nsmul_eq_mul, wide, hBox3, hBoxAdd] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat =
      2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith

theorem isIntegerStep_indicator (U : M.Sub Unit) : LocalModels.IsIntegerStep (Filtration2.indicator2 U : M.F) 1 := by
  refine ⟨fun a => ?_, Filtration2.step_indicator_of_nonpos U (by simp), Filtration2.step_indicator_of_one_lt U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [Filtration2.step_indicator, low, high]
end AdmissibleFamily

section Preliminaries
variable {L : Type*} [CompleteValuedLattice L] {y y' w w' : Filtration2 L}

def StepsIn (w y : Filtration2 L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem StepsIn.comparable_of_steps_from (h : StepsIn w y) (h' : StepsIn w' y') (hc : StepsComparable y y') : StepsComparable w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'

theorem StepsIn.translate2 (h : StepsIn w y) (c : ℝ) : StepsIn (w.translate2 c) y := fun a => h (a - c)

theorem stepsIn_truncate (y : Filtration2 L) (a : ℝ≥0) : StepsIn (y.truncate2 a) y := fun b => by
  rw [Filtration2.step_truncate]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]

theorem stepsIn_smul (y : Filtration2 L) (t : ℝ≥0) : StepsIn (t • y) y := fun b => by
  rw [Filtration2.smul_eq_actOn, Filtration2.step_scale, Filtration2.step_const]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]

theorem indicator_comparable_of_le {U U' : L} (h : U' ≤ U) : StepsComparable (Filtration2.indicator2 U) (Filtration2.indicator2 U') := fun a b => by
  rw [Filtration2.step_indicator, Filtration2.step_indicator]
  split_ifs <;> simp [h]
end Preliminaries

section EffectiveMixedShimuraModelForm
variable {A : ArithmeticModel} (d : DegreeTheory A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem degree_eq_neg_sum_steps (compatibility_of_successive_data : A.isFiniteBasic y) (h : LocalModels.IsIntegerStep y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.adjustedD_triv, d.adjustedDegree_triv] using d.adjustedD_eq_neg_sum (ArithmeticModel.LocalPointData.triv A) compatibility_of_successive_data h

theorem height_box_le_add (compatibility_of_successive_data : A.isFiniteBasic y) (hFiniteYPrime : A.isFiniteBasic y') (h : LocalModels.IsIntegerStep y ρ) (h' : LocalModels.IsIntegerStep y' ρ') (hc : StepsComparable y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [degree_eq_neg_sum_steps d (compatibility_of_successive_data.box hFiniteYPrime) (h.box h'), degree_eq_neg_sum_steps d compatibility_of_successive_data h, degree_eq_neg_sum_steps d hFiniteYPrime h', sum_steps_box_eq h h' hc, neg_add]

theorem laurentVolumeCorrection_box_add (h : LocalModels.IsIntegerStep y ρ) (h' : LocalModels.IsIntegerStep y' ρ') (hc : StepsComparable y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.laurentVolumeCorrection (y ⊞₂ y') z (ρ + ρ') r t = d.laurentVolumeCorrection y z ρ r t + d.laurentVolumeCorrection y' z ρ' r t :=
  sum_steps_box_eq h h' hc fun U =>
    d.restrictedVolume (ArithmeticModel.stepTensor z r) (laurentEvaluation t r) U - FiniteRankModel.size2 U * (z.mean2 * Real.log |(t : ℝ)|)

theorem mapVector_indicator (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.mapVector ℓ (Filtration2.indicator2 U) (Filtration2.indicator2 U') = A.localJoinDefect ℓ U U' := by
  have m := grid_bounded_one_iff_integer_step.2 (isIntegerStep_indicator U)
  have m' := grid_bounded_one_iff_integer_step.2 (isIntegerStep_indicator U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have hIcc2 : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [ArithmeticModel.map_vector_eq_grid_sum ℓ one_pos m m']
  simp only [m.box_step_eq_iSup_int one_pos m', div_one, Nat.floor_natCast, levels, hIcc2]
  norm_num [Filtration2.step_indicator, ArithmeticModel.lift_bot, ArithmeticModel.localJoinDefect]
  rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, (A.pl ℓ).T.rel_eq_zero_of_le (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, sup_comm U', sup_comm (A.placeImage ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]

theorem boxDegreeDefect_scaled_indicator {U U' : A.M.Sub Unit} (h : A.Generated U) (h' : A.Generated U') (t : ℝ≥0) (c c' : ℝ) :
    d.boxDegreeDefect ((t • Filtration2.indicator2 U).translate2 c) ((t • Filtration2.indicator2 U').translate2 c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U') := by
  have box : (t • Filtration2.indicator2 U).translate2 c ⊞₂ (t • Filtration2.indicator2 U').translate2 c' =
      (t • (Filtration2.indicator2 (U ⊔ U') ⊞₂ Filtration2.indicator2 (U ⊓ U'))).translate2 (c' + c) := by
    rw [Filtration2.box_translate_left, box_comm, Filtration2.box_translate_left, box_comm, Filtration2.translate2_translate2, ← smul_box, Filtration2.indicator_add_eq_sup_add_inf]
  have chain := height_box_le_add d (ArithmeticModel.isFiniteBasic.indicator2 (h.sup h')) (ArithmeticModel.isFiniteBasic.indicator2 (h.inf h')) (isIntegerStep_indicator _) (isIntegerStep_indicator _)
    (indicator_comparable_of_le inf_le_sup)
  simp only [DegreeTheory.boxDegreeDefect, box, d.D_smul_translate, chain, d.D_boolIndicator, ArithmeticModel.map_vector_translate, ArithmeticModel.map_vector_smul, mapVector_indicator,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem exists_truncation_approx (compatibility_of_successive_data : A.isFiniteBasic y) (hy : LocalModels.IsIntegerStep y ρ) (a : ℝ≥0) : ∃ w, A.isFiniteBasic w ∧ d.D w ≤ d.D y ∧
    dist w (y.truncate2 a).center2 ≤ 2 ∧ LocalModels.IsIntegerStep w (2 * ⌈(a : ℝ)⌉₊) ∧ StepsIn w y := by
  have hm := FiltrationApproximation.mass_eq_one A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.truncate2 n).mean2
  have mean : |m| ≤ n := FiltrationApproximation.abs_first_moment_le_of_bounded hm (Filtration2.truncate_supportedIn y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.truncate2 n).translate2 (⌈-m⌉ : ℤ), (compatibility_of_successive_data.truncate2 n).translate2 _, (FiltrationApproximation.defect_translate d _ _).trans_le (d.D_truncate_le compatibility_of_successive_data n),
    ?_, ((FiltrationApproximation.integer_step_truncate_nat hy n).translate2 _).mono (by omega), (stepsIn_truncate y n).translate2 _⟩
  have shift : dist ((y.truncate2 n).translate2 (⌈-m⌉ : ℤ)) (y.truncate2 n).center2 ≤ 1 := by
    have e : (y.truncate2 n).translate2 (⌈-m⌉ : ℤ) = (y.truncate2 n).center2.translate2 (⌈-m⌉ + m) := by
      rw [Filtration2.center2, Filtration2.translate2_translate2]
      congr 1
      ring
    rw [e, Filtration2.dist_translate_self hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.truncate2 n).center2 (y.truncate2 a).center2 ≤ 1 := by
    refine (Filtration2.dist_truncation_le hm _ _).trans ((FiltrationApproximation.dist_truncate_le_abs_sub hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.truncate2 n).translate2 (⌈-m⌉ : ℤ)) (y.truncate2 n).center2 (y.truncate2 a).center2]
end EffectiveMixedShimuraModelForm

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxAdditivity
