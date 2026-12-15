/- Reading edition
Shows that box sums of integer-step filtrations have steps given by a lattice convolution,
so step sums add. Derives additivity of degree functionals and correction terms, plus
truncation and comparability facts for steps.
-/

module

public import P.Filtrations.U.UltralimitHeightsOfSubspaceSequences
import P.Auxiliary.G.GridBoundedFiltrationsAndDiscreteConvolution
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxAdditivity
open MetricCone

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem sum_conv_eq (hY : LatticeConvolution.BoundedFiltration r Y) (hDataZ : LatticeConvolution.BoundedFiltration r Z)
    (h0 : Y (-r) = Z (-r)) (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (LatticeConvolution.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  let P : L → Prop := fun a => a = ⊥ ∨ ∃ j, a = Y j ∨ a = Z j
  have cmp : ∀ a b, P a → P b → a ≤ b ∨ b ≤ a := by
    rintro a b (rfl | ⟨i, rfl | rfl⟩) (rfl | ⟨j, rfl | rfl⟩)
    all_goals first
      | exact Or.inl bot_le | exact Or.inr bot_le | exact hc i j | exact (hc j i).symm
      | exact ((le_total i j).imp (hY.anti ·) (hY.anti ·)).symm
      | exact ((le_total i j).imp (hDataZ.anti ·) (hDataZ.anti ·)).symm
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * r ≤ 2 ^ q := ⟨2 * r, Nat.lt_two_pow_self.le⟩
  have key (χ : L → ℝ) (h₀ : χ ⊥ = 0) := LatticeConvolution.sum_conv_dyadic_bound hY hDataZ hq h0 P
    (fun j => ⟨.inr ⟨j, .inl rfl⟩, .inr ⟨j, .inr rfl⟩⟩)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (sup_eq_right.2 h).symm ▸ hb)
      fun h => (sup_eq_left.2 h).symm ▸ ha)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (inf_eq_left.2 h).symm ▸ ha)
      fun h => (inf_eq_right.2 h).symm ▸ hb)
    χ h₀ 0 fun a b ha hb => by
      rcases cmp a b ha hb with h | h
      · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
      · rw [sup_eq_left.2 h, inf_eq_right.2 h]; linarith
  have h₁ := key (-χ ·) (by simp [h₀])
  simp only [mul_zero, sub_zero, ← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] at h₁
  exact le_antisymm h₁ (by simpa using key χ h₀)

end Order

section AdmissibleFamily
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem sum_Ioc_add_sum_Ioc_eq (f : ℤ → ℝ) {a b c : ℤ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    ∑ i ∈ Finset.Ioc a b, f i + ∑ i ∈ Finset.Ioc b c, f i = ∑ i ∈ Finset.Ioc a c, f i := by
  rw [← Finset.sum_union (Finset.disjoint_left.2 fun i hi hi' => by
    simp only [Finset.mem_Ioc] at hi hi'; omega)]
  congr 1; ext i; simp only [Finset.mem_union, Finset.mem_Ioc]; omega

private theorem step_eq_top_of_le_neg2 (h : LocalModels.IsIntegerStep y ρ) {i : ℤ} (hi : i ≤ -(ρ : ℤ)) : y.step i = ⊤ := by
  have le := y.anti (show (i : ℝ) ≤ -(ρ : ℝ) by exact_mod_cast hi)
  rw [h.2.1] at le
  exact top_unique le

private theorem step_eq_bot_of_gt (h : LocalModels.IsIntegerStep y ρ) {i : ℤ} (hi : (ρ : ℤ) < i) : y.step i = ⊥ := by
  have le := y.anti (show (ρ : ℝ) + 1 ≤ i by exact_mod_cast Int.add_one_le_iff.2 hi)
  rw [h.2.2] at le
  exact le_bot_iff.1 le

private theorem sum_steps_enlarged_range (h : LocalModels.IsIntegerStep y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  have e1 := sum_Ioc_add_sum_Ioc_eq (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ -(ρ : ℤ) by omega) (show -(ρ : ℤ) ≤ ρ by omega)
  have e2 := sum_Ioc_add_sum_Ioc_eq (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ ρ by omega) (show (ρ : ℤ) ≤ (ρ + k : ℕ) by omega)
  have t1 : ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (-(ρ : ℤ)), φ (y.step i) = k * φ ⊤ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [step_eq_top_of_le_neg2 h (Finset.mem_Ioc.1 hi).2],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (-(ρ : ℤ) - -((ρ + k : ℕ) : ℤ)).toNat = k by omega]
  have t2 : ∑ i ∈ Finset.Ioc (ρ : ℤ) (ρ + k : ℕ), φ (y.step i) = k * φ ⊥ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [step_eq_bot_of_gt h (Finset.mem_Ioc.1 hi).1],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (((ρ + k : ℕ) : ℤ) - ρ).toNat = k by omega]
  linarith

private theorem step_box_eq_conv (h : LocalModels.IsIntegerStep y ρ) (h' : LocalModels.IsIntegerStep y' ρ') (c : ℝ) :
    (y ⊞₂ y').step c =
      LatticeConvolution.conv (ρ + ρ') (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) ⌈c⌉ := by
  have hy : GridBounded y 1 ((ρ + ρ' : ℕ) : ℝ) := grid_bounded_one_iff_integer_step.2 (h.of_le2 (Nat.le_add_right ρ ρ'))
  have hy' : GridBounded y' 1 ((ρ + ρ' : ℕ) : ℝ) := grid_bounded_one_iff_integer_step.2 (h'.of_le2 (Nat.le_add_left ρ' ρ))
  rw [GridBounded.box_step_eq_discrete_conv one_pos hy hy' c]
  simp only [div_one, mul_one, Nat.floor_natCast]

private theorem isIntegerStep_box (h : LocalModels.IsIntegerStep y ρ) (h' : LocalModels.IsIntegerStep y' ρ') :
    LocalModels.IsIntegerStep (y ⊞₂ y') (ρ + ρ') := by
  refine ⟨fun a => by rw [step_box_eq_conv h h', step_box_eq_conv h h', Int.ceil_intCast], ?_, ?_⟩
  · have le := Filtration2.inf_steps_le_add_step y y' (-(ρ : ℝ)) (-(ρ' : ℝ))
    rw [h.2.1, h'.2.1, top_inf_eq,
      show -(ρ : ℝ) + -(ρ' : ℝ) = -((ρ + ρ' : ℕ) : ℝ) by push_cast; ring] at le
    exact top_unique le
  · rw [step_box_eq_conv h h', show ((ρ + ρ' : ℕ) : ℝ) + 1 = ((ρ + ρ' + 1 : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    refine le_bot_iff.1 (Finset.sup_le fun j _ => ?_)
    dsimp only
    rcases le_or_gt j ρ with hj | hj
    · rw [step_eq_bot_of_gt h' (show (ρ' : ℤ) < ρ + ρ' + 1 - j by omega)]; exact inf_le_right
    · rw [step_eq_bot_of_gt h hj]; exact inf_le_left

theorem sum_steps_box_eq (h : LocalModels.IsIntegerStep y ρ) (h' : LocalModels.IsIntegerStep y' ρ') (hc : StepsComparable y y')
    (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) +
        ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  obtain ⟨r, hr⟩ : ∃ r, r = ρ + ρ' := ⟨_, rfl⟩
  rw [← hr]
  have hb : LocalModels.IsIntegerStep (y ⊞₂ y') r := hr ▸ isIntegerStep_box h h'
  have hconv : ∀ x : ℤ,
      LatticeConvolution.conv r (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) x = (y ⊞₂ y').step x :=
    fun x => by rw [hr, step_box_eq_conv h h', Int.ceil_intCast]
  have hy := (GridBounded.sample_bounds_and_top one_pos (grid_bounded_one_iff_integer_step.2 (h.of_le2 (Nat.le_add_right ρ ρ'))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  have hy' := (GridBounded.sample_bounds_and_top one_pos (grid_bounded_one_iff_integer_step.2 (h'.of_le2 (Nat.le_add_left ρ' ρ))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  simp only [mul_one] at hy hy'
  have h0 : y.step ((-(r : ℤ) : ℤ) : ℝ) = y'.step ((-(r : ℤ) : ℤ) : ℝ) := by
    rw [step_eq_top_of_le_neg2 (h.of_le2 (hr ▸ Nat.le_add_right ρ ρ')) le_rfl,
      step_eq_top_of_le_neg2 (h'.of_le2 (hr ▸ Nat.le_add_left ρ' ρ)) le_rfl]
  have main := sum_conv_eq hy hy' h0 (fun i j => hc i j) (fun S => φ S - φ ⊥) (sub_self _)
  simp only [hconv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Int.card_Ioc, nsmul_eq_mul] at main
  have a1 := sum_steps_enlarged_range hb φ r
  have a2 := sum_steps_enlarged_range h φ ρ'
  have a3 := sum_steps_enlarged_range h' φ ρ
  rw [← hr] at a2
  rw [show ρ' + ρ = r by omega] at a3
  have hrR : (r : ℝ) = ρ + ρ' := by rw [hr]; push_cast; ring
  rw [show -((r + r : ℕ) : ℤ) = -(2 * r : ℤ) by push_cast; ring,
    show ((r + r : ℕ) : ℤ) = 2 * r by push_cast; ring] at a1
  rw [show (2 * (r : ℤ) - -(2 * r)).toNat = 4 * r by omega,
    show ((r : ℤ) - -r).toNat = 2 * r by omega] at main
  push_cast at main
  linear_combination -a1 + main + a2 + a3 - (φ ⊤ + φ ⊥) * hrR

theorem isIntegerStep_indicator (U : M.Sub Unit) : LocalModels.IsIntegerStep (Filtration2.indicator2 U : M.F) 1 := by
  refine ⟨fun a => ?_, Filtration2.step_indicator_of_nonpos U (by norm_num),
    Filtration2.step_indicator_of_one_lt U (by norm_num)⟩
  have h0 : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
  have h1 : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_le, Int.ceil_le]
  simp only [Filtration2.step_indicator, h0, h1]

end AdmissibleFamily

section Preliminaries
variable {L : Type*} [CompleteValuedLattice L] {y y' w w' : Filtration2 L}

def StepsIn (w y : Filtration2 L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem StepsIn.comparable_of_steps_from (h : StepsIn w y) (h' : StepsIn w' y') (hc : StepsComparable y y') : StepsComparable w w' := by
  intro a b
  rcases h a with ha | ha | ⟨c, hca⟩
  · exact Or.inr (by rw [ha]; exact le_top)
  · exact Or.inl (by rw [ha]; exact bot_le)
  rcases h' b with hb | hb | ⟨e, hCaEq⟩
  · exact Or.inl (by rw [hb]; exact le_top)
  · exact Or.inr (by rw [hb]; exact bot_le)
  · rw [hca, hCaEq]; exact hc c e

theorem StepsIn.translate2 (h : StepsIn w y) (c : ℝ) : StepsIn (w.translate2 c) y := fun a => by
  rw [Filtration2.step_translate]; exact h (a - c)

theorem stepsIn_truncate (y : Filtration2 L) (a : ℝ≥0) : StepsIn (y.truncate2 a) y := fun b => by
  rw [Filtration2.step_truncate]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem stepsIn_smul (y : Filtration2 L) (t : ℝ≥0) : StepsIn (t • y) y := fun b => by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul', Filtration2.zero_step]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨b / t, Filtration2.smul_step_of_ne_zero ht y b⟩)

theorem indicator_comparable_of_le {U U' : L} (h : U' ≤ U) : StepsComparable (Filtration2.indicator2 U) (Filtration2.indicator2 U') := by
  intro a b
  simp only [Filtration2.step_indicator]
  split_ifs <;> simp [h]

end Preliminaries

section EffectiveMixedShimuraModelForm
variable {A : ArithmeticModel} (d : DegreeTheory A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem degree_eq_neg_sum_step_degrees (h : LocalModels.IsIntegerStep y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  rw [DegreeTheory.D,
    (grid_bounded_one_iff_integer_step.2 h).integral_eq_sum one_pos d.deg d.deg_bot d.deg_top (r := ρ) (by simp)]
  simp

theorem height_box_le_add (compatibility_of_successive_data : A.isFiniteBasic y) (hyPrimeBasic : A.isFiniteBasic y') (h : LocalModels.IsIntegerStep y ρ) (h' : LocalModels.IsIntegerStep y' ρ')
    (hc : StepsComparable y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [degree_eq_neg_sum_step_degrees d (isIntegerStep_box h h'), degree_eq_neg_sum_step_degrees d h, degree_eq_neg_sum_step_degrees d h', sum_steps_box_eq h h' hc d.deg]
  ring

theorem laurentVolumeCorrection_box_add (h : LocalModels.IsIntegerStep y ρ) (h' : LocalModels.IsIntegerStep y' ρ') (hc : StepsComparable y y') (z : A.M.F) (r : ℕ)
    (t : ℚ) :
    d.laurentVolumeCorrection (y ⊞₂ y') z (ρ + ρ') r t = d.laurentVolumeCorrection y z ρ r t + d.laurentVolumeCorrection y' z ρ' r t := by
  simp only [DegreeTheory.laurentVolumeCorrection]
  exact sum_steps_box_eq h h' hc fun S =>
    d.restrictedVolume (ArithmeticModel.stepTensor z r) (laurentEvaluation t r) S - FiniteRankModel.size2 S * (z.mean2 * Real.log |(t : ℝ)|)

theorem mapVector_indicator (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.mapVector ℓ (Filtration2.indicator2 U) (Filtration2.indicator2 U') = A.localJoinDefect ℓ U U' := by
  have hU : GridBounded (Filtration2.indicator2 U : A.M.F) 1 ((1 : ℕ) : ℝ) := grid_bounded_one_iff_integer_step.2 (isIntegerStep_indicator U)
  have hU' : GridBounded (Filtration2.indicator2 U' : A.M.F) 1 ((1 : ℕ) : ℝ) := grid_bounded_one_iff_integer_step.2 (isIntegerStep_indicator U')
  rw [ArithmeticModel.map_vector_eq_grid_sum ℓ one_pos hU hU']
  simp only [GridBounded.box_step_eq_iSup_int one_pos hU hU']
  simp only [Nat.cast_one, div_one, Nat.floor_one, mul_one, one_mul]
  rw [show Finset.Ioc (-2 : ℤ) 2 = {-1, 0, 1, 2} by decide,
    show Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} by decide]
  have r1 : (A.pl ℓ).T.rel (A.placeImage ℓ (⊤ : A.M.Sub Unit)) (A.placeImage ℓ ⊤ ⊔ A.placeImage ℓ U) = 0 :=
    (A.pl ℓ).T.rel_eq_zero_of_le le_sup_left
  have r2 :
      (A.pl ℓ).T.rel (A.placeImage ℓ (⊤ : A.M.Sub Unit)) (A.placeImage ℓ U' ⊔ (A.placeImage ℓ ⊤ ⊔ A.placeImage ℓ U)) = 0 :=
    (A.pl ℓ).T.rel_eq_zero_of_le (le_sup_left.trans le_sup_right)
  have hRelSelfZero : ∀ S : A.M.Sub Unit, (A.pl ℓ).T.rel (A.placeImage ℓ S) (A.placeImage ℓ S) = 0 := fun S =>
    (A.pl ℓ).T.rel_eq_zero_of_le le_rfl
  simp [Filtration2.step_indicator]
  rw [r1, r2, ite_eq_left (by norm_num), ArithmeticModel.lift_bot, bot_sup_eq, bot_sup_eq, hRelSelfZero, sup_comm U' U,
    sup_comm (A.placeImage ℓ U') (A.placeImage ℓ U)]
  simp [ArithmeticModel.localJoinDefect]

theorem boxDegreeDefect_scaled_indicator {U U' : A.M.Sub Unit} (h : A.Generated U) (h' : A.Generated U') (t : ℝ≥0) (c c' : ℝ) :
    d.boxDegreeDefect ((t • Filtration2.indicator2 U).translate2 c) ((t • Filtration2.indicator2 U').translate2 c') =
      t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U') := by
  have hTranslateAdd : (t • Filtration2.indicator2 U).translate2 c ⊞₂ (t • Filtration2.indicator2 U').translate2 c' =
      (t • (Filtration2.indicator2 (U ⊔ U') ⊞₂ Filtration2.indicator2 (U ⊓ U'))).translate2 (c' + c) := by
    rw [Filtration2.box_translate_left, MetricCone.box_comm (t • Filtration2.indicator2 U) ((t • Filtration2.indicator2 U').translate2 c'),
      Filtration2.box_translate_left, Filtration2.translate2_translate2, MetricCone.box_comm (t • Filtration2.indicator2 U') (t • Filtration2.indicator2 U),
      ← MetricCone.smul_box, Filtration2.indicator_add_eq_sup_add_inf]
  have hsup := ArithmeticModel.generated_sup h h'
  have hinf := ArithmeticModel.generated_inf h h'
  have hD : d.D ((t • Filtration2.indicator2 U).translate2 c ⊞₂ (t • Filtration2.indicator2 U').translate2 c') =
      -(t * (d.deg (U ⊔ U') + d.deg (U ⊓ U'))) := by
    rw [hTranslateAdd, d.D_smul_translate,
      height_box_le_add d (ArithmeticModel.isFiniteBasic.indicator2 hsup) (ArithmeticModel.isFiniteBasic.indicator2 hinf) (isIntegerStep_indicator _) (isIntegerStep_indicator _)
      (indicator_comparable_of_le inf_le_sup), d.D_boolIndicator, d.D_boolIndicator]
    ring
  have hcol : ∀ ℓ : Nat.Primes,
      A.mapVector ℓ ((t • Filtration2.indicator2 U).translate2 c) ((t • Filtration2.indicator2 U').translate2 c') =
      t * A.localJoinDefect ℓ U U' := fun ℓ => by rw [ArithmeticModel.map_vector_translate, ArithmeticModel.map_vector_smul, mapVector_indicator]
  simp only [DegreeTheory.boxDegreeDefect, hD, d.D_smul_translate, d.D_boolIndicator, hcol, mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem exists_truncate_rep_stepsIn (compatibility_of_successive_data : A.isFiniteBasic y) (hy : LocalModels.IsIntegerStep y ρ) (a : ℝ≥0) : ∃ w, A.isFiniteBasic w ∧ d.D w ≤ d.D y ∧
    dist w (y.truncate2 a).center2 ≤ 2 ∧ LocalModels.IsIntegerStep w (2 * ⌈(a : ℝ)⌉₊) ∧ StepsIn w y := by
  have hm := FiltrationApproximation.mass_eq_one A
  set n := ⌈(a : ℝ)⌉₊
  have hx : LocalModels.IsIntegerStep (y.truncate2 n) n := FiltrationApproximation.integer_step_truncate_nat hy n
  set m := (y.truncate2 n).mean2 with hmDef
  have hmn : |m| ≤ n := FiltrationApproximation.abs_first_moment_le_of_bounded hm hx.bounded2 (Nat.cast_nonneg _)
  have k₁ : -m ≤ (⌈-m⌉ : ℤ) := Int.le_ceil _
  have k₂ : ((⌈-m⌉ : ℤ) : ℝ) < -m + 1 := Int.ceil_lt_add_one _
  refine ⟨(y.truncate2 n).translate2 (⌈-m⌉ : ℤ), (compatibility_of_successive_data.truncate2 n).translate2 _, ?_, ?_, ?_,
    (stepsIn_truncate y n).translate2 _⟩
  · rw [FiltrationApproximation.defect_translate]; exact d.D_truncate_le compatibility_of_successive_data n
  · have e₁ : dist ((y.truncate2 n).translate2 (⌈-m⌉ : ℤ)) (y.truncate2 n).center2 ≤ 1 := by
      rw [← Filtration2.truncation_translate hm (y.truncate2 n) (⌈-m⌉ : ℤ), FiltrationApproximation.dist_centered_eq_abs_first_moment hm]
      simp only [Filtration2.degree_translate, hm, mul_one, ← hmDef]
      rw [abs_le]; constructor <;> linarith
    have e₂ : dist (y.truncate2 n).center2 (y.truncate2 a).center2 ≤ 1 := by
      refine (Filtration2.dist_truncation_le hm _ _).trans ((FiltrationApproximation.dist_truncate_le_abs_sub hm y _ _).trans ?_)
      have c₁ : (a : ℝ) ≤ n := Nat.le_ceil _
      have c₂ : (n : ℝ) < a + 1 := Nat.ceil_lt_add_one a.coe_nonneg
      push_cast
      rw [abs_le]; constructor <;> linarith
    linarith [dist_triangle ((y.truncate2 n).translate2 (⌈-m⌉ : ℤ)) (y.truncate2 n).center2 (y.truncate2 a).center2]
  · refine (hx.translate2 _).of_le2 ?_
    rw [abs_le] at hmn
    have v₁ : -(n : ℤ) ≤ ⌈-m⌉ := by exact_mod_cast (show -(n : ℝ) ≤ (⌈-m⌉ : ℤ) by linarith)
    have v₂ : ⌈-m⌉ < (n : ℤ) + 1 := by exact_mod_cast (show ((⌈-m⌉ : ℤ) : ℝ) < n + 1 by linarith)
    omega

end EffectiveMixedShimuraModelForm

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxAdditivity
