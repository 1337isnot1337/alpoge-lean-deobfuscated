/- Reading edition
Bounds the norm of a dominated equivariant level function by the parameter t when n·log p
≤ t², and uses scaling estimates to construct the next level function in the graded chain.
-/

import P.Arithmetic.P.PreliminaryShiftAndLevelProperties
import P.Arithmetic.S.ShiftedStepLiftCut
import P.PrimeCoordinates.P.PrimeShiftInvariantLineInterpolation
import P.PrimeCoordinates.T.ThresholdBranchWeights

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace ShiftedParameterComparison

theorem le_scaled_energy_of_eta_shift {η η' l ρ μ : ℝ} (hl : 0 ≤ l) (hρ : 1 ≤ ρ) (hη : η = η' + 2 / ρ)
    (hμ : μ ∈ joinShiftedUnit η' l) :
    l ≤ ρ * (energy η l μ : ℝ) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have ρ₀ : 0 < ρ := by linarith
  have key : l / ρ ≤ min (upperWindow η l - μ) (2 * μ - 2 * lo η l) := by
    simp only [lo, upperWindow] at h₁ h₂ ⊢
    subst hη
    have e₁ : l * (1 + (η' + 2 / ρ) / 2) = l * (1 + η' / 2) + l / ρ := by ring
    have e₂ : l * (1 - (η' + 2 / ρ) / 4) = l * (1 - η' / 4) - l / ρ / 2 := by ring
    rw [e₁, e₂]
    exact le_min (by linarith) (by linarith)
  rw [energy, Real.coe_toNNReal _ ((div_nonneg hl ρ₀.le).trans key)]
  calc l = ρ * (l / ρ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key ρ₀.le

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]

theorem norm_le_of_boundedBy {m n : ℕ} {x : LevelFunction W m} (hx : EquivariantPolarFamily x) (hle : Le x (partitionValue W)) {E : SampleDomain → ZMod (p ^ m)}
    (hE : Uniform2 E)
    (hm : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (hn : n * Real.log p ≤ t ^ 2) : norm2 (x E) ≤ t := by
  refine (norm_le_sqrt_log_card hx hle hE).trans ?_
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have : (m : ℝ) * Real.log p ≤ t ^ 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) lp).trans hn
  exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq ht)

end ShiftedParameterComparison
open ShiftedParameterComparison

theorem choose_intermediate_model : ShiftedParameterComparison := by
  intro p _ _ W _ n j l ρ t J η η' D L hN hη hEtaAux hρ he hj
  have hp := hN.seven_le_p
  obtain ⟨O, hG', -, -⟩ := L.step j
  have hG := L.good j
  have hx₀ : O.Lift (l : ℝ).toNNReal ((joinShiftedUnit η' l).indicator fun _ => (l : ℝ).toNNReal)
      fun E => (l : ℝ).toNNReal • L.G (j + 1) E := by
    have := hG'.smul hEtaAux hG (l : ℝ).toNNReal
    convert this using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ joinShiftedUnit η' l <;> simp [windowIndicator, hμ]
  obtain ⟨q, hq, hQAux⟩ := exists_lift_cut_shifted_step (S := joinShiftedUnit η' l) O hEtaAux hG hη (by exact measurableSet_Ioo) hx₀
  have hx : O.Lift l ((joinShiftedUnit η' l).indicator fun _ => l) fun E => l • L.G (j + 1) E := by
    simpa only [Real.toNNReal_coe] using hx₀
  simp only [Real.toNNReal_coe] at hQAux
  have hOneLeRhoReal : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : 0 ≤ t := by linarith [hN.partitionEntropy.2.1]
  have mono : Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E := by
    refine hx.mono hEtaAux hG (hq.smul hEtaAux hG ρ) ?_ fun μ _ => ?_
    · have e0 := hη.hEtaNonneg3
      have hi₀ : 0 ≤ upperWindow η l := by rw [upperWindow]; nlinarith [l.2]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, upperThreshold, Real.coe_toNNReal _ hi₀]
      have a : (l : ℝ) ≤ upperWindow η l := by rw [upperWindow]; nlinarith [l.2]
      nlinarith
    · by_cases hμ : μ ∈ joinShiftedUnit η' l
      · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul]
        rw [← NNReal.coe_le_coe, NNReal.coe_mul]
        exact le_scaled_energy_of_eta_shift l.2 hOneLeRhoReal he hμ
      · simp [Set.indicator_of_notMem hμ]
  have up := hG.up_properties hEtaAux j.le_succ
  have hl := O.lift_smul_up_zero hEtaAux hG l
  have hy := O.lift_smul_up_zero hEtaAux hG (upperScaleNN η l)
  refine ⟨q, ⟨⟨hG'.symmetric2, hG.symmetric2, hq.symmetric2⟩, ⟨by simpa using hG'.le, hG.le_partition hEtaAux, hq.le⟩, ?_⟩, mono⟩
  intro Δ A₁ A₂ Z c hA hi hc
  obtain ⟨-, hRightNondegenerate, -⟩ := nondegenerate_pair_iff.1 hA
  have shift : WeightedStepFiberCompatibility.PrimeShiftInvariant (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hx.shift hEtaAux hG le_rfl hL
  have hQShiftInvariant : WeightedStepFiberCompatibility.PrimeShiftInvariant q (fun E => upperScaleNN η l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hq.shift hEtaAux hG le_rfl hL
  have label : ∀ v, component2 (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) A₁ A₂
      (WeightedStepFiberCompatibility.branchSpace p (sampleDegrees v)) = l • L.G (j + 1) (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • (L.G j).up (j + 1) A₂ :=
    fun v => shift.shiftedStep_at_integer_node hA _
  have hBranchSix : WeightedStepFiberCompatibility.branchSpace p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [WeightedStepFiberCompatibility.branchSpace]
  have hu := WeightedStepFiberCompatibility.integer_interp_eq_fibre_interp label 6
  have ext := (WeightedStepFiberCompatibility.nodeIndex_cast_injective (WeightedStepFiberCompatibility.sample_degrees_injective_mod_prime hp)).extend_apply c fun _ => 0
  have add : hDataZ p (fun v => (sampleDegrees v : ℤ))
      (fun v => (l • L.G (j + 1) (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ⊞₂ c v) 6 =
      hDataZ p (fun v => (sampleDegrees v : ℤ)) (fun v =>
          l • L.G (j + 1) (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6 ⊞₂
        hDataZ p (fun v => (sampleDegrees v : ℤ)) c 6 := by
    rw [WeightedStepFiberCompatibility.integer_interp_eq_fibre_interp (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v),
        WeightedStepFiberCompatibility.integer_interp_eq_fibre_interp ext]
    refine (hx.fibreInterp_add_fixed hEtaAux hG hA _ hi _ (fun v hWitness => ?_) _).trans
        (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, WeightedStepFiberCompatibility.branchSpace p (sampleDegrees i) = v := by simpa [WeightedStepFiberCompatibility.threeBranchMatrices] using hWitness
    exact (ext i).symm ▸ hc i
  set U := hDataZ p (fun v => (sampleDegrees v : ℤ))
    (fun v => l • L.G (j + 1) (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6
  have hCutEq : cut2 W (upperLevel η l) U = q (linearCombo A₁ A₂ 6) ⊞₂ upperScaleNN η l • (L.G j).up (j + 1) A₂ := by
    have hCutThreePoints : cut2 W (upperLevel η l) (fibreInterp p (zeroTwoThreePoints p) (component2 (fun E => l • L.G (j + 1) E)
        (fun E => l • (L.G j).up (j + 1) E) A₁ A₂) ((6 : ZMod p) : OnePoint (ZMod p))) =
        component2 q (fun E => upperScaleNN η l • (L.G j).up (j + 1) E) A₁ A₂ ((6 : ZMod p) : OnePoint (ZMod p)) :=
                hQAux A₁ A₂ hA
    rw [← hBranchSix, ← WeightedStepFiberCompatibility.sample_nodes_eq_zero_two_three, ← hu, hQShiftInvariant.shiftedStep_at_integer_node hA] at hCutThreePoints
    exact hCutThreePoints
  obtain ⟨hComboNondegenerate, -, iL⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA 6)
  have hCutInFixedPolar : InFixedPolar (cut2 W (upperLevel η l) U) := hCutEq ▸
    (invariantPart_and_polar_box_of_indep iL (hq.symmetric2.outputNode _ hComboNondegenerate) (hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hComboNondegenerate) (hy.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hRightNondegenerate)).2 (hy.symmetric2.outputNode _ hRightNondegenerate)
  have hUControl : InFixedPolar U := by
    have := (hx.controlledApprox_fibreInterp hEtaAux hG hA (zeroTwoThreePoints p) (DigitPartitions.card_zeroTwoThree hEtaAux).ge
        (DigitPartitions.six_not_mem_zeroTwoThree hEtaAux)).2 0
    rw [hu, WeightedStepFiberCompatibility.sample_nodes_eq_zero_two_three, hBranchSix]
    simpa using this
  have hThreePointsFixed : ∀ v : Fin 3, Invariant2 (pair2 A₁ A₂)
      (l • L.G (j + 1) (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • (L.G j).up (j + 1) A₂) :=
    fun v => fixed_box ((hx.symmetric2.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA _)).1).mono
      (line_point_factors_through (TowerApproximation.fst_factors_through_pair _ _) (TowerApproximation.snd_factors_through_pair _ _) _))
      ((hl.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hRightNondegenerate).mono (TowerApproximation.snd_factors_through_pair _ _))
  have box := weight_cut_box_defect_le hA hi (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hThreePointsFixed 6) (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hc 6) (upperLevel η l) hUControl hCutInFixedPolar
  dsimp only [cutThreePointAtSix]
  rw [add, ← hCutEq]
  refine box.trans (mul_le_mul_of_nonneg_right ?_ (normOf_nonneg _))
  have lt : ∀ v : Fin 3, norm2 (l • L.G (j + 1) (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ≤
      2 * l * t := by
    intro v
    have a := norm_le_of_boundedBy hG'.symmetric2 (by simpa using hG'.le)
        (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA (sampleDegrees v))).1 hj ht hN.partitionEntropy.1
    have b := norm_le_of_boundedBy up.1 up.2.2.1 hRightNondegenerate hj ht hN.partitionEntropy.1
    refine (norm_box_le_add _ _).trans ?_
    rw [normOf_smul, normOf_smul]
    nlinarith [l.2]
  have hUNormBound : norm2 U ≤ 6 * l * t := by
    refine (norm_eval_int_le_sum p (injective_cast_zero_two_three hp) _ 6).trans ?_
    refine (Finset.sum_le_sum fun v _ => lt v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have hH : √(H (pair2 A₁ A₂)) ≤ 3 / 2 * t := by
    rw [hA.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    have : ((j + 1 : ℕ) : ℝ) * Real.log p ≤ t ^ 2 :=
        (mul_le_mul_of_nonneg_right hj' lp).trans hN.partitionEntropy.1
    refine (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (3 / 2 * t) ^ 2)).trans_eq
        (Real.sqrt_sq (by positivity))
  have hθ : (upperLevel η l : ℝ) ≤ 2 * l := by exact_mod_cast hN.le.1
  have hThetaHMulBound := mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  nlinarith
