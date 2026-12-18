/- Reading edition
Proves PrependDigitLevelComparison, deriving the three-point split for prependDigit (L.G
j) via interpolation and bounding projectedShift W l (ρ • L.q j) by l • L.G (j + 1).
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples
import P.PrimeCoordinates.W.WindowLiftMixingAndThreeNodeCut
import P.PrimeCoordinates.P.PrimeShiftInvariantLineInterpolation
import P.PrimeCoordinates.G.GrowthCompatibleWindowLifts

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace PrependDigitLevelComparison
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ}

omit [W.IsDense] in
theorem le_partition (L : OrderedLevels D η l) (j : ℕ) : Le (L.G j) (partitionValue W) := by
  cases j with
  | zero => rw [L.zero]; intro E E' _; rfl
  | succ k =>
    obtain ⟨O, hG', -, -⟩ := L.step k
    simpa using hG'.le

theorem projected_shift_le_scaled_next_level (h : PrimeCoordinates.WindowParams p η l) (L : OrderedLevels D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    EquivariantPolarFamily (projectedShift W l.toNNReal fun E => ρ • L.q j E) ∧
      Le (projectedShift W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j + 1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.lift_clipped_scaled_tentWeight h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := RowInterpolation.exists_indicator_lift_of_scaled_row h hG hG' (x := L.G (j + 1)) (Or.inr rfl)
  refine ⟨hm.symmetric2, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ : μ ∈ scaleWindow η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have : tentWeight η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.tentWeight_bound_and_pos_iff μ).2.1 e))
    simp [this]


omit [NeZero p] [W.IsDense] in
private theorem eval_eq_linear_combo_add {j : ℕ} (x y : LevelFunction W (j + 1)) (A₁ A₂ : SampleDomain → ZMod (p ^ (j + 1))) {s : ℕ} (hs : s < p) :
    projectivePairSum x y A₁ A₂ (WeightedStepFiberCompatibility.primeFieldNode p s) = x (linearCombo A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [projectivePairSum, WeightedStepFiberCompatibility.primeFieldNode, Int.cast_natCast]
  have hl : linearCombo A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by simp [linearCombo]
  simp only [projectiveForm, projectiveCompanion, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem succ_mul_log_le_sq {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def threePointSample (L : OrderedLevels D η l) (j : ℕ) (A₁ A₂ : SampleDomain → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • prependDigit (L.G j) (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : PrimeCoordinates.WindowParams p η l) (L : OrderedLevels D η l) {j n : ℕ} (hp : 7 ≤ p) (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (upperLevel η l : ℝ) ≤ 2 * l) {Δ : Type} (A₁ A₂ : SampleDomain → ZMod (p ^ (j + 1)))
    (Z : SampleDomain → Δ) (c : Fin 3 → W.M.F) (hE : Uniform2 (pair2 A₁ A₂)) (hi : Indep (pair2 A₁ A₂) Z) (hc : ∀ v, Invariant2 Z (c v)) :
    dist (cutThreePointAtSix (upperLevel η l) fun v => threePointSample L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (linearCombo A₁ A₂ 6) ⊞₂ upperScaleNN η l • (L.G j).up (j + 1) A₂) ⊞₂ cutThreePointAtSix (upperLevel η l) c) ^ 2 ≤
        20 * l * t * norm2 (fixedProj (cutThreePointAtSix (upperLevel η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.two_le_l]
  obtain ⟨S, hS, hA, hx⟩ := RowInterpolation.exists_indicator_lift_of_scaled_row h hG hG' (x := prependDigit (L.G j)) (Or.inl rfl)
  obtain ⟨inFixedPolar, hOutput⟩ := RowInterpolation.three_node_interp_polar_and_cut h hG hq hS hA hx hE
  set x := threePointSample L j A₁ A₂ with hxDef
  set X := projectivePairSum (fun E => l.toNNReal • prependDigit (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, sampleDegrees v < p := fun v => by fin_cases v <;> simp [sampleDegrees] <;> omega
  have hXEq : ∀ v : Fin 3, X (WeightedStepFiberCompatibility.primeFieldNode p (sampleDegrees v)) = x v := fun v => by
    exact eval_eq_linear_combo_add (fun E => l.toNNReal • prependDigit (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => WeightedStepFiberCompatibility.primeFieldNode p (sampleDegrees v)) c fun _ => 0
  have ext : ∀ v, c' (WeightedStepFiberCompatibility.primeFieldNode p (sampleDegrees v)) = c v :=
    (WeightedStepFiberCompatibility.nodeIndex_cast_injective (WeightedStepFiberCompatibility.sample_degrees_injective_mod_prime hp)).extend_apply c _
  have hBranchSix : WeightedStepFiberCompatibility.primeFieldNode p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [WeightedStepFiberCompatibility.primeFieldNode]
  have hx₁ : fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) x 6 = fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p) := by
    rw [WeightedStepFiberCompatibility.integer_interp_eq_fibre_interp hXEq, WeightedStepFiberCompatibility.sample_nodes_eq_zero_two_three, hBranchSix]
  have hc₁ : fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) c 6 = fibreInterp p (zeroTwoThreePoints p) c' (6 : ZMod p) := by
    rw [WeightedStepFiberCompatibility.integer_interp_eq_fibre_interp ext, WeightedStepFiberCompatibility.sample_nodes_eq_zero_two_three, hBranchSix]
  have hy : ∀ v ∈ zeroTwoThreePoints p, Invariant2 Z (c' v) := fun v hvMem => by
    rw [← WeightedStepFiberCompatibility.sample_nodes_eq_zero_two_three] at hvMem
    obtain ⟨i, rfl⟩ : ∃ i, WeightedStepFiberCompatibility.primeFieldNode p (sampleDegrees i) = v := by simpa [WeightedStepFiberCompatibility.intNodeFinset] using hvMem
    exact (ext i).symm ▸ hc i
  have box := hx.fibreInterp_add_fixed h hG hE (zeroTwoThreePoints p) hi c' hy (6 : ZMod p)
  have hsum : fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) x 6 ⊞₂ fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, WeightedStepFiberCompatibility.integer_interp_eq_fibre_interp (w := fun s => X s ⊞₂ c' s) (fun v => by simp only [hXEq, ext]),
      WeightedStepFiberCompatibility.sample_nodes_eq_zero_two_three, hBranchSix]
  set u₁ := fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) x 6
  set cutVec := fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) c 6
  have hE2 := (uniform_pair_iff.1 hE).2.1
  have hFixedLift : Invariant2 A₂ ((L.G j).up (j + 1) A₂) := (O.lift_up_zero h hG).symmetric2.eqv.invariant_of_uniform hE2
  have fx : ∀ v, Invariant2 (pair2 A₁ A₂) (x v) := fun v => EquivariantPartitions.fixed_box
    (EquivariantPartitions.fixed_smul (((O.lift_successor_one h hG).symmetric2.eqv.invariant_of_uniform (uniform_pair_iff.1 (nondegenerate_line_point_pair hE _)).1).mono
      (line_point_factors_through (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _) (EquivariantPartitions.fixed_smul (hFixedLift.mono fun _ _ e => congrArg Prod.snd e) _)
  have hCutEq : cut2 W (upperLevel η l) u₁ = L.q j (linearCombo A₁ A₂ 6) ⊞₂ upperScaleNN η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine hOutput.trans ?_
    have e := eval_eq_linear_combo_add (L.q j) (fun E => upperThreshold η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← hBranchSix]
    exact e
  obtain ⟨hNondeg, -, iL⟩ := uniform_pair_iff.1 (nondegenerate_line_point_pair hE 6)
  have hFixedU : InFixedPolar u₁ := by rw [hx₁]; exact inFixedPolar
  have hFixedCut : InFixedPolar (cut2 W (upperLevel η l) u₁) := by
    rw [hCutEq]
    exact (invariantPart_and_polar_box_of_indep iL (hq.symmetric2.inFixedPolar _ hNondeg) (hq.symmetric2.eqv.invariant_of_uniform hNondeg) (EquivariantPartitions.fixed_smul hFixedLift _)).2
      (((O.lift_up_zero h hG).symmetric2.inFixedPolar _ hE2).smul _)
  have key := weight_cut_box_defect_le hE hi (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) fx 6) (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hc 6) (upperLevel η l) hFixedU hFixedCut
  rw [hCutEq] at key
  have hNormAux := succ_mul_log_le_sq (by omega) hj hn
  have hNormLeT : ∀ {y : LevelFunction W (j + 1)}, EquivariantPolarFamily y → Le y (partitionValue W) → ∀ E, Uniform2 E → norm2 (y E) ≤ t := fun hy hle E hEPrime =>
    (norm_le_sqrt_log_card hy hle hEPrime).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt hNormAux).trans (Real.sqrt_sq ht).le)
  have hNormBound : ∀ v, norm2 (x v) ≤ 2 * l * t := fun v => by
    refine (EquivariantPartitions.norm_box_le_add _ _).trans ?_
    rw [normOf_smul, normOf_smul, Real.coe_toNNReal _ hl]
    have a := hNormLeT (O.lift_successor_one h hG).symmetric2 (by simpa using (O.lift_successor_one h hG).le) _ (uniform_pair_iff.1 (nondegenerate_line_point_pair hE (sampleDegrees v))).1
    have b := hNormLeT (O.lift_up_zero h hG).symmetric2 (by simpa using (O.lift_up_zero h hG).le) _ hE2
    nlinarith
  have hu₁ : norm2 u₁ ≤ 6 * l * t := (norm_eval_int_le_sum p (injective_cast_zero_two_three hp) x 6).trans (by
    rw [Fin.sum_univ_three]
    linarith [hNormBound 0, hNormBound 1, hNormBound 2])
  have hH : √(H (pair2 A₁ A₂)) ≤ 3 / 2 * t := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [hE.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hLevelBound : (upperLevel η l : ℝ) * √(H (pair2 A₁ A₂)) ≤ 2 * l * (3 / 2 * t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  change dist (cut2 W (upperLevel η l) (fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (normOf_nonneg _))
  nlinarith [mul_nonneg hl ht]

end PrependDigitLevelComparison
theorem single_pre_step : PrependDigitLevelComparison := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, hLeNextLevel⟩ := PrependDigitLevelComparison.projected_shift_le_scaled_next_level h L j hρ
  rw [hl] at nm hLeNextLevel
  refine ⟨⟨⟨(O.lift_successor_one h hG).symmetric2, hG.symmetric2, hq.symmetric2⟩, ⟨by simpa using (O.lift_successor_one h hG).le, PrependDigitLevelComparison.le_partition L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, hLeNextLevel⟩
  have e := PrependDigitLevelComparison.split h L hN.seven_le_p hj hN.logModulusBounds.1 (by linarith [hN.logModulusBounds.2.1]) (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [PrependDigitLevelComparison.threePointSample, hl] using e

end ArithmeticCore.E.PreliminaryApproximation
