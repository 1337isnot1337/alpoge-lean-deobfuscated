/- Reading edition
Collects level-step lemmas showing scaled level functions are adapted and dominated,
three-point cuts split into a main term plus controlled error, and translated partition
elements regroup under independence.
-/

import P.Arithmetic.P.PreliminaryShiftAndLevelProperties
import P.PrimeCoordinates.W.WindowLiftMixingAndThreeNodeCut
import P.PrimeCoordinates.P.PrimeShiftInvariantLineInterpolation
import P.PrimeCoordinates.G.GrowthCompatibleWindowLifts

section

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

theorem projected_shift_le_scaled_partition (h : PrimeCoordinates.Orthogonal2 p η l) (L : OrderedLevels D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    EquivariantPolarFamily (meet2 W l.toNNReal fun E => ρ • L.q j E) ∧
      Le (meet2 W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j + 1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.lift_scaled_energy h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := RowInterpolation.exists_indicator_lift_of_scaled_row h hG hG' (x := L.G (j + 1)) (Or.inr rfl)
  refine ⟨hm.symmetric2, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ : μ ∈ joinShiftedUnit η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have : energy η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.energy_bound_and_pos_iff μ).2.1 e))
    simp [this]

omit [NeZero p] [W.IsDense] in
private theorem eval_eq_linear_combo_add {j : ℕ} (x y : LevelFunction W (j + 1)) (A₁ A₂ : SampleDomain → ZMod (p ^ (j + 1))) {s : ℕ}
    (hs : s < p) :
    component2 x y A₁ A₂ (WeightedStepFiberCompatibility.branchSpace p s) = x (linearCombo A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [component2, WeightedStepFiberCompatibility.branchSpace, Int.cast_natCast]
  have hl : linearCombo A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by
    simp [linearCombo]
  simp only [projectiveForm, projectiveCompanion, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem succ_mul_log_le_sq {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def to_classWord (L : OrderedLevels D η l) (j : ℕ) (A₁ A₂ : SampleDomain → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • prependDigit (L.G j) (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : PrimeCoordinates.Orthogonal2 p η l) (L : OrderedLevels D η l) {j n : ℕ} (hp : 7 ≤ p)
    (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (upperLevel η l : ℝ) ≤ 2 * l) {Δ : Type}
    (A₁ A₂ : SampleDomain → ZMod (p ^ (j + 1)))
    (Z : SampleDomain → Δ) (c : Fin 3 → W.M.F) (hE : Uniform2 (pair2 A₁ A₂)) (hi : Indep (pair2 A₁ A₂) Z)
    (hc : ∀ v, Invariant2 Z (c v)) :
    dist (cutThreePointAtSix (upperLevel η l) fun v => to_classWord L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (linearCombo A₁ A₂ 6) ⊞₂ upperScaleNN η l • (L.G j).up (j + 1) A₂) ⊞₂ cutThreePointAtSix (upperLevel η l) c) ^ 2 ≤
        20 * l * t * norm2 (fixedProj (cutThreePointAtSix (upperLevel η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.routing_lower_bound]
  obtain ⟨S, hS, hA, hx⟩ := RowInterpolation.exists_indicator_lift_of_scaled_row h hG hG' (x := prependDigit (L.G j)) (Or.inl rfl)
  obtain ⟨outputNode, hOutput⟩ := RowInterpolation.three_node_interp_polar_and_cut h hG hq hS hA hx hE
  set x := to_classWord L j A₁ A₂ with hxDef
  set X := component2 (fun E => l.toNNReal • prependDigit (L.G j) E)
      (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, sampleDegrees v < p := fun v => by fin_cases v <;> simp [sampleDegrees] <;> omega
  have hXEq : ∀ v : Fin 3, X (WeightedStepFiberCompatibility.branchSpace p (sampleDegrees v)) = x v := fun v => by
    exact eval_eq_linear_combo_add (fun E => l.toNNReal • prependDigit (L.G j) E)
        (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => WeightedStepFiberCompatibility.branchSpace p (sampleDegrees v)) c fun _ => 0
  have ext : ∀ v, c' (WeightedStepFiberCompatibility.branchSpace p (sampleDegrees v)) = c v :=
    (WeightedStepFiberCompatibility.nodeIndex_cast_injective (WeightedStepFiberCompatibility.sample_degrees_injective_mod_prime hp)).extend_apply c _
  have hBranchSix : WeightedStepFiberCompatibility.branchSpace p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [WeightedStepFiberCompatibility.branchSpace]
  have hx₁ : hDataZ p (fun v => (sampleDegrees v : ℤ)) x 6 = fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p) := by
    rw [WeightedStepFiberCompatibility.integer_interp_eq_fibre_interp hXEq, WeightedStepFiberCompatibility.sample_nodes_eq_zero_two_three, hBranchSix]
  have hc₁ : hDataZ p (fun v => (sampleDegrees v : ℤ)) c 6 = fibreInterp p (zeroTwoThreePoints p) c' (6 : ZMod p) := by
    rw [WeightedStepFiberCompatibility.integer_interp_eq_fibre_interp ext, WeightedStepFiberCompatibility.sample_nodes_eq_zero_two_three, hBranchSix]
  have hy : ∀ v ∈ zeroTwoThreePoints p, Invariant2 Z (c' v) := fun v hWitness => by
    rw [← WeightedStepFiberCompatibility.sample_nodes_eq_zero_two_three] at hWitness
    obtain ⟨i, rfl⟩ : ∃ i, WeightedStepFiberCompatibility.branchSpace p (sampleDegrees i) = v := by simpa [WeightedStepFiberCompatibility.threeBranchMatrices] using hWitness
    exact (ext i).symm ▸ hc i
  have box := hx.fibreInterp_add_fixed h hG hE (zeroTwoThreePoints p) hi c' hy (6 : ZMod p)
  have hsum : hDataZ p (fun v => (sampleDegrees v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      hDataZ p (fun v => (sampleDegrees v : ℤ)) x 6 ⊞₂ hDataZ p (fun v => (sampleDegrees v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, WeightedStepFiberCompatibility.integer_interp_eq_fibre_interp (w := fun s => X s ⊞₂ c' s)
        (fun v => by simp only [hXEq, ext]),
      WeightedStepFiberCompatibility.sample_nodes_eq_zero_two_three, hBranchSix]
  set u₁ := hDataZ p (fun v => (sampleDegrees v : ℤ)) x 6
  set secondVolume := hDataZ p (fun v => (sampleDegrees v : ℤ)) c 6
  have hE2 := (nondegenerate_pair_iff.1 hE).2.1
  have hFixedLift : Invariant2 A₂ ((L.G j).up (j + 1) A₂) := (O.lift_up_zero h hG).symmetric2.eqv.perm_apply_eq_of_fixes_torsion hE2
  have fx : ∀ v, Invariant2 (pair2 A₁ A₂) (x v) := fun v => EquivariantPartitions.fixed_box
    (EquivariantPartitions.fixed_smul (((O.lift_successor_one h hG).symmetric2.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE _)).1).mono
      (line_point_factors_through (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _)
          (EquivariantPartitions.fixed_smul (hFixedLift.mono fun _ _ e => congrArg Prod.snd e) _)
  have hCutEq : cut2 W (upperLevel η l) u₁ = L.q j (linearCombo A₁ A₂ 6) ⊞₂ upperScaleNN η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine hOutput.trans ?_
    have e := eval_eq_linear_combo_add (L.q j) (fun E => upperThreshold η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← hBranchSix]
    exact e
  obtain ⟨hNondeg, -, iL⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE 6)
  have hFixedU : InFixedPolar u₁ := by rw [hx₁]; exact outputNode
  have hFixedCut : InFixedPolar (cut2 W (upperLevel η l) u₁) := by
    rw [hCutEq]
    exact (invariantPart_and_polar_box_of_indep iL (hq.symmetric2.outputNode _ hNondeg) (hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hNondeg) (EquivariantPartitions.fixed_smul hFixedLift _)).2
      (((O.lift_up_zero h hG).symmetric2.outputNode _ hE2).smul _)
  have key := weight_cut_box_defect_le hE hi (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) fx 6) (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hc 6) (upperLevel η l) hFixedU hFixedCut
  rw [hCutEq] at key
  have hlog := succ_mul_log_le_sq (by omega) hj hn
  have hSplit : ∀ {y : LevelFunction W (j + 1)}, EquivariantPolarFamily y → Le y (partitionValue W) → ∀ E, Uniform2 E → norm2 (y E) ≤ t :=
      fun hy hle E hRenamed =>
    (norm_le_sqrt_log_card hy hle hRenamed).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt hlog).trans (Real.sqrt_sq ht).le)
  have hNormBound : ∀ v, norm2 (x v) ≤ 2 * l * t := fun v => by
    refine (EquivariantPartitions.norm_box_le_add _ _).trans ?_
    rw [normOf_smul, normOf_smul, Real.coe_toNNReal _ hl]
    have a := hSplit (O.lift_successor_one h hG).symmetric2 (by simpa using (O.lift_successor_one h hG).le) _
        (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE (sampleDegrees v))).1
    have b := hSplit (O.lift_up_zero h hG).symmetric2 (by simpa using (O.lift_up_zero h hG).le) _ hE2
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
  change dist (cut2 W (upperLevel η l) (hDataZ p (fun v => (sampleDegrees v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (normOf_nonneg _))
  nlinarith [mul_nonneg hl ht]

end PrependDigitLevelComparison
theorem single_pre_step : PrependDigitLevelComparison := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, hNorm⟩ := PrependDigitLevelComparison.projected_shift_le_scaled_partition h L j hρ
  rw [hl] at nm hNorm
  refine ⟨⟨⟨(O.lift_successor_one h hG).symmetric2, hG.symmetric2, hq.symmetric2⟩,
      ⟨by simpa using (O.lift_successor_one h hG).le, PrependDigitLevelComparison.le_partition L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, hNorm⟩
  have e := PrependDigitLevelComparison.split h L hN.seven_le_p hj hN.partitionEntropy.1 (by linarith [hN.partitionEntropy.2.1])
      (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [PrependDigitLevelComparison.to_classWord, hl] using e

end ArithmeticCore.E.PreliminaryApproximation

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace ProjectedCutExistence

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem fixed_by_stabilizer_linear_combo_add_up {y : LevelFunction W (j + 1)} {y' : LevelFunction W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E E₂)) (v : Fin 3) :
    Invariant2 (pair2 E E₂) (y (linearCombo E E₂ ((sampleDegrees v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  fixed_box ((hy.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE _)).1).mono
      (line_point_factors_through (Locality.fst_factors_through_pair _ _) (Locality.snd_factors_through_pair _ _) _))
    (((hy'.comp (balanced_reduce (Nat.le_succ j))).perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 hE).2.1).mono
      (Locality.snd_factors_through_pair _ _))

theorem smul_threePointCut2 (hp : 7 ≤ p) (θ : ℝ≥0) {y : LevelFunction W (j + 1)} {y' : LevelFunction W j} (hy : Eqv y)
    (hy' : Eqv y')
    {E E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E E₂)) (g : RenamingGroup) :
    g • shiftedThreePointCut θ y y' E E₂ = shiftedThreePointCut θ y y' (rename2 g E) (rename2 g E₂) := by
  unfold shiftedThreePointCut
  rw [smul_cut_three_point hp hE.1 (fixed_by_stabilizer_linear_combo_add_up hy hy' hE) θ g]
  congr 1
  funext v
  rw [smul_box2, hy g _ (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE _)).1, rename_line_point,
    (hy'.comp (balanced_reduce (Nat.le_succ j))) g _ (nondegenerate_pair_iff.1 hE).2.1]

end ProjectedCutExistence

open ProjectedCutExistence in
theorem choose_fourth_term : ProjectedCutExistence := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := exists_nondegenerate_indep (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : SampleDomain => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : SampleDomain → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : SampleDomain → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : Uniform2 (pair2 A₁ A₂) := hA
  have u₁ := (nondegenerate_pair_iff.1 hA).1
  obtain ⟨eqv, -⟩ := orbit_extension_eqv_and_base u₁ (fixed_proj A₁ (shiftedThreePointCut θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : rename2 g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : rename2 g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, orbit_extension_apply_smul (fixed_proj _ _), smul_stabilizer_proj, smul_threePointCut2 hp θ hy hy' hA, g₂]

end ArithmeticCore.E.PreliminaryApproximation

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace ShiftLevelApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

theorem dist_partition_le_one_of_close {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : CutParameters p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : SampleDomain → ZMod Q} (hA : Uniform2 A) (hB : Uniform2 B)
    (hAB : prob (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • partitionValue W A) (l • partitionValue W B) ≤ 1 := by
  have hIndexJ : 16 ≤ J := by nlinarith [hN.partitionEntropy.2.1, hN.partitionEntropy.2.2]
  have hInvCubeLeQuarter : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hIndexJ 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have hTauNonneg : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := dist_le_entropy_of_approx_le (x := fun E : SampleDomain → ZMod Q => l • partitionValue W E) (eqv_smul partitionElement_equivariant l)
      (app_le_app_iff.1 (partition_element_le_self.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.conditionalEntropy_le_error_bound, mul_le_mul_of_nonneg_left hs hl]

end ShiftLevelApproximation

open ShiftLevelApproximation in
theorem evaluate_independent_input (hIndepExt : IndependentExtension) : ShiftLevelApproximation := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V hVRange hV E hENondegenerate2 hat
  obtain ⟨g, hRangeStable, hTerm2⟩ := hIndepExt hVRange hENondegenerate2.1
  have hNondegEPrime : Uniform2 (rename2 g E) := hENondegenerate2.rename2 g
  have hRenameMismatchLe : prob (fun ω => rename2 g E ω ≠ project2 _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ project2 (p ^ j) V ω := (hENondegenerate2.1.pair2 hVRange.1).of_determined (by prove_determined_by)
    rw [← hRangeStable]
    exact (prob_rename g loc).trans_le hat
  have red : dist (projectedShift2 Z x a l V) (Y E) = dist (projectedShift2 Z x a l V) (Y (rename2 g E)) := by
    have hSmulFixed : g • projectedShift2 Z x a l V = projectedShift2 Z x a l V := fixed_proj V _ g hRangeStable
    rw [← hY.1 g E hENondegenerate2, ← _root_.dist_smul g, hSmulFixed]
  rw [red, hY.2 _ hNondegEPrime (TowerApproximation.indep_of_determined_left hTerm2 (TowerApproximation.fst_factors_through_pair _ _))]
  clear red hat
  generalize rename2 g E = E' at hNondegEPrime hRenameMismatchLe hTerm2
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 =
      (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = project2 _ V ω → S (pair2 E' V ω) = V ω - lift2 E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, hTransform⟩, ha⟩ := hP (pair2 E' V) S hTerm2 fun ω => by
    have hm := hS.size.1
    have hWitness := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = project2 _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [lift2]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - lift2 E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, TowerApproximation.integer_lift_cast_eq, e, project2, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (pair2 E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith
                  [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have hRenamed : rename2 h E' = E' := rename_eq_of_factors_through hT (TowerApproximation.fst_factors_through_pair _ _)
  have iX : Indep (x ∘ Z) (pair2 E' V) := TowerApproximation.indep_of_determined_left hTerm2.symm fun _ _ e => congrArg x e
  obtain ⟨hLiftShiftNondeg, -⟩ := TowerApproximation.nondegenerate_indep_integer_shift (V := lift2 E') hS.exists_uniform_multiplier_of_lifts iX (by prove_determined_by)
  obtain ⟨hVShiftNondeg, -⟩ := TowerApproximation.nondegenerate_indep_integer_shift (V := V) hS.exists_uniform_multiplier_of_lifts iX (by prove_determined_by)
  have hRenameShift : rename2 h (shift2 (x ∘ Z) (lift2 E')) = shift2 (rename2 h (x ∘ Z)) (lift2 E') := by
    conv_rhs => rw [← hRenamed]
    rfl
  have hShiftMismatchLe : prob (fun ω => shift2 (rename2 h (x ∘ Z)) (lift2 E') ω ≠ shift2 (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have hIndexJ : 1 ≤ J := by nlinarith [hN.partitionEntropy.2.1, hN.partitionEntropy.2.2]
    have hFourthPower : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hIndexJ)
        (by norm_num)
    refine (TowerApproximation.event_measure_le_add_of_imp_or hTransform hRenameMismatchLe fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [shift2] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) (lift2 E')))) (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) V)) ≤
      d + 1 := by
    rw [smul_box2, smul_comm h l, partitionElement_equivariant h _ hLiftShiftNondeg, hRenameShift]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ha
      (dist_partition_le_one_of_close hN hS.size.2.2 (hRenameShift ▸ hLiftShiftNondeg.rename2 h) hVShiftNondeg hShiftMismatchLe))
  have f₁ : Invariant2 (pair2 Z E') (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) (lift2 E'))) :=
    fixed_box (hS.fix.mono (TowerApproximation.fst_factors_through_pair _ _))
        (fixed_smul ((partitionElement_equivariant.perm_apply_eq_of_fixes_torsion hLiftShiftNondeg).mono (by prove_determined_by)) l)
  have f₂ : Invariant2 (pair2 Z V) (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) V)) :=
    fixed_box (hS.fix.mono (TowerApproximation.fst_factors_through_pair _ _))
        (fixed_smul ((partitionElement_equivariant.perm_apply_eq_of_fixes_torsion hVShiftNondeg).mono (by prove_determined_by)) l)
  have p₁ := proj_eq_of_indep_factor hTerm2.symm (TowerApproximation.fst_factors_through_pair _ _) f₁
  rw [stabilizer_proj_eq_of_mutual_dep (TowerApproximation.determined_by_integer_lift E') (by prove_determined_by)] at p₁
  have p₂ := proj_eq_of_indep_factor hTerm2.symm (TowerApproximation.snd_factors_through_pair _ _) f₂
  have p₃ := smul_stabilizer_proj h (pair2 E' V) (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) (lift2 E')))
  rw [hT, fixed_proj _ _ h hT] at p₃
  unfold projectedShift2
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (dist_proj_le2 _ _ _).trans hu

end ArithmeticCore.E.PreliminaryApproximation

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions AuxiliaryTheory.PrimeCoordinates.TowerApproximation MetricCone

namespace ShiftLevelPartitionBound

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {Q : ℕ} [NeZero Q]
  {Δ Γ Θ : Type}

omit [NeZero p] in
theorem smul_partition_add_pair_eq {D : SampleDomain → Γ} {T : SampleDomain → Θ} {V : SampleDomain → Δ} (h : Indep D T) (hV : determinedBy V T) {a : W.M.F}
    (ha : PrimeCoordinates.Invariant2 T a) (l : ℝ≥0) : l • partitionValue W D ⊞₂ (a ⊞₂ l • partitionValue W V) =
        a ⊞₂ l • partitionValue W (pair2 D V) := by
  have hSmul := (polar_partitionElement (W := W) h.1).smul l
  have hFixedSmul : PrimeCoordinates.Invariant2 D (l • partitionValue W D) := fixed_smul (partitionElement_fixedByStabilizer h.1) l
  have hDetermined3 : PrimeCoordinates.Invariant2 T (l • partitionValue W V) := (fixed_smul (partitionElement_fixedByStabilizer (h.2.1.of_determined hV)) l).mono hV
  rw [(partitionElement_pair_of_indep (indep_of_determined_right h hV)).1, smul_box, box_comm a, (dist_box_and_assoc_of_indep h hSmul hFixedSmul hDetermined3 ha).2]
  exact box_comm _ _

omit [NeZero Q] in
theorem smul_partition_add_level_eq_proj {j : ℕ} {Z : SampleDomain → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : LevelFunction W j}
    (hY : isShiftModel Z x a l Y) (ha : PrimeCoordinates.Invariant2 Z a) {D E : SampleDomain → ZMod (p ^ j)}
    (hu : Uniform2 (pair2 D E))
    (hi : Indep (pair2 D E) Z) :
    l • partitionValue W D ⊞₂ Y E = stabilizerProj (pair2 D E) (a ⊞₂ l • partitionValue W (pair2 D (shift2 (x ∘ Z) (lift2 E)))) := by
  obtain ⟨-, hENondegenerate2, hIndepDE⟩ := nondegenerate_pair_iff.1 hu
  have hIndepDPair2 : Indep D (pair2 Z E) := indep_of_determined_right (indep_pair_of_pair_indep hIndepDE hi)
      (pair_determinedBy_restrict_union (snd_factors_through_pair _ _) (fst_factors_through_pair _ _))
  have hDetermined3 : determinedBy (shift2 (x ∘ Z) (lift2 E)) (pair2 Z E) := by prove_determined_by
  have hFixedPair : PrimeCoordinates.Invariant2 (pair2 Z E) (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) (lift2 E))) :=
    fixed_box (ha.mono (fst_factors_through_pair _ _)) (fixed_smul (partitionElement_fixedByStabilizer ((hIndepDPair2.2.1).of_determined hDetermined3)) l |>.mono hDetermined3)
  rw [hY.2 E hENondegenerate2 (indep_of_determined_left hi (snd_factors_through_pair _ _)), projectedShift2, stabilizer_proj_eq_of_mutual_dep (by prove_determined_by) (determined_by_integer_lift E),
    ← pair_proj_box_of_indep hIndepDPair2 (snd_factors_through_pair _ _) ((polar_partitionElement (W := W) hIndepDPair2.1).smul l)
        (fixed_smul (partitionElement_fixedByStabilizer hIndepDPair2.1) l) hFixedPair,
    smul_partition_add_pair_eq hIndepDPair2 hDetermined3 (ha.mono (fst_factors_through_pair _ _))]

theorem inv_cube_and_entropy_bound {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : CutParameters p n l θ R t J) (hj : j ≤ n)
    (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
          (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.partitionEntropy
  have hIndexJ : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have hInvPos : 0 < J⁻¹ ^ 3 := by positivity
  have hInvLe : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hIndexJ
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hInvPos.le, by linarith⟩ ⟨by linarith, hInvLe⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.conditionalEntropy_le_error_bound
  have hlNonneg : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root hlNonneg]⟩

end ShiftLevelPartitionBound

open ShiftLevelPartitionBound in
theorem compare_model_to_reference : ShiftLevelPartitionBound := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, hENondegenerate2, hEProp⟩ := exists_nondegenerate_indep (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, hIndepDPair2⟩ := exists_nondegenerate_indep (ZMod (p ^ j)) (hENondegenerate2.1.pair2 hs.loc)
  have hIndepDE : Indep D E := indep_of_determined_right hIndepDPair2 (fst_factors_through_pair _ _)
  have hTerm2 : Indep (pair2 D E) Z := (indep_pair_rotate hIndepDPair2 hEProp).symm
  set E' : SampleDomain → ZMod (p ^ j) := fun ω => E ω + D ω with hRenamed
  have hPair : determinedBy E' (pair2 D E) := by rw [hRenamed]; prove_determined_by
  obtain ⟨hNondegEPrime, hShift⟩ := shift hENondegenerate2 hIndepDE.symm (factors_through_self D)
  have part : determinedBy (pair2 D E) (pair2 D E') := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq, hRenamed] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have hIndepPairZ : Indep (pair2 D E') Z := indep_of_determined_left hTerm2 (pair_determinedBy_restrict_union (fst_factors_through_pair _ _) hPair)
  refine approx_le_of_one_uniform_pair hY.1 (eqv_smul partitionElement_equivariant l) (nondegenerate_pair_linear_forms hENondegenerate2 uD hIndepDE.symm) ?_
  rw [box_comm (Y _), box_comm (Y E), smul_partition_add_level_eq_proj hY hs.fix (nondegenerate_pair_linear_forms uD hNondegEPrime hShift.symm) hIndepPairZ,
    smul_partition_add_level_eq_proj hY hs.fix (nondegenerate_pair_linear_forms uD hENondegenerate2 hIndepDE) hTerm2, stabilizer_proj_eq_of_mutual_dep (pair_determinedBy_restrict_union (fst_factors_through_pair _ _) hPair) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ :=
      fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (pair2 D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (pair2 D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ :=
          ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, pair2]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, pair2]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨hgFactors, hgBound⟩, ga⟩ := hP (pair2 D E) S hTerm2 size
  have hRenameD : rename2 g D = D := rename_eq_of_factors_through hgFactors (fst_factors_through_pair _ _)
  have hRenameE : rename2 g E' = E' := rename_eq_of_factors_through hgFactors hPair
  set V := pair2 D (shift2 (x ∘ Z) (lift2 E')) with hV
  have hDetermined3 : determinedBy V (pair2 Z (pair2 D E)) := by rw [hV, hRenamed]; prove_determined_by
  have hLocV : Loc V := (hs.loc.pair2 hTerm2.1).of_determined hDetermined3
  rw [← fixed_proj (pair2 D E) _ g hgFactors, smul_stabilizer_proj, hgFactors]
  refine (dist_proj_le2 _ _ _).trans ?_
  have hRangeStable : rename2 g V = pair2 D (shift2 (rename2 g (x ∘ Z)) (lift2 E')) := by
    show pair2 (rename2 g D) (shift2 (rename2 g (x ∘ Z)) (lift2 (rename2 g E'))) = _
    rw [hRenameD, hRenameE]
  rw [smul_box2, smul_comm, smul_partitionElement g hLocV, hRangeStable]
  refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (pair2 D E) := indep_of_determined_left hTerm2.symm fun ω ω' e => by
    simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := nondegenerate_indep_integer_shift (V := lift2 E') hs.exists_uniform_multiplier_of_lifts iX (by rw [hRenamed]; prove_determined_by)
  obtain ⟨secondVolume, i₂⟩ := nondegenerate_indep_integer_shift (V := lift2 E) hs.exists_uniform_multiplier_of_lifts iX (by prove_determined_by)
  obtain ⟨u₃, i₃⟩ := nondegenerate_indep_integer_shift (V := lift2 D) secondVolume i₂ (by prove_determined_by)
  have hNondegV : Uniform2 V := nondegenerate_pair_linear_forms uD u₁ (indep_of_determined_right i₁ (fst_factors_through_pair _ _)).symm
  have hRenamed2 := hNondegV.rename2 g
  rw [hRangeStable] at hRenamed2
  have hNondegThree := nondegenerate_pair_linear_forms uD u₃ (indep_of_determined_right i₃ (fst_factors_through_pair _ _)).symm
  have target_matches : partitionValue W (pair2 D (shift2 (x ∘ Z) (lift2 E))) =
      partitionValue W (pair2 D (shift2 (shift2 (x ∘ Z) (lift2 E)) (lift2 D))) := by
    refine partitionElement_eq_of_refines (fun ω ω' e => ?_) fun ω ω' e =>
        ?_ <;> simp only [pair2, shift2, lift2, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : prob (fun ω => pair2 D (shift2 (rename2 g (x ∘ Z)) (lift2 E')) ω ≠ pair2 D
      (shift2 (shift2 (x ∘ Z) (lift2 E)) (lift2 D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (prob_mono fun ω hOmegaMem => ?_).trans hgBound
    intro heq
    apply hOmegaMem
    simp only [pair2, shift2, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [shift2, hS, lift2, hRenamed, pair2, Function.comp]
    push_cast
    ring
  obtain ⟨cellsFromWires, endpointCutWeight⟩ := inv_cube_and_entropy_bound hN hj hs.size.2.2
  have hControlledApprox := dist_le_entropy_of_approx_le (eqv_smul (partitionElement_equivariant (W := W)) l)
      (app_le_app_iff.1 ((partition_element_le_self (W := W)).smul l)) hRenamed2 hNondegThree hpr cellsFromWires
  rw [target_matches]
  linarith

end ArithmeticCore.E.PreliminaryApproximation

end

end
