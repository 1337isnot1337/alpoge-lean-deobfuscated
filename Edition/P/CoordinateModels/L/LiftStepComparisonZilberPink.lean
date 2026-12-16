/- Reading edition
A second copy of the lift comparison file, with constant lifts, window energy bounds,
threshold estimates and domination of lift-step outputs by the next growth function, using
a different internal positivity fact.
-/

module

public import P.PrimeCoordinates.O.OrderedLevelLiftSequencePart2
import P.CoordinateModels.P.PairedLevelFunctionOrderPart2
import P.CoordinateModels.M.MeetOperatorMonotonicityPart2
import P.CoordinateModels.S.ShiftedStepLiftExistencePart2
import P.PrimeCoordinates.Z.ZilberPinkWindowLiftInterpolation
import P.PrimeCoordinates.M.ModularReductionLevelLiftPart2
import P.PrimeCoordinates.Z.ZeroTwoThreeBranchWeights
import all P.PrimeCoordinates.P.PrefixPartitionGrowthFunctionsPart2

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {η l η' l' : ℝ} {j : ℕ}
  [W.IsDense] {G G' : LevelFunction W j} {O : GrowthActionCompatibility D η l G} {O' : GrowthActionCompatibility D η' l' G'}

private theorem lift_constant_prependDigit (O : GrowthActionCompatibility D η l G) (h : PrimeCoordinates.WindowParameterBounds p η l)
    (hG : Good D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • prependDigit G E := by
  simpa [Pi.smul_def] using (O.lift_successor_one h hG).smul h hG c

private theorem energy_le_threshold_smul (h' : PrimeCoordinates.WindowParameterBounds p η' l') (sub : joinShiftedUnit η' l' ⊆ joinShiftedUnit η l) {μ : ℝ}
    (hμ : 1 ≤ μ) : energy η' l' μ ≤ (upperThreshold η' l' • windowIndicator η l) μ := by
  by_cases hA : μ ∈ joinShiftedUnit η l
  · simp only [Pi.smul_apply, windowIndicator, Set.indicator_of_mem hA, Pi.one_apply, smul_eq_mul, mul_one]
    exact Real.toNNReal_le_toNNReal ((min_le_left _ _).trans (by linarith))
  · simp [nonpos_iff_eq_zero.1 (not_lt.1 fun e => hA (sub ((h'.energy_bound_and_pos_iff μ).2.1 e)))]

omit [Fact p.Prime] in
private theorem level_le_upperThreshold (h : PrimeCoordinates.WindowParameterBounds p η l) : l.toNNReal ≤ upperThreshold η l :=
  Real.toNNReal_le_toNNReal (by rw [upperWindow]; nlinarith [h.hEtaNonneg3, h.routing_lower_bound])

variable (h : PrimeCoordinates.WindowParameterBounds p η l) (h' : PrimeCoordinates.WindowParameterBounds p η' l') (hG : Good D η l j G)
  (hG' : Good D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem exists_lift_ge (O : GrowthActionCompatibility D η l G) {q' : LevelFunction W (j + 1)}
    (hq' : O'.Lift (upperThreshold η' l') (energy η' l') q') : ∃ q, O.Lift (upperThreshold η' l') (energy η' l') q ∧ Le q' q := by
  set c := l'.toNNReal
  have hx := lift_constant_prependDigit O h hG c
  have hx' := lift_constant_prependDigit O' h' hG' c
  have y := (O.lift_smul_up_zero h hG c).symmetric2
  have y' := (O'.lift_smul_up_zero h' hG' c).symmetric2
  have r := (O.lift_smul_up_zero h hG (upperThreshold η' l')).symmetric2
  have r' := (O'.lift_smul_up_zero h' hG' (upperThreshold η' l')).symmetric2
  obtain ⟨q, hq, hqSpec⟩ := shifted_step_eq_upper_threshold_step O h hG h' .univ (Set.subset_univ _) hx
  refine ⟨q, hq, le_left_of_shiftedPair_le hq'.symmetric2 r' hq.symmetric2.eqv r (fibre_interp_mono
    (fun v => eqv_shiftedPair hx'.symmetric2.eqv y'.eqv v) (fun v => eqv_shiftedPair hx.symmetric2.eqv y.eqv v)
    (fun E E' hE => ?_) (fun E => inFixedPolar_shiftedPair hq'.symmetric2 r' _) (fun E => inFixedPolar_shiftedPair hq.symmetric2 r _)
    (fun E => RowInterpolation.three_node_interp_polar_and_cut h' hG' hq' .univ (Set.subset_univ _) hx'
      (E₁ := fun ω => (E ω).1))
    (fun E => hqSpec (fun ω => (E ω).1) (fun ω => (E ω).2)) fun v => shiftedPair_mono hx'.symmetric2 y' hx.symmetric2.eqv
      y.eqv ((prepend_digit_mono hG'.symmetric2.eqv (hG'.le_partition h') hG.symmetric2.eqv le).smul c)
      ((RowInterpolation.le_up_of_le j.le_succ le).smul c) v)⟩
  exact hx'.fibreInterp_add_fixed h' hG' (E₁ := fun ω => (E ω).1) hE.toPaired _ hE.linear_independent_of_cover _
    (fun v _ => (eqv_shiftedPair hx.symmetric2.eqv y.eqv v).perm_apply_eq_of_fixes_torsion hE.snd) _

theorem le_pointInsertion (sub : joinShiftedUnit η' l' ⊆ joinShiftedUnit η l) {G₁ secondGraph q q' : LevelFunction W (j + 1)}
    (hG₁ : Good D η l (j + 1) G₁) (step : IsStepConstant D η l G G₁ q) (opposite_step_neg_eq : IsStepConstant D η' l' G' secondGraph q') :
    Le secondGraph G₁ := by
  obtain ⟨O, hOSpec, -, -⟩ := step
  obtain ⟨O', -, hq', hNegEq⟩ := opposite_step_neg_eq
  set c := l'.toNNReal
  have hl : 0 < l' := by linarith [h'.routing_lower_bound]
  obtain ⟨q₂, hq₂, le₂⟩ := exists_lift_ge h h' hG hG' le O hq'
  have top := hOSpec.smul h hG (upperThreshold η' l')
  have below : Le q' fun E => upperThreshold η' l' • G₁ E := le₂.trans hq'.symmetric2.eqv hq₂.symmetric2 top.symmetric2.eqv
    (hq₂.mono h hG top (mul_one _).ge fun μ hμ => energy_le_threshold_smul h' sub hμ.1)
  set ρ : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1) ^ 2
  have one_le : ∀ n, 1 ≤ ρ n := fun n => one_le_pow₀ le_add_self
  have hLeScaledG : ∀ n, Le (meet2 W c fun E => ρ n • q' E) fun E => c • G₁ E := fun n => by
    have hy := symmetric_smul hG₁.symmetric2 (ρ n * upperThreshold η' l')
    have hc : c ≤ ρ n * upperThreshold η' l' := (level_le_upperThreshold h').trans (le_mul_of_one_le_left' (one_le n))
    have eq := fun E (hE : Uniform2 E) => hG₁.scaled_growth_restrict_eq h hc hE
    refine le_congr_right_of_nondegenerate (projectedComplement_mono (symmetric_smul hq'.symmetric2 _) hy c
      (O'.lift_scaled_energy h' hG' hq' (one_le n)).symmetric2
      ⟨projected_shift_equivariant hy.eqv c, fun E hE => (eq E hE).symm ▸ (symmetric_smul hG₁.symmetric2 c).outputNode E hE⟩ ?_) eq
    simpa only [smul_smul] using below.smul (ρ n)
  refine le_of_smul_le_smul (Real.toNNReal_pos.2 hl).ne' (le_of_tendsto2 hLeScaledG fun L hL => ?_)
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (g := fun n : ℕ => l' * (1 / ((n : ℝ) + 1))) (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul l'))
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
    ((hNegEq _ (one_le n) L hL).trans_eq ?_)
  push_cast [ρ]
  field_simp

end AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
