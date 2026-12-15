/- Reading edition
Defines a three-point limit built from a graded representation and proves it is
controlled-approximated by torus-twisted vectors, with error of order 3/pᴰ along p-power
torus elements.
-/

module

public import P.CoordinateModels.M.MeasurableFunctionalCalculus
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLatticesPart3
public import P.PrimeCoordinates.B.BinomialSubstitutionStepShifts
import P.CoordinateModels.L.LimitsOfThreePointInterpolantsPart2
import P.Auxiliary.F.FiltrationDiscretizationEstimates

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.LocalModels
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep M} {y : M.F}

def gradingThreePointLimit (N : GradingRep M) (y : M.F) (s : OnePoint (PrimeFieldClosure p)) : M.F := supportFiberLimit p (threePoints p) (threePointFun N.up y N.down2) s

variable (law_basis_singleton_zero : ∀ a, N.up.extendedGroupLaw {a} = 0) (fix : gradingThreePointLimit N y (1 : PrimeFieldClosure p) = y)
include law_basis_singleton_zero fix

theorem localPairScore (j i : ℕ) :
    IsEigen (N.subst_computed_inputs fun a => binomialSequence (PrimeFieldClosure p) (-1) (-1) i (scaledFloor p j a)) y y (i / (p : ℝ) ^ j) := by
  obtain ⟨G, -, hFLe6, hSumLe23, hlt⟩ := N.exists_grading_of_opposite (Fact.out : p.Prime).ne_zero j
  let S : FiltrationSteps.AffineWeightedSystem M := ⟨N.up, N.down2, y, G, 1 / (p : ℝ) ^ j,
    fun a => FiniteRankModel.isCompl_step_one_sub_ceil N.of_equiv2 (law_basis_singleton_zero a), fun i => by rw [hSumLe23 i, mul_one_div], fun i => by
      rw [hlt i, mul_one_div]
      have c : IsCompl (N.up.step (i / (p : ℝ) ^ j)) (⨆ b > -(i / (p : ℝ) ^ j), N.down2.step b) :=
        N.of_equiv2.isCompl_step_iSup_gt _
      refine FiniteRankModel.eq_of_le_of_dim_le (iSup₂_le fun b hb => N.down2.anti hb.le) ?_
      linarith [FiniteRankModel.dim_add_eq_mass_of_isCompl c,
        FiniteRankModel.dim_add_eq_mass_of_isCompl (FiniteRankModel.isCompl_step_one_sub_ceil N.of_equiv2 (law_basis_singleton_zero (i / (p : ℝ) ^ j)))]⟩
  rw [gradingThreePointLimit] at fix
  intro β
  have h : (y.step β).mapEnd (G.subst_computed_inputs (binomialSequence (PrimeFieldClosure p) (-1) (-1) i)) ≤
      y.step (β - i * (1 / (p : ℝ) ^ j)) :=
    S.localPairScore p rfl law_basis_singleton_zero (v := (1, 1)) (by simp) (fun e T => by
      have := AffineLine.dist_threePointLimit_le T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y)
        ((p : ℝ≥0) ^ e • N.down2) (1 : PrimeFieldClosure p)
      rwa [AffineLine.threePointLimit_prime_pow_smul, one_pow, fix, AffineLine.threePointLimit_eq_genericFiber T] at this) i β
  rwa [hFLe6, mul_one_div] at h
private theorem controlled_approx_torus_pow (D : ℕ) {t : (PrimeFieldClosure p)ˣ} (ht : t ≠ 1) :
    ControlledApprox ((p : ℝ≥0) ^ D • gradingThreePointLimit N y ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p))
      (unitAction2 (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hLamPos2 : (p : ℝ≥0) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have hCoePowEq : (((p : ℝ≥0) ^ D : ℝ≥0) : ℝ) = (p : ℝ) ^ D := by push_cast; rfl
  obtain ⟨G, -, hFLe6, hSumLe23, hlt⟩ := N.exists_grading_of_opposite hp D
  obtain ⟨b, hb⟩ : ∃ b : M.F, ∀ a, b.step a = ((p : ℝ≥0) ^ D • y).step ⌈a⌉ :=
    ⟨((p : ℝ≥0) ^ D • y).discretize 1 0 one_pos, fun a => by simp⟩
  have fib := AffineLine.threePointLimit_eq_unitAction G (b := b) (fun a => by rw [hb, hb, Int.ceil_intCast])
    (fun n l => by
      simp only [hFLe6, hb, Int.ceil_intCast, Filtration2.smul_step_of_ne_zero hLamPos2, hCoePowEq]
      exact (localPairScore law_basis_singleton_zero fix D n _).trans_eq (congrArg _ (by push_cast; ring)))
    t.ne_zero (mt Units.val_eq_one.1 ht) (u := (N.tor p D t)⁻¹)
    (by rw [← map_inv, GradingRep.tor_val, hFLe6]; simp)
  rw [gradingThreePointLimit, ← AffineLine.threePointLimit_prime_pow_smul]
  refine ⟨fun r => ?_, fun r => ?_⟩ <;> rw [unitAction_step2]
  · refine (AffineLine.threePointLimit_step_le_shift (a' := AffineLine.affineLineGrading G) (b' := b) (c' := AffineLine.oppositeAffineGrading G)
      (α := 1) (β := 1) (γ := 0) (fun r => ?_) (fun r => ?_) (fun r => ?_) _ r).trans ?_
    · rw [Filtration2.smul_step_of_ne_zero hLamPos2, AffineLine.affineLineGrading_step, hSumLe23, hCoePowEq]
      exact N.up.anti (by gcongr; linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [hb]
      exact Filtration2.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [Filtration2.smul_step_of_ne_zero hLamPos2, AffineLine.oppositeAffineGrading_step, hlt, sub_zero, hCoePowEq]
      exact le_iSup₂_of_le (r / (p : ℝ) ^ D)
        (by rw [← neg_div]; gcongr; push_cast; linarith [Int.ceil_lt_add_one r]) le_rfl
    · rw [fib, unitAction_step, hb]
      exact SubmoduleModel.Sub.map_end_mono _ (Filtration2.anti _ (by linarith [Int.le_ceil (r - (1 + 1 + 0))]))
  · refine le_trans ?_ ((AffineLine.threePointLimit_step_le_shift (a := AffineLine.affineLineGrading G) (b := b)
      (c := AffineLine.oppositeAffineGrading G) (α := 0) (β := 0) (γ := 1) (fun r => ?_) (fun r => ?_) (fun r => ?_)
      _ (r - 1)).trans (Filtration2.anti _ (by linarith)))
    · rw [fib, unitAction_step, hb]
      exact SubmoduleModel.Sub.map_end_mono _ (Filtration2.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)]))
    · rw [Filtration2.smul_step_of_ne_zero hLamPos2, AffineLine.affineLineGrading_step, hSumLe23, hCoePowEq, sub_zero]
      exact N.up.anti (by gcongr; exact Int.le_ceil r)
    · rw [hb, sub_zero]
      exact Filtration2.anti _ (Int.le_ceil r)
    · rw [Filtration2.smul_step_of_ne_zero hLamPos2, AffineLine.oppositeAffineGrading_step, hlt, hCoePowEq]
      exact iSup₂_le fun c hc => N.down2.anti
        (le_trans (by rw [← neg_div]; gcongr; push_cast; linarith [Int.le_ceil r]) hc.le)
theorem controlled_limit_inverse_torus (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    ControlledApprox (gradingThreePointLimit N y ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)) (unitAction2 (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rcases eq_or_ne t 1 with rfl | ht
  · simp only [Units.val_one, one_pow, map_one, inv_one, one_smul, fix]
    exact ControlledApprox.refl2 y (by positivity)
  have hLamPos2 : (p : ℝ≥0) ^ D ≠ 0 := by exact_mod_cast hp
  have h := controlled_approx_torus_pow law_basis_singleton_zero fix D ht
  refine ControlledApprox.mono (c := 2 / (p : ℝ) ^ D) ⟨fun a => ?_, fun a => ?_⟩ (by gcongr; norm_num)
  on_goal 1 => have := h.1 (a * p ^ D)
  on_goal 2 => have := h.2 (a * p ^ D)
  all_goals simpa only [unitAction_step2, Filtration2.smul_step_of_ne_zero hLamPos2, NNReal.coe_pow, NNReal.coe_natCast, sub_div,
    mul_div_cancel_right₀ _ hp] using this
end AuxiliaryTheory.CoordinateModels
