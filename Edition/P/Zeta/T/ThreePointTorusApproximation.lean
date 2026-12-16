/- Reading edition
Shows that for an element eigen for every binomial grading operator, and a torus
parameter whose p to the level power is not one, the inverse torus action on it is
approximated by a three point limit grading within error 3 divided by p to the level.
One local step bound keeps an archive name about modular reduction. Its statement
compares down grading steps with opposite affine steps, not modular reduction.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.P.PeriodicEigenboundsForGradings
public import P.CoordinateModels.G.GradingThreePointTorusApprox
public import P.CoordinateModels.L.LimitsOfThreePointInterpolants
public import P.CoordinateModels.B.BinomialWindowsForGradedOperators
public import P.Auxiliary.P.PairingScoreShiftAveraging
public import P.PrimeCoordinates.I.IntegerGradingFiltrations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ThreePointTorusApprox
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep M}

theorem torus_inverse_three_point_approx (law_basis_singleton_zero : ∀ a, N.up.extendedGroupLaw {a} = 0) {y : M.F}
    (h : ∀ j i : ℕ, IsEigen (N.subst_computed_inputs fun a => binomialSequence (PrimeFieldClosure p) (-1) (-1) i (scaledFloor p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (ht : (t : PrimeFieldClosure p) ^ p ^ D ≠ 1) :
    AuxiliaryTheory.CoordinateModels.ControlledApprox (gradingThreePointLimit N y ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)) (unitAction2 (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set Λ : ℝ≥0 := (p : ℝ≥0) ^ D with hΛ
  have hLambdaNeZero : Λ ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have hLambdaCast : (Λ : ℝ) = (p : ℝ) ^ D := by rw [hΛ]; push_cast; rfl
  have hLambdaPos : (0 : ℝ) < Λ := by rw [hLambdaCast]; exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hp) D
  obtain ⟨G, -, hGradingSpec, hGradingBound, hlt⟩ := N.exists_grading_of_opposite hp D
  set b : M.F := ShiftDiscretize.shiftDiscretize 0 (Λ • y) with hbDef
  have hb : ∀ a, b.step a = (Λ • y).step (⌈a⌉ : ℤ) := fun a => by
    rw [hbDef, ShiftDiscretize.shiftDiscretize_step, sub_zero]
  have hint : ∀ a, b.step a = b.step (⌈a⌉ : ℤ) := fun a => by rw [hb, hb, Int.ceil_intCast]
  have hsy : ∀ a, (Λ • y).step a = y.step (a / Λ) := fun a => Filtration2.smul_step_of_ne_zero hLambdaNeZero y a
  have low : ∀ n, FiltrationSteps.HasShiftBound (fun l : ℤ => b.step l) n (G.subst_computed_inputs (binomialSequence (PrimeFieldClosure p) (-1) (-1) n)) := by
    intro n l
    show (b.step (l : ℝ)).mapEnd (G.subst_computed_inputs (binomialSequence (PrimeFieldClosure p) (-1) (-1) n)) ≤ b.step ((l - n : ℤ) : ℝ)
    rw [hGradingSpec, hb, hb, Int.ceil_intCast, Int.ceil_intCast, hsy, hsy]
    have e : (((l - n : ℤ) : ℝ) / Λ) = (l : ℝ) / Λ - n / (p : ℝ) ^ D := by
      rw [← hLambdaCast]; push_cast; field_simp
    rw [e]
    exact h D n ((l : ℝ) / Λ)
  have hTNeZero : (t : PrimeFieldClosure p) ≠ 0 := t.ne_zero
  have hTNeOne : (t : PrimeFieldClosure p) ≠ 1 := fun h1 => ht (by rw [h1, one_pow])
  have hu : ((N.tor p D t)⁻¹).1 = G.subst_computed_inputs fun H => (t : PrimeFieldClosure p)⁻¹ ^ H := by
    rw [hGradingSpec, ← map_inv, GradingRep.tor_val]
    simp only [Units.val_inv_eq_inv_val]
  have hGradedLimit := AffineLine.threePointLimit_eq_unitAction G hint low hTNeZero hTNeOne hu
  have hPrimePowSmul := AffineLine.threePointLimit_prime_pow_smul N.up y N.down2 D (t : PrimeFieldClosure p)
  have hUpStepLeAffineShift : ∀ r, (Λ • N.up).step r ≤ (AffineLine.affineLineGrading G).step (r - 1) := fun r => by
    rw [AffineLine.affineLineGrading_step, hGradingBound, Filtration2.smul_step_of_ne_zero hLambdaNeZero, ← hLambdaCast]
    refine N.up.anti (div_le_div_of_nonneg_right ?_ hLambdaPos.le)
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have hAffineStepLeUp : ∀ r, (AffineLine.affineLineGrading G).step r ≤ (Λ • N.up).step (r - 0) := fun r => by
    rw [AffineLine.affineLineGrading_step, hGradingBound, Filtration2.smul_step_of_ne_zero hLambdaNeZero, ← hLambdaCast, sub_zero]
    exact N.up.anti (div_le_div_of_nonneg_right (Int.le_ceil r) hLambdaPos.le)
  have toZMod_eq_zero_iff_norm_lt_one : ∀ r, (Λ • N.down2).step r ≤ (AffineLine.oppositeAffineGrading G).step (r - 0) := fun r => by
    rw [AffineLine.oppositeAffineGrading_step, hlt, Filtration2.smul_step_of_ne_zero hLambdaNeZero, sub_zero]
    refine le_iSup₂_of_le (f := fun b (_ : b > -((((1 - ⌈r⌉ : ℤ)) : ℝ) / (p : ℝ) ^ D)) => N.down2.step b) (r / Λ) ?_ le_rfl
    rw [← hLambdaCast, gt_iff_lt, ← neg_div, div_lt_div_iff_of_pos_right hLambdaPos]
    have := Int.ceil_lt_add_one r
    push_cast
    linarith
  have hGradingStepLeDownShift : ∀ r, (AffineLine.oppositeAffineGrading G).step r ≤ (Λ • N.down2).step (r - 1) := fun r => by
    rw [AffineLine.oppositeAffineGrading_step, hlt, Filtration2.smul_step_of_ne_zero hLambdaNeZero]
    refine iSup₂_le fun c hc => N.down2.anti ?_
    rw [← hLambdaCast, gt_iff_lt, ← neg_div] at hc
    have h2 : (r - 1) / Λ ≤ -(((1 - ⌈r⌉ : ℤ)) : ℝ) / Λ := by
      refine div_le_div_of_nonneg_right ?_ hLambdaPos.le
      have := Int.le_ceil r
      push_cast
      linarith
    linarith
  have hYStepLeBShift : ∀ r, (Λ • y).step r ≤ b.step (r - 1) := fun r => by
    rw [hb]
    refine (Λ • y).anti ?_
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have hBStepLeY : ∀ r, b.step r ≤ (Λ • y).step (r - 0) := fun r => by
    rw [hb, sub_zero]
    exact (Λ • y).anti (Int.le_ceil r)
  have hLimitStepLeShift2 := AffineLine.threePointLimit_step_le_shift hUpStepLeAffineShift hYStepLeBShift toZMod_eq_zero_iff_norm_lt_one ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
  have hLimitStepLeShift := AffineLine.threePointLimit_step_le_shift hAffineStepLeUp hBStepLeY hGradingStepLeDownShift ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
  rw [hPrimePowSmul, hGradedLimit] at hLimitStepLeShift2 hLimitStepLeShift
  have hW : ∀ a, (gradingThreePointLimit N y ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)).step a =
      ((Λ : ℝ≥0) • supportFiberLimit p (threePoints p) (threePointFun N.up y N.down2) ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)).step (Λ * a) := by
    intro a
    rw [Filtration2.smul_step_of_ne_zero hLambdaNeZero, mul_div_cancel_left₀ _ hLambdaPos.ne']
    rfl
  have hV : ∀ a, (unitAction2 (N.tor p D t)⁻¹ • y).step a = ((Λ • y).step (Λ * a)).mapEnd ((N.tor p D t)⁻¹).1 := by
    intro a
    rw [unitAction_step2, hsy, mul_div_cancel_left₀ _ hLambdaPos.ne']
  have h3 : (3 : ℝ) / (p : ℝ) ^ D = 3 / Λ := by rw [hLambdaCast]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [hW, hV, h3]
    refine (hLimitStepLeShift2 (Λ * a)).trans ?_
    rw [unitAction_step]
    refine (SubmoduleModel.Sub.map_end_mono _ (hBStepLeY _)).trans (SubmoduleModel.Sub.map_end_mono _ ((Λ • y).anti ?_))
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith
  · rw [hW, hV, h3]
    refine (SubmoduleModel.Sub.map_end_mono _ (hYStepLeBShift _)).trans ?_
    rw [← unitAction_step]
    refine (hLimitStepLeShift (Λ * a - 1)).trans (Filtration2.anti _ ?_)
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith
