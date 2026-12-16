/- Reading edition
P.M33361 (project-08) · The sixteen-jump point bound and the Ackermann-18 model bound
Line numbers in this note refer to the archive.
Notation:
- `ack` is the Ackermann function.
- `jump2 G b = G^[G^[99] b] b` is the jump.
- `G₀ b = ack (4 * b + 21) (b + 5)`, and `G₉ = jump2^[9] G₀ = heightThreshold5` (P.M51103 line 45).

Model bound:
- `manyPointsModelConstant g = ack 18 (g + 5)` (line 8) is computable (line 16).
- It is reached from the lifted Vojta bound in five lifts (`iterated_lift_five_ack_eighteen`,
  line 35, via P.M51103 line 47 with `18 = 4 + (5 + 8) + 1`).
- `curve_model_height_bound_ack_eighteen` (line 41) then gives `BoundedModelOfManyPoints`.

Point bound:
- `sixteenJumpPointBound = jump2^[16] G₀` (line 10).
- `uniform_bound_eq_jump_seven` (line 29) rewrites it as `jump2^[7] G₉`, which is definitional.
- It is computable (line 32).

`UniformCurveAndPointBounds B` (lines 43–49) packages six conclusions:
- `degree`: the uniform point count `UniformPointCountBound B`
- `affineZeroCount`: the uniform count of zeros of affine families
- `numberFieldThue`: a number-field Thue bound with `B`
- `line`, `generalPosition`, `lineOrCircleBound`: three geometric bounds at `B 0`
  (rational-distance structure, general position, line-or-circle exceptions)

`uniform_bounds_of_jump_seven` (lines 51–65) proves all six at `B = jump2^[7] G` from
`Good G` and the combined height inputs at `G`:
- `up i k n` provides `IteratedLift k (jump2^[i] G) (jump2^[n] G)` when `k + i ≤ n`.
- `first n` provides the dense height bound at `jump2^[n] G` for `n ≥ 1`.
- The pipeline at five lifts gives `hPointAndZeroCounts` at jump 7 and `c₆` at jump 6.
- One more lift gives `hConjugateSquare` and the remaining bounds.

`uniform_bounds_sixteen_jumps` (line 67) instantiates this at `G = G₉`. Lines 70–80 project
out the six conclusions. Lines 82–84 restate the integral-basis corollaries of P.M51103:
`hyperelliptic_genus_formula` and `pole_space_dimension_formula`. Line 86 builds a genus ≥ 2
model of `y⁴ = x⁴ - c`.
-/

import P.Arithmetic.E.ExplicitAckermannIntegralBounds
import P.Consequences.Q.QuantitativeBoundsAssemblyPart2
import P.Consequences.R.RationalDistanceBoundsFromCurveCounts

namespace ArithmeticCore.CurveBounds2
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticResults ArithmeticResults.Curves2 ArithmeticResults.RelativeHeightBounds Polynomial

def manyPointsModelConstant (g : ℕ) : ℕ := ack 18 (g + 5)

def sixteenJumpPointBound : ℕ → ℕ := jump2^[16] fun b => ack (4 * b + 21) (b + 5)

theorem ack_eighteen_bound_eq : manyPointsModelConstant = fun g => ack 18 (g + 5) := Eq.refl manyPointsModelConstant

theorem uniform_bound_eq : sixteenJumpPointBound = jump2^[16] fun b => ack (4 * b + 21) (b + 5) := Eq.refl sixteenJumpPointBound

theorem computable_ack_eighteen_bound : Computable manyPointsModelConstant := ExplicitAckermannBounds.computable_ack_shift ack_eighteen_bound_eq

theorem iterate_sixteen_eq_seven_of_nine {α : Type} (f : α → α) {x y z : α} (hz : z = f^[16] x) (hy : y = f^[9] x) : z = f^[7] y := by
  subst hz hy
  rfl

theorem computable_of_eq_jump_seven {G B : ℕ → ℕ} (hB : B = jump2^[7] G) (h : Computable G) : Computable B := by
  subst hB
  generalize 7 = i
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact computable_amplify_growth _ ih

theorem uniform_bound_eq_jump_seven : sixteenJumpPointBound = jump2^[7] heightThreshold5 :=
  iterate_sixteen_eq_seven_of_nine jump2 uniform_bound_eq ExplicitAckermannBounds.base_bound_eq_jump_nine

theorem computable_uniform_bound : Computable sixteenJumpPointBound :=
  computable_of_eq_jump_seven uniform_bound_eq_jump_seven (height_bound_function_computable computable_amplify_growth)

theorem iterated_lift_five_ack_eighteen : IteratedLift 5 liftedVojtaBound manyPointsModelConstant :=
  ExplicitAckermannBounds.lifted_vojta_iterated_lift_ack ack_eighteen_bound_eq (by norm_num)

theorem curve_model_height_bound_of_lift {G B : ℕ → ℕ} (h : IteratedLift 5 G B) (fibre : UnrestrictedDenseHeightBound G) : BoundedModelOfManyPoints B :=
  (Curves2.quantitative_bounds_of_pipeline _ _ h).1 fibre

theorem curve_model_height_bound_ack_eighteen : BoundedModelOfManyPoints manyPointsModelConstant := curve_model_height_bound_of_lift iterated_lift_five_ack_eighteen lifted_vojta_height_bound

structure UniformCurveAndPointBounds (B : ℕ → ℕ) : Prop where
  degree : UniformPointCountBound B
  affineZeroCount : UniformAffineZeroCountBound B
  numberFieldThue : Integral.numberFieldThueBoundWith B
  line : ConjugateSquareBounds.RationalDistanceStructureAt (B 0)
  generalPosition : ConjugateSquareBounds.GeneralPositionBoundAt (B 0)
  lineOrCircleBound : HyperellipticHeights.lineOrCircleExceptionBound (B 0)

theorem uniform_bounds_of_jump_seven {G B : ℕ → ℕ} (hB : B = jump2^[7] G) (h : Good G) (all : CombinedArithmeticBounds G) : UniformCurveAndPointBounds B := by
  subst hB
  have frames := all.1
  have up : ∀ i k n, k + i ≤ n → IteratedLift k (jump2^[i] G) (jump2^[n] G) := fun i k n hn => ⟨h.jump_iterate_step_bounded i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.jump_iterate_mono (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → BoundedDegreeDenseHeightBound (jump2^[n] G) := fun n hn =>
    (height_bound_implications_of_lift (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (Curves2.quantitative_bounds_of_pipeline _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have hPointAndZeroCounts := (Curves2.quantitative_bounds_of_pipeline _ _ (up 1 5 7 (by norm_num))).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have hConjugateSquare := HyperellipticHeights.quantitative_conjugate_square_bounds _ _ (up 6 1 7 le_rfl) f₆ c₆.1 c₆.2
  exact ⟨hPointAndZeroCounts.1, hPointAndZeroCounts.2, (ExplicitAckermannBounds.quantitative_bounds_of_pipeline _ _ (up 6 1 7 le_rfl)).2.2 c₆.2, hConjugateSquare.1, hConjugateSquare.2,
    HyperellipticHeights.sharp_concentration (up 6 (0 + 1) 7 le_rfl).lift f₆ c₆.1 c₆.2⟩

theorem uniform_bounds_sixteen_jumps : UniformCurveAndPointBounds sixteenJumpPointBound :=
  uniform_bounds_of_jump_seven uniform_bound_eq_jump_seven ExplicitAckermannBounds.base_bound_is_growth HeightBounds12.combined_bounds_at_height_threshold

theorem point_bound_sixteen_jumps : UniformPointCountBound sixteenJumpPointBound := uniform_bounds_sixteen_jumps.degree

theorem uniform_affine_zero_count_bound : UniformAffineZeroCountBound sixteenJumpPointBound := uniform_bounds_sixteen_jumps.affineZeroCount

theorem number_field_thue_bound : Integral.numberFieldThueBoundWith sixteenJumpPointBound := uniform_bounds_sixteen_jumps.numberFieldThue

theorem rational_distance_bound : ConjugateSquareBounds.RationalDistanceStructureAt (sixteenJumpPointBound 0) := uniform_bounds_sixteen_jumps.line

theorem general_position_bound : ConjugateSquareBounds.GeneralPositionBoundAt (sixteenJumpPointBound 0) := uniform_bounds_sixteen_jumps.generalPosition

theorem line_or_circle_exception_bound : HyperellipticHeights.lineOrCircleExceptionBound (sixteenJumpPointBound 0) := uniform_bounds_sixteen_jumps.lineOrCircleBound

theorem hyperelliptic_genus_formula : HyperellipticGenusFormula := ExplicitAckermannBounds.integral_basis_corollaries.1

theorem pole_space_dimension_formula : PoleSpaceDimensionFormula := ExplicitAckermannBounds.integral_basis_corollaries.2

theorem exists_fermat_quartic_curve_model (F : Type) [Field F] [CharZero F] {c : F} (hc : c ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (t y : K), IsCurveFunctionField F K ∧ 2 ≤ genus2 F K ∧
      importedIsModel (C (C 1) * X ^ 4 - C (X ^ 4 - C c)) t y := by
  have h : Integral.IsSquarefreeBinaryForm 4 (X ^ 4 - C c : F[X]) :=
    ⟨(separable_X_pow_sub_C c (by norm_num) hc).squarefree, Or.inl natDegree_X_pow_sub_C⟩
  obtain ⟨K, _, _, t, y, -, hK, hm, -⟩ := Integral.superelliptic_model_exists F 4 (X ^ 4 - C c) 1 (by norm_num) one_ne_zero h.1
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  exact ⟨K, _, _, t, y, hK, Integral.superelliptic_genus_of_form_bounds (integral_basis_to_regular_dual_basis exists_two_chart_integral_basis trace_dual_denominator_bounds) (differential_basis_of_trace_duality trace_dual_denominator_bounds)
    trace_dual_denominator_bounds F K 4 _ 1 t y le_rfl one_ne_zero h hK hm, hm⟩

end ArithmeticCore.CurveBounds2
