import RationalAbc.LocalEstimate.ColumnLoss
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Three jet tests and a triangular estimate

For a polynomial of degree below e the charts at zero, infinity and
one read its coefficient vector forwards, backwards and after a
translation. Their intersection lies in the column space used by
ColumnLoss. Its length is bounded by the sum of lengths of
successive spaces of values at one.

At degree e − 1 compare that length with one flag alone at
radius 3R. For e ≤ 2R the proof of nonnegativity uses vanishing
of the jet space. At e = 2R + t the difference bounds the sum of
columnLoss s (t − s) for s < t. Summing compares the triangular
sum of losses with a sum of length differences.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace LatticeFiltration
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open WeightWindow
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

open Polynomial JetSteps
namespace IntegralTriple
variable (T : IntegralTriple M)

-- Project 11 · P.M17080 · lines 58–68
def charts (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem charts_det (v : Fin 3) : (charts K v).det ≠ 0 := by fin_cases v <;> simp [charts, Matrix.det_fin_two]

theorem charts_separate : Pairwise fun v w => charts K v 0 0 * charts K w 0 1 ≠ charts K v 0 1 * charts K w 0 0 := by
  intro v w h
  fin_cases v <;> fin_cases w <;> simp_all [charts]

theorem integral_inputs (v : Fin 3) : IntegralLevels (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.int₀, T.intInf, T.int₁]

-- P.M17080 line 70 and the coefficient space used at lines 121–139,
-- specialized to the three charts, common radius and zero background.
def jets (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v : Fin 3, (productSpace fun j : Fin e =>
    ((![T.x₀, T.x', T.x₁] v).step (T.R - j))).map (changeMatrix (charts K v) e)

-- Project 11 · P.M17080 · lines 104–109
theorem reverse_chart (e : ℕ) (y : Fin e → M.W) (i : Fin e) : matrixAction M.W (changeMatrix (charts K 1) e) y i = y i.rev := by
  rw [matrixAction_apply, Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)]
  · have : e - 1 - (e - (i + 1)) = i := by have := i.2; omega
    simp [changeMatrix, linearForm, charts, this]
  · have : (i : ℕ) ≠ e - 1 - j := fun h => hj (Fin.ext (by have := j.2; rw [Fin.val_rev]; omega))
    simp [changeMatrix, linearForm, charts, coeff_X_pow, this]

-- Project 11 · P.M17080 · lines 111–119
-- Instead of applying Taylor to each basis vector of a changed chart,
-- expand each monomial about one and use uniqueness of a matrix inverse.
theorem pascal_chart (e : ℕ) : pascal K e * changeMatrix (charts K 2) e = 1 := by
  apply mul_eq_one_comm.mpr
  ext i j
  have low : (taylor (1 : K) (X ^ (j : ℕ))).degree < e := by
    rw [degree_taylor, degree_X_pow]
    exact_mod_cast j.isLt
  have expansion := sum_taylor_eq (X ^ (j : ℕ)) (1 : K)
  rw [← sum_fin _ (by simp) low, taylor_X_pow] at expansion
  have coeff := congrArg (fun f : K[X] => f.coeff i) expansion
  simp only [Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] at coeff
  rw [Matrix.mul_apply, Matrix.one_apply, ← coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]
  simp [changeMatrix, charts, linearForm, pascal, coeff_X_add_one_pow, sub_eq_add_neg]

-- Project 11 · P.M17080 · lines 121–139
theorem jets_le_columns (e : ℕ) : T.jets e ≤ columns T.A T.A' T.P e T.R := by
  intro f hf
  have mem : ∀ v : Fin 3, ∃ y : Fin e → M.W,
      (∀ j : Fin e, y j ∈ slotSubspace ((![T.x₀, T.x', T.x₁] v).step (T.R - j))) ∧
      matrixAction M.W (changeMatrix (charts K v) e) y = f := fun v => by
    obtain ⟨y, hy, h⟩ := iInf_le (fun v : Fin 3 => (productSpace fun j : Fin e =>
      ((![T.x₀, T.x', T.x₁] v).step (T.R - j))).map (changeMatrix (charts K v) e)) v hf
    exact ⟨y, GapFrame.product_test.1 hy, h⟩
  refine ⟨GapFrame.product_test.2 fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem 0
    have one : changeMatrix (charts K 0) e = 1 := by
      ext i j
      simp [changeMatrix, linearForm, charts, coeff_X_pow, Fin.val_inj, Matrix.one_apply]
    rw [one, matrixAction_one_apply]
    exact hy i
  · obtain ⟨y, hy, rfl⟩ := mem 1
    rw [reverse_chart, show e - 1 - i = i.rev by rw [Fin.val_rev]; omega]
    exact hy i.rev
  · obtain ⟨y, hy, rfl⟩ := mem 2
    rw [Sub.val_comap, SetLike.mem_coe, Submodule.mem_comap, matrixAction_comp_apply,
      pascal_chart, matrixAction_one_apply]
    refine GapFrame.product_test.2 fun j => ?_
    rw [P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hy j

-- Project 11 · P.M17080 · lines 145–161
def lengthLoss (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, subspaceLength (T.x₁.step ((3 * T.R : ℕ) - j)) - subspaceLength (T.jets e)

theorem lengthLoss_nonneg {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.lengthLoss e := by
  have := length_mono (T.jets_le_columns e)
  rw [columns_eq_bot fun i hi => T.entry_eq_bot he hi, dim_bot] at this
  exact sub_nonneg.2 (this.trans (Finset.sum_nonneg fun _ _ => length_nonneg _))

theorem diagonal_loss_le (t : ℕ) : ∑ s ∈ Finset.range t, T.columnLoss s (t - s) ≤ T.lengthLoss (2 * T.R + t) := by
  have h := (length_mono (T.jets_le_columns (2 * T.R + t))).trans
    (length_columns_le T.mono_A T.mono_A' (fun i hi => T.entry_eq_bot le_rfl hi) t T.R)
  simp only [columnLoss, Finset.sum_sub_distrib, lengthLoss, Finset.sum_range_add]
  refine sub_le_sub (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => length_nonneg _) (le_of_eq ?_)) h
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [P]
  congr 2
  push_cast
  ring

-- Project 11 · P.M17080 · lines 188–191, before substituting the moment formula.
theorem lossSum_le : T.lossSum ≤ ∑ e ∈ Finset.range (2 * (3 * T.R)), T.lengthLoss (e + 1) := by
  rw [show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e he => T.lengthLoss_nonneg (Finset.mem_range.1 he)) ?_
  exact Finset.sum_le_sum fun t _ => T.diagonal_loss_le (t + 1)

end IntegralTriple

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
