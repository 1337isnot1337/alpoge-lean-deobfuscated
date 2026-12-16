/- Reading edition
Defines recursive Elimination2, proving X ≠ ∞ and X.toReal + y ≤ weightedEntropyBound
U a on products of basic subobjects U, plus permutation, shift and count rules.
-/

module

public import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
import P.Auxiliary.W.WeightedSubmoduleChainExtension

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
variable (A : ArithmeticModel)

open Classical in
def eliminationMatrix {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0

open Classical in
inductive Elimination2 : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : Elimination2 ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι) (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      Elimination2 ι' (integerMatrixImage (eliminationMatrix e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      Elimination2 ι S a c (A.globalMapDefect (eliminationMatrix e v) S + X)
        (y + a (e none) * (FiniteRankModel.relativeDimension S - FiniteRankModel.relativeDimension (integerMatrixImage (eliminationMatrix e v) S)) - Real.log (1 + c (e none)))

def weightedEntropyBound {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * FiniteRankModel.relativeDimension (U j) + Real.binEntropy (FiniteRankModel.relativeDimension (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞} {y : ℝ}

private theorem eliminationMatrix_split [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    SplitMatrixActions.Split2 (eliminationMatrix e v) (SplitMatrixActions.someInclusionMatrix e) (SplitMatrixActions.extendVectorByOne e v) (SplitMatrixActions.noneProjectionMatrix e) where
  mul_section := by
    ext j j'
    simp [Matrix.mul_apply, SplitMatrixActions.someInclusionMatrix, eliminationMatrix, Matrix.one_apply]
  mul_col_zero := by
    ext j _
    simp [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_option, SplitMatrixActions.colMatrix, SplitMatrixActions.extendVectorByOne, eliminationMatrix]
  decomp_one := by
    ext k k'
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨k', rfl⟩ := e.surjective k'
    cases k <;> cases k' <;>
      simp [Matrix.mul_apply, SplitMatrixActions.someInclusionMatrix, SplitMatrixActions.colMatrix, SplitMatrixActions.extendVectorByOne, SplitMatrixActions.noneProjectionMatrix, eliminationMatrix, Matrix.one_apply]

private theorem Elimination2.unfold (h : A.Elimination2 ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ), SplitMatrixActions.WeightedChain S a c X y v T lam := by
  induction h with
  | nil ι S a c => exact ⟨0, _, _, _, SplitMatrixActions.WeightedChain.empty2 S a c⟩
  | step e v S a c X y hWitness _ ih =>
    classical
    obtain ⟨n, w, T, lam, h⟩ := ih
    exact ⟨n + 1, _, _, _, SplitMatrixActions.WeightedChain.prepend e (eliminationMatrix_split e v) hWitness h⟩

theorem Elimination2.ne_top_and_to_real_add_le {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.basicSubs) (h : A.Elimination2 ι (LocalModels.productSub U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.weightedEntropyBound U a := by
  obtain ⟨n, v, T, lam, h⟩ := h.unfold
  exact h.ne_top_and_to_real_add_le hU

omit [Fintype ι] in
private theorem mul_permMatrix_eq_submatrix {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * equivMatrix R e = t.submatrix id e := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i) (fun k _ hk => by simp [equivMatrix, hk.symm]) (by simp)]
  simp [equivMatrix]

private theorem dim_perm_matrix (e : ι ≃ κ) (S : A.M.Sub ι) : FiniteRankModel.relativeDimension (reindexSub e S) = FiniteRankModel.relativeDimension S := by
  have le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      FiniteRankModel.relativeDimension (reindexSub e S) ≤ FiniteRankModel.relativeDimension S := fun e S => by
    rw [FiniteRankModel.dim_eq_map_add_ker (equivMatrix ℚ e) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine le_antisymm (le e S) ?_
  have back : reindexSub e.symm (reindexSub e S) = S := by
    classical
    have one : equivMatrix ℚ e.symm * equivMatrix ℚ e = 1 := by
      rw [mul_permMatrix_eq_submatrix]
      ext i j
      simp [equivMatrix, Matrix.one_apply, eq_comm]
    rw [reindexSub, reindexSub, SplitMatrixActions.map_map2, one, SplitMatrixActions.map_one2]
  simpa only [back] using le e.symm (reindexSub e S)

theorem Elimination2.perm_matrix (h : A.Elimination2 ι S a c X y) (e : ι ≃ κ) :
    A.Elimination2 κ (reindexSub e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  induction h generalizing κ with
  | nil ι S a c =>
    have : IsEmpty κ := e.symm.isEmpty
    exact Elimination2.nil κ _ _ _
  | @step ι ι' _ _ p v S a c X y hWitness h _ =>
    have hIntegerMatrixImageEq : integerMatrixImage (eliminationMatrix (p.trans e) v) (ArithmeticModel.reindexSub e S) = integerMatrixImage (eliminationMatrix p v) S := by
      rw [integerMatrixImage, ArithmeticModel.reindexSub, SplitMatrixActions.map_map2, mul_permMatrix_eq_submatrix]
      congr 1
      ext j k
      simp [eliminationMatrix]
    have hDefectEq : A.globalMapDefect (eliminationMatrix (p.trans e) v) (ArithmeticModel.reindexSub e S) = A.globalMapDefect (eliminationMatrix p v) S :=
      tsum_congr fun ℓ => congrArg _ (extendedLocalDefect_reindex ℓ e (Equiv.refl ι') (eliminationMatrix p v) S)
    have := Elimination2.step (p.trans e) v (ArithmeticModel.reindexSub e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using hWitness) (by simpa [hIntegerMatrixImageEq] using h)
    simpa [hIntegerMatrixImageEq, hDefectEq, dim_perm_matrix] using this

theorem Elimination2.shift (h : A.Elimination2 ι S a c X y) (α : ℝ) :
    A.Elimination2 ι S (fun j => a j + α) c X (y + α * FiniteRankModel.relativeDimension S) := by
  induction h with
  | nil ι S a c =>
    rw [SplitMatrixActions.sub_eq_of_isEmpty S ⊥, FiniteRankModel.dim_bot, mul_zero, add_zero]
    exact Elimination2.nil ι _ _ _
  | step e v S a c X y hWitness _ ih =>
    have := Elimination2.step e v S (fun j => a j + α) c X _ (by simpa using hWitness) ih
    convert this using 1
    ring

private theorem log_one_add_add_le (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  linarith

theorem Elimination2.count2 (h : A.Elimination2 ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.Elimination2 ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, Elimination2.nil ι _ _ _⟩
  | step e v S a c X y hWitness _ ih =>
    obtain ⟨y', hy, h⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, Elimination2.step e v S a (fun j => c j + c' j) X y' hWitness (by simpa only [add_right_comm] using h)⟩
    have := log_one_add_add_le (c (e none)) (c' (e none))
    rw [SplitMatrixActions.sum_option_equiv e]
    linarith

end ArithmeticModel
end AuxiliaryTheory
