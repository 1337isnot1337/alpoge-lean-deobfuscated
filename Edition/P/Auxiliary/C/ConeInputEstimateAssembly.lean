/- Reading edition
Exposes three Elimination2 lemmas combining flat S and projection bounds with
globalMapDefect, giving constant-weight bound α * relativeDimension S, and pulling back
zero-count bounds along injective g under entry log bounds with logRowSupport loss.
-/

module

public import P.Auxiliary.C.ConeEliminationEntropyBound
import P.Auxiliary.B.BlockProjectionAndEliminationBounds
import P.Auxiliary.C.ConeEstimateColumnInduction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
variable {A : ArithmeticModel} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem Elimination2.of_flat_and_projection {S : A.M.Sub (ι ⊕ κ)} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ} {X X' y y'}
    (h' : A.Elimination2 κ (flat S) a' c' X' y') (h : A.Elimination2 ι (leftProjectionImage S) a c X y) :
    ∃ X'', X' + A.globalMapDefect (projLeft ι κ) S + X ≤ X'' ∧
      A.Elimination2 (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := SubmoduleMatrixLemmas.of_flat_and_projection h' S rfl h

theorem Elimination2.constant_weight (S : A.M.Sub ι) (α : ℝ) : ∃ X, A.Elimination2 ι S (fun _ => α) 0 X (α * FiniteRankModel.relativeDimension S) :=
  SubmoduleMatrixLemmas.self2 α _ ι rfl S

theorem Elimination2.of_injective_map {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.Elimination2 (κ ⊕ μ) (blockSum2 (integerMatrixImage g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.globalMapDefect g S ≤ X' ∧ y - logRowSupport g ≤ y' ∧
      A.Elimination2 ((ι ⊕ κ) ⊕ μ) (blockSum2 (blockSum2 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' :=
          SubmoduleMatrixLemmas.of_injective_map hg hab h

end ArithmeticModel
end AuxiliaryTheory
