/- Reading edition
Extends graded filtration data by appending a new matrix and integer-step fiber element,
and constructs a signed digit expansion for any nondegenerate finite-valued map on points.
-/

module
public import P.Zeta.E.EndomorphismOrderSumBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem extend2 {A : ArithmeticModel} {k : ℕ} (D : LocalModels.Data2 A.M k) (g' : Matrix (Fin 2) (Fin 2) ℚ) (hg' : g'.det ≠ 0)
    (hap : ∀ u, D.g u 0 0 * g' 0 1 ≠ D.g u 0 1 * g' 0 0) (y : A.M.F) (R : ℕ) (hy : LocalModels.IsIntegerStep y R) :
    ∃ D' : LocalModels.Data2 A.M (k + 1), (∀ u : Fin k, D'.g u.castSucc = D.g u) ∧ (∀ u : Fin k, D'.z u.castSucc = D.z u) ∧
      (∀ u : Fin k, D'.R u.castSucc = D.R u) ∧ D'.g (Fin.last k) = g' ∧ D'.z (Fin.last k) = y ∧
      D'.R (Fin.last k) = R := by
  have hSnocDetNeZero : ∀ v : Fin (k + 1), (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v).det ≠ 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simpa using hg'
    | cast u => simpa using D.det u
  have hSnocPairwise : Pairwise fun v w : Fin (k + 1) =>
      Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v 0 0 *
          Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' w 0 1 ≠
        Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v 0 1 *
          Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' w 0 0 := by
    intro v w hvw
    induction v using Fin.lastCases with
    | last =>
      induction w using Fin.lastCases with
      | last => exact absurd rfl hvw
      | cast u =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro h
        exact hap u (by linear_combination -h)
    | cast u =>
      induction w using Fin.lastCases with
      | last => simpa using hap u
      | cast u' =>
        simp only [Fin.snoc_castSucc]
        exact D.pairwise_first_rows_independent fun h => hvw (by rw [h])
  refine ⟨⟨Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g', hSnocDetNeZero, hSnocPairwise, Fin.snoc (α := fun _ => A.M.F) D.z y,
    Fin.snoc (α := fun _ => ℕ) D.R R, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    induction v using Fin.lastCases with
    | last => simpa using hy
    | cast u => simpa using D.int u
  all_goals first | (intro u; simp) | simp

theorem exists_signedDigitExpansion {Γ : Type} [Fintype Γ] {Z : SampleDomain → Γ} (hDataZ : Uniform2 Z) : ∃ B : SignedDigitExpansion, B.Is Z := by
  have hloc : Loc (fun _ : SampleDomain => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep Z (fun _ : SampleDomain => ()) := by
    refine ⟨hDataZ.1, hloc, fun c z => ?_⟩
    simp [prob]
  obtain ⟨B, hB, -⟩ := hDataZ.exists_representative_of_blocks hind
  exact ⟨B, hB⟩

end ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound
