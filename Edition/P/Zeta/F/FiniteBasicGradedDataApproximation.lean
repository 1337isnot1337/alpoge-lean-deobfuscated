/- Reading edition
Constructs finite-basic graded data approximating normalized truncations of scaled
path-approximable elements while preserving metadata, controlling pointwise distances and
size bounds, and bounding the distance between support filtration generic fibers.
-/

module

public import P.Zeta.T.TruncationAndNormalization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.FiniteBasicApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZetaTheory.IsAdmissibleZeta

theorem exists_finite_basic_graded_approx (w : ZeroEstimates.Setup2) {m : ℕ} (D : LocalModels.Data2 w.A.M m) (R : ℕ) (hR : ∀ u, D.R u = R)
    (X : Fin m → w.A.M.F) (t : Fin m → ℝ≥0) (ht : ∀ u, 1 ≤ t u) (ρ B o : Fin m → ℝ)
    (hX : ∀ u, w.PathApproximation (X u) (ρ u) (B u) (o u)) (hBalance6 : ∀ u, t u * (ρ u + o u) + 4 ≤ R)
    (hz : ∀ u, D.z u = LocalModels.normalizeTrunc R (t u • X u)) :
    ∃ D' : LocalModels.Data2 w.A.M m, D'.g = D.g ∧ D'.R = D.R ∧ (∀ u, w.A.isFiniteBasic (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ t u * B u) ∧ (∀ u, dist (D'.z u) (t u • X u) ≤ t u * o u + 4) ∧
      ∀ p : ℚ × ℚ, p ≠ 0 → dist (D.supportFiltration.eval2 p) (D'.supportFiltration.eval2 p) ≤ ∑ u, (3 * (t u * o u) + 10) := by
  have hs := fun u => WittInputsSetup.exists_integer_step_of_path_approximation (hX u) (ht u) (hBalance6 u)
  choose z hzI hzAux6 hZCastSucc3 hZAux2 hzi using hs
  have hint : ∀ u, LocalModels.IsIntegerStep (z u) (D.R u) := fun u => by rw [hR u]; exact hzI u
  let D' : LocalModels.Data2 w.A.M m := ⟨D.g, D.det, D.pairwise_first_rows_independent, z, D.R, hint⟩
  have hg : D.g = D'.g := rfl
  refine ⟨D', rfl, rfl, hzAux6, hZCastSucc3, hZAux2, ?_⟩
  intro p hp
  refine (LocalModels.dist_supportFiltration_eval_le D D' hg p hp).trans (Finset.sum_le_sum fun u _ => ?_)
  show dist (D.z u) (z u) ≤ _
  rw [hz u, dist_comm]
  exact hzi u

end ZetaTheory.IsAdmissibleZeta.FiniteBasicApproximation
