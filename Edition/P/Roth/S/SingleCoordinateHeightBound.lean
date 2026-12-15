/- Reading edition
Proves the form height of a single coordinate of α is at most the form height of α by
comparing suprema of place values over prepended vectors.
-/

module
public import P.Roth.E.ExponentialZeroHeightBoundParameters
public import P.Roth.A.ApproximationFormProductIdentity

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K]

private theorem iSup_cons_single_le (f : K → ℝ) {n : ℕ} (α : Fin n → K) (l : Fin n) :
    ⨆ k : Fin (1 + 1), f ((Fin.cons 1 ![α l] : Fin (1 + 1) → K) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → K) k) := by
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → K) k)).bddAbove
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · exact le_ciSup_of_le hb 0 (by simp)
  · refine Fin.cases ?_ (fun j => j.elim0) k'
    exact le_ciSup_of_le hb l.succ (by simp)

theorem form_height_single_le : CoordinateFormHeightBound := by
  intro K _ _ n α l
  exact form_height_le_of_norm_le _ _ (fun w => iSup_cons_single_le (fun y => w y) α l)
    (fun v => iSup_cons_single_le (fun y => v y) α l)

end ArithmeticCore.Roth2.Subspace2
