/- Reading edition
Establishes a divisorial bound for a logarithmic wedge, derives adapted independent powers
from coordinate data, and verifies a zero-dimensional identity atlas.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.PluriformRegularity

namespace ArithmeticCore.imports

theorem log_wedge_has_divisorial_bound {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (y : Fin p → K) :
    IsGlobalLogForm (wedgeSum L ![1 / ∏ i, y i] ![y]) := fun O _ =>
  ⟨1, ![1], ![y], fun a => by fin_cases a; exact O.one_mem, by simp [wedgeSum]⟩

theorem adapted_powers_of_coordinate_data {L K : Type} [Field L] [Field K] [Algebra L K] {X : ImportedModel L K} {Δ : WeightedEquationSystem X}
    {n p m : ℕ} {τ : Fin p → K} {f : Fin (p + 1) → K} (h : HasLocalWeightedForms Δ n m τ f) :
    hasAdaptedIndependentPowers Δ n m (wedgeD2 L p τ) f := h

theorem zero_dimensional_identity_atlas : CompatibleChartIntegralData (n := 0) (J := Unit) (fun _ => Set.univ) (fun _ _ => Set.univ) (fun _ _ => id)
    (fun _ _ _ => 1) (fun _ _ => 0) fun _ _ _ => 0 where
  isOpen _ _ := ⟨isOpen_univ, isOpen_univ, le_rfl⟩
  transition _ _ _ _ := ⟨trivial, rfl, differentiableAt_id⟩
  smooth _ _ := ⟨contDiffOn_const, fun _ _ => zero_le_one⟩
  agree _ _ _ _ _ := rfl
  support _ _ _ h := (h.2 trivial).elim
  compact _ := ⟨Set.univ, le_rfl, (Set.toFinite _).isCompact, fun _ h => (h.2 trivial).elim⟩
  hPartition12 _ _ _ := by simp
  hSmooth40 _ := ⟨contDiffOn_const, fun _ => contDiffOn_const⟩
  chartCompatibility2 _ _ _ _ := by simp
  top _ _ _ _ := by simp
  below _ _ _ _ _ := Subsingleton.elim _ _

end ArithmeticCore.imports
