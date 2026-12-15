/- Reading edition
Proves that mapping the joint vertex submodule through the evaluation row at (0,1) gives a
prescribed step of the generic fibre, assuming the expansion data is adapted at (0,1) and
sandwiched by steps.
-/

module
public import P.AuxiliaryBounds.V.VertexSymmetricPowerSubobjects
public import P.AuxiliaryBounds.E.ExpansionSectionComparison
public import P.AuxiliaryBounds.J.JointVertexShift

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace ExpansionMatrix
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem map_evalRow_jointVertexSub_eq_step (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.StepSandwich E s W) {N : ℕ} (hN : ∀ v, LocalModels.IsIntegerStep (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      SubmoduleModel.Sub.map (LocalModels.evalRow ((0 : L), (1 : L)) e) (jointVertexSub E s ((N : ℤ) - t) e) =
        (E.eval2 (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (SectionComparison2.genericFiber_step_eq_map_jointVertexSub E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have hStep := JointVertexShift.evalRow_jointVertexSub_level_shift E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at hStep
    rw [← hStep, ih (by omega)]
    congr 1
    push_cast
    ring

end ExpansionMatrix
end ZeroEstimates.Field
