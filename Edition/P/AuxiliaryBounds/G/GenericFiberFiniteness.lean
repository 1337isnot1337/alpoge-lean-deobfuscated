/- Reading edition
Shows that for expansion data, the generic fiber at any nonzero pair of algebraic integers
satisfies the finiteness predicate required by the reduction error bounds.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem genericFiber_fin_of_ne_zero {k : ℕ} (E : h.ExpansionData k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) :
    h.isFiniteBasic (E.supportFiltration.eval2 ((p.1 : L), (p.2 : L))) := by
  classical
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨?_, fun a => ?_⟩
  · refine (E.toData2.generated_steps_finite_range.image (fun b => b.eval2 ((p.1 : L), (p.2 : L)))).subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, (E.toData2.supportFiltration_eval_step _ a).symm⟩
  · rw [E.toData2.supportFiltration_eval_step _ a, E.toData2.eval_generatedFamily_eq_diagonal _ hq]
    exact SubmoduleModel.Generated.map _ (E.toData2.word_saturatedFamily_and_sections (fun v b => (E.fin v).2 b) _ _).1

end ZeroEstimates.Field.ReductionErrorBounds
