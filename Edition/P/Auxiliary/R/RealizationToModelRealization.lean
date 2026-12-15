/- Reading edition
Converts a realization of shift data into a model realization and concludes that model
realizations always exist.
-/

module
public import P.Auxiliary.S.ShiftDataRealizationNonempty
import P.Auxiliary.S.ShiftedLevelPairModel

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace ShiftData
variable {T : Type} [Preorder T] (τ : ShiftData T)

theorem Realization2.interpretation_nonempty {τ : ShiftData T} (R : τ.Realization2) : Nonempty τ.ModelRealization := by
  have hO (φ : ℝ) : R.pairModel.pairModel2.shiftedBase φ Unit = R.CoordPolynomial φ := by rw [R.pairModel_level_pow, SubmoduleModel.Sub.pow_unit]
  have hatom : (fun p : T × ℝ => R.U p.1 ⊔ R.pairModel.pairModel2.shiftedBase p.2 Unit) = R.pairModel.U :=
    funext fun p => by rw [hO]; rfl
  have hgen : R.pairModel.pairModel2.GeneralPosition2 fun p : T × ℝ => R.U p.1 ⊔ R.pairModel.pairModel2.shiftedBase p.2 Unit :=
    (congrArg (R.pairModel.pairModel2.GeneralPosition2 (A := T × ℝ)) hatom).mpr R.pairModel.gen
  exact ⟨{
    N := R.pairModel.pairModel2
    pairModel_property := R.pairModel_property
    U := R.U
    mono := R.mono
    origin2 := fun φ => (hO φ).symm
    gen := hgen
    shift := fun ϑ φ l => by
      have e : (⟨_, hgen.1 (l, φ)⟩ : R.pairModel.pairModel2.L Unit) = ⟨_, R.pairModel.gen.1 (l, φ)⟩ :=
        Subtype.ext (congrFun hatom (l, φ))
      rw [e, hO]
      exact (R.pairModel.pairModel_shift_generator ϑ (l, φ) _).trans (R.pairSub_shiftPair ϑ (l, φ))
    value := fun φ ρ κ _ _ v l => by rw [R.pairModel_level_pow]; exact R.volume_span_sup_level φ v l }⟩

theorem interpretation_nonempty : Nonempty τ.ModelRealization :=
  τ.realization_nonempty.elim fun R => R.interpretation_nonempty
end ShiftData

end AuxiliaryTheory
