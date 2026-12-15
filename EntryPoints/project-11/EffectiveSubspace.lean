import Statements.EffectiveSubspace
import P.ExplicitBounds.E.ExplicitSubspaceHeightConclusion

/-!
The public `relativeLogHeight` is a product of local norms. The logarithm and division by the field degree occur in `affineHeight`, the projective log height. The form height also uses a leading coordinate equal to one.

Source · project-11 · Statements.EffectiveSubspaceProved · lines 1–21
-/

namespace ReadingEdition.EffectiveSubspaceAdapter

open ArithBounds.SubspaceTheorem2 renaming
  effective_subspace_annihilator → subspaceBound
open ArithmeticCore.Roth2.Subspace2 renaming
  infiniteNorm2 → sourceInfiniteNorm,
  finiteNorm2 → sourceFiniteNorm,
  relativeMultiplicativeHeight → sourceRelativeMultiplicativeHeight,
  absoluteLogProjectiveHeight → sourceProjectiveLogHeight,
  formHeight2 → sourceFormHeight,
  listHeight2 → sourceListHeight,
  lhs → sourceLeftHandSide,
  PlacewiseLinearIndependent → sourceFrames,
  subspaceHeightThresholdFactor → sourceSingleBound

theorem definitions_eq :
    @EffectiveSubspace.Arithmetic.Roth.Subspace.infiniteNorm = @sourceInfiniteNorm ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.finiteNorm = @sourceFiniteNorm ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight = @sourceRelativeMultiplicativeHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight = @sourceProjectiveLogHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.formHeight = @sourceFormHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.listHeight = @sourceListHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.leftHandSide = @sourceLeftHandSide ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.Frames = @sourceFrames ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound = @sourceSingleBound :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem target_eq :
    EffectiveSubspace.Statement = (type_of% @subspaceBound) :=
  rfl

theorem effectiveSubspace : EffectiveSubspace.Statement :=
  @subspaceBound

end ReadingEdition.EffectiveSubspaceAdapter
