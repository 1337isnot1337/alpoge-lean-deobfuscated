import Statements.EffectiveSubspace
import P.M50883

/-!
Check the norms and heights before identifying the public statement with the theorem about frames.

Source · project-11 · Statements.EffectiveSubspaceProved · lines 1–21
-/

namespace ReadingEdition.EffectiveSubspaceAdapter

open w403962.w560503 renaming
  w268253 → subspaceBound
open w439130.v447140.v804606 renaming
  w467041 → sourceInfiniteNorm,
  w369295 → sourceFiniteNorm,
  w126728 → sourceRelativeLogHeight,
  v818239 → sourceAffineHeight,
  w819823 → sourceFormHeight,
  w224273 → sourceListHeight,
  lhs → sourceLeftHandSide,
  v249888 → sourceFrames,
  w311950 → sourceSingleBound

theorem definitions_eq :
    @EffectiveSubspace.Arithmetic.Roth.Subspace.infiniteNorm = @sourceInfiniteNorm ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.finiteNorm = @sourceFiniteNorm ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight = @sourceRelativeLogHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight = @sourceAffineHeight ∧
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
