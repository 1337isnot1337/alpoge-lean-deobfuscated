import Statements.SharpMordellConjectureDefinitions
import P.M90027
import P.M81726
import P.M12030
import P.M98984

/-!
The proof combines eight equivalences that identify the public groups of sharp Mordell
assertions with the types of the imported theorems. It assembles all twenty-six imported
proofs in the required conjunction order and transports them through the resulting
equivalence.

Source · project-02 · Statements.SharpMordellConjectureProved · lines 1–59
-/

namespace ReadingEdition.SharpMordellConjectureAdapter

open w439130.w285463 renaming
  w215705 → importedSharpMordellExplicitAckermann,
  w188566 → importedSharpMordellAllWithAckermann,
  w074223 → importedPsiExists,
  w328907 → importedSharpMordellAll,
  w318829 → importedFiniteBad,
  v452909 → importedComplete,
  w932023 → importedComparable,
  w039976 → importedPsiOfOne,
  w137915 → importedSharpMordellAllWithNestedBound,
  w098485 → importedDiscIsPsi,
  w755491 → importedSharpMordellDiscWithNestedBound,
  w397653 → importedDiscsOfWeil,
  w871127 → importedDiscHeightIsGLB,
  w639321 → importedSharpMordellWithAckermann,
  w267157 → importedDiscMordellWithAckermann,
  w670620 → importedHeightAckermannBounds,
  w285260 → importedCanonicalAckermannBounds,
  w211664 → importedDivisorAckermannBounds,
  w438591 → importedWeilOfDiscs,
  w227862 → importedPsiFibre,
  w069825 → importedSharpMordell,
  w987453 → importedPointedHeight,
  w975502 → importedDivisorForms,
  w578598 → importedSplittingProperties
open w439130.w705092 renaming
  w097608 → importedPointHeightDiagonal,
  w754460 → importedPairHeightDiagonal
open w888971 renaming
  w297038 → explicitInequalities_iff_imported,
  w919388 → sharpInequality_iff_imported,
  w047254 → comparisons_iff_imported,
  w462809 → explicitConstantsForm_iff_imported,
  w357693 → ackermannBounds_iff_imported,
  w724987 → auxiliaryInequalities_iff_imported,
  w258880 → families_iff_imported,
  w088338 → rings_iff_imported

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace SharpMordellConjectureProof

-- Group the imported theorem types according to the eight conjuncts of the public
-- statement.
theorem sharpMordellStatement_iff_imported : _root_.SharpMordellConjecture.Statement ↔
    (((type_of% @importedSharpMordellExplicitAckermann) ∧
      (type_of% @importedSharpMordellAllWithAckermann)) ∧
    ((type_of% @importedPsiExists) ∧
      (type_of% @importedSharpMordellAll) ∧
      (type_of% @importedFiniteBad)) ∧
    ((type_of% @importedComplete) ∧
      (type_of% @importedComparable) ∧
      (type_of% @importedPsiOfOne) ∧
      (type_of% @importedSharpMordellAllWithNestedBound)) ∧
    ((type_of% @importedDiscIsPsi) ∧
      (type_of% @importedSharpMordellDiscWithNestedBound) ∧
      (type_of% @importedDiscsOfWeil) ∧
      (type_of% @importedDiscHeightIsGLB)) ∧
    ((type_of% @importedSharpMordellWithAckermann) ∧
      (type_of% @importedDiscMordellWithAckermann) ∧
      (type_of% @importedHeightAckermannBounds) ∧
      (type_of% @importedCanonicalAckermannBounds) ∧
      (type_of% @importedDivisorAckermannBounds)) ∧
    ((type_of% @importedWeilOfDiscs) ∧
      (type_of% @importedPsiFibre) ∧
      (type_of% @importedSharpMordell)) ∧
    ((type_of% @importedPointedHeight) ∧
      (type_of% @importedDivisorForms) ∧
      (type_of% @importedSplittingProperties)) ∧
    ((type_of% @importedPointHeightDiagonal) ∧
      (type_of% @importedPairHeightDiagonal))) :=
  -- Repeated conjunction congruence combines the eight established equivalences into one
  -- equivalence for the whole statement.
  and_congr explicitInequalities_iff_imported
    (and_congr sharpInequality_iff_imported
    (and_congr comparisons_iff_imported
    (and_congr explicitConstantsForm_iff_imported
    (and_congr ackermannBounds_iff_imported
    (and_congr auxiliaryInequalities_iff_imported
    (and_congr families_iff_imported
    rings_iff_imported))))))

theorem sharpMordellConjectureTheorem : SharpMordellConjecture.Statement :=
  -- The reverse implication converts the assembled imported proofs into a proof of the
  -- public conjecture.
  sharpMordellStatement_iff_imported.mpr ⟨⟨@importedSharpMordellExplicitAckermann, @importedSharpMordellAllWithAckermann⟩,
    ⟨@importedPsiExists, @importedSharpMordellAll, @importedFiniteBad⟩,
    -- The comparison group includes the uniform inequality with the nested bound alongside
    -- the three height comparison results.
    ⟨@importedComplete, @importedComparable, @importedPsiOfOne, @importedSharpMordellAllWithNestedBound⟩,
    -- The explicit constants group also requires the greatest lower bound characterization
    -- of the discriminant height.
    ⟨@importedDiscIsPsi, @importedSharpMordellDiscWithNestedBound, @importedDiscsOfWeil, @importedDiscHeightIsGLB⟩,
    -- The five Ackermann estimates supply the two Mordell inequalities and the height,
    -- canonical and divisor bounds.
    ⟨@importedSharpMordellWithAckermann, @importedDiscMordellWithAckermann, @importedHeightAckermannBounds, @importedCanonicalAckermannBounds, @importedDivisorAckermannBounds⟩,
    ⟨@importedWeilOfDiscs, @importedPsiFibre, @importedSharpMordell⟩,
    ⟨@importedPointedHeight, @importedDivisorForms, @importedSplittingProperties⟩,
    -- The two diagonal height results complete the final conjunction concerning rings.
    ⟨@importedPointHeightDiagonal, @importedPairHeightDiagonal⟩⟩

end SharpMordellConjectureProof

end ReadingEdition.SharpMordellConjectureAdapter
