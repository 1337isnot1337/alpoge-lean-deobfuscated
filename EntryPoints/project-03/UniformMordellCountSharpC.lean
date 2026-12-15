import Statements.UniformMordellCountSharp
import P.Curves.U.UniformPointsFromCurveModels

/-!
The argument converts smooth curves between the public and imported structures by
retaining the scheme, structure morphism and geometric hypotheses. These conversions
preserve genus and rational points definitionally, allowing the imported bound with G(b)
= ack 11 (b + 5) to be transferred to the public counting statement.

Source · project-03 · Statements.UniformMordellCountSharpProvedC · lines 1–40
-/

namespace ReadingEdition.UniformMordellCountSharpCAdapter

open ArithmeticCore.SmoothCurveData (importedSharpUniformMordellCount)
open ArithmeticCore.SmoothCurveData renaming
  formsOn2 → importedFormsOn,
  constants2 → importedConstants,
  localRing2 → importedLocalRing,
  mk → mkImportedSmoothCurve,
  RationalPointBoundByGenusAndDegree → ImportedUniformPoints
open ArithmeticCore renaming
  SmoothCurveData → ImportedSmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace SharpUniformMordellCountProof

-- The constructions of local differential forms, constants and local rings agree
-- definitionally.
theorem differentialDefinitions_eq :
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.formsOn = @importedFormsOn ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.constants = @importedConstants ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.localRing = @importedLocalRing :=
  ⟨rfl, rfl, rfl⟩

-- Reusing every field of the public curve produces an imported curve with the same
-- geometric data.
abbrev toImportedCurve {F : Type} [Field F] (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) : ImportedSmoothCurve F :=
  @mkImportedSmoothCurve F _ C.X C.hom C.smooth C.proper C.integral

-- The reverse conversion rebuilds the public structure from precisely the same fields.
abbrev fromImportedCurve {F : Type} [Field F] (C : ImportedSmoothCurve F) : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
  @UniformMordellCountSharp.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

-- The round trips recover the original curves and the forward conversion preserves
-- genus.
theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCountSharp.Arithmetic.SmoothCurve F, fromImportedCurve (toImportedCurve C) = C ∧ (toImportedCurve C).genus2 = C.genus) ∧
    ∀ C : ImportedSmoothCurve F, toImportedCurve (fromImportedCurve C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformPoints G ↔ ImportedUniformPoints G :=
  -- Applying each bound to the converted curve preserves both the genus hypothesis and
  -- the cardinality of its rational points.
  ⟨fun h F fieldInstance numberFieldInstance C => @h F fieldInstance numberFieldInstance (fromImportedCurve C), fun h F fieldInstance numberFieldInstance C => @h F fieldInstance numberFieldInstance (toImportedCurve C)⟩

theorem count_iff_imported : UniformMordellCountSharp.Count ↔ (type_of% @importedSharpUniformMordellCount) :=
  -- Specialising the equivalence to the stated Ackermann function identifies the counting
  -- theorem.
  points _

-- The reverse implication transfers the imported uniform bound to public smooth curves.
theorem sharpUniformMordellCount : UniformMordellCountSharp.Count := count_iff_imported.mpr importedSharpUniformMordellCount

end SharpUniformMordellCountProof

end

end ReadingEdition.UniformMordellCountSharpCAdapter
