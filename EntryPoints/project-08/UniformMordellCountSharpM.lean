import Statements.UniformMordellCountSharp
import P.Curves.I.ImportedPointAndModelBounds

/-!
The proof identifies the two smooth curve structures by preserving their schemes and
structure morphisms, so their genera and point conditions agree. It transfers polynomial
model witnesses together with their degree and height bounds and specializes the
resulting equivalence to strongBound.

Source · project-08 · Statements.UniformMordellCountSharpProvedM · lines 1–62
-/

namespace ReadingEdition.UniformMordellCountSharpMAdapter

open ArithmeticCore.SmoothCurveData (importedUniformModelTheorem)
open ArithmeticCore.SmoothCurveData renaming
  formsOn2 → importedFormsOn,
  constants2 → importedCurveConstants,
  localRing2 → importedCurveLocalRing,
  mk → mkImportedSmoothCurve,
  RationalPointBoundByGenusAndDegree → importedUniformPoints,
  ManyPointsGiveBoundedModel → importedUniformModel
open ArithmeticCore renaming
  SmoothCurveData → ImportedSmoothCurve
open StatementData renaming
  ht → importedAbsoluteLogHeight
open ArithmeticResults.Curves2 (importedIsModel)
open ArithmeticResults.Curves2 renaming
  DegreeLe2 → importedModelDegreeLe,
  height2 → importedModelHeight
open ArithmeticCore.CurveBounds2 renaming
  manyPointsModelConstant → importedStrongBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace UniformMordellModelProof

-- The definitions of differentials, constants and local rings agree and therefore give
-- the same ingredients for genus.
theorem smoothCurveDefinitionsAgree :
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.formsOn = @importedFormsOn ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.constants = @importedCurveConstants ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.localRing = @importedCurveLocalRing :=
  ⟨rfl, rfl, rfl⟩

-- Keeping the underlying scheme and morphism unchanged preserves the geometric
-- hypotheses on the curve.
abbrev toImportedCurve {F : Type} [Field F] (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) : ImportedSmoothCurve F :=
  @mkImportedSmoothCurve F _ C.X C.hom C.smooth C.proper C.integral

abbrev fromImportedCurve {F : Type} [Field F] (C : ImportedSmoothCurve F) : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
  @UniformMordellCountSharp.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

-- The inverse identities and genus equality allow numerical hypotheses to pass between
-- the curve structures.
theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCountSharp.Arithmetic.SmoothCurve F, fromImportedCurve (toImportedCurve C) = C ∧ (toImportedCurve C).genus2 = C.genus) ∧
    ∀ C : ImportedSmoothCurve F, toImportedCurve (fromImportedCurve C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

-- The point bound transfers directly because the curve conversions preserve the
-- structure morphism defining rational points.
theorem points (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformPoints G ↔ importedUniformPoints G :=
  ⟨fun h F fieldInstance numberFieldInstance C => @h F fieldInstance numberFieldInstance (fromImportedCurve C), fun h F fieldInstance numberFieldInstance C => @h F fieldInstance numberFieldInstance (toImportedCurve C)⟩

-- The coefficient height, degree condition and growth function must agree to retain the
-- same quantitative model bounds.
theorem modelBoundDefinitionsAgree :
    @UniformMordellCountSharp.AbcStatement.absoluteLogHeight = @importedAbsoluteLogHeight ∧
    @UniformMordellCountSharp.Corollaries.Curves.DegreeLe = @importedModelDegreeLe ∧
    @UniformMordellCountSharp.Corollaries.Curves.height = @importedModelHeight ∧
    @UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound = @importedStrongBound :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Reassembling the five defining properties transfers the model condition for the same
-- polynomial and generators.
theorem isModelIff {k K : Type} [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K) :
    UniformMordellCountSharp.Corollaries.Curves.IsModel G t y ↔ importedIsModel G t y :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

-- Each direction retains the witnesses and numerical bounds while converting the curve
-- and its model certificate.
theorem model (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformModel G ↔ importedUniformModel G :=
  ⟨fun h F fieldInstance numberFieldInstance C hg hc =>
    (@h F fieldInstance numberFieldInstance (fromImportedCurve C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (isModelIff P t y).mp c.1, c.2⟩,
   fun h F fieldInstance numberFieldInstance C hg hc =>
    (@h F fieldInstance numberFieldInstance (toImportedCurve C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (isModelIff P t y).mpr c.1, c.2⟩⟩

theorem uniformModelStatementIff : UniformMordellCountSharp.Model ↔ (type_of% @importedUniformModelTheorem) := by
  unfold UniformMordellCountSharp.Model
  -- Rewriting strongBound aligns the public growth function with the imported theorem.
  rw [modelBoundDefinitionsAgree.2.2.2]
  exact model _

-- The reverse implication specializes the imported model theorem to the public
-- statement.
theorem proveUniformMordellModel : UniformMordellCountSharp.Model := uniformModelStatementIff.mpr importedUniformModelTheorem

end UniformMordellModelProof

end

end ReadingEdition.UniformMordellCountSharpMAdapter
