# How published statements connect to the proof library

These 56 reading drafts connect 41 published statements to their proofs. Each entry imports the [renamed proof library](../Edition/) for its source project. The opening `open` commands give shorter names to the imported objects used in the proof. The source marker identifies the corresponding archive file. The [name index](../data/name-evidence.tsv) traces the local terminology to the original declarations.

The repository checks the project, import list and source references of every entry. The entries remain drafts until their complete import trees build, their conclusions are compared with the published statements and their explanations are reviewed.

Start with [Effective Roth](project-11/EffectiveRoth.lean). The first equality compares the threshold functions. The second compares the published proposition with the type of the internal theorem. The proof itself is supplied by that theorem. In contrast, the [Dedekind compositum argument](project-zeros/DedekindConjectureE.lean) also proves a transport result by matching ideals of each norm across a ring equivalence.

The [rational abc walkthrough](../RATIONAL_ABC.md) follows the argument beyond the entry. The separate [teaching proof](../RationalAbc.lean) exposes the remaining hypotheses of that reconstruction.

## Checking an entry

To check [rational abc](project-11/AbcInequalityRationals.lean), run this from the repository root.

```sh
python3 scripts/verify_entry.py project-11 AbcInequalityRationals
```

The [target table](../data/entry-targets.tsv) lists the two theorem names and the exact conclusion for every entry. For a multipart result, use the name of the individual entry, including its suffix. For instance, `FueterPolyaConjectureB` proves the rational case. Its theorem about the full conjecture takes the integer case as a hypothesis.

The [checker](../scripts/verify_entry.py) follows the imports back to the archive hashes, verifies the unchanged public statement and builds the renamed wrapper. It checks the entry separately using only its own imports. For both proofs Lean compares the type of the named theorem to the public claim and rejects dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. This includes a check that each theorem is declared in the expected file. The mathematical interpretation of the definitions still needs review.

An entry can require thousands of modules. Read the [build notes](../Edition/README.md) first. The repository's ordinary Python checks validate the target inventory. They do not run these Lean builds.

| Published target | Project | Original module |
| --- | --- | --- |
| [AbcInequalityFields.Statement](project-13/AbcInequalityFields.lean) | project-13 | `Statements.AbcInequalityFieldsProved` |
| [AbcInequalityRationals.Statement](project-11/AbcInequalityRationals.lean) | project-11 | `Statements.AbcInequalityRationalsProved` |
| [AbcInequalityRelative.AllDegrees](project-02/AbcInequalityRelativeB.lean) | project-02 | `Statements.AbcInequalityRelativeProvedB` |
| [AbcInequalityRelative.RelativeForm](project-13/AbcInequalityRelativeA.lean) | project-13 | `Statements.AbcInequalityRelativeProvedA` |
| [ArtinHolomorphy.Statement](project-zeros/ArtinHolomorphy.lean) | project-zeros | `Statements.ArtinHolomorphyProved` |
| [BogomolovMiyaokaYau.Statement](project-02/BogomolovMiyaokaYau.lean) | project-02 | `Statements.BogomolovMiyaokaYauProved` |
| [BombieriLangConjecture.BombieriLangBound](project-05/BombieriLangConjectureA.lean) | project-05 | `Statements.BombieriLangConjectureProvedA` |
| [BombieriLangConjecture.LangVojtaFiniteness](project-01/BombieriLangConjectureB.lean) | project-01 | `Statements.BombieriLangConjectureProvedB` |
| [BombieriLangHeights.ExplicitlyComputed](project-09/BombieriLangHeightsD.lean) | project-09 | `Statements.BombieriLangHeightsProvedD` |
| [BombieriLangHeights.FromEquations](project-04/BombieriLangHeightsA.lean) | project-04 | `Statements.BombieriLangHeightsProvedA` |
| [BombieriLangHeights.WithForms](project-05/BombieriLangHeightsC.lean) | project-05 | `Statements.BombieriLangHeightsProvedC` |
| [BombieriLangHypersurface.Statement](project-04/BombieriLangHypersurface.lean) | project-04 | `Statements.BombieriLangHypersurfaceProved` |
| [ClassGroupsAndFields.Statement](project-11/ClassGroupsAndFields.lean) | project-11 | `Statements.ClassGroupsAndFieldsProved` |
| [DedekindConjecture.Compositum](project-zeros/DedekindConjectureE.lean) | project-zeros | `Statements.DedekindConjectureProvedE` |
| [DedekindConjecture.Quotient](project-zeros/DedekindConjectureC.lean) | project-zeros | `Statements.DedekindConjectureProvedC` |
| [EffectiveFaltings.Statement](project-02/EffectiveFaltings.lean) | project-02 | `Statements.EffectiveFaltingsProved` |
| [EffectiveFaltingsCosets.Statement](project-05/EffectiveFaltingsCosets.lean) | project-05 | `Statements.EffectiveFaltingsCosetsProved` |
| [EffectiveMordell.Statement](project-03/EffectiveMordell.lean) | project-03 | `Statements.EffectiveMordellProved` |
| [EffectiveMordellSharp.AllDegrees](project-06/EffectiveMordellSharpB.lean) | project-06 | `Statements.EffectiveMordellSharpProvedB` |
| [EffectiveMordellSharp.Special](project-03/EffectiveMordellSharpA.lean) | project-03 | `Statements.EffectiveMordellSharpProvedA` |
| [EffectiveRidout.Statement](project-03/EffectiveRidout.lean) | project-03 | `Statements.EffectiveRidoutProved` |
| [EffectiveRoth.Statement](project-11/EffectiveRoth.lean) | project-11 | `Statements.EffectiveRothProved` |
| [EffectiveShafarevich.Statement](project-02/EffectiveShafarevich.lean) | project-02 | `Statements.EffectiveShafarevichProved` |
| [EffectiveSubspace.Statement](project-11/EffectiveSubspace.lean) | project-11 | `Statements.EffectiveSubspaceProved` |
| [ErdosSzemeredi.Statement](project-03/ErdosSzemeredi.lean) | project-03 | `Statements.ErdosSzemerediProved` |
| [ExtendedRiemannHypothesis.Statement](project-zeros/ExtendedRiemannHypothesisB.lean) | project-zeros | `Statements.ExtendedRiemannHypothesisProvedB` |
| [FourTermEquation.Bound](project-12/FourTermEquationA.lean) | project-12 | `Statements.FourTermEquationProvedA` |
| [FueterPolyaConjecture.IntegerStatement](project-07/FueterPolyaConjectureA.lean) | project-07 | `Statements.FueterPolyaConjectureProvedA` |
| [FueterPolyaConjecture.RationalCase](project-05/FueterPolyaConjectureB.lean) | project-05 | `Statements.FueterPolyaConjectureProvedB` |
| [FueterPolyaExplicit.Statement](project-03/FueterPolyaExplicit.lean) | project-03 | `Statements.FueterPolyaExplicitProved` |
| [HeightConjecture.Statement](project-03/HeightConjecture.lean) | project-03 | `Statements.HeightConjectureProved` |
| [LangSilvermanConjecture.Statement](project-01/LangSilvermanConjecture.lean) | project-01 | `Statements.LangSilvermanConjectureProved` |
| [MordellPlaneCurves.Statement](project-11/MordellPlaneCurves.lean) | project-11 | `Statements.MordellPlaneCurvesProved` |
| [PolynomialValues.FewValues](project-07/PolynomialValuesA.lean) | project-07 | `Statements.PolynomialValuesProvedA` |
| [PolynomialValues.Sectors](project-07/PolynomialValuesB.lean) | project-07 | `Statements.PolynomialValuesProvedB` |
| [SerreUniformityQuestion.LargeImageAbove](project-06/SerreUniformityQuestionWA.lean) | project-06 | `Statements.SerreUniformityQuestionProvedWA` |
| [SerreUniformityQuestion.SerreUniformityRatAbove](project-07/SerreUniformityQuestionWD.lean) | project-07 | `Statements.SerreUniformityQuestionProvedWD` |
| [SerreUniformityQuestion.SerreUniformity](project-08/SerreUniformityQuestionWC.lean) | project-08 | `Statements.SerreUniformityQuestionProvedWC` |
| [SerreUniformityQuestion.StrongUniformity](project-04/SerreUniformityQuestionWB.lean) | project-04 | `Statements.SerreUniformityQuestionProvedWB` |
| [ShafarevichVarieties.Hypersurfaces](project-01/ShafarevichVarietiesA.lean) | project-01 | `Statements.ShafarevichVarietiesProvedA` |
| [ShafarevichVarieties.Varieties](project-01/ShafarevichVarietiesB.lean) | project-01 | `Statements.ShafarevichVarietiesProvedB` |
| [SharpMordellConjecture.Statement](project-02/SharpMordellConjecture.lean) | project-02 | `Statements.SharpMordellConjectureProved` |
| [SkolemPositivity.Statement](project-03/SkolemPositivity.lean) | project-03 | `Statements.SkolemPositivityProved` |
| [SkolemProblem.Statement](project-03/SkolemProblem.lean) | project-03 | `Statements.SkolemProblemProved` |
| [SzpiroConjecture.OverField](project-05/SzpiroConjectureA.lean) | project-05 | `Statements.SzpiroConjectureProvedA` |
| [SzpiroConjecture.OverRationals](project-10/SzpiroConjectureB.lean) | project-10 | `Statements.SzpiroConjectureProvedB` |
| [SzpiroConjectureSharp.OverField](project-01/SzpiroConjectureSharpF.lean) | project-01 | `Statements.SzpiroConjectureSharpProvedF` |
| [SzpiroConjectureSharp.OverRationals](project-10/SzpiroConjectureSharpQ.lean) | project-10 | `Statements.SzpiroConjectureSharpProvedQ` |
| [TorsionConjecture.Statement](project-01/TorsionConjecture.lean) | project-01 | `Statements.TorsionConjectureProved` |
| [UniformBombieriLang.Statement](project-04/UniformBombieriLang.lean) | project-04 | `Statements.UniformBombieriLangProved` |
| [UniformMordellCount.Statement](project-08/UniformMordellCount.lean) | project-08 | `Statements.UniformMordellCountProved` |
| [UniformMordellCountSharp.Count](project-03/UniformMordellCountSharpC.lean) | project-03 | `Statements.UniformMordellCountSharpProvedC` |
| [UniformMordellCountSharp.Model](project-08/UniformMordellCountSharpM.lean) | project-08 | `Statements.UniformMordellCountSharpProvedM` |
| [VojtaConjecture.Statement](project-06/VojtaConjecture.lean) | project-06 | `Statements.VojtaConjectureProved` |
| [ZilberPinkConjecture.Statement](project-zilber-pink/ZilberPinkConjectureC.lean) | project-zilber-pink | `Statements.ZilberPinkConjectureProvedC` |
| [ZilberPinkHeights.Statement](project-zilber-pink/ZilberPinkHeightsC.lean) | project-zilber-pink | `Statements.ZilberPinkHeightsProvedC` |
