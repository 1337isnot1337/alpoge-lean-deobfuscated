# How published statements connect to the proof library

These are uncompiled reading drafts of all 56 original entry files across 41 statements. Each file keeps its upstream imports. The numbered names are concentrated in the opening alias list so the proof body can refer to the mathematical objects by name. A few numbered imports, field projections and root declarations still appear in the proofs to match the upstream API.

Start with [Effective Roth](project-11/EffectiveRoth.lean). The first equality compares the threshold functions. The second compares the published proposition with the type of the internal theorem. The proof itself is supplied by that theorem. In contrast, the [Dedekind compositum argument](project-zeros/DedekindConjectureE.lean) also proves a transport result by matching ideals of each norm across a ring equivalence.

An entry file explains how a proof is presented to a reader of the public statement. Its imported mathematics can still be opaque. [Rational abc](../RationalAbc.lean) is the first result with a separate standalone reading edition under development.

To check one file, use the environment of the **matching original project**. The same short module name can have a different meaning in another project. These files are outside the standalone Lake target.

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
