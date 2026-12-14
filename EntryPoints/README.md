# How published statements connect to the proof library

These are uncompiled reading drafts of 18 original entry files. Each file keeps its upstream imports. The numbered names are concentrated in the opening alias list so the proof body can refer to the mathematical objects by name.

Start with [Effective Roth](project-11/EffectiveRoth.lean). The first equality compares the threshold functions. The second compares the published proposition with the type of the internal theorem. The proof itself is supplied by that theorem. In contrast, the [Dedekind compositum argument](project-zeros/DedekindConjectureE.lean) also proves a transport result by matching ideals of each norm across a ring equivalence.

An entry file explains how a proof is presented to a reader of the public statement. Its imported mathematics can still be opaque. [Rational abc](../RationalAbc.lean) is the first result with a separate standalone reading edition under development.

To check one file, use the environment of the **matching original project**. The same short module name can have a different meaning in another project. These files are outside the standalone Lake target.

| Published target | Project | Original module |
| --- | --- | --- |
| [AbcInequalityRationals.Statement](project-11/AbcInequalityRationals.lean) | project-11 | `Statements.AbcInequalityRationalsProved` |
| [AbcInequalityRelative.RelativeForm](project-13/AbcInequalityRelativeA.lean) | project-13 | `Statements.AbcInequalityRelativeProvedA` |
| [AbcInequalityRelative.AllDegrees](project-02/AbcInequalityRelativeB.lean) | project-02 | `Statements.AbcInequalityRelativeProvedB` |
| [ArtinHolomorphy.Statement](project-zeros/ArtinHolomorphy.lean) | project-zeros | `Statements.ArtinHolomorphyProved` |
| [ClassGroupsAndFields.Statement](project-11/ClassGroupsAndFields.lean) | project-11 | `Statements.ClassGroupsAndFieldsProved` |
| [DedekindConjecture.Quotient](project-zeros/DedekindConjectureC.lean) | project-zeros | `Statements.DedekindConjectureProvedC` |
| [DedekindConjecture.Compositum](project-zeros/DedekindConjectureE.lean) | project-zeros | `Statements.DedekindConjectureProvedE` |
| [EffectiveMordellSharp.Special](project-03/EffectiveMordellSharpA.lean) | project-03 | `Statements.EffectiveMordellSharpProvedA` |
| [EffectiveMordellSharp.AllDegrees](project-06/EffectiveMordellSharpB.lean) | project-06 | `Statements.EffectiveMordellSharpProvedB` |
| [EffectiveRidout.Statement](project-03/EffectiveRidout.lean) | project-03 | `Statements.EffectiveRidoutProved` |
| [EffectiveRoth.Statement](project-11/EffectiveRoth.lean) | project-11 | `Statements.EffectiveRothProved` |
| [EffectiveSubspace.Statement](project-11/EffectiveSubspace.lean) | project-11 | `Statements.EffectiveSubspaceProved` |
| [ExtendedRiemannHypothesis.Statement](project-zeros/ExtendedRiemannHypothesisB.lean) | project-zeros | `Statements.ExtendedRiemannHypothesisProvedB` |
| [FourTermEquation.Bound](project-12/FourTermEquationA.lean) | project-12 | `Statements.FourTermEquationProvedA` |
| [FueterPolyaExplicit.Statement](project-03/FueterPolyaExplicit.lean) | project-03 | `Statements.FueterPolyaExplicitProved` |
| [MordellPlaneCurves.Statement](project-11/MordellPlaneCurves.lean) | project-11 | `Statements.MordellPlaneCurvesProved` |
| [PolynomialValues.FewValues](project-07/PolynomialValuesA.lean) | project-07 | `Statements.PolynomialValuesProvedA` |
| [PolynomialValues.Sectors](project-07/PolynomialValuesB.lean) | project-07 | `Statements.PolynomialValuesProvedB` |
