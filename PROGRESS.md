# Source coverage

The goal is a readable counterpart for **every Lean file** in the [14 source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html), including helpers and build entry points. Scope is tracked per original path. A translation can cover several modules, and a long module can split into several lessons.

| Scope | Files | Lines |
| --- | ---: | ---: |
| All archived Lean source | 100,481 | 14,588,931 |
| Reachable from the 56 proof entry points | 100,327 | 14,577,554 |
| Outside those import trees | 154 | 11,377 |

There are **39,600 distinct file contents** by SHA-256. The [compressed inventory](data/source-files.tsv.gz) lists each project, module, archive, newline count and file digest. To locate a file and all its identical copies, run `python3 scripts/inventory.py --copies project-11 P.M06157` from the repository root. Use Python 3.11 or later. Recreate the index from local archives with `python3 scripts/inventory.py --rebuild ARCHIVE_DIR`. The script verifies the hashes before reading each archive.

## Drafts covering entire source passages

There are **79 whole-file drafts**. The [56 entry files](EntryPoints/) show how published targets connect to their imported results. The following **23** project 11 files have reading drafts for every declaration. This conservative count excludes partial translations, generalized arguments and duplicates in other projects. **No file has been marked checked.** For that status we require a build, a comparison against the original declarations and a review of the explanation.

| Original module | Reading edition |
| --- | --- |
| P.M02305 | [Assembling the local estimate](Integration/LocalEstimate.lean) |
| P.M03901 | [Terminal contradiction](Integration/Contradiction.lean) |
| P.M06157 | [Height estimates](RationalAbc/Height.lean) |
| P.M10113 | [First-stage membership](Integration/FirstStage.lean) |
| P.M12122 | [Harmonic estimate](RationalAbc/Harmonic.lean) |
| P.M12917 | [Factor membership by Taylor expansion](Integration/FactorMembership.lean) |
| P.M34862 | [Second-stage membership](Integration/SecondStage.lean) |
| P.M36453 | [Witt coordinate polynomials](Integration/WittCoordinates.lean) |
| P.M41035 | [Weights under substitution](Integration/SubstitutionWeights.lean) |
| P.M41697 | [Definitions of both stages](Integration/Predicates.lean) |
| P.M53227 | [Weighted point from a small radical](Integration/PointWeights.lean) |
| P.M56484 | [Vanishing and prime selection](Integration/Vanishing.lean) |
| P.M58480 | [Size bound](RationalAbc/Size.lean) |
| P.M58921 | [Certificate construction](Integration/Construction.lean) |
| P.M59357 | [Admissibility](RationalAbc/Parameters.lean) |
| P.M63695 | [Factorization by prime exponents](RationalAbc/Factorization.lean) |
| P.M65465 | [Transfer of weights](Integration/WeightTransfer.lean) |
| P.M74499 | [Growth](RationalAbc/Growth.lean) and [explicit cutoff](RationalAbc/Cutoff.lean) |
| P.M77181 | [Logarithmic gap](RationalAbc/LogGap.lean) |
| P.M77618 | [Witt coordinate substitution](Integration/CoordinateSubstitution.lean) |
| P.M86911 | [Cutoff reduction](RationalAbc/Reduction.lean) |
| P.M94397 | [Polynomial degree and coefficients](Integration/PolynomialBounds.lean) |
| P.M98521 | [Lifts](Integration/Lifts.lean) |

## Reuse across projects

The last column counts paths whose contents are byte-identical to a file in the 2,511-module rational abc import tree. It measures possible reuse. Imports and notation must still be checked in each project.

| Project | Lean files | Matches in rational abc |
| --- | ---: | ---: |
| [project-01](https://math.mit.edu/~drew/alpoge-anon-claude/project-01/index.html) | 13,129 | 2,148 |
| [project-02](https://math.mit.edu/~drew/alpoge-anon-claude/project-02/index.html) | 11,459 | 2,148 |
| [project-03](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html) | 8,043 | 2,148 |
| [project-04](https://math.mit.edu/~drew/alpoge-anon-claude/project-04/index.html) | 7,806 | 2,148 |
| [project-05](https://math.mit.edu/~drew/alpoge-anon-claude/project-05/index.html) | 7,093 | 2,148 |
| [project-06](https://math.mit.edu/~drew/alpoge-anon-claude/project-06/index.html) | 6,154 | 2,148 |
| [project-07](https://math.mit.edu/~drew/alpoge-anon-claude/project-07/index.html) | 4,787 | 2,148 |
| [project-08](https://math.mit.edu/~drew/alpoge-anon-claude/project-08/index.html) | 4,667 | 2,148 |
| [project-09](https://math.mit.edu/~drew/alpoge-anon-claude/project-09/index.html) | 4,236 | 2,059 |
| [project-10](https://math.mit.edu/~drew/alpoge-anon-claude/project-10/index.html) | 4,077 | 2,148 |
| [project-11](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html) | 3,435 | 2,511 |
| [project-12](https://math.mit.edu/~drew/alpoge-anon-claude/project-12/index.html) | 3,283 | 2,059 |
| [project-13](https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html) | 3,176 | 2,063 |
| [project-zeros](https://math.mit.edu/~drew/alpoge-anon-claude/project-zeros/index.html) | 6,525 | 71 |
| [project-zilber-pink](https://math.mit.edu/~drew/alpoge-anon-claude/project-zilber-pink/index.html) | 12,611 | 160 |

## Published statements

A statement can have multiple [proof entry points](data/targets.tsv). The table tracks standalone proof work separately from the [entry files](EntryPoints/). A checked result requires the complete readable proof to compile against the published statement with its dependencies and axioms reviewed.

| Public statement | Project numbers or names | Reading edition |
| --- | --- | --- |
| AbcInequalityFields | 13 | Open |
| AbcInequalityRationals | 11 | [Conditional draft](RationalAbc.lean) |
| AbcInequalityRelative | 02, 13 | Open |
| ArtinHolomorphy | zeros | Open |
| BogomolovMiyaokaYau | 02 | Open |
| BombieriLangConjecture | 01, 05 | Open |
| BombieriLangHeights | 04, 05, 09 | Open |
| BombieriLangHypersurface | 04 | Open |
| ClassGroupsAndFields | 11 | Open |
| DedekindConjecture | zeros | Open |
| EffectiveFaltings | 02 | Open |
| EffectiveFaltingsCosets | 05 | Open |
| EffectiveMordell | 03 | Open |
| EffectiveMordellSharp | 03, 06 | Open |
| EffectiveRidout | 03 | Open |
| EffectiveRoth | 11 | Open |
| EffectiveShafarevich | 02 | Open |
| EffectiveSubspace | 11 | Open |
| ErdosSzemeredi | 03 | Open |
| ExtendedRiemannHypothesis | zeros | Open |
| FourTermEquation | 12 | Open |
| FueterPolyaConjecture | 05, 07 | Open |
| FueterPolyaExplicit | 03 | Open |
| HeightConjecture | 03 | Open |
| LangSilvermanConjecture | 01 | Open |
| MordellPlaneCurves | 11 | Open |
| PolynomialValues | 07 | Open |
| SerreUniformityQuestion | 04, 06, 07, 08 | Open |
| ShafarevichVarieties | 01 | Open |
| SharpMordellConjecture | 02 | Open |
| SkolemPositivity | 03 | Open |
| SkolemProblem | 03 | Open |
| SzpiroConjecture | 05, 10 | Open |
| SzpiroConjectureSharp | 01, 10 | Open |
| TorsionConjecture | 01 | Open |
| UniformBombieriLang | 04 | Open |
| UniformMordellCount | 08 | Open |
| UniformMordellCountSharp | 03, 08 | Open |
| VojtaConjecture | 06 | Open |
| ZilberPinkConjecture | zilber-pink | Open |
| ZilberPinkHeights | zilber-pink | Open |
