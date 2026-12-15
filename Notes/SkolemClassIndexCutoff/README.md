# Why can neither kind of late zero survive?

After fixing a residue class, a Skolem recurrence is written as an
exponential-polynomial sum with no identically zero coefficient
polynomials. Write $m$ for the index **within that class**, $N$ for
the recurrence order, $M$ for the input height bound, and
`R = zeroThreshold N M` for the coefficient house bound. For a nonempty
grouped sum, the [proof](Proof.lean) rules out a zero with
`levelBound A C N M < m` in two ways:

1. If every coefficient evaluation vanishes, the first nonzero
   polynomial has integer root $m$. Its [Cauchy bound](IntegerRootFromConjugateCoefficients.lean)
   follows by choosing a conjugate where its integral leading
   coefficient has norm at least one. This gives
   $m\le R+1\le\texttt{levelBound}$; the extra term in the cutoff is
   nonnegative, regardless of the functions $A$ and $C$.
2. If some coefficient evaluation is nonzero, the given $A$ bounds
   the index of the vanishing exponential sum. The [height estimate](FormHeightFromIntegralHouseBounds.lean)
   uses a padded leading one to make the finite-place product one;
   the infinite-place product is bounded before taking the normalized
   logarithm. The [second branch](NonzeroEvaluationCutoff.lean) budgets
   the heights of the grouped bases and coefficient polynomials
   separately. The $C$ estimate uses the original generating roots.
   Each needed $A$ or $C$ entry lies in its rectangular sum, so
   the proof needs no monotonicity of either function.

The exact `ExponentialPolynomialZeroBounds A` and
`GeneratorDiscriminantBounds C` remain hypotheses. Only their validity,
not their computability, is used here. The discriminant predicate and
height data are shared with the
[cubic discriminant example](../CubicDiscriminantBound/README.md).
The chapter does not group the roots, handle the empty group, prove
arithmetic validity of $A$, or derive the full sequence cutoff or
decidability. For those later steps and their assumptions, see the
[Skolem zero-set route](../../SkolemZero/ReadableZeroSetRoute.md).

| Archive passage (project 03) | Teaching proof |
| --- | --- |
| [P.M97121:10–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M97121.lean#L10-L20), `w640553`, and [P.M97121:22–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M97121.lean#L22-L49), `w708533` | `existsConjugateNormAtLeastOne`, `integerRootAbsLeOfConjugateCoefficientBound` |
| [P.M55551:10–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55551.lean#L10-L14), `w439816`; [P.M55551:16–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55551.lean#L16-L60), `w343847`; [P.M55551:63–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55551.lean#L63-L68), `w275519` | `finitePlaceLeOneOfIntegral`, `formHeightLeLogOfPlaceBounds`, `formHeightLeLogOfIntegralHouseBound` |
| [P.M28172:18–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28172.lean#L18-L23), `w633393` | `entryLeRectangularSum` |
| [P.M28172:46–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28172.lean#L46-L54) and [P.M28172:55–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28172.lean#L55-L86), the cases of `w366719` | `allEvaluationsVanishContradictsLateIndex`, `nonzeroEvaluationContradictsLateZero` |
| [P.M28172:46–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28172.lean#L46-L86), both cases together | `lateZeroImpossibleForNonemptyGroupedForm` |

The [statement data](StatementData.lean) use the torsion bound in
[P.M37901:68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M37901.lean#L68-L68), the evaluation formula and cutoff constants in
[P.M40951:17–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M40951.lean#L17-L21) and [P.M40951:26–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M40951.lean#L26-L43), and the form height estimate in
[P.M75280:77–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M75280.lean#L77-L79). The hypothesis on $A$ comes from [P.M44426:86–96](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44426.lean#L86-L96)
and [P.M44426:99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44426.lean#L99-L99). The [shared discriminant predicate](../CubicDiscriminantBound/StatementData.lean)
supplies the hypothesis on $C$ from [P.M44426:139–141](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44426.lean#L139-L141) and [P.M44426:144](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44426.lean#L144-L144).

The local proof takes $1 \le R$ as an explicit input. In the enclosing
proof, a nonempty group forces $N > 0$, and the factorial bound in
[P.M28172:40–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28172.lean#L40-L45) gives this inequality before the case split.

These passages compare the local residue-class argument of `w366719`,
not the type of the entire enclosing recurrence theorem.

## Replay

From the repository root with its pinned Lean and Mathlib:

```sh
python3 scripts/check_examples.py Notes/SkolemClassIndexCutoff --plan
lake env python3 scripts/check_examples.py Notes/SkolemClassIndexCutoff
```

[Check.lean](Check.lean) compiles and audits nine teaching proofs for
standard axioms. The stock example fingerprint covers this teaching
check, not the exact archive comparison.

Run the exact comparison separately:

```sh
python3 Notes/SkolemClassIndexCutoff/Replay/verify_archive.py --plan
lake env python3 Notes/SkolemClassIndexCutoff/Replay/verify_archive.py --fetch
```

[CheckArchive.lean](Replay/CheckArchive.lean) compares 21 definition
types and values and nine full proof types, verifies the axiom sets,
and checks that the teaching proofs use the stated steps rather
than their comparators. For each single branch, the opposite case
is closed using the explicit case hypothesis; the joint comparison
replays both cases with the original root and height proofs supplied.

The [script](Replay/verify_archive.py) verifies the byte size, Git
blob and SHA-256 of eight entire source files, fills the 16 slots
in the [authored replay recipe](Replay/OriginalPassages.recipe), then
compiles the resulting comparator only in a temporary directory.
Pass `--archive-dir PATH` for the official parts 4 and 5, or
`--source-dir PATH` for the unpacked project's `src/P` directory,
instead of `--fetch`. Add `--verify-only` to authenticate and
generate the comparator in memory without Lean. The original source
is credited to Levent Alpöge, Anonymous and Claude and remains
subject to its original terms. No literal archive fixture is included
in the teaching example.
