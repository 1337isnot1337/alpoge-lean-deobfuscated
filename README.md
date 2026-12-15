# Alpöge’s Lean proofs, deobfuscated

**Work in progress.** This independent reading edition gives the [Alpöge–Anonymous–Claude proofs](https://math.mit.edu/~drew/alpoge-anon-claude/) descriptive names and explains the arguments behind them. You can trace each renamed file back to the original Lean source.

[Read rational abc](RATIONAL_ABC.md) · [Explore all 41 statements](Guides/README.md) · [Run a short proof](EXAMPLES.md) · [Contribute](CONTRIBUTING.md)

## What has Lean checked?

**Entry checks** · **11 of 41 statements** checked in full · [14 of 56 entries](EntryPoints/README.md#results)

![Published statements with every part checked](.github/statement-progress.svg)

Some statements have several parts. We count a statement only when **every part** builds, matches the published type and passes the axiom check. [See the results by statement](EntryPoints/README.md#results).

**Lean builds** · [11,533 of 44,128 library modules](Edition/README.md#lean-build-records) compiled with their renamed imports (26.14%). [See each proof](Edition/STATUS.md#proofs)

![Renamed proof library compiled with Lean](.github/edition-progress.svg)

**[Teaching progress](PROGRESS.md#teaching-translations-by-source-module)** · 674 whole-file translations · [632 checked translations](VERIFICATION.md) · 42 drafts remaining

![Checked teaching translations](.github/teaching-progress.svg)

The library contains the renamed source. Teaching translations explain selected arguments in smaller steps. A checked translation can still have explicit hypotheses. The [verification log](VERIFICATION.md) lists what each check covers.

<details>
<summary>Source coverage and how the counts work</summary>

<!-- edition-coverage -->
**[Proof library drafts](Edition/)** · 100,481 of 100,481 original paths (100.00%) · 44,128 reading modules · 282,394 proposed names

Coverage measures byte-for-byte source recovery. It includes the 41 unchanged statement files. Lean checks and mathematical review are tracked separately.
<!-- /edition-coverage -->

The 14 [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) contain 15 projects. Many files occur in several projects. The inventory has 39,600 distinct file contents. [How to restore a file](Edition/README.md#look-up-an-original-module) · [How to read the counts](Edition/README.md#how-to-read-the-counts)

[MIT’s checks](https://math.mit.edu/~drew/alpoge-anon-claude/) cover the original proofs. The checks above apply to this edition. Lean can verify a theorem’s type and proof. Judging whether a name or explanation captures the intended mathematics still takes human review.

</details>

## Rational abc progress

The original proof ends with these two lines in [project 11](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#AbcInequalityRationalsProved).

```lean
theorem w072955.w765667 : AbcInequalityRationals.Statement :=
  w439130.w398142
```

The [same lines in the reading edition](Edition/Statements/AbcInequalityRationalsProved.lean#L21-L22) point to a theorem you can follow by name.

```lean
theorem AbcProof.published_result : AbcInequalityRationals.Statement :=
  ArithmeticCore.rational_abc
```

**The renamed proof passed Lean.** All 2,511 modules in its import tree compiled. The [entry check](EntryPoints/project-11/AbcInequalityRationals.lean) matches the published statement and finds only `propext`, `Classical.choice` and `Quot.sound`.

Follow [`rational_abc`](Edition/P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean#L56) one step further. The proof takes the first half of [a pair of inequalities](Edition/P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean#L30). The first bounds $c$ in terms of the distinct primes dividing $abc$. The second bounds a logarithmic gap. [See why the same cutoff works for both](RATIONAL_ABC.md#1-one-cutoff-two-estimates).

**The teaching proof** uses [one prime-selection theorem for abc, Roth and the Subspace Theorem](Notes/SharedSelection/README.md). Lean checked all three conclusions using selection from the renamed library. [Four equalities](Notes/SharedSelection/Check.lean#L33-L45) connect the definitions.

**Standalone teaching draft** · 8 of 10 milestones checked in Lean

![Eight of ten rational abc milestones checked in Lean](.github/abc-progress.svg)

The [standalone proof](RationalAbc.lean#L429-L433) still assumes uniform prime selection. The remaining work is to prove that estimate inside the teaching version and check the result against the published statement. The milestones differ greatly in size.

[See all ten steps](RATIONAL_ABC_NOTES.md#standalone-teaching-draft) · [Try the example $1+8=9$](RATIONAL_ABC_NOTES.md#where-does-the-exponent-come-from) · [Trace the original modules](RATIONAL_ABC_NOTES.md#follow-the-source)

## Read another argument

| Question | Where to start |
| --- | --- |
| How can a prime rule out a rational approximation? | [Effective Roth](EffectiveRoth/README.md) |
| How does the Subspace Theorem use an auxiliary polynomial? | [Effective Subspace](EffectiveSubspace/Assembly.lean#L569-L603) |
| Why are there two cutoffs for plane curves? | [Effective Mordell](MordellPlaneCurves/README.md#why-two-cutoffs-matter) |
| How do bounds for number fields control a single discriminant? | [Class groups and fields](ClassGroupsAndFields.lean) |
| What does rational abc imply about elliptic curves? | [A Szpiro estimate](SzpiroRationals/README.md#use-the-published-abc-proof) |

## Contribute

Pick [an open issue](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues) or a passage from the [proof guides](Guides/README.md). A useful first change is to give one definition a better name and explain how the next lemma uses it. Include the project, module, source lines and checks you ran. [Contributor guide](CONTRIBUTING.md)

To look up a name from the original proof without building Lean, run this from the repository root.

```sh
python3 scripts/inventory.py --name w398142
```

## Follow the source

[Proof entry points](data/targets.tsv) · [Name correspondences](data/names.tsv) · [Name evidence](data/name-evidence.tsv) · [Archive checksums](data/tarballs.sha256)

<details>
<summary>Rational abc source indexes</summary>

- [Project 11 import tree](data/rational-abc-imports.tsv) lists every import in the renamed abc proof.
- [Weighted-count index](data/weighted-count.tsv) maps 460 declarations in 47 project 11 modules to reading names, files and lines. [Reproduce the comparison](CONTRIBUTING.md#report-what-you-checked).
- The [optional integration draft](Integration/) uses 2,334 upstream modules. Its full build is still pending.

</details>

## License

Original contributions to the reading edition are licensed under [Apache-2.0](LICENSE). The [upstream source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) retains its own terms. See [NOTICE](NOTICE) for attribution and scope.

<details>
<summary>Credit and citation</summary>

The original proofs are credited to Alpöge–Anonymous–Claude. Andrew Sutherland published the verification records at MIT. GPT Astra and Cinna Davis prepared this reading edition.

If you use this edition, please credit its authors and cite [itsdavis.com](https://itsdavis.com/) and [this repository](https://github.com/1337isnot1337/alpoge-lean-deobfuscated), ideally linking the exact revision and declaration you used. For mathematical claims, cite the [original proofs](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the relevant [verification record](https://math.mit.edu/~drew/alpoge-anon-claude/). For author context, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>
