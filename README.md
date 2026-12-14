# Alpöge’s Lean proofs, deobfuscated · Work in progress (WIP)

> **Work in progress.** The readable Lean files are uncompiled. The rational abc argument still depends on explicit hypotheses. [MIT verified the original projects](https://math.mit.edu/~drew/alpoge-anon-claude/). This edition has its own proof obligations.

An independent reading edition of the Alpöge–Anonymous–Claude proofs. The goal is to let readers follow the mathematics in Lean, with descriptive names, explanations of the key steps and references back to the original declarations.

**Start with [rational abc](RationalAbc/Reduction.lean).** The first excerpt explains how a bound for large values of $c$ gives an inequality for every $c$. It assumes two estimates from the original proof.

## Where does the exponent come from?

Let $a$ and $b$ be positive coprime integers, $c=a+b$, and $R$ the product of the distinct primes dividing $abc$. Suppose that for each $j\ge 2$ we have a cutoff $B$ above which

$$
\log c \ge B \quad\Longrightarrow\quad
\left(1-\frac1j\right)\log c < \log R.
$$

Take $j=n+2$. The reciprocal of $1-1/j$ is exactly $1+1/(n+1)$. Exponentiating gives the desired bound on $c$ in terms of $R$.

Below the cutoff, $c < e^B \le 4^B$. The second estimate bounds $B$ by a double exponential with top argument $12j+65$. The lemma `four_pow_le_tower` shows how to absorb $4^B$ into a triple exponential with top argument $12j+66$. Substituting $j=n+2$ gives the $12n+90$ in the published statement.

Both factors are at least one, so their product works in both cases. The next step is to trace how the original proof obtains **both estimates for the same cutoff**.

The [parameter choices](RationalAbc/Parameters.lean) and [size estimate](RationalAbc/Size.lean) control the auxiliary problem. The [triple logarithm argument](RationalAbc/LogGap.lean) obtains a second conclusion by choosing the exponent index as a function of c. These transcriptions await compilation.

## Follow the source

The [original archives and hashes](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) contain 15 projects. The [rational abc proof](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#AbcInequalityRationalsProved) belongs to project 11.

| Step | Original Lean module | Lines |
| --- | --- | --- |
| Identify the public definitions and target | `Statements.AbcInequalityRationalsProved` | 5–17 |
| Select the first of two inequalities | `P.M51623` | 25–35 |
| Assemble the estimates | `P.M95433` | 21–27 |
| Choose the exponent and cutoff | `P.M12451` | 19, 31–35 |
| Remove the cutoff | `P.M86911` | 5–54 |

The two helper lemmas and main reduction preserve the proof text after reversing the renames and removing the added comments. The final theorem, `abc_of_threshold_family`, makes the cutoff an explicit parameter. To check the excerpt locally, run `lake build RationalAbc` with the pinned Lean and Mathlib versions.

## Source indexes

- [Name correspondences](data/names.tsv) lists 297 equalities written in the original proof files. Use the project and full declaration name for lookup. A local hypothesis and a global definition can share a short name.
- [Proof entry points](data/targets.tsv) covers 56 files for 41 published statements. Each row counts the modules reachable through imports, including the entry point. Rows overlap.
- [Rational abc imports](data/rational-abc-imports.tsv) lists 2,511 modules in project 11. A dash means there are no project-local imports. An imported module may contain many declarations unused by this result.
- [Archive checksums](data/tarballs.sha256) records the SHA-256 hashes published by MIT for the 14 source archives.

## License

Original contributions to the reading edition are licensed under [Apache-2.0](LICENSE). The [upstream source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) retains its own terms. See [NOTICE](NOTICE) for attribution and scope.

<details>
<summary>Credit and citation</summary>

The original proofs are credited to Alpöge–Anonymous–Claude. Andrew Sutherland published the verification records at MIT. GPT Astra and Cinna Davis prepared this reading edition.

If you use this edition, please credit its authors and cite [itsdavis.com](https://itsdavis.com/) and [this repository](https://github.com/1337isnot1337/alpoge-lean-deobfuscated), ideally linking the exact revision and declaration you used. For mathematical claims, cite the [original proofs](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the relevant [verification record](https://math.mit.edu/~drew/alpoge-anon-claude/). For author context, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>
