# Reading the proof library

Start with the [rational abc theorem](Statements/AbcInequalityRationalsProved.lean#L21-L22). The published proof calls `ArithmeticCore.rational_abc`, which takes [the first of two bounds](P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean#L56). The [joint proof](P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean#L30-L50) gives the precise list of inputs. [Follow them in order](../RATIONAL_ABC.md).

For other results, select **Read Lean** in the [proof table](STATUS.md#proofs). Each file preserves the release’s proof steps. The [entry checks](../EntryPoints/README.md#results) record which conclusions and assumptions have been checked against the release.

For a short chain from the final statement to the cutoff calculation, run

```sh
python3 scripts/routes.py --path project-11 Statements.AbcInequalityRationalsProved P.M12451
```

The result lists original modules next to their readable counterparts. Follow any other dependency by changing the last argument.

## Look up an original module

From the repository root, use Python 3.11 or newer.

```sh
python3 scripts/edition.py --find project-11 P.M75145
python3 scripts/edition.py --restore project-11 P.M75145
python3 scripts/edition.py --verify
```

The first command gives the path to the renamed module. The second reconstructs the original Lean file and checks its SHA-256 against the [inventory](../data/source-files.tsv.gz) before printing it. The third checks every module, including the version of each import. None of these commands downloads a source archive.

## Follow a source citation

To read project 11, `P.M51623`, line 29 in the [new notation](P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean), run

```sh
python3 scripts/edition.py --line project-11 P.M51623 29
```

The command checks the recovered SHA-256, prints the path and starting line, and shows the full passage. This one source line expands into several lines. Read the innermost application first. The coordinate substitution and its weight bound give factor membership. That supplies first-stage membership, then second-stage membership.

## Check one module in Lean

The optional Lake libraries share the source directory `Edition`. The default target stays on the standalone teaching draft. Use a Lake module target to pick up the compiler options of the original project. Running `lake env lean` on a file directly skips those library settings.

| Original sources | Lake library | Elaboration settings |
| --- | --- | --- |
| P, Statements and the main files of projects 01–13 | ReadingLibrary | Both implicit-variable options off, `maxSynthPendingDepth = 3` |
| Q | ReadingQ | Both implicit-variable options on |
| R and the Zilber–Pink main file | ReadingDefaults | Lean defaults |

The depth setting matters for typeclass inference. In [issue #45](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues/45), for example, Lean could choose different zero instances for the same endomorphism type. Small examples from that report elaborate with the original depth setting.

After installing the pinned Lean and Mathlib dependencies, start with a small module that imports only Mathlib.

```sh
lake build +P.Auxiliary.A.AntitoneIntegrableTail
```

The plus sign selects a module. To check the published rational abc theorem, the target is `+Statements.AbcInequalityRationalsProved`. That selects its full 2,511-module dependency tree. The [project roots](Roots/) have separate names. Results of builds are welcome in pull requests, including the first diagnostic on failure.

## How to read the counts

The 15 projects contain 100,481 paths and 39,600 distinct file contents. A file can have identical text in two projects and import different versions of a lemma. We share one reading module only when the original module name, file digest and all transitive imports agree. This gives 44,128 modules across the release. The 41 published statements are retained verbatim as comparison points.

The [module index](Index/) lists the original projects, old and new module names, layout changes and local name overrides. Layout records refer to one-based source lines. A triple of numbers records the line, old indentation and new indentation. A `b` triple records the line and indentation of a continuation added for readability. A `t` or `T` triple records the line and number of trailing spaces or tabs removed. An `n` triple restores omitted blank lines at the end of the file.

A record field and its local proof sometimes share an archive spelling. For
example, the two names in `matrixIs := hBDef` in the
[paired cap construction](P/ZeroEstimates/P/PairedCapsFromShiftedModels.lean)
both recover `w166854`. The left side must match the imported field. The
right side refers to a local hypothesis. Each reading name has a unique
inverse within the file. Lean checks that each name resolves in its own role.

Run `python3 scripts/edition.py` to see how many original lines the published modules wrap. A line split in three contributes one wrapped line and two continuation lines. The count includes each shared module once. In the first automated pass, Lean parsed 52,363 proposed line edits in matching syntax trees. Only edits that still matched the exact input bytes after renaming were applied. [The first published pass](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/commit/785fd7a2) contained 25,988 wrapped lines across 4,428 modules, including 13 lines already wrapped by hand. This syntax check does not establish that the proofs elaborate.

The [name tables](Names/) record the proposed readings for all 15 projects. The same short string can mean quite different things in separate proofs. A local override takes priority in its own file. The [evidence table](../data/name-evidence.tsv) records the smaller set of explicit comparisons.

## Lean build records

The [build table](../data/edition-builds.tsv) lists the renamed modules that have compiled successfully with all their imports. Each row binds the module name and source bytes to the exact versions of its dependencies, the Lean toolchain, the Lake configuration and the package manifest. A shared module counts once. The first records come from the rational abc dependency tree, using Lean directly with the options above and the pinned Mathlib objects.

To check a module and update the table, use its dotted reading name from the repository root.

```sh
python3 scripts/edition_builds.py --build P.Auxiliary.A.AntitoneIntegrableTail
```

The command uses Lake, checks recovery of the corresponding archive sources and records the modules in the requested import tree on success. After editing a dependency, run the command for any affected roots you want to verify again. If a build is outside your contribution, `python3 scripts/edition_builds.py --prune` drops stale records and updates the README count. Commit both changes.

Compilation checks that Lean accepts the files. [Checking a proof entry](../EntryPoints/README.md#checking-an-entry) also compares two theorem types with a published claim and audits both proofs for unexpected axioms. Review of the mathematical names and explanations is a separate step.

## What the checks establish

[Named argument checks](../data/argument-bindings.tsv) tie selected call sites to the declarations that bind their parameters. They use original line numbers, so changing an opening summary or wrapping a line leaves the references intact. A label in `(parameter := value)` must agree with the binder in the declaration even when the value has a different local name.

The reading edition preserves the proof text through reversible changes to names, imports and indentation. Opening comments summarize the mathematics. The verifier removes each summary, reverses the edits and compares the recovered bytes with the upstream digest. That catches dropped tactics, changes to constants and imports from the wrong project variant. It cannot tell whether a mathematical explanation is good or whether Lean will resolve a new name in the intended scope.

The names and summaries are machine-assisted proposals. Please [report mistakes or improve a passage](../CONTRIBUTING.md). The [build table](../data/edition-builds.tsv) records which modules have compiled with their current imports. The [proof table](STATUS.md#proofs) gives the counts by statement. [MIT’s checks](https://math.mit.edu/~drew/alpoge-anon-claude/) concern the original projects. Original proofs are credited to Alpöge, Anonymous and Claude. See the [license notice](../NOTICE).
