# Contributing to the reading edition

## Start with a small change

Work on the published Lean proofs in [Edition](Edition/). Preserve their statements, hypotheses, imports and mathematical arguments. A useful pull request can clarify a single definition, explain a difficult step in the module’s opening comment, fix an ambiguous name or check an entire proof with Lean.

For example, [the rational abc conclusion](Edition/P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean#L56) is the first projection of a pair. A reader can now follow the name `abc_and_gap` to [the proof of both bounds](Edition/P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean#L30-L50). Look for the next place where the reader would lose the thread.

1. Check [open issues](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues) for an overlapping claim. For a larger change, reserve the original project, module and lines.
2. Find the renamed file and compare it with the archive. Explain in the PR what the original identifier means and how its use supports your reading.
3. Make the smallest change that helps a reader follow the existing proof. Run the checks below and include the results.

Please keep new work in the reading edition and its source guides. Separate proofs, exercises and new examples are outside the current scope. If you already have a draft of that kind, the most useful part to bring over is a name or explanation attached to the corresponding original step.

## Trace the mathematics

The [MIT source page](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) hosts 14 archives split across project boundaries. Project 11 spans parts 10 and 11. To find the archive for a module and check whether another project has the same file, run

```sh
python3 scripts/inventory.py --copies project-11 P.M51623
```

Download just the archive for the chosen project. For example, with part 10 in the repository root, run

```sh
grep '  Arithmetic_part10of14.tar.gz$' data/tarballs.sha256 | sha256sum -c -
python3 scripts/inventory.py --read . project-11 P.M51623 | cat -n
```

The second command checks the file against the [source inventory](data/source-files.tsv.gz) before printing it. It leaves the archive compressed. The same command works for any project and module in the inventory. The [progress table](PROGRESS.md) links each entry draft to the corresponding project, and each draft gives its original module name.

Cite the original project, module, line range and declaration in the PR. Include a link to the corresponding lines in the reading edition. If a published proof calls an earlier theorem, keep that call and follow its definition before describing it as an assumption.

## Improve a proof library draft

Use `python3 scripts/edition.py --find project-11 P.M75145` to locate a [library draft](Edition/). To follow an exact archive citation, try [`python3 scripts/edition.py --line project-11 P.M51623 29`](Edition/README.md#follow-a-source-citation). When correcting the summary, keep the opening and closing comment markers. For a local rename, update its `original:reading` pair in the matching [index row](Edition/Index/) and all uses in that file. Make sure the old name has a single local meaning there. For a shared rename, update its [dictionary row](Edition/Names/) and all affected modules together.

After adding a guide or a new library module, refresh the [per-proof table](Edition/STATUS.md) with `python3 scripts/routes.py --update`. Run `python3 scripts/edition.py --verify` to check that every original file can still be recovered.

## Look up a coded name

To find remaining numeric identifiers in the rational abc proof and its imports, run

```sh
python3 scripts/routes.py --numeric-names project-11 Statements.AbcInequalityRationalsProved
```

Each row gives the reading file and line, the spelling, and its count on that line. The scan looks for one letter followed by six digits. It skips the opening explanation. A result is a lead for a reader, and an empty report says nothing about the quality of names already assigned.

For example, `o097893` in project 11’s `P.M38138` counts coordinate indices whose slot lies in a given finite set. Other uses have different meanings. Record such replacements in the module’s `locals` column in the [index](Edition/Index/) and check each caller. The source digest still has to match after undoing the renames.

Run `python3 scripts/inventory.py --name w719260`. Each [comparison](data/name-evidence.tsv) gives the original project, module, line and the location of the proposed reading. An `alias` comes from an explicit renaming. The labels `namespace`, `declaration` and `body` record comparisons with the corresponding parts of a reading draft. For a `block`, the line numbers locate the starts of matching declaration blocks in the proof library and the published definitions.

For example, project 11 uses `w351061.w719260` for the tower function. P.M12451 line 31 also uses `w719260` as a local hypothesis about a bound. Check the full name and local context before reusing a reading.

To reproduce the 360 block comparisons, run `python3 scripts/align.py ARITHMETIC_DIRECTORY data` with the extracted upstream directory containing the project folders. It checks source digests and matches declarations after normalizing whitespace and substituting ASCII identifiers. Each retained block has at least three distinct substitutions. A match suggests a name. Lean must still check any claimed equality.

## Checking a renamed library module

For changes under `Edition/`, [build the affected module](Edition/README.md#lean-build-records) or remove obsolete build records with `python3 scripts/edition_builds.py --prune`. For a complete statement, [check its entry](EntryPoints/README.md#checking-an-entry). Include the project, target and results in the pull request.

## Report what you checked

Run `python3 scripts/check.py` from the repository root with Python 3.11 or later. It checks source recovery, references and recorded results. For changes to the scripts, also run `python3 -m unittest discover -s scripts`.

For Lean work, use the pinned toolchain and Mathlib revision. Report the exact target and commands, the revision tested, and any failures. A source-only check leaves compilation unverified. A successful build alone leaves statement equality and axioms unchecked.

When a change invalidates a build record, rebuild the affected modules and their dependents. If you cannot finish the rebuild, flag the affected entries for review and leave them unverified. See [build records](Edition/README.md#lean-build-records) and [checking an entry](EntryPoints/README.md#checking-an-entry).

Original contributions are under [Apache-2.0](LICENSE). Preserve the credit and terms of the [upstream work](NOTICE).
