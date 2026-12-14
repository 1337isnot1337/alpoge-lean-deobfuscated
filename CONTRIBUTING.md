# Contributing to the reading edition

## Start with a small change

Pick one [open issue](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues) or a step in the [reading plan](README.md#rational-abc-progress). Explain a constant, improve a name or check a source reference. A pull request with one clear change is welcome. You can also open an issue with the line where you lost the thread.

For a larger translation, look for an existing claim and comment on the issue before starting. Otherwise open a passage claim with the project, module, lines and intended result. If you stop, leave a short handoff.

## Trace the mathematics

The [MIT source page](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) hosts 14 archives split across project boundaries. Project 11 spans parts 10 and 11. Verify the two archives against the [published checksums](data/tarballs.sha256) and read one module without extracting the tree. For example, from the repository root with part 10 downloaded there, run

```sh
grep '  Arithmetic_part10of14.tar.gz$' data/tarballs.sha256 | sha256sum -c -
tar -xOzf Arithmetic_part10of14.tar.gz Arithmetic/project-11/src/P/M51623.lean | cat -n
```

Record the source above each translated block, for example `-- Project 11 · P.M58480 · lines 6–93`. Mark a changed proof or statement with `· adapted` and explain the difference. Keep renames separate from new mathematical arguments. A local hypothesis can share a name with a global function. Check the scope before renaming.

Use [the equality index](data/names.tsv) for correspondences established by the source. Explain inferred names in the relevant module. Leave missing estimates as explicit hypotheses. Introduce no placeholders or new axioms. Add new standalone abc modules to the import graph rooted at [RationalAbc](RationalAbc.lean).

## Report what you checked

Run `python3 scripts/check.py` from the repository root with Python 3.11 or later. The same check runs on pushes and pull requests. It checks the entry files against the source inventory, traces the rational abc imports, checks source ranges and compares the draft counts with the progress tables. This check does not run Lean.

For Lean changes, use the pinned toolchain and Mathlib revision. Fetching cached dependencies can save a long source build.

```sh
lake exe cache get
lake build RationalAbc
```

Give the revision, commands and outcome in your pull request. If a build failed, include the first error. Clearly marked uncompiled drafts and documentation changes are welcome. A successful build of a conditional result still leaves its hypotheses to prove.

Keep original author credit and link the exact upstream declaration. See [NOTICE](NOTICE) for the scope of Apache-2.0.
