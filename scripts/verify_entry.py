"""Build a renamed proof wrapper and check its entry against the same public claim."""
import argparse
import csv
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re
import subprocess

from edition import Library, ROOT, require
import routes


@dataclass(frozen=True)
class Target:
    project: str
    entry: str
    wrapper_theorem: str
    entry_theorem: str
    claim: str

    @property
    def path(self):
        return ROOT / "EntryPoints" / self.project / (self.entry + ".lean")

    @property
    def statement(self):
        return "Statements." + self.claim.partition(".")[0]

    def source(self):
        text = self.path.read_text(encoding="utf-8")
        marker = re.findall(r"^Source · (\S+) · (\S+) · lines 1–\d+$", text, re.M)
        require(len(marker) == 1 and marker[0][0] == self.project, f"Wrong source for {self.path}")
        wrapper = marker[0][1]
        require(wrapper.replace("Proved", "") == "Statements." + self.entry,
                f"Wrong proof wrapper for {self.path}")
        require(wrapper.partition("Proved")[0] == self.statement,
                f"Wrong statement for {self.path}")
        return wrapper, text


def catalog():
    with (ROOT / "data/entry-targets.tsv").open(encoding="utf-8") as stream:
        rows = [Target(**row) for row in csv.DictReader(stream, delimiter="\t")]
    table = {(r.project, r.entry): r for r in rows}
    require(len(table) == len(rows), "Duplicate entry in data/entry-targets.tsv")
    return table


def check_statement(target, library):
    key = target.project, target.statement
    statement = library.lookup(*key)
    require(sha256(statement.path.read_bytes()).hexdigest() == library.hashes[key],
            f"The public statement differs from the archive in {statement.path}")


def check_catalog(library):
    """Cheap inventory checks. A Lean run is required to validate the declarations."""
    targets = catalog()
    require({r.path for r in targets.values()} == set((ROOT / "EntryPoints").glob("*/*.lean")),
            "Match every entry to exactly one row in data/entry-targets.tsv")
    for r in targets.values():
        wrapper, _ = r.source()
        check_statement(r, library)
        library.lookup(r.project, wrapper)


def audit(theorem, claim, wrapper=None):
    """Check the type without applying any arguments and audit the original declaration."""
    if wrapper is None:
        owner = f"unless (env.getModuleIdxFor? decl).isNone do\n    throwError \"{theorem} was imported\""
    else:
        owner = f"""let some i := env.header.moduleNames.findIdx? (· == `{wrapper})
    | throwError "Missing module {wrapper}"
  unless env.header.moduleData[i]!.constNames.contains decl do
    throwError "{theorem} was not declared in {wrapper}" """
    return f"""
set_option autoImplicit false in
set_option smartUnfolding false in
example : (type_of% @_root_.{theorem}) = ({claim}) := rfl

open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let decl := `{theorem}
  let env ← getEnv
  let .thmInfo _ ← getConstInfo decl | throwError "Expected a theorem"
  {owner.rstrip()}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms decl
  let extra := axioms.filter fun ax => !allowed.contains ax
  unless extra.isEmpty do
    throwError "{{decl}} depends on unexpected axioms {{extra}}"
  logInfo m!"Checked {{decl}} with axioms {{axioms}}"
"""


def programs(target, wrapper, text):
    # Keep the entry independent of the wrapper. An extra import could hide a missing dependency.
    yield f"import {wrapper}\nimport Lean\n" + audit(target.wrapper_theorem, target.claim, wrapper)
    yield text + "\n" + audit(target.entry_theorem, target.claim)


def verify(target):
    library = Library()
    original, text = target.source()
    check_statement(target, library)
    graph, _ = routes.inputs()
    for key in routes.walk(graph, (target.project, original)):
        library.recover(library.lookup(*key), graph)
    wrapper = library.lookup(target.project, original).reading
    subprocess.run(["lake", "build", wrapper], cwd=ROOT, check=True)
    for program in programs(target, wrapper, text):
        subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, check=True,
                       input=program, encoding="utf-8")
    print(f"Matched both proofs of {target.claim} for {target.project}/{target.entry}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", help="for example project-11")
    parser.add_argument("entry", help="entry filename without .lean")
    args = parser.parse_args()
    try:
        table = catalog()
        if (args.project, args.entry) not in table:
            parser.error("Unknown project or entry. See data/entry-targets.tsv.")
        verify(table[args.project, args.entry])
    except (ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
