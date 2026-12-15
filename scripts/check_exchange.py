"""Partial replays only. No module here is eligible for whole-file promotion."""
import argparse
import csv
import subprocess
from pathlib import Path

from check_abc import CHECK_PAIRS, ROOT, checked_pairs, original


def level_replay(directory):
    """Run the archive's numerical arguments without translating identifiers."""
    def source(module, *ranges):
        return original(directory, module, *ranges)

    pairs = checked_pairs(source, "level-identities.tsv")
    if len(pairs) != 37:
        raise SystemExit("Expected 37 level identities")
    return "\n".join([
        "import RationalAbc.ExchangeSum",
        "import Lean",
        "open scoped NNReal BigOperators",
        "noncomputable section",
        "namespace w357961.w080701",
        source("P.M68397", (15, 17)),
        "end w357961.w080701",
        "namespace w357961.w075803",
        source("P.M68977", (29, 30), (33, 33), (35, 37)),
        "namespace w550942",
        "open w357961.w080701",
        source("P.M36592", (14, 45), (65, 114)),
        source("P.M87647", (94, 111)),
        "end w550942",
        "end w357961.w075803",
        "namespace w357961.w560388",
        "open w357961.w080701 w357961.w075803",
        source("P.M11504", (21, 22)),
        "namespace w480668",
        source("P.M06879", (14, 49)),
        "end w480668",
        "end w357961.w560388",
        "namespace w439130.E.w790156",
        "open w357961",
        source("P.M27798", (14, 20), (36, 37)),
        "namespace w178017.w533961",
        source("P.M78325", (9, 12)),
        "end w178017.w533961",
        "end w439130.E.w790156",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


# P.M54853 uses a concrete probability space. Restore that outcome type
# and the section instances omitted in the teaching statements.
SHEAR_ADAPTERS = """
namespace ShearReplay
open RationalAbcReading.Preliminary.Exchange
open w357961.w080701

-- The source chooses a cast instance in the presence of a prime modulus.
def modResidue {p : ℕ} [Fact p.Prime] {n : ℕ} (x : ZMod (p ^ n)) : ZMod p := residue p x

section
variable {p : ℕ} [hp : Fact p.Prime] [hn : NeZero p] {n : ℕ}
include hp hn

theorem lift {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * residue p β = residue p χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := lift_label h

theorem splitLabel (χ : ZMod (p ^ n)) :
    ∃ χ' : ZMod (p ^ n), χ = 1 * (residue p χ).val + p * χ' := split_label χ

theorem unitLabel {s t : ZMod p} (h : s ≠ t) :
    IsUnit ((t.val : ZMod (p ^ n)) - s.val) := isUnit_val_sub h
end

def shifted {σ : Type} {p n : ℕ} := @shifted_value σ w131897 p n
def single {σ : Type} [dec : DecidableEq σ] {p n : ℕ} := @shear σ dec w131897 p n
def double {σ : Type} [dec : DecidableEq σ] {p n : ℕ} := @doubleShear σ dec w131897 p n
def updateEq {σ : Type} [dec : DecidableEq σ] {α γ : σ} := @doubleShear_eq σ dec α γ w131897
def swapEq {σ : Type} [dec : DecidableEq σ] {α γ : σ} := @doubleShear_swap σ dec α γ w131897
end ShearReplay
"""


def shear_replay(directory):
    def source(module, *ranges):
        return original(directory, module, *ranges)

    pairs = checked_pairs(source, "shear-identities.tsv")
    if len(pairs) != 10:
        raise SystemExit("Expected 10 label, shear and scalar identities")
    for old, target, adapter in [
        ("w342176", "residue", "modResidue"),
        ("v768555", "lift_label", "lift"), ("w950199", "split_label", "splitLabel"),
        ("w264684", "isUnit_val_sub", "unitLabel"), ("w023032", "shifted_value", "shifted"),
        ("v532100", "shear", "single"), ("v629579", "doubleShear", "double"),
        ("w991149", "doubleShear_eq", "updateEq"), ("w269707", "doubleShear_swap", "swapEq"),
    ]:
        ns = "w357961.w075803" if old == "w342176" else "w357961.w075803.w550942"
        prefix = f"(`{ns}.{old}, "
        expected = prefix + f"`RationalAbcReading.Preliminary.Exchange.{target})"
        if pairs.count(expected) != 1:
            raise SystemExit(f"Expected one mapping from {old} to {target}")
        pairs[pairs.index(expected)] = prefix + f"`ShearReplay.{adapter})"
    return "\n".join([
        "import RationalAbc.SingleExchange",
        "import Lean",
        "open scoped NNReal BigOperators",
        "open Function",
        "noncomputable section",
        "namespace w357961",
        source("P.M64137", (13, 15), (21, 27)),
        "namespace w080701",
        source("P.M27058", (13, 13)),
        "end w080701",
        "end w357961",
        "namespace w357961.w075803",
        "open w357961.w080701",
        "section",
        source("P.M46990", (30, 30), (32, 32)),
        "end",
        "namespace w550942",
        source("P.M54853", (13, 13), (35, 73), (79, 94)),
        # The ten-real-variable lemma omits the surrounding uniformity
        # assumptions. Its original proof is independent of that context.
        source("P.M78494", (135, 156)),
        "end w550942",
        "end w357961.w075803",
        SHEAR_ADAPTERS,
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def main():
    from verification import AUDIT

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=("level", "shear"))
    parser.add_argument("directory", type=Path, help="project 11 archive directory")
    args = parser.parse_args()
    code = (level_replay if args.group == "level" else shear_replay)(args.directory)
    with (ROOT / "data" / f"{args.group}-identities.tsv").open(encoding="utf-8") as rows:
        names = ["`" + r["reading_name"] for r in csv.DictReader(rows, delimiter="\t")]
    code += AUDIT.replace("NAMES", ",\n    ".join(names))
    target = "RationalAbc.ExchangeSum" if args.group == "level" else "RationalAbc.SingleExchange"
    subprocess.run(["lake", "build", target], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8", cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
