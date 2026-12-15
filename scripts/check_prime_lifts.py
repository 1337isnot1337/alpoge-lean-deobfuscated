"""Replay the prime-lift proof before introducing the edition theorem used for comparison."""
import re

import edition

SOURCE = "P.M98521"
MODULE = "P.Arithmetic.P.PrimeParameterLiftFamily"
FILE = "WorkedExamples/PrimeLifts.lean"
NAMESPACE = "ArithmeticCore.E.PrimeLifting"


def build_digest():
    import edition_builds

    digest = edition_builds.read().get(MODULE)
    if not digest:
        raise SystemExit(f"Missing reading build for {MODULE}")
    return digest


def comparison(original):
    library = edition.Library()
    module = library.lookup("project-11", SOURCE)
    if module.reading != MODULE or library.recover(module) != original.encode():
        raise SystemExit(f"{MODULE} no longer matches the supplied project 11 archive")
    source = module.path.read_text(encoding="utf-8")
    proof = (edition.ROOT / FILE).read_text(encoding="utf-8")
    imports = re.findall(r"^import ([\w.]+)$", source, re.M)
    if not imports or re.findall(r"^import ([\w.]+)$", proof, re.M) != imports:
        raise SystemExit("The prime lift example must use the source theorem's imports")
    # Elaborate the example with only the imported lemmas in scope. Introduce
    # the edition theorem afterwards, then compare the two types by reduction.
    header = "namespace " + NAMESPACE
    body = source[source.index(header):]
    guard = f"""
open Lean in
run_cmd do
  if (← getEnv).contains `{NAMESPACE}.provide_lifts then
    throwError "The edition theorem was already available to the teaching proof"
"""
    code = proof.replace("/-!", "import Lean\n\n/-!", 1) + guard + body
    code += f"""
open {NAMESPACE} in
example : (type_of% @prime_combination_lifts) = (type_of% @provide_lifts) := rfl
"""
    return ["+" + dep for dep in imports], code
