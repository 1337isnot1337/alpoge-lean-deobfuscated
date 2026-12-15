from check_abc import ROOT, CHECK_PAIRS, original, checked_pairs

UNIFORM_GROUPS = {
    "abc-filtrations": ("P.M35661", "P.M51915"),
    "abc-bezout": ("P.M86572", "P.M46574"),
    "abc-homogenized": ("P.M67371", "P.M69435"),
    "abc-stages": ("P.M39741", "P.M20350"),
}

# End lines of the archived theorem statements, in source order. Preserve
# all intervening definitions, variables and include/omit annotations.
UNIFORM_HEADERS = {
    # Certificate bounds, inverse homogenization and the Witt inverse.
    "P.M35618": (11, 20, 46),
    "P.M05615": (14, 20, 27, 33, 45, 58, 64, 74, 83, 90, 110, 117, 126, 137, 147, 155, 159, 172, 186, 199),
    "P.M76538": (12, 18, 27, 38, 52, 58, 92, 119, 124, 130, 177, 220),
    "P.M35661": (14, 22, 66, 71, 78, 102, 135, 146, 162),
    "P.M51915": (14, 30, 42, 47, 61, 71, 81, 91, 102, 111, 123, 138, 164, 173, 198, 212, 224, 249),
    "P.M86572": (12, 15, 22, 50, 65, 78, 92, 102, 108, 121, 128, 150),
    "P.M46574": (19, 25, 32, 39, 44, 49, 63, 72, 92, 98, 116, 168, 192, 280),
    "P.M67371": (17, 24, 29, 39, 52, 61, 67, 73, 87, 95, 101, 118, 128, 139, 155, 182),
    "P.M69435": (17, 26, 44, 50, 65, 79, 99, 129, 144, 168),
    "P.M39741": (16, 28, 36, 41, 73),
    "P.M20350": (14, 18, 36),
}

# Revert the local binders and use the translated theorem at the archived
# type. This also handles private lemmas, which cannot be named directly.
# Lean checks these proof terms, then CHECK_PAIRS checks all declaration
# types and the values of the archived definitions and abbreviations.
REUSE_READING = """
open Lean Meta Elab Tactic in
elab "reuse_reading " mod:ident thm:ident : tactic => do
  let n := thm.getId
  let name := if (← getEnv).contains n then n else mkPrivateNameCore mod.getId n
  liftMetaTactic1 fun goal => do
    let g ← goal.revertAll
    let proof ← mkConstWithFreshMVarLevels name
    let target ← instantiateMVars (← g.getType)
    let supplied ← instantiateMVars (← inferType proof)
    -- The recursive null filtrations have distinct auxiliary definitions.
    -- The kernel can compare closed types directly. Use the elaborator
    -- when fresh universe metavariables still need to be assigned.
    if target.hasMVar || supplied.hasMVar then
      unless ← isDefEq target supplied do
        throwError "The archived header differs from {name}"
    else
      unless Lean.Kernel.isDefEqGuarded (← getEnv) {} target supplied do
        throwError "The archived header differs from {name}"
    unless ← g.checkedAssign proof do
      throwError "Could not apply {name}"
    return none
"""


def uniform_headers(module, text, rows):
    """Replace proof bodies only. Any unexpected top-level syntax fails closed."""
    import re

    statements = [row for row in rows if row["source_module"] == module and row["kind"] == "theorem"]
    lines = text.splitlines()
    for row, last in reversed(list(zip(statements, UNIFORM_HEADERS[module], strict=True))):
        first = int(row["source_line"])
        if first > last or not re.match(r"^(private )?theorem ", lines[first-1]) or " :=" not in lines[last-1]:
            raise ValueError(f"Unexpected theorem at {module}:{first}")
        # All proof continuations in these modules are indented.
        stop = last
        while stop < len(lines) and (not lines[stop].strip() or lines[stop][0].isspace()):
            stop += 1
        mod = row["reading_file"][:-5].replace("/", ".")
        proof = f"by reuse_reading {mod} {row['reading_name']}"
        lines[last-1:stop] = [lines[last-1].rsplit(" :=", 1)[0] + " := " + proof, ""]
    block = "\n".join(line for line in lines if not line.startswith("import ")) + "\nend"
    # Comparing two copies of the substitution homomorphism at each use
    # can force large reductions of aeval. Its definition and type are
    # checked separately in abc-transfer-descent (P.M69338:83).
    occurrences = {"P.M46574": 3, "P.M05615": 2, "P.M76538": 4}
    if module in occurrences:
        block, count = re.subn(r"\bw295700\b", "RationalAbcReading.UniformTransfer.dehomogenize", block)
        if count != occurrences[module]:
            raise ValueError(f"Unexpected number of dehomogenization references in {module}")
    if module == "P.M46574":
        # Ascribe the result to the archived polynomial abbreviation.
        # The two spellings of the index type can obstruct HMul inference.
        lhs = ("RationalAbcReading.UniformTransfer.dehomogenize K (m + 1) "
               "m.succ_pos (ev K _ r (monomial a' 1))")
        if block.count(lhs) != 1:
            raise ValueError("Expected the polynomial factor of w626471")
        block = block.replace(lhs, f"(@id (v129527 K fun _ : w443265 ι φ s => m + 1) ({lhs}))")
    return block


def uniform_replay(directory, suite):
    """Check the filtration bounds, lift and vanishing descent in four independent batches."""
    import csv

    def source(module):
        return original(directory, module)

    with (ROOT / "data" / (suite + ".tsv")).open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    modules = UNIFORM_GROUPS[suite]
    pairs = checked_pairs(source, suite + ".tsv", modules)
    replay = [REUSE_READING, "noncomputable section", "set_option smartUnfolding false",
              original(directory, "P.M36453", (8, 11), (26, 36), (40, 45), (55, 70), (88, 89), (93, 93), (106, 106)),
              original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
              original(directory, "P.M58801", (9, 12), (17, 18), (162, 162)),
              original(directory, "P.M56484", (9, 10), (13, 13), (78, 88)),
              "namespace E", original(directory, "P.M44363", (22, 23)), "end E", "end w439130",
              "end"]
    # Both support modules consist entirely of definitions.
    for module in ("P.M44798", "P.M69338"):
        replay.extend([source(module).split("\n", 1)[1], "end"])
    if suite == "abc-filtrations":
        shape = original(directory, "Q.M32042", (17, 20)).replace("w560912", "Filtration")
        if shape not in (ROOT / "RationalAbc/Weights/Filtration.lean").read_text(encoding="utf-8"):
            raise ValueError("The filtration differs from Q.M32042")
        replay.extend([
            "noncomputable section", "namespace w548559",
            "abbrev w560912 (S : Type*) [CommRing S] := RationalAbcReading.WeightedCount.Support.Filtration S",
            original(directory, "Q.M32042", (35, 36)),
            "example : @w265716 = @RationalAbcReading.WeightedCount.Support.DegreeBound := rfl",
            original(directory, "Q.M18194", (8, 11), (18, 23), (230, 249)),
            "example : @w178168 = @RationalAbcReading.WeightedCount.Support.weightFiltration := rfl",
            "end w548559", "end",
        ])
    if suite == "abc-homogenized":
        replay.extend([
            original(directory, "P.M21827", (6, 14)), original(directory, "P.M08473", (11, 11), (34, 34)),
            "end w357961.w560388.w846893.w846084", "end",
        ])
    if suite == "abc-stages":
        replay.extend([
            "noncomputable section", original(directory, "P.M35199", (5, 6), (15, 31)),
            "end w439130.w949381", "namespace w403962.v823908",
            "open w357961 w357961.w560388.w846893",
            original(directory, "P.M87160", (28, 28), (32, 38)),
            "end w403962.v823908", "end",
        ])
    replay += [uniform_headers(m, source(m), rows) for m in modules]
    replay.append("set_option smartUnfolding false in\n" + CHECK_PAIRS.lstrip().replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(replay)


def selection_comparisons(directory):
    """Replay the fixed-index and uniform prime-selection implications."""
    module = "P.M00169"

    def source(name):
        return original(directory, name)

    pairs = checked_pairs(source, "abc-selection.tsv", (module,))
    # The standalone theorem takes a proof of pointwise transfer. Supply
    # the assembled proof, which is itself the second audited declaration.
    last = "(`w403962.w089526.w213371, `RationalAbcReading.UniformTransfer.uniform_transfer)"
    pairs[pairs.index(last)] = last.replace("uniform_transfer", "assembled_selection")
    return "\n".join([
        "noncomputable section",
        original(directory, "P.M36453", (8, 11), (26, 36), (40, 45), (55, 70), (88, 89), (93, 93), (106, 106)),
        original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
        original(directory, "P.M58801", (9, 12), (17, 18), (162, 162)),
        original(directory, "P.M56484", (9, 10), (13, 13), (78, 101)),
        "end w439130",
        original(directory, "P.M35199", (5, 6), (15, 31)), "end w439130.w949381",
        "namespace w439130.E", "open MvPolynomial",
        original(directory, "P.M44363", (22, 38)),
        original(directory, "P.M09223", (18, 19), (21, 22), (32, 32), (35, 43), (60, 60)),
        original(directory, "P.M44798", (5, 10), (24, 24), (89, 89)),
        "end",
        "set_option smartUnfolding false",
        "namespace RationalAbcReading.UniformTransfer",
        """theorem assembled_selection (B : ℕ → ℕ → ℕ → ℕ → ℕ)
    (preliminary : UniformFiniteBound PreliminarySelection B) :
    UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing) (squareEnvelope B) :=
  uniform_transfer pointwise_transfer_holds B preliminary""",
        "end RationalAbcReading.UniformTransfer",
        original(directory, module, (4, 27)),
        "  exact RationalAbcReading.UniformTransfer.pointwise_transfer_holds ι κ φ n s k J₀ Q hι hκ hφ hn hnk hs hF",
        original(directory, module, (51, 51)),
        "  exact RationalAbcReading.UniformTransfer.uniform_transfer RationalAbcReading.UniformTransfer.pointwise_transfer_holds",
        original(directory, module, (63, 63)), "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])



def calculus_comparisons(directory):
    """Replay all 42 declarations from the Witt polynomial calculus."""
    module = "P.M44118"
    ns = "w357961.w560388.w846893"

    def source(name):
        return original(directory, name)

    pairs = checked_pairs(source, "abc-calculus.tsv", (module,))

    def adapter(first, last, reading, proof):
        header = original(directory, module, (first, last)).strip()
        if not header.endswith(" := by"):
            raise ValueError(f"Expected a theorem header at {module}:{first}")
        name = header.split()[1]
        pair = f"(`{ns}.{name}, `RationalAbcReading.{reading})"
        pairs[pairs.index(pair)] = f"(`{ns}.{name}, `{ns}.replay_{name})"
        return header.replace(" " + name + " ", " replay_" + name + " ", 1) + "\n  " + proof

    return "\n".join([
        "noncomputable section", "open MvPolynomial",
        original(directory, "P.M36453", (8, 38), (40, 47), (55, 95), (106, 106)),
        original(directory, "P.M14500", (7, 43)),
        # The support and carry statements are supplied by the already
        # translated lemmas. Their files are not counted by this check.
        original(directory, "P.M26744", (7, 7), (10, 10), (61, 61), (102, 103)),
        "  exact RationalAbcReading.Certificates.support_expand_coeff (p := p) (Q := Q) ha",
        original(directory, "P.M26744", (109, 109)),
        original(directory, "P.M59446", (7, 7), (10, 15), (31, 32)),
        "  exact RationalAbcReading.Elimination.carry_linear_coeff_zero (p := p) (K := K) w573381",
        original(directory, "P.M59446", (39, 39)),
        "  exact RationalAbcReading.Elimination.carry_coeff_supported (p := p) (K := K) u I",
        original(directory, "P.M59446", (46, 48)),
        "  exact RationalAbcReading.Elimination.expand_linear_coeff (p := p) (K := K) u v",
        original(directory, "P.M59446", (54, 54)),
        original(directory, module, (9, 357)),
        # The stronger zero-evaluation theorem permits an arbitrary
        # target algebra. Here the target is K and its structure map is id.
        adapter(55, 55, "Elimination.eval_zero_family_constantCoeff",
                "exact RationalAbcReading.Elimination.eval_zero_family_constantCoeff (p := p) (S := K) Q"),
        # These readings bind K before the slot type. Recover the original order.
        adapter(75, 75, "WeightedPoint.integerWittPoint_coeff_zero",
                "exact RationalAbcReading.WeightedPoint.integerWittPoint_coeff_zero (p := p) (K := S) z l"),
        adapter(272, 273, "Elimination.translate_derivative",
                "exact RationalAbcReading.Elimination.translate_derivative y I Q"),
        f"end {ns}", "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])



def shear_comparisons(directory):
    """Replay the shear and prove agreement on its supporting definitions."""
    def source(module):
        return original(directory, module)

    module = "P.M17587"
    pairs = checked_pairs(source, "abc-shear.tsv", (module,))
    return "\n".join([
        "noncomputable section",
        original(directory, "P.M36453", (8, 11), (106, 106)),
        "namespace w439130.G", "open w357961",
        original(directory, "P.M38138", (13, 25)),
        "end w439130.G", "end",
        original(directory, module, (5, 6), (9, 39)), "end",
        """
open RationalAbcReading.Preliminary.Selection w439130.G
example : @w036615.v153197 = @slotOf := rfl
example : @w036615.v879376 = @depthOf := rfl
example : @w536022 = @Label := rfl
example : @v099498 = @shearLabels := rfl
""",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {
    "abc-shear": shear_comparisons,
    "abc-calculus": calculus_comparisons,
    "abc-selection": selection_comparisons,
    **{name: (lambda directory, s=name: uniform_replay(directory, s)) for name in UNIFORM_GROUPS},
}
