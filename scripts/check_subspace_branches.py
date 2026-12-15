"""Independent comparisons of selected Effective Subspace branches."""
import re

from check_abc import ROOT, check_reference, declarations
from check_subspace import BRANCHES, comparisons, original, strip_imports

FRAMES = ("P.M77914", "P.M30141", "P.M92319", "P.M07678", "P.M70091", "P.M16428", "P.M05519")
LATTICES = ("P.M99340", "P.M01130", "P.M18701", "P.M43837", "P.M89326", "P.M52152")
GAPS = ("P.M80769", "P.M46662", "P.M76405", "P.M23981", "P.M66031",
        "P.M18636", "P.M71222", "P.M19507", "P.M63685")

FIELDS = ("P.M54084", "P.M71112", "P.M13706", "P.M46933", "P.M26910", "P.M52899")
FORMS = ("P.M97191", "P.M42423", "P.M78830", "P.M04381", "P.M73054", "P.M28830")

WITT_SYSTEM = ("P.M47247", "P.M51821", "P.M45749", "P.M86354", "P.M78864")
AUXILIARY = ("P.M44981", "P.M51462")
MINORS = ("P.M41134", "P.M53107", "P.M56317", "P.M92045", "P.M98171", "P.M06270")
SPECIALIZATION = ("P.M88377", "P.M33011", "P.M20152")
DERIVATIVES = ("P.M94782", "P.M44472")
WITT_SUITES = {
    "subspace-series": ("Q.M56457", "P.M89119"),
    "subspace-shifts": ("Q.M43683", "Q.M63779"),
    "subspace-specialization": SPECIALIZATION,
    "subspace-auxiliary": AUXILIARY,
    "subspace-minors": MINORS,
    "subspace-derivatives": DERIVATIVES,
    "subspace-linear": ("P.M89810",),
}

# The readings omit unused instances in these private lemmas. Only here
# compare the stronger theorem with the original after deleting exactly
# the specified instances from its telescope, retaining every other binder.
OMIT_PRIME = {
    ("Q.M63779", "20"), ("Q.M63779", "30"), ("Q.M63779", "33"),
    ("P.M06270", "57"), ("P.M33011", "11"), ("P.M33011", "15"),
    ("P.M44981", "44"), ("P.M44981", "93"), ("P.M51462", "23"),
    ("P.M51462", "97"), ("P.M51462", "126"), ("P.M56317", "159"),
    ("P.M56317", "162"),
}
OMIT_FINITE = {("P.M51462", "156"), ("P.M51462", "170")}

SUITES = {
    **WITT_SUITES,
    "subspace-fields": FIELDS,
    "subspace-forms": FORMS,
    "subspace-frames": FRAMES,
    "subspace-lattices": LATTICES,
    "subspace-gaps": GAPS,
}

# Resolve a private reading only in the file identified by its source row.
# This matters for names like weightAtMost_mono' shared across branches.
CHECK = """
open Lean Meta in
set_option smartUnfolding false in
set_option maxHeartbeats 16000000 in
run_meta do
  let names : Array (Name × Name × Name × List Name) := #[PAIRS]
  let env ← getEnv
  let resolveDecl (n modName : Name) : MetaM Name := do
    match [n, mkPrivateNameCore modName n].filter (fun c => env.contains c) with
    | [c] => return c
    | [] => throwError "Missing declaration {n} in {modName}"
    | _ => throwError "Ambiguous declaration {n} in {modName}"
  let mut definitions : Nat := 0
  for (a, b, modName, omitClasses) in names do
    let a ← resolveDecl a env.mainModule
    let b ← resolveDecl b modName
    let source ← getConstInfo a
    let reading ← getConstInfo b
    unless source.levelParams.length == reading.levelParams.length do
      throwError "Different universe arities for {a} and {b}"
    let params := source.levelParams.map Level.param
    let target := reading.type.instantiateLevelParams reading.levelParams params
    let expected ← if omitClasses.isEmpty then pure source.type else
      forallTelescope source.type fun xs result => do
        let mut ys : Array Expr := #[]
        let mut found : List Name := []
        for x in xs do
          let decl ← x.fvarId!.getDecl
          let head := decl.type.getAppFn.constName?.getD .anonymous
          if decl.binderInfo.isInstImplicit && omitClasses.contains head then
            found := head :: found
          else
            ys := ys.push x
        unless found.length == omitClasses.length && omitClasses.all found.contains do
          throwError "Unexpected omitted instance binders for {a}"
        mkForallFVars ys result
    unless ← isDefEq expected target do
      throwError "Different types for {a} and {b}"
    let axioms ← Lean.collectAxioms b
    unless axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "{b} depends on unexpected axioms {axioms}"
    if source.isDefinition then
      definitions := definitions + 1
      unless ← isDefEq (mkConst a params) (mkConst b params) do
        throwError "Different values for {a} and {b}"
  logInfo m!"Matched {names.size} declaration types and {definitions} definitions"
"""


def transport_frame(text):
    """Compare the two record presentations, then use one carrier downstream."""
    record = original_record(text, "w911996")
    archived = record.replace("structure w911996 ", "structure SourceFrame ", 1)
    bridge = """
abbrev w911996 := @EffectiveSubspaceReading.AdelicFrame

example (K : Type) [Field K] [NumberField K] (n : ℕ) :
    SourceFrame K n ≃ w911996 K n where
  toFun a := ⟨a.T, a.inf, a.fin⟩
  invFun a := ⟨a.T, a.inf, a.fin⟩
  left_inv _ := rfl
  right_inv _ := rfl
"""
    return text.replace(record, archived + "\n" + bridge)


def original_record(text, name):
    head = "structure " + name + " "
    if text.count(head) != 1:
        raise ValueError(f"Unknown record {name}")
    return text[text.index(head):].split("\n\n", 1)[0]


# Source structures are separately elaborated. Explicit constructor maps
# check every field in both directions. Dependent declarations are replayed
# over the common carrier only after that transport.
WITNESS_RECORDS = {
    "w930029": ("MultiUnitIntegralWitness", 11),
    "w722904": ("UnitFormIntegralWitness", 11),
    "w391704": ("MultiUnitArchimedeanData", 10),
    "w977125": ("MultiUnitFinitePlaceData", 9),
    "w470308": ("MultiUnitMinorData", 17),
    "w667463": ("UnitFormArchimedeanData", 10),
    "w509226": ("UnitFormFinitePlaceData", 9),
    "w137960": ("UnitFormMinorData", 17),
}


def transport_witness(text, name):
    record = original_record(text, name).split("\nend ", 1)[0]
    reading, count = WITNESS_RECORDS[name]
    params, fields = record.removeprefix("structure " + name + " ").split(" : Prop where")
    if len(re.findall(r"^  \w+\s*:", fields, re.M)) != count:
        raise ValueError(f"Field count changed for {name}")
    args = " ".join(" ".join(re.findall(r"\(([\w\s']+?)\s*:", params)).split())
    hs = [f"f{i}" for i in range(count)]
    archived = record.replace("structure " + name, "structure Source_" + name, 1)
    mapping = f"  · rintro ⟨{', '.join(hs)}⟩\n    exact ⟨{', '.join(hs)}⟩"
    bridge = f"""
abbrev {name} := @EffectiveSubspaceReading.{reading}

set_option smartUnfolding false in
set_option maxHeartbeats 1600000 in
example {params} : Source_{name} {args} ↔ {name} {args} := by
  constructor
{mapping}
{mapping}
"""
    return text.replace(record, archived + "\n" + bridge)


def field_branch(directory, suite):
    chunks = [
        comparisons(directory),
        "noncomputable section\nnamespace w439130.v896959\nopen NumberField",
        original(directory, "P.M95527", (75, 76)),
        "end w439130.v896959\nend",
    ]
    modules = list(FIELDS[:4])
    if suite == "subspace-fields":
        modules += ["P.M17137", "P.M50334", "P.M79881", "P.M21713",
                    "P.M97191", "P.M78830", "P.M26910", "P.M52899"]
    elif suite == "subspace-forms":
        chunks += [
            "noncomputable section",
            original(directory, "P.M44118", (9, 16)),
            "end w357961.w560388.w846893",
            original(directory, "P.M56484", (9, 10), (103, 119)),
            original(directory, "P.M23309", (9, 13)),
            original(directory, "P.M98778", (11, 13)),
            "end w439130",
            original(directory, "P.M59609", (7, 23)),
            "end w439130.v896959\nend",
        ]
        modules = ["P.M54084", "P.M17137", "P.M39043", "P.M50334", "P.M79881",
                   "P.M09344", "P.M65151", *FORMS]
    else:
        raise ValueError(suite)
    chunks.extend(module_text(directory, m) for m in modules)
    return "\n".join(chunks)


# The local Witt lifting replay also uses these imports. Here, in contrast to
# the light interface excerpts, entire dependency files are needed because
# the archived proofs apply lemmas on the filtrations.
WITT_BASE = ("Q.M94296", "Q.M32042", "Q.M18194", "Q.M31110", "Q.M54411", "Q.M97701",
             "P.M36453", "P.M14500", "P.M26744", "P.M59446", "P.M44118", "P.M28137")


def witt_interfaces(directory):
    return "\n".join([
        "noncomputable section",
        original(directory, "P.M28689", (8, 14), (66, 66)),
        original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
        original(directory, "P.M58801", (9, 12), (17, 18), (162, 162)),
        original(directory, "P.M56484", (9, 10), (13, 13), (78, 101), (121, 121)),
        "end",
    ])


def share_filtration(text):
    """Check Q.M32042's carriers in both directions before sharing them."""
    record = original_record(text, "w560912")
    text = text.replace(record, record.replace("structure w560912", "structure SourceFiltration") + """

abbrev w560912 (S : Type*) [CommRing S] := RationalAbcReading.WeightedCount.Support.Filtration S

example (S : Type*) [CommRing S] : SourceFiltration S ≃ w560912 S where
  toFun a := ⟨a.F, a.one, a.mul⟩
  invFun a := ⟨a.F, a.one, a.mul⟩
  left_inv _ := rfl
  right_inv _ := rfl
""")
    return text


# Retain both archived predicates. The translated versions and their
# constructors are private, so only expose them in the comparison proofs.
SLOT_BRIDGE = """
noncomputable section
namespace w548559
open MvPolynomial
open private AuxSlotProp AuxSlotProp.mk from EffectiveSubspace.LinearFormReduction

theorem slotEquiv {p n : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {β : Type*}
    {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ}
    {P : MvPolynomial (V n) k} :
    v052606 B' m μ₁ μ₂ T P ↔ AuxSlotProp B' m μ₁ μ₂ T P := by
  constructor
  · exact fun h => AuxSlotProp.mk h.ne h.supp h.deg h.up h.lo h.pole
  · rintro ⟨a, b, c, d, e, f⟩
    exact ⟨a, b, c, d, e, f⟩
end w548559
end
"""

# Apply the readings at the original signatures after transporting the
# record arguments. The raw reading names remain in the axiom audit.
SLOT_ADAPTERS = {
    ("Q.M43683", "41"): "exists_shiftProdVec_decomposition",
    ("Q.M63779", "39"): "evSlots_pole_filtration",
    ("P.M89810", "12"): "exists_auxSlotPoly",
    ("P.M89810", "187"): "dvd_evSlots_pole",
    ("P.M89810", "291"): "headExponent_lower_of_auxSlot",
    ("P.M89810", "340"): "mapDomain_mem_rename_support",
}


def slot_comparisons(directory, *, shifts):
    def proof(module, first, last, term):
        target = SLOT_ADAPTERS[module, str(first)]
        header = original(directory, module, (first, last)).strip()
        if not header.endswith(" := by"):
            raise ValueError(f"Expected a theorem at {module}:{first}")
        header = re.sub(r"^(?:private )?theorem \w+ ", f"theorem replay_{target} ", header)
        return header + "\n  " + term

    if shifts:
        return "\n".join([
            SLOT_BRIDGE,
            """
noncomputable section
namespace w548559
open MvPolynomial
open private IsLocalFiltration IsLocalFiltration.mk exists_shiftProdVec_decomposition
  evSlots_pole_filtration from EffectiveSubspace.LinearFormReduction
theorem localEquiv {K : Type*} [Field K] {Φ : w560912 K} {τ : K} :
    Loc Φ τ ↔ IsLocalFiltration Φ τ := by
  constructor
  · exact fun h => IsLocalFiltration.mk h.mono h.ne h.mem h.inv h.loc
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨a, b, c, d, e⟩
section
""",
            original(directory, "Q.M43683", (12, 12)),
            proof("Q.M43683", 41, 48, "exact exists_shiftProdVec_decomposition "
                  "(localEquiv.mp hΦ) he hE w512847 w019127 hS hS0 hη"),
            "end",
            original(directory, "Q.M63779", (14, 15)),
            proof("Q.M63779", 39, 47, "exact evSlots_pole_filtration (localEquiv.mp hΦ) hk "
                  "(slotEquiv.mp hP) b he hE w512847 w019127 hS hS0 hη hM"),
            "end w548559", "end",
        ])
    return "\n".join([
        SLOT_BRIDGE,
        """
noncomputable section
namespace w403962.w560503
open private exists_auxSlotPoly dvd_evSlots_pole headExponent_lower_of_auxSlot
  mapDomain_mem_rename_support from EffectiveSubspace.LinearFormReduction
open MvPolynomial w548559 w548559.w992120 in
""",
        proof("P.M89810", 12, 18, """obtain ⟨P, hP, hlo⟩ := exists_auxSlotPoly h p T hT k B'
  exact ⟨P, slotEquiv.mpr hP, hlo⟩"""),
        "open w357961 w357961.w560388.w846893 MvPolynomial",
        original(directory, "P.M89810", (166, 168)),
        proof("P.M89810", 187, 193, "exact dvd_evSlots_pole (w548559.slotEquiv.mp hP) b he hu hy"),
        proof("P.M89810", 291, 297, "exact headExponent_lower_of_auxSlot (Q := Q) "
              "(w548559.slotEquiv.mp hP) b he ha"),
        "end Points",
        original(directory, "P.M89810", (320, 321)),
        proof("P.M89810", 340, 343, "exact mapDomain_mem_rename_support (R := R) ha"),
        "end Main", "end w403962.w560503", "end",
    ])


def witt_branch(directory, suite):
    def sequence(modules):
        shared = suite in {"subspace-shifts", "subspace-linear"}
        chunks = []
        for m in modules:
            text = module_text(directory, m)
            if m == "Q.M32042" and (shared or suite in {"subspace-auxiliary", "subspace-minors"}):
                text = share_filtration(text)
            chunks.append(text)
        return "\n".join(chunks)

    series = ("Q.M15210", "Q.M56457", "Q.M57844", "P.M89119")
    shifts = ("Q.M28486", "Q.M38002", "Q.M43683", "Q.M63779")
    if suite == "subspace-series":
        return sequence((*WITT_BASE[:2], *series))
    if suite == "subspace-shifts":
        return sequence((*WITT_BASE[:6], *shifts)) + slot_comparisons(directory, shifts=True)
    chunks = [sequence(WITT_BASE), witt_interfaces(directory)]
    if suite == "subspace-specialization":
        chunks.append(sequence(("P.M42316", *SPECIALIZATION)))
    elif suite == "subspace-auxiliary":
        chunks += [
            sequence((*WITT_SYSTEM, "P.M42929", "P.M81211", *AUXILIARY)),
        ]
    elif suite == "subspace-minors":
        # Supply two imported helpers from the existing certificate library,
        # checking the applications at their archived types. Neither earns
        # whole-module credit for P.M58801.
        chunks += [
            original(directory, "P.M58801", (8, 12)),
            original(directory, "P.M58801", (56, 57)).split(":= by", 1)[0]
            + ":= RationalAbcReading.Certificates.homogeneous_lift_exactWeight (p := p) h0 hf",
            original(directory, "P.M58801", (156, 158)).split(":= by", 1)[0]
            + ":= RationalAbcReading.Certificates.mem_span_derivative_products hQ hR h",
            "end w357961.w560388.w846893\nend",
        ]
        chunks.append(sequence((*WITT_SYSTEM, "P.M76977", "P.M81211", *MINORS)))
    elif suite == "subspace-derivatives":
        chunks.append(sequence((*WITT_SYSTEM, "P.M76977", *DERIVATIVES)))
    elif suite == "subspace-linear":
        # Only evaluation under renaming, bounded-support descent and the
        # two conversions from normalized index weight to integer weight
        # enter the auxiliary polynomial construction.
        chunks += [
            sequence(("P.M78864", *series, *shifts, "Q.M49862", "Q.M85062")),
            original(directory, "P.M01690", (7, 11)),
            "end w357961.w560388.w846893\nend",
            original(directory, "P.M90144", (7, 25), (76, 76)),
            "end w357961.w560388.w846893.w295993\nend",
            original(directory, "P.M34780", (7, 12), (106, 126)),
            "end",
            module_text(directory, "P.M89810"),
            slot_comparisons(directory, shifts=False),
            # The source binds the variable type before the coefficient ring.
            "noncomputable section",
            "open private gradedFiltration from EffectiveSubspace.LinearFormReduction",
            original(directory, "P.M89810", (49, 49), (82, 82)),
            "def gradingFromReading (w : σ → ℤ) := gradedFiltration K w",
            "end",
        ]
    else:
        raise ValueError(suite)
    return "\n".join(chunks)


def module_text(directory, module):
    """Close the anonymous sections left open at a source module boundary."""
    text = original(directory, module)
    if text.startswith("module\n"):
        _, contents = text.split("@[expose] public section", 1)
        return f"-- {module}\nsection\n{contents}" + "\nend" * (1 if module == "Q.M94296" else 2)
    text = strip_imports(text)
    # Check the two large cutoffs at function type. Keeping a common
    # constant downstream avoids reducing their powers under real casts
    # in both the record transports and the applications in P.M28830.
    cutoffs = {
        "P.M79881": ("w898457", "framePrimeCutoff"),
        "P.M09344": ("w040448", "auxPrimeCutoff"),
    }
    if module in cutoffs:
        code, target = cutoffs[module]
        start = text.index("def " + code + " ")
        definition = text[start:].split("\n\n", 1)[0]
        checked = definition.replace("def " + code + " ", "def Source_" + code + " ", 1)
        text = text.replace(definition, checked + f"""

set_option smartUnfolding false in
set_option maxHeartbeats 1600000 in
example : @Source_{code} = @EffectiveSubspaceReading.{target} := rfl

abbrev {code} := EffectiveSubspaceReading.{target}""")
    if module == "P.M98171":
        # Its private helper has the same name as P.M92045:55.
        text = re.sub(r"\bw423968\b", "w423968_complement", text)
    if module == "P.M77914":
        text = transport_frame(text)
    if module == "P.M19983":
        # The four arithmetic lemmas do not use the number field namespace.
        text = text.replace("open v896959\n", "")
    for name in re.findall(r"^structure (w\d+) ", text, re.M):
        if name in WITNESS_RECORDS:
            text = transport_witness(text, name)
    if module == "P.M28830":
        text = text.replace("theorem w135334 ", "set_option smartUnfolding false in\nset_option maxHeartbeats 3000000 in\ntheorem w135334 ")
        for name, target in [
            ("w246440", "cBounds"), ("hb", "hNonneg"), ("w837950", "shiftLe"),
            ("w833129", "jNe"), ("w031609", "normTargetBounds"),
        ]:
            text = re.sub(r"\bfd\." + name + r"\b", "fd." + target, text)
    single = {"P.M42929", "P.M44981", "P.M51462", "P.M33011", "P.M53107",
              "P.M07678", "P.M42423", "P.M04381", "P.M28830"}
    return f"-- {module}\n{text}" + "\nend" * BRANCHES.get(module, 1 if module in single else 2)


def archived_branch(directory, suite):
    """Only the selected suite earns coverage. Other modules supply prerequisites."""
    if suite in WITT_SUITES:
        return witt_branch(directory, suite)
    if suite in ("subspace-fields", "subspace-forms"):
        return field_branch(directory, suite)
    modules = ["P.M47247", "P.M51821", "P.M41242", "P.M77914", "P.M30141"]
    if suite == "subspace-frames":
        modules.extend(["P.M92319", "P.M07678", "P.M19983", "P.M70091", "P.M16428", "P.M05519"])
    elif suite == "subspace-lattices":
        modules.extend(LATTICES)
    elif suite == "subspace-gaps":
        modules.extend(["P.M92319", "P.M55077", "P.M05519", *GAPS])
    else:
        raise ValueError(suite)
    return "\n".join(module_text(directory, m) for m in modules)


def target_pair(module, line, a, b):
    if (module, line) == ("P.M77914", "11"):
        if b != "EffectiveSubspaceReading.AdelicFrame":
            raise ValueError("Unexpected adelic frame target")
        a = "w403962.w560503.SourceFrame"
    if (module, line) == ("P.M98171", "258"):
        a += "_complement"
    if (module, line) == ("P.M89810", "83"):
        if b != "EffectiveSubspaceReading.gradedFiltration":
            raise ValueError("Unexpected graded filtration")
        b = "gradingFromReading"
    if (module, line) in SLOT_ADAPTERS:
        target = SLOT_ADAPTERS[module, line]
        if b != "EffectiveSubspaceReading." + target:
            raise ValueError(f"Unexpected target for {module}:{line}")
        scope = "w548559" if module.startswith("Q.") else "w403962.w560503"
        b = f"{scope}.replay_{target}"
    ns, _, name = a.rpartition(".")
    if name in WITNESS_RECORDS and module in FORMS:
        if b != "EffectiveSubspaceReading." + WITNESS_RECORDS[name][0]:
            raise ValueError(f"Unexpected witness target {b}")
        a = ns + ".Source_" + name
    return a, b


def replay(suite, directory, table):
    if set(table) != set(SUITES[suite]):
        raise SystemExit(f"Incomplete source module set in {suite}")
    readings, pairs = {}, []
    for m in SUITES[suite]:
        src = declarations(m, original(directory, m))
        seen = set()
        for row in table[m]:
            line, kind, a = row["source_line"], row["kind"], row["source_name"]
            if row["project"] != "project-11" or row["source_module"] != m or line in seen:
                raise SystemExit(f"Unexpected or repeated mapping in {m}:{line}")
            seen.add(line)
            check_reference(src, m, line, kind, a)
            file, b = row["reading_file"], row["reading_name"]
            if not re.fullmatch(r"EffectiveSubspace/\w+\.lean", file):
                raise SystemExit(f"Unexpected reading path {file}")
            if file not in readings:
                readings[file] = declarations(file, (ROOT / file).read_text(encoding="utf-8"))
            check_reference(readings[file], file, row["reading_line"], kind, b)
            owner = file[:-5].replace("/", ".")
            a, b = target_pair(m, line, a, b)
            omitted = ("[``Fact]" if (m, line) in OMIT_PRIME else
                       "[``Fintype, ``DecidableEq]" if (m, line) in OMIT_FINITE else "[]")
            pairs.append(f"(`{a}, `{b}, `{owner}, {omitted})")
        if seen != src.keys():
            raise SystemExit(f"Missing declarations in {m}: {sorted(src.keys() - seen)}")
    imports = ["import EffectiveSubspace", "import Lean"]
    if suite in {"subspace-shifts", "subspace-linear"}:
        imports.append("import Batteries.Tactic.OpenPrivate")
    if suite == "subspace-gaps":
        imports.append("import Mathlib.Algebra.Group.Pi.Units")  # P.M18636:177
    return "\n".join([*imports, archived_branch(directory, suite),
                      CHECK.replace("PAIRS", ",\n    ".join(pairs))]) + "\n"
