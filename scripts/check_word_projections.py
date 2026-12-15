"""Replay P.M22993 on the shared valued space."""

import csv

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, stripped

TABLE = "abc-word-projections"
FILE = "RationalAbc/LocalEstimate/WordProjections.lean"
MODULES = ("P.M22993",)
NAMES = {
    "w357961": "LinearSystems", "w560388": "Coordinates", "w903466": "MetricCone",
    "w105072": "image_hyperplane_shear", "w732298": "shear_basisVector",
    "w996551": "shear_erase", "w516264": "WordProjection", "v384681": "sub_apply_mem_ker",
    "v538817": "isCompl_ker_range", "w601521": "range_containsTail", "v391256": "fg_ker",
    "w764814": "zero_of_mem_ker", "w916807": "map_perturbed", "w079363": "span_sup_ker",
    "w021669": "disjoint_ker", "w652103": "exists_word_projection",
    "w638919": "lift_mapped_permutation", "w698788": "UnitDiagonalLimit", "v122109": "one",
    "v308409": "inv", "w991724": "transport_shear", "w879110": "shear_line",
    "w118856": "letterAt_erase", "w136076": "wordOrbit_erase", "w665050": "projectionPair",
    "w883973": "gradedLimit_up", "w950390": "gradedLimit_down",
    "w018396": "diagonalLimit_spectralEval", "w490114": "unitDiagonalLimit_torus",
    "v481252": "BlockFrame.image", "v657442": "vectorSpan", "v663444": "basisVector",
    "v688623": "spectralEval", "v755777": "DiagonalLimit", "v836415": "linePair",
    "v879065": "SpectralOperator", "w002690": "image_span", "w110838": "coordinatePair",
    "w147110": "line_cancels", "w217645": "equivariant", "w234091": "BlockFrame",
    "w248723": "GaussianGrid.FrameSystem", "w278090": "fixesTail", "w298430": "basis_apply",
    "w322504": "ValuedSpace", "w415338": "ContainsTail", "w470989": "assign_sup",
    "w480725": "Admissible", "w519805": "BlockFrame.shear", "w573381": "hv",
    "w574338": "of_cancels", "w607196": "of_distribution_box_eq", "w617383": "BlockVector",
    "w635643": "cancels_of_split", "w677758": "transport", "w702044": "PrimeFieldClosure",
    "w705900": "BlockSupport.mem_hyperplane", "w713276": "nonzero",
    "w746031": "CancelsOnSteps", "w807418": "down", "w816164": "OppositePair",
    "w832109": "GradedLimit", "w855427": "zFinal", "w857491": "wordOrbit",
    "w868153": "letterAt", "w883369": "complementaryPair",
    "w892202": "BlockFrame.shear_apply", "w942977": "wordAction", "w990904": "cancels",
    "w995239": "frameHyperplane_containsTail", "hyp": "frameHyperplane", "tor": "torus",
}


def body(sources, prefix):
    module, = MODULES
    text = stripped(sources[module]).replace("open w903466 w357961.w080701", "")
    text = text.replace("X.a (", "X.actionHom (").replace("X.ζ", "X.assign")
    # P.M92575:66–74,162,242–252 are now shared frame-system lemmas.
    text = text.replace("w571133", "linePair_zero").replace("w456032", "transport_linePair")
    text = text.replace("w972567", "line_distribution")
    text = text.replace("X.w635643 _ _ _", "X.cancels_of_split h.fg_ker h.range_containsTail h.isCompl_ker_range")
    text = text.replace("w732298]; rfl", "w732298] <;> rfl")
    # Explicit applications select the declarations in the replay
    # namespace even when their first arguments belong to shared types.
    text = text.replace("n.w698788", "w698788 n")
    text = text.replace("(X.w665050 h).w698788", "w816164.w698788 (w665050 X h)")
    for name in ["w665050", "w883973", "w950390", "w018396"]:
        text = text.replace("X." + name, name + " X")
    text = text.replace("⟨v755777.v122109, v755777.v122109⟩", "⟨.one, .one⟩")
    text = text.replace("simp [π]", "simp [π, basisVector]").replace("simp [f, this]", "simp [f, this, basisVector]")
    text = text.replace("simpa [hx]", "simpa [hx, basisVector]")
    text = text.replace("fun w => by simp", "fun w => by simp [basisVector]")
    text = text.replace("namespace w357961.w560388", "namespace w357961.w560388\nopen MetricCone")
    intro = ["noncomputable section", "namespace " + prefix, "open RationalAbcReading.Lifts",
             "open " + READING + ".LinearSystems " + READING + ".LinearSystems.Coordinates",
             "open " + READING + ".LinearSystems.Coordinates.GaussianGrid",
             "open " + READING + ".LinearSystems.Coordinates.GaussianGrid.BlockSubmodule",
             "open " + READING + ".LinearSystems.Coordinates.GaussianGrid.FrameSystem"]
    return "\n".join([*intro, rename(text, NAMES, module), "end " + prefix, "end\n"])


def ledger(sources):
    targets = {name: (kind, loc) for loc, (kind, name) in index(FILE, (ROOT / FILE).read_text()).items()}
    for module in MODULES:
        for line, (kind, name) in index(module, sources[module]).items():
            dest = READING + "." + rename(name, NAMES, module)
            new_kind, loc = targets.pop(dest)
            if new_kind != kind:
                raise ValueError(f"Changed kind for {name}")
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=dest, reading_file=FILE,
                       reading_line=loc)
    if targets:
        raise ValueError("Unmapped word projection declarations")


# Check the projection on all nine system-dependent declarations as well.
# The interpolation operations in P.M81457:16–18 and P.M67832:41–43
# occur only inside the two discarded compatibility fields. Quantify over
# the operations and the first one's target for the fixed prime.
FULL_NAMES = {
    "w694147": "CompleteValuedLattice", "w560912": "LatticeFiltration",
    "v008408": "distribution", "w225675": "coneNorm", "w322504": "ValuedSpace",
    "w702044": "PrimeFieldClosure", "w943200": "BlockSubmodule", "v296260": "totalValue",
    "w480725": "Admissible", "w530770": "coneInner", "w339841": "logIndex",
    "w415338": "ContainsTail", "w062227": "FlatCone", "v265048": "DiagonalIn",
    "v099498": "frameVector", "w788448": "twistedPlane", "w696799": "LengthAction",
    "w234091": "BlockFrame", "w392085": "act", "v481252": "BlockFrame.image",
    "tov747052": "toSubmoduleModel", "w289513": "PreservesLength", "w880964": "IsOpposite",
    "w842033": "mapUnitFiltration", "v642264": "levelSpan", "w858603": "AvoidsOrContains",
    "w746031": "CancelsOnSteps",
}


def full_frame(directory, source):
    ns = READING + ".LinearSystems.Coordinates.GaussianGrid.SourceFrame"
    yield "noncomputable section\nnamespace " + ns
    yield """open RationalAbcReading.Lifts
open MetricCone BlockSubmodule ValuedSpace ProbabilityTheory
open scoped NNReal BigOperators
universe u
structure Operations {p : ℕ} [Fact p.Prime] (Ω : ValuedSpace.{0} (PrimeFieldClosure p)) where
  Target : Type u
  interpolate : Finset (OnePoint (PrimeFieldClosure p)) →
    (OnePoint (PrimeFieldClosure p) → Ω.UnitFiltration) → Target
  evaluate : Finset (OnePoint (PrimeFieldClosure p)) →
    (OnePoint (PrimeFieldClosure p) → Ω.UnitFiltration) →
      OnePoint (PrimeFieldClosure p) → Ω.UnitFiltration

-- P.M67832:44–48
def primeNode (p : ℕ) [Fact p.Prime] : OnePoint (ZMod p) ↪ OnePoint (PrimeFieldClosure p) :=
  ⟨OnePoint.map (algebraMap (ZMod p) (PrimeFieldClosure p)),
    Option.map_injective (algebraMap (ZMod p) (PrimeFieldClosure p)).injective⟩
"""
    model = original(directory, "P.M30832", (44, 89))
    model = model.replace("M.F", "M.UnitFiltration").replace("Ω.F", "Ω.UnitFiltration")
    model = model.replace("w080701.v099498", "frameVector")
    model = model.replace(": Prop extends w199202", "(ops : Operations M) : Prop extends w199202")
    model = model.replace("(κ : ℝ) where", "(κ : ℝ) (ops : Operations Ω) where")
    model = model.replace("w760996 m κ ζ", "w760996 m κ ζ ops")
    model = model.replace("v090231 p ", "ops.interpolate ").replace("w926984 p ", "ops.evaluate ")
    model = model.replace("v343061 p s", "primeNode p s")
    yield rename(model, FULL_NAMES, "P.M30832")
    yield """variable {m : ℕ} {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} {ops : Operations Ω}
    (X : w248723 m Ω κ ops)

def project : FrameSystem m Ω κ where
  assign := X.ζ
  laws := ⟨X.w727006.mass, X.w727006.pos, X.w727006.bot, X.w727006.top, X.w727006.mod,
    X.w727006.w361286, X.w727006.w107468, X.w727006.w871252⟩
  action := ⟨X.act, X.w163620⟩

variable {π : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m} (h : WordProjection π)
"""
    lines = source.splitlines()

    def header(first, last):
        s = "\n".join(lines[first - 1:last]).split(" :=", 1)[0]
        s = s.replace("X.a (", "lengthActionHom X.act (")
        s = s.replace("X.w665050 h", "originalPair X h").replace("X.w", "(project X).w")
        s = s.replace("X.v836415", "(project X).v836415")
        return rename(s, NAMES, MODULES[0])

    for first, last, args in [(168, 168, "v"), (171, 171, "v"), (174, 174, "a u D t"),
                              (177, 177, "D 𝔴"), (183, 183, "h v"), (194, 194, "h v"),
                              (199, 199, "h v f"), (204, 205, "h v D t")]:
        if first == 183:
            definition = lines[180].replace("def w665050", "def originalPair")
            definition = definition.replace("X.w883369", "(project X).w883369")
            yield rename(definition, NAMES, MODULES[0])
            yield "example : originalPair X h = (project X).projectionPair h := rfl"
        kind, name, rest = header(first, last).split(" ", 2)
        if kind != "theorem":
            raise ValueError(f"Expected P.M22993 theorem at line {first}")
        yield f"example {rest} := (project X).{name} {args}"
    # P.M22993:168–206 contains eight theorems and the pair definition.
    yield "end " + ns + "\nend\n"


def comparisons(directory):
    sources = {module: original(directory, module) for module in MODULES}
    rows = list(ledger(sources))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check word projections ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    bridge = "\n\n".join(full_frame(directory, sources[MODULES[0]]))
    return body(sources, ISOLATED) + bridge + check.replace("EXPECTED_VALUES", "2")


SUITES = {TABLE: comparisons}
