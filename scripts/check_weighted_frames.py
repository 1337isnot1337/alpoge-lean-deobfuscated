"""Replay all of P.M92575 on the full frame laws."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import index
from check_geometry_support import READING
from check_word_projections import FULL_NAMES
from check_local_geometry import rename, stripped

TABLE = "abc-weighted-frames"
FILE = "RationalAbc/LocalEstimate/WeightPairs.lean"
MODULE = "P.M92575"
NAMES = {
    "v657442": "vectorSpan", "w796965": "weightSpace", "w161170": "CarriesWeights",
    "w735106": "GradedBy", "w425505": "BlockFrame.shearMap",
    "w965476": "BlockFrame.shearMap_apply", "w466190": "BlockFrame.shearMap_inverse",
    "w519805": "BlockFrame.shear", "w892202": "BlockFrame.shear_apply",
    "w030014": "BlockFrame.shear_add", "w222168": "BlockFrame.shear_zero",
    "w705900": "mem_standardHyperplane", "w314679": "eraseCoordinate",
    "w353116": "twoLevelSpan", "a": "actionHom", "w217645": "action_assign",
    "w677758": "transport", "w434651": "action_torus", "w046511": "transport_periodic",
    "w515262": "opposite_of_complement", "w883369": "complementaryPair",
    "w635643": "cancels_of_split", "w470989": "assign_sup",
    "w031225": "common_opposite_distribution", "w972567": "line_distribution",
    "w523976": "basis_distribution_no_atoms", "w957648": "exists_coordinate_cells",
    "C": "jointCells", "v957874": "weightedCoordinate", "w863860": "cell_coordinate",
    "w826471": "cell_neg_coordinate", "w325211": "weightedCoordinate_zero",
    "w965969": "weightedCoordinate_single", "w411955": "weightedCoordinate_add",
    "w336226": "weightedCoordinate_zsmul", "w661022": "weightedCoordinate_neg",
    "w486091": "integrable_weightedCoordinate", "v945348": "weightPair",
    "w110838": "singlePair", "w330332": "weightPair_eq",
    "w316189": "singlePair_eq_complement", "w662417": "weightPair_add",
    "w003283": "weightPair_zero", "w778701": "singlePair_up", "w198644": "singlePair_down",
    "w665844": "weightPair_indicator", "w646789": "weightPair_zero_one",
    "w571133": "linePair_zero", "w439379": "weightPair_neg",
    "w929397": "weightPair_cancels", "w773455": "weightPair_nonzeroLevel",
    "w464648": "cancellingWeights", "w834862": "cancels_of_graded",
    "w533742": "commutesWith_weightPair", "w246775": "transportedWeights",
    "w659082": "nonzeroLevel_mem", "w684678": "transport_weightPair",
    "w456032": "transport_linePair", "w147110": "line_cancels", "w278568": "periodic_add",
    "w526364": "periodic_neg", "w932938": "torus_add_error",
    "w089411": "periodic_of_prime_pow_mul", "w573381": "hv", "w573091": "down'",
    "w004690": "hscale",
}
SHARED = {
    "w978653": "hyperplane_eq_supported", "w414776": "span_eq_supported",
    "w528877": "mem_hyperplane", "w705636": "finite_support_fg",
    "w014114": "cofinite_support_containsTail", "w881579": "isCompl_supported",
    "w080881": "isCompl_of_coord_one", "w079863": "hyperplane_containsTail",
    "w442990": "nonzeroLevel_zero", "w897848": "nonzeroLevel_apply",
    "w963056": "sum_nonzeroLevel", "w875545": "supported_complement",
    "w828692": "split_at_level", "w420018": "MeasureLattice",
    "w020489": "levelFiltration_zero", "w246466": "levelFiltration_add",
    "w104392": "cancels_levelFiltration", "w903466": "MetricCone",
    "w986523": "coneNorm_zero", "w880964": "IsOpposite", "w746031": "CancelsOnSteps",
    "w271414": "cancels_on_box_pair", "w224517": "opposite", "w161072": "box_disjoint",
    "w480590": "sum_of_codisjoint", "w802354": "sq_norm", "w143768": "orthogonalPairs",
    "v570375": "no_atoms", "w103036": "levelSpan_full",
    "w601781": "isFrameVector_frameVector", "w573973": "logIndex_levelSpan",
    "w095080": "memLp_of_cell_eq_step", "w322504": "ValuedSpace", "w816164": "OppositePair",
    "w697109": "CommutesWith", "w961386": "commutesWith_spectralEval",
    "w383202": "map_torus", "w509382": "SquareIntegrableCoordinate",
    "w094551": "coordinatePair", "w631184": "coordinatePair_eq",
    "w033884": "valuePreservingAutos", "w249114": "UniformStepError",
    "w287216": "unitAction", "w886527": "lengthActionHom",
    "w644171": "lengthActionHom_mul_unitAction", "w702044": "PrimeFieldClosure",
    "w880008": "preservesLength", "w392085": "act", "w939713": "act_box",
    "w401747": "act_zero", "w357961": "LinearSystems",
    "w560388": "Coordinates.GaussianGrid", "w804277": "BlockSupport",
    "w248723": "WeightedFrame", "w199202": "BlockLaws", "w617383": "BlockVector",
    "v663444": "basisVector", "w415338": "ContainsTail", "w943200": "BlockSubmodule",
    "w234091": "BlockFrame", "w480725": "Admissible", "v481252": "BlockFrame.image",
    "v008408": "distribution", "w339841": "logIndex", "v777704": "nonzeroLevel",
    "w499190": "levelFiltration", "w560912": "LatticeFiltration", "w911999": "CancelsOnIndicator",
    "w960171": "CellConstruction", "w766448": "measurable", "w807418": "down",
    "v688623": "spectralEval", "w163620": "equivariant", "w727006": "laws",
    "w990904": "cancels_on_steps", "w943628": "cancels_of_le", "v286093": "PeriodicBound",
    "v274980": "map_iff", "v480196": "swap", "w509634": "UniformPeriodicBound",
    "w546948": "periodicBound_refine", "w561151": "periodicBound_add",
    "w950161": "torus_add_stepError", "tow199202": "toBlockLaws",
}


def body(source, teaching=False):
    if teaching:
        # Reuse the published vector-span and shear implementations.
        lines = source.splitlines()
        source = "\n".join(lines[:18] + lines[19:22] + lines[40:])
        source = source.replace("def a :", "def actionHom :").replace("X.a ", "X.actionHom ").replace("[a,", "[actionHom,")
        source = source.replace("def C :", "def jointCells :").replace("X.C", "X.jointCells")
    text = stripped(source)
    text = text.replace("open w903466 w357961.w080701", "open MetricCone BlockSubmodule ValuedSpace")
    text = "open RationalAbcReading.Lifts\n" + text
    text = text.replace("w804277.co ", "w804277.supported ").replace("w804277.co,", "w804277.supported,")
    text = text.replace("hyp (1 : w234091 p m)", "hyperplane p m").replace("hyp 1", "hyperplane p m")
    text = text.replace("Ω.F", "Ω.UnitFiltration").replace("X.ζ", "X.assign").replace(".tor ", ".torus ")
    text = text.replace("(X : w248723 m Ω κ)", "{ops : FrameOperations Ω} (X : w248723 m Ω κ ops)")
    text = text.replace("X.v836415", "X.laws.toBlockLaws.perturbedPair").replace(", v836415]", ", BlockLaws.perturbedPair]")
    text = text.replace(".w957648.imp", ".exists_joint_cells.imp")
    text = text.replace("_root_.w357961", "_root_." + READING + ".w357961")
    text = text.replace("simp [ne]", "simp [basisVector, ne, ne.symm]").replace("h (by simp)", "h (by simp [basisVector])")
    text = text.replace("w080881 (by simp)", "w080881 (by simp [basisVector])")
    text = text.replace("(by simp))\ntheorem w523976", "(by simp [basisVector]))\ntheorem w523976")
    text = text.replace(", BlockLaws.perturbedPair]", ", BlockLaws.perturbedPair, v657442]")
    text = text.replace("w880008 g)]; rfl", "w880008 g)] <;> rfl")
    table = SHARED | NAMES if teaching else SHARED
    table = {k: v for k, v in table.items() if k not in {"a", "C"}}
    return "\n".join(["noncomputable section", "namespace " + READING,
                      rename(text, table, MODULE),
                      "end " + READING, "end\n"])


def ledger(source):
    root = "RationalAbc/LocalEstimate/"
    targets = {}
    for file in (FILE, root + "FrameSystem.lean", root + "FrameShears.lean"):
        for line, item in index(file, (ROOT / file).read_text(encoding="utf-8")).items():
            kind, name = item
            targets[kind, name.split("._root_.")[-1]] = file, line
    for line, (kind, name) in index(MODULE, source).items():
        name = name.split("._root_.")[-1]
        target = READING + "." + rename(name, SHARED | NAMES, MODULE)
        file, loc = targets.pop((kind, target))
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=file,
                   reading_line=loc)
    if any(file == FILE for file, _ in targets.values()):
        raise ValueError("Unmapped weighted-frame declaration")


def frame_roundtrip(directory):
    # Preserve every field of the ambient record, including the unused extension.
    model = original(directory, "P.M30832", (81, 89))
    model = model.replace("w080701.v099498", "frameVector").replace("w760996 m κ ζ", "FrameLaws m κ ζ ops")
    model = model.replace("M.F", "M.UnitFiltration").replace("Ω.F", "Ω.UnitFiltration")
    model = model.replace("(κ : ℝ) where", "(κ : ℝ) (ops : FrameOperations Ω) where")
    return "\n".join(["noncomputable section",
        "namespace " + READING + ".LinearSystems.Coordinates.GaussianGrid.FrameReplay",
        "open BlockSubmodule", "variable {p : ℕ} [Fact p.Prime]",
        rename(model, FULL_NAMES, "P.M30832"), """
variable {m : ℕ} {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} {ops : FrameOperations Ω}

def toReading (x : w248723 m Ω κ ops) : WeightedFrame m Ω κ ops :=
  ⟨x.act, x.ζ, x.w727006, x.w163620, x.w517237⟩
def toArchive (x : WeightedFrame m Ω κ ops) : w248723 m Ω κ ops :=
  ⟨x.act, x.assign, x.laws, x.equivariant, x.extension⟩
example (x : w248723 m Ω κ ops) : toArchive (toReading x) = x := rfl
example (x : WeightedFrame m Ω κ ops) : toReading (toArchive x) = x := rfl
""", "end " + READING + ".LinearSystems.Coordinates.GaussianGrid.FrameReplay", "end\n"])


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check weighted-frames ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return frame_roundtrip(directory) + body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
