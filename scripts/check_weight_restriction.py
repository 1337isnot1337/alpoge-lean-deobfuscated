"""Replay all of P.M24690 on the full frame data."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import READING, index
from check_local_geometry import rename, stripped

TABLE = "abc-weight-restriction"
FILE = "RationalAbc/LocalEstimate/WeightRestriction.lean"
MODULE = "P.M24690"
NAMES = {
    "Over": "Over", "w791260": "OperatorOver", "v665726": "zero",
    "v791575": "of_unitAction", "v122109": "one", "v308409": "inv",
    "v688623": "spectralEval", "w318313": "weightPair_up_add",
    "w701090": "weightPair_up_zero", "w687018": "weightPair_up_neg",
    "w520333": "weightsOver", "w616478": "weightPair_over", "w263898": "extend_at_level",
    "w172310": "remove_level_stepError", "w468492": "remove_level_mapsSteps",
    "w015213": "remove_levels_stepError", "w631435": "RegularAt", "w043923": "of_graded",
    "v464556": "of_prime_pow", "v479243": "sup_disjoint", "w216266": "erase_off_line",
    "v467638": "inter_hyperplane", "w002935": "constant_family",
}
SHARED = {
    "w170315": "disjoint_of_le_hyperplane", "w020489": "levelFiltration_zero",
    "w246466": "levelFiltration_add", "w903466": "MetricCone", "v720974": "zero_scale",
    "w305512": "zero_box", "w574338": "of_cancels", "w746031": "CancelsOnSteps",
    "w472739": "cancels_left", "w426290": "cancels_smul", "w184614": "box_assoc_right",
    "v657442": "vectorSpan", "w224517": "opposite",
    "w995239": "frameHyperplane_containsTail", "w616680": "fg_levelSpan",
    "w938530": "fg_of_le", "v747052": "SubmoduleModel", "w322504": "ValuedSpace",
    "v099498": "shear", "w222759": "sameSum", "w816164": "OppositePair",
    "w697109": "CommutesWith", "w196339": "map_spectralEval",
    "w233240": "commutesWith_iff_stable_steps", "w961386": "commutesWith_spectralEval",
    "v879065": "SpectralOperator", "w287216": "unitAction",
    "w520144": "SlotTransport.operators", "w169362": "mapHalf",
    "w166058": "mapHalf_unitAction", "w088271": "stepError_mapHalf_iff",
    "w232054": "SlotTransport.map_steps", "w702044": "PrimeFieldClosure",
    "w127528": "mapUnitFiltration_box", "w608777": "mapUnitFiltration_zero",
    "w553964": "preserves", "w289513": "PreservesLength", "w357961": "LinearSystems",
    "w560388": "Coordinates.GaussianGrid", "w248723": "WeightedFrame",
    "v663444": "basisVector", "w943200": "BlockSubmodule", "w234091": "BlockFrame",
    "w480725": "Admissible", "v481252": "BlockFrame.image", "w499190": "levelFiltration",
    "w807418": "down", "v688623": "spectralEval", "w727006": "laws", "w990904": "hcancel",
    "v286093": "PeriodicBound", "v480196": "swap", "w509634": "UniformPeriodicBound",
    "w161170": "CarriesWeights", "w735106": "GradedBy", "w314679": "eraseCoordinate",
    "w217645": "action_assign", "w046511": "transport_periodic", "w470989": "assign_sup",
    "v957874": "weightedCoordinate", "v945348": "weightPair", "w110838": "singlePair",
    "w778701": "singlePair_up", "w198644": "singlePair_down", "w439379": "weightPair_neg",
    "w929397": "weightPair_cancels", "w834862": "cancels_of_graded",
    "w684678": "transport_weightPair", "w278568": "periodic_add",
    "w089411": "periodic_of_prime_pow_mul", "w354077": "WeightProjection",
    "w814697": "join_projection", "w788490": "meet_projection",
    "w874673": "submodule_of_line", "w803625": "levelSpan_le",
    "w113902": "other_line_le_hyperplane", "w818459": "isCompl_basis_hyperplane",
    "w843013": "image_eraseCoordinate", "w272689": "gradedBy_single",
    "w411773": "off_coordinate", "w858603": "AvoidsOrContains", "v642264": "levelSpan",
    "w623087": "StepError", "w633124": "MapsSteps", "w867545": "cancels_box",
    "w517237": "extension", "v193183": "remove_shift", "w392597": "RemoveLevel",
    "hyp": "frameHyperplane", "Over": "ArchiveOver", "w640302": "otherFamily",
    "w067924": "hweights", "w119464": "hpair", "w918237": "hstep", "w443008": "hperiod",
    "w043798": "hmapped",
}


def body(source, teaching=False):
    if teaching:
        # The constant-family definition and its reindexing lemma are shared with BasisTori.
        lines = source.splitlines()
        source = "\n".join(lines[:117] + lines[119:172] + lines[173:])
    text = stripped(source).replace("open w903466 w357961.w080701", "open MetricCone BlockSubmodule ValuedSpace")
    text = "open RationalAbcReading.Lifts\n" + text
    text = text.replace("{κ : ℝ}", "{κ : ℝ} {ops : FrameOperations Ω}")
    text = text.replace("w248723 m Ω κ", "w248723 m Ω κ ops").replace("Ω.F", "Ω.UnitFiltration")
    text = text.replace("w080701.v099498", "frameVector").replace("X.ζ", "X.assign").replace("X.C", "X.jointCells")
    text = text.replace("X.w727006.mod ", "X.laws.modular ").replace("w697109.v308409", "w697109.units_inv")
    text = text.replace("w697109.w990904", "w697109.cancelsOnSteps_unitAction")
    text = text.replace("rw [← w232054 ", "unfold mapHalf at add; rw [← w232054 ")
    text = text.replace("w439379]; rfl", "w439379] <;> rfl")
    return "\n".join(["noncomputable section", "namespace " + READING,
                      rename(text, SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


def ledger(source):
    root = "RationalAbc/LocalEstimate/"
    targets = {}
    for file in (FILE, root + "BasisTori.lean"):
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
        raise ValueError("Unmapped weight-restriction declaration")


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check weight-restriction ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
