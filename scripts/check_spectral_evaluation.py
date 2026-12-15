"""Re-elaborate all of archive P.M39365, including the three records."""

import csv

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename
from check_spectral_cells import NAMES as FIBERS, SHARED

TABLE = "abc-spectral-evaluation"
FILE = "RationalAbc/LocalEstimate/SpectralEvaluation.lean"
PAIR = "RationalAbc/LocalEstimate/ThresholdBlocks.lean"
MODULE = "P.M39365"
PREFIX = ".LinearSystems.Coordinates"
NAMES = SHARED | FIBERS | {
    "w481656": "CountableFibers", "w766448": "measurable", "w361913": "countable_range",
    "v499985": "measurableSet_preimage", "v908891": "pair", "v902640": "of_int",
    "v371112": "indicator_one", "v378646": "exists_scalar_on_fibers", "w932676": "exists_cell_eval",
    "w571012": "cellEval", "w165171": "cellEval_one", "w409202": "cellEval_mul",
    "w086005": "cellEval_add", "w148283": "cellEval_smul", "w999259": "operatorImage_cellEval",
    "w481402": "cellEval_default", "w908007": "operatorRank_cellEval_sub",
    "w562478": "Indicators", "w289628": "indicator_mul_indicator",
    "w873044": "indicator_idempotent", "w533913": "one_sub_indicator",
    "w312334": "operatorImage_indicator", "w630465": "cellEval_on_constant_set",
    "w698746": "ext_on_fiber_projectors", "w269848": "tendsto_fiber_expansion",
    "w546364": "mapEnd_cellEval_le", "w538317": "respectsCells_iff_stable_indicators",
    "w737917": "cellEval_stable", "w926188": "respectsCells_of_stable_indicators",
    "w303348": "cellEval_commute", "w573352": "map_cellEval",
    "w477990": "cellEval_comp", "w099887": "mapsSteps_of_generating_ring",
    "w816164": "OppositePair", "w807418": "down", "w224517": "opposite",
    "v480196": "swap", "w911999": "CancelsAt", "w746031": "CancelsOnSteps",
    "w957648": "exists_real_cells", "v205952": "spectralCells", "w654965": "cell_Ici",
    "w757835": "cell_Iic_neg", "w917099": "cell_Iic", "w386315": "respectsCells_iff_cancelsAt",
    "w905591": "cell_unique", "v688623": "spectralEval", "w697109": "CommutesWith",
    "w196339": "map_spectralEval", "w988799": "swap_spectralEval",
    "w095933": "operatorImage_Ici", "w114777": "operatorImage_Iic_neg",
    "w522434": "spectralEval_stable", "w233240": "commutesWith_iff_stable_steps",
    "w961386": "commutesWith_spectralEval", "v308409": "units_inv",
    "w625158": "cancelsAt_mapEnd", "w990904": "cancelsOnSteps_unitAction",
    "w963078": "unitAction_eq_of_stable", "w037675": "floorIndex",
    "w706709": "countableFibers_floorIndex", "w795338": "spectralEval_character_mul",
    "w447978": "spectralEval_character_one", "tor": "torus", "w808315": "torus_val",
    "v780494": "floorProjector", "w457392": "preimage_floorIndex_Ici",
    "w983829": "operatorImage_floorProjector", "w667667": "summable_floorProjector_moment",
    "w931247": "exists_floor_resolution", "w383202": "map_torus",
    "w509382": "SquareIntegrableCoordinate", "w094551": "coordinatePair",
    "w199735": "coordinatePair_up", "w379764": "coordinatePair_down",
    "w668163": "spectralEval_coordinatePair", "w631184": "coordinatePair_eq",
    # Shared prerequisites and local binders.
    "w433116": "remainder", "w745764": "hE'", "w775305": "orthogonal",
    "w074632": "exists_cell_action", "w509447": "exists_sum_in_rank", "w445682": "operatorRank_nonneg",
    "w168669": "length_mono", "w521557": "eq_zero_of_rank_bound", "w606456": "operatorRank_mul_le",
    "w832570": "length_operatorImage", "w230914": "val_eq_dim", "w962122": "mapEnd_sum_le",
    "w388351": "mapEnd_le_iff_split", "v665726": "zero", "w311867": "projector_eq_of_ranges_eq",
    "w633124": "MapsSteps", "v879065": "SpectralOperator", "w560912": "LatticeFiltration",
    "w880964": "IsOpposite", "v008408": "distribution", "w469112": "OrthogonalPairs",
    "w472739": "cancels_left", "w190929": "cancels_right", "v663963": "pushforward",
    "w556583": "distribution_eq_of_tail", "w023243": "cancelsOnIndicator_iff_split",
    "w289513": "PreservesLength", "w169362": "mapHalf", "w253856": "mapUnitFiltration_isOpposite",
    "w520144": "SlotTransport.operators", "w922136": "app_top", "w147806": "app_mapEnd",
    "v878620": "mapLattice", "w982359": "reverse_cancellation", "w135733": "mapEnd_mul",
    "w287216": "unitAction", "w481802": "eq_of_le_of_length_ge", "w221558": "length_mapEnd_unit",
    "w553964": "subspaceLength", "w832482": "summable_sq_floor_masses",
    "w067741": "IntegerResolution", "v494659": "atLeast", "v269580": "below",
    "w061948": "ext_columns", "w984951": "diagonal_mul", "w499190": "levelFiltration",
    "w966982": "opposite_levelFiltration", "w871590": "step_levelFiltration",
}


def body(source, prefix):
    ns = prefix + PREFIX
    shared = READING + ".LinearSystems"
    text = source.split("open w903466 w357961.w080701\n", 1)[1]
    text = text.rsplit("end w357961.w560388", 1)[0]
    if prefix == READING:
        # The record already lives in ThresholdBlocks. Still generate a
        # separate copy for the replay, checking the constructor as well.
        start = text.index("@[ext] structure w816164")
        text = text[:start] + text[text.index("namespace w816164", start):]
    text = text.replace("_root_.w357961.w560388.", "_root_." + ns + ".")
    text = text.replace("M.F", "M.UnitFiltration")
    # Give the domain and both rays explicitly for elaboration.
    text = text.replace("Set.ext fun q => le_neg", "show {q : Unit → ℝ | q () ≤ -a} = {q | a ≤ -q ()} from Set.ext fun q => (show q () ≤ -a ↔ a ≤ -q () from le_neg)")
    text = text.replace("Set.ext fun b => le_neg", "show {b : ℝ | a ≤ -b} = Set.Iic (-a) from Set.ext fun b => (show a ≤ -b ↔ b ≤ -a from le_neg)")
    text = text.replace("Set.ext fun b => neg_le", "show {b : ℝ | -b ≤ a} = Set.Ici (-a) from Set.ext fun b => (show -b ≤ a ↔ -a ≤ b from neg_le)")
    text = text.replace("Set.ext fun _ => neg_le_neg_iff.symm", "show {x | h x ≤ a} = {x | -a ≤ -h x} from Set.ext fun x => (show h x ≤ a ↔ -a ≤ -h x from neg_le_neg_iff.symm)")
    text = text.replace("C.w911999", "C.RespectsCells").replace("v205952.w911999", "v205952.RespectsCells")
    text = text.replace("w560912.w911999", "LatticeFiltration.CancelsOnIndicator")
    text = text.replace("comm.w957648", "comm.exists_joint_cells").replace("w990904 S", "hSplit S")
    text = text.replace("coord, w990904", "coord, hSplit").replace("G.v688623", "G.diagonal")
    cells = "FiberCells" if prefix == READING else shared + ".Coordinates.FiberCells"
    return "\n".join(["noncomputable section", "open MeasureTheory Filter Topology",
                      "open scoped NNReal ENNReal BigOperators", "namespace " + ns,
                      f"open {shared} {shared}.Coordinates.GaussianGrid",
                      rename(text, NAMES | {"w043537": cells}, MODULE),
                      "end " + ns, "end\n"])


def ledger(source):
    targets = {}
    for file in [FILE, PAIR]:
        for loc, (kind, name) in index(file, (ROOT / file).read_text()).items():
            name = name.split("_root_.")[-1]
            if file == FILE or name == READING + PREFIX + ".OppositePair":
                targets[name] = (kind, file, loc)
    for line, (kind, name) in index(MODULE, source).items():
        name = name.split("_root_.")[-1]
        dest = READING + "." + rename(name, NAMES, MODULE)
        new_kind, file, loc = targets.pop(dest)
        if new_kind != kind:
            raise ValueError(f"Changed kind for {name}")
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=dest, reading_file=file,
                   reading_line=loc)
    if targets:
        raise ValueError("Unmapped spectral evaluation declarations")


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check spectral evaluation ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    return body(source, ISOLATED) + check.replace("EXPECTED_VALUES", "12")


SUITES = {TABLE: comparisons}
