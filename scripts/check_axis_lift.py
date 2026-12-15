"""Replay P.M62710 with an independent four-index record."""

import csv

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, stripped

TABLE = "abc-axis-lift"
FILE = "RationalAbc/LocalEstimate/AxisLift.lean"
MODULES = ("P.M62710",)
NAMES = {
    "w357961": "LinearSystems", "w560388": "Coordinates.GaussianGrid",
    "w364233": "AxisLift", "w234091": "BlockFrame", "v481252": "BlockFrame.image",
    "w617383": "BlockVector", "v663444": "basisVector", "w943200": "BlockSubmodule",
    "v657442": "vectorSpan", "v642264": "levelSpan", "w426864": "image_sup",
    "w002690": "image_span", "w796965": "weightSpace", "w161170": "CarriesWeights",
    "w735106": "GradedBy", "w519805": "BlockFrame.shear",
    "w892202": "BlockFrame.shear_apply", "w030014": "BlockFrame.shear_add",
    "w222168": "BlockFrame.shear_zero", "w705900": "mem_standardHyperplane",
    "w314679": "eraseCoordinate", "w353116": "twoLevelSpan", "hyp": "frameHyperplane",
    "v646410": "frame_mul_apply", "w650187": "image_vectorSpan", "w306453": "shear_fix",
    "w547287": "image_shear_of_off", "w089774": "shear_neg_eq_inverse",
    "w114046": "image_shear_of_stable", "w214036": "mem_weightSpace",
    "w743046": "shear_carries_equal_weights", "w417160": "graded_of_one_weight",
    "w087803": "graded_sup", "w635908": "graded_single_of_off", "w636103": "graded_axis",
    "w062002": "twoLevelSpan_cast", "w726401": "vectorSpan_fg",
    "w721190": "twoLevelSpan_fg", "w113902": "vectorSpan_off",
    "w333886": "twoLevelSpan_off", "w229434": "graded_zero_slope",
    "w312066": "shear_add_slope", "v132842": "scaledPlane", "w903656": "scaledPlane_fg",
    "w154840": "graded_scaledPlane", "w306894": "scaledPlane_off",
    "w712753": "mem_two_spans", "w945500": "scaledPlane_le_plane", "w227866": "mem_plane",
    "w239743": "plane_complement", "w759556": "scaledPlane_levels",
    "w211114": "image_shear_scaledPlane", "v817492": "FourDistinct", "w085426": "ab",
    "w910061": "bc", "w236842": "bd", "w032052": "exists_four_distinct",
    "w308357": "copyPair", "w948645": "copyPair_apply", "w213132": "shear_pair_commutes",
    "w971797": "image_copyPair", "w777497": "erase_copyPair", "w534655": "sup_translate",
    "w958752": "image_sup_plane", "w401622": "annihilator_divisible",
    "w585789": "complementary_powers", "w468606": "image_inf_plane",
    "w664862": "joined_inf_plane", "w573381": "hv",
}


def body(sources, prefix):
    text = stripped(sources[MODULES[0]])
    # The qualified v099498 denotes a frame vector in this namespace.
    text = text.replace("w080701.v099498", "frameVector")
    grid = READING + ".LinearSystems.Coordinates.GaussianGrid"
    text = text.replace("open w357961.w080701", "open " + grid + " " + grid + ".BlockSubmodule")
    return "\n".join(["noncomputable section", "namespace " + prefix,
                      rename(text, NAMES | {"v657442": "_root_." + grid + ".vectorSpan"}, MODULES[0]), "end " + prefix, "end\n"])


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
        raise ValueError("Unmapped axis lift declarations")


def comparisons(directory):
    sources = {module: original(directory, module) for module in MODULES}
    rows = list(ledger(sources))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check axis lift ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    return body(sources, ISOLATED) + check.replace("EXPECTED_VALUES", "2")


SUITES = {TABLE: comparisons}
