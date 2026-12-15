"""Replay length transport and filtration comparisons on the shared carriers."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-step-comparison"
MODULES = ("P.M18360", "P.M26886")
FILE = "RationalAbc/LocalEstimate/StepComparison.lean"
NAMES = {
    "w423731": "length_comap_selection_equiv", "w487361": "mem_finite_iInf",
    "w669972": "length_map_of_comap_bot", "w698036": "val_step_le_shift_add",
    "w281593": "val_step_le_of_tendsto", "w587381": "distribution_eq_of_tendsto",
    "w798857": "smul_mono", "w908556": "truncate_mono", "w139378": "smul_translate",
    "w701346": "tendsto_translate",
}
SHARED = {
    "w357961": "LinearSystems", "v747052": "SubmoduleModel", "w322504": "ValuedSpace",
    "w553964": "subspaceLength", "v663963": "comap2", "w996693": "selectionMatrix",
    "w361357": "length_eq_map_add_kernel", "w998530": "ext2", "v860310": "mem_bot2",
    "w708436": "mem_map_reindex", "w336600": "mem_comap_reindex", "w629957": "dim_bot",
    "w560912": "LatticeFiltration", "w903466": "MetricCone", "w919496": "ValuedLattice",
    "w694147": "CompleteValuedLattice", "w178012": "sq_shift_mul_rel_le_dist_sq",
    "w472769": "val_mono", "w945007": "tendsto_val_step_left", "v008408": "distribution",
    "w556583": "distribution_eq_of_tail", "w212221": "distribution_Ici",
    "v050755": "smul_eq_scale", "w994537": "step_scale", "v311397": "truncate",
    "w664324": "step_truncate", "v933416": "translate", "w927538": "step_smul_of_ne_zero",
    "w328518": "step_translate", "v296260": "totalValue", "w600814": "dist_translate",
    "w363269": "dist_le_of_le_shift",
}


def body(archive, teaching=False):
    names = SHARED | NAMES if teaching else SHARED
    chunks = ["noncomputable section", "namespace " + READING, "open RationalAbcReading.Lifts"]
    for module, source in archive.items():
        chunks.extend(["\n-- Project 11 · " + module, "section", rename(stripped(source), names, module), "end"])
    return "\n".join([*chunks, "\nend " + READING, "end\n"])


def comparisons(directory):
    archive = {m: original(directory, m) for m in MODULES}
    rows = list(source_rows(FILE, archive, SHARED | NAMES))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check step-comparison ledger")
    pairs = ",\n    ".join(
        f"(`{READING}.{rename(r['source_name'], SHARED, r['source_module'])}, `{r['reading_name']})"
        for r in rows
    )
    return body(archive) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
