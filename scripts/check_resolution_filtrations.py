"""Replay all integer-resolution laws of archive P.M41338."""

import csv
import re

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, stripped

TABLE = "abc-resolution-filtrations"
MODULE = "P.M41338"
DIR = "RationalAbc/LocalEstimate/"
FILE = DIR + "ResolutionFiltrations.lean"
REUSE = {
    "GridInputs": {18},
    "SpectralRank": {42, 43, 45, 46, 47, 48, 60},
    "SpectralTransport": {73},
    "IntegerResolution": {65, 74, 77, 115, 119, 123, 128, 135, 136, 138, 150},
}
NAMES = {
    "w357961": "LinearSystems", "w080701": "Coordinates.GaussianGrid",
    "v825352": "resolutionImage", "Stab": "ResolutionStable", "w221558": "length_mapEnd_unit",
    "w547876": "exists_hom_for_unit", "w960654": "homForUnit", "w158848": "homForUnit_apply",
    "w577193": "homForUnit_length", "w610807": "actOnFiltration", "w440119": "step_actOnFiltration",
    "w543881": "mul_actOnFiltration", "w836857": "actOnFiltration_box",
    "w777593": "actOnFiltration_smul", "w767119": "coneInner_actOnFiltration",
    "w551076": "actOnFiltration_eq_of_stable", "w613999": "operatorImage_mul",
    "w675749": "operatorImage_mul_le", "w278915": "operatorImage_add_le",
    "w305339": "operatorImage_eq_bot", "w210015": "operatorImage_le_iff_mul",
    "w291878": "mapEnd_le_operatorImage", "w832570": "length_operatorImage",
    "v665726": "zero", "v122109": "one", "v121055": "sub", "v078602": "sum",
    "w521557": "eq_zero_of_rank_bound", "w067741": "IntegerResolution", "w775305": "orthogonal",
    "v494659": "atLeast", "v269580": "below", "w083006": "SupportedIn", "w425475": "proj_mul",
    "w087908": "sum_columns_mul_proj", "w251827": "sum_mul_proj", "w615180": "sum_mul_sum",
    "w912097": "tendsto_rank_remainder", "w626800": "summable_lengths",
    "w067739": "summable_shifted_squares", "w357731": "image_columns", "w061948": "ext_columns",
    "w068013": "ext_rows", "v378646": "assemble", "v688623": "diagonal", "w984951": "diagonal_mul",
    "w459284": "mul_diagonal", "w105532": "diagonal_map_mul", "w249843": "diagonal_map_add",
    "w817256": "diagonal_map_smul", "w181547": "diagonal_one", "w768415": "stable_of_blocks",
    "w505550": "stable_of_blocks_and_projections", "w606335": "_stable",
    "w522434": "stable_diagonal", "v780494": "projectOnto", "w936783": "projectOnto_mul_proj",
    "w051792": "projectOnto_mul", "w020030": "projectOnto_idempotent", "w622687": "one_sub_projectOnto",
    "w861796": "projectOnto_singleton", "w537022": "projectOnto_difference",
    "w554909": "mapEnd_image_projectOnto", "w983829": "image_projectOnto",
    "w390620": "atLeast_eq_image", "v255247": "below_eq_image", "w474072": "antitone_atLeast",
    "v512986": "monotone_below", "w773080": "image_le_atLeast", "w746417": "image_le_below",
    "v538817": "isCompl_atLeast_below", "w388229": "mapEnd_atLeast", "w774933": "mapEnd_below",
    "w486888": "stabilizes_iff_split", "v952861": "reflected", "w367837": "atLeast_reflected",
    "w545487": "length_projectOnto_le", "w765423": "tendsto_mul_length_atLeast",
    "w660976": "iSup_atLeast", "w914411": "iInf_atLeast", "w910207": "integrable_upper_tail",
    "w047005": "upperLaws", "w316692": "lowerLaws", "v204373": "upperFiltration",
    "w453511": "step_upperFiltration", "w290717": "step_lowerFiltration",
    "w431398": "opposite_filtrations", "w023243": "cancelsOnIndicator_iff_stabilizes",
    "w281340": "atLeast_eq_bot", "w779571": "below_eq_bot", "w843813": "atLeast_eq_top",
    "w155751": "integralLevels_even", "w909293": "nested_mul_difference",
    "v826406": "difference_mul_difference", "w342274": "difference_mul_next",
    "v480167": "exists_nested_projectors", "w979834": "image_le_sup_differences",
    "w756381": "exists_of_cut_pairs", "w931247": "exists_resolution_of_opposite",
    "w259713": "imA", "w854394": "idemDiff", "w594975": "lengthDiff",
}
SHARED = {
    "w903466": "MetricCone", "w530770": "coneInner", "w880964": "IsOpposite",
    "w581649": "integrableOn_mul_tail", "w123700": "val_iSup_le_tsum",
    "w516254": "split_step_strict_complement", "w832482": "summable_sq_floor_masses",
    "w497637": "isCompl_iSup", "w750518": "opposite_of_dense_isCompl", "w023178": "IsFiltration",
    "v747052": "SubmoduleModel", "w322504": "ValuedSpace", "w775052": "endomorphismAlgebra",
    "v945542": "mapEnd", "w135733": "mapEnd_mul", "w830938": "mapEnd_one", "w661116": "mapEnd_zero",
    "w588601": "mapEnd_add_le", "w009068": "exists_projector_of_isCompl", "w388351": "mapEnd_le_iff_split",
    "w694147": "CompleteValuedLattice", "w974805": "eq_bot_of_val_nonpos", "w446637": "tendsto_val_iSup",
    "w630051": "tendsto_val_iInf", "w245241": "mapEnd_smul_le", "w962122": "mapEnd_sum_le",
    "w571547": "mapEnd_top_mul_le", "w827412": "mapEnd_top_le_iff_left_mul",
    "w551292": "isCompl_mapEnd_idempotent", "w989222": "mapEnd_iSup", "w472516": "length_add_of_isCompl",
    "w372272": "le_of_eventually_le_sup_of_tendsto_zero", "w316784": "mapEnd_mono",
    "w847496": "length_nonneg", "w168669": "length_mono", "w481802": "eq_of_le_of_length_ge",
    "w127528": "mapUnitFiltration_box", "w919229": "mapUnitFiltration_smul",
    "w948989": "coneInner_mapUnitFiltration", "w553964": "subspaceLength", "w629957": "dim_bot",
    "w230914": "val_eq_dim", "w842033": "mapUnitFiltration", "v857391": "operatorRank",
    "w445682": "operatorRank_nonneg", "w794152": "operatorRank_eq_zero", "w776086": "operatorRank_add_le",
    "w606456": "operatorRank_mul_le", "w672522": "operatorRank_add_orthogonal", "w509447": "exists_sum_in_rank",
    "w911999": "CancelsOnIndicator", "w927538": "step_smul_of_ne_zero", "v008408": "distribution",
    "v296260": "unitLength", "w712659": "mapEnd_sub_le", "w560912": "LatticeFiltration",
    "w924329": "mapEnd_top_eq_bot_iff", "w143785": "integrablePositive", "w394606": "integrableNegative",
    "w327685": "IntegralLevels",
}


def adapted(source):
    text = stripped(source).replace("M.F", "M.UnitFiltration")
    text = text.replace(" v767560 w904492", "").replace(" Topology Polynomial", " Topology")
    text = text.replace("w322504.w353791", "ValuedSpace.exists_length_hom_of_unit")
    text = text.replace("v747052.w353791", "SubmoduleModel.exists_hom_of_unit")
    text = text.replace("w322504.w948958", "ValuedSpace.totalValue_unit, show M.totalValue = M.unitLength from rfl")
    text = text.replace("G.w047005.w392085", "LatticeFiltration.ofLaws _ G.upperLaws")
    text = text.replace("G.w316692.w392085", "LatticeFiltration.ofLaws _ G.lowerLaws")
    text = text.replace("G.w431398.w023243", "G.opposite_filtrations.cancelsOnIndicator_iff_split")
    text = text.replace("h.v538817 hi", "h.isCompl_of_no_atom hi")
    text = text.replace("[hb.le]", "[(Set.mem_Iio.mp hb).le]")
    # P.M41338:161. Expand the two products before collecting like terms.
    text = text.replace(":= by noncomm_ring", ":= by rw [sub_mul, one_mul, mul_sub, mul_one]; abel")
    # Inline the zero case of P.M19127:91–92 on the shared IntegralLevels.
    text = text.replace("simpa using w327685.v665726",
                        "simp [IntegralLevels, LatticeFiltration.step_zero, Int.ceil_nonpos]")
    return rename(re.sub(r"\bw'", "lowerFiltration", text), SHARED | NAMES, MODULE)


def body(source, prefix):
    return "\n".join(["noncomputable section", "namespace " + prefix,
                      "open RationalAbcReading.Lifts " + READING + ".LinearSystems",
                      "open RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation",
                      adapted(source), "end " + prefix, "end\n"])


def ledger(source):
    paths = {line: DIR + name + ".lean" for name, lines in REUSE.items() for line in lines}
    targets = {path: {item: line for line, item in index(path, (ROOT / path).read_text()).items()}
               for path in [FILE, *set(paths.values())]}
    for line, (kind, name) in index(MODULE, source).items():
        path = paths.get(int(line), FILE)
        target = READING + "." + rename(name.replace(".w'", ".lowerFiltration"), NAMES, MODULE)
        loc = targets[path].pop((kind, target))
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=path, reading_line=loc)
    if targets[FILE]:
        raise ValueError("Unexpected declaration in " + FILE)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check integer resolution ledger")
    # Choice of an assembled operator and proofs stored in a reflected
    # resolution can introduce local auxiliaries. Re-elaborate these five
    # definitions on the shared IntegerResolution and compare their actual
    # values without attempting to identify generated proof names.
    direct = {135, 171, 223, 303, 304}
    code = original(directory, MODULE, (9, 14), (71, 72), (135, 135), (171, 171),
                    (223, 230), (303, 304))
    shared = body(code + "\nend w067741\nend w357961.w080701", READING)
    pairs = []
    for row in rows:
        if int(row["source_line"]) in direct:
            target = row["reading_name"]
            ns, item = target.rsplit(".", 1)
            shared = shared.replace("def " + item + " ", "def source_" + item + " ")
            pairs.append(f"(`{ns}.source_{item}, `{target})")
    if len(pairs) != len(direct):
        raise ValueError("Missing shared resolution checks")
    rows = [r for r in rows if int(r["source_line"]) not in direct]
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    values = sum(row["kind"] in {"def", "abbrev"} for row in rows)
    return "\n".join([body(source, ISOLATED), check.replace("EXPECTED_VALUES", str(values)),
                      shared, CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])


SUITES = {TABLE: comparisons}
