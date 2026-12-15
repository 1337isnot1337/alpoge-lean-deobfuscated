"""Replay all of P.M72738 over the integral monoid algebra."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-witt-symbols"
FILE = "RationalAbc/LocalEstimate/WittSymbols.lean"
MODULE = "P.M72738"
NAMES = {
    "w335606": "SymbolRing", "w059037": "symbolOf", "v463679": "additionDefect",
    "w001567": "defectIdeal", "v384309": "teichmullerEvaluation", "w559825": "symbolOf_mul",
    "w793777": "symbolOf_one", "w382294": "symbolOf_pow", "w954732": "symbolOf_mul_defect",
    "w637632": "additionDefect_mem", "w193812": "teichmullerEvaluation_symbolOf",
    "w076287": "addSubgroup_contains_symbols",
    "w287044": "mem_additiveClosure_of_mem_defectIdeal", "ev": "symbolEvaluation",
    "w052609": "symbolEvaluation_symbolOf", "w402408": "symbolModDefects",
    "w708458": "mem_defectIdeal_of_eval_eq_zero", "w290572": "additionDefect_split",
    "w988572": "mem_closure_of_nonvanishing_defects",
    "w928778": "mem_closure_of_defect_products", "w964676": "prime_mem_defectIdeal",
    "w941369": "defectIdeal_le_square_sup_prime", "w099209": "defectIdeal_le_pow_sup_prime",
    "w461552": "coeff_zero_teichmullerEvaluation",
    "w201965": "pow_dvd_of_mem_defectIdeal_pow",
    "w885865": "mem_defectIdeal_pow_of_pow_dvd", "w708352": "pow_dvd_iff_coeff_eq_zero",
    "w466277": "teichmuller_neg_one", "w391275": "coeff_teichmuller_sum",
    "w998337": "wittSymbol", "w563726": "coeff_teichmullerEvaluation_wittSymbol",
    "w557340": "wittSymbol_congr_frobenius", "w828810": "wittSymbol_add_sub_mem",
    "w771015": "wittSymbol_intCast_sub_mem",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates", "w751357": "stableSymbol",
    "w573381": "hv", "w107972": "twiceHalf",
}


def body(source, teaching=False):
    text = stripped(source).replace("open MeasureTheory Filter Topology", "")
    text = text.replace("open scoped NNReal ENNReal BigOperators", "open scoped BigOperators")
    return "\n".join(["noncomputable section", "namespace " + READING,
                      rename(text, SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


def ledger(source):
    return source_rows(FILE, {MODULE: source}, SHARED | NAMES)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check Witt symbol ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
