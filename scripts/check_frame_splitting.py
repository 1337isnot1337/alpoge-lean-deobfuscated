"""Replay all of P.M00706 using the single-vector frame extension."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-frame-splitting"
FILE = "RationalAbc/LocalEstimate/FrameSplitting.lean"
MODULE = "P.M00706"
NAMES = {
    "w560388": "Coordinates.GaussianGrid.BlockSubmodule", "low": "initialBlock",
    "w820074": "IsFrameVector", "w738029": "fg_iff_finite",
    "w049001": "fg_iff_le_initialBlock", "w333862": "not_fg", "v467638": "inf",
    "w529565": "top_containsTail", "w810339": "frameTail_containsTail",
    "w995239": "frameHyperplane_containsTail", "w616680": "fg_levelSpan",
    "w656289": "fg_framePrefix", "w458535": "fg_initialBlock", "w938530": "fg_of_le",
    "v479243": "sup", "w207211": "admissible", "w707779": "initialBlock_eq_prefix",
    "w003388": "prefix_tail_compl", "w370996": "initial_tail_compl",
    "w024065": "split_off_tail", "w402691": "isCompl_initialBlock_tail",
    "w546812": "isCompl_line_hyperplane", "w483624": "isCompl_prefix_tail",
    "w129485": "image_one", "w873907": "image_mul", "w426864": "image_sup",
    "w333718": "image_inf", "w232185": "image_bot", "w002690": "image_span",
    "w295315": "image_levelSpan", "w251338": "image_framePrefix",
    "w035008": "image_frameHyperplane", "w491067": "image_fg_iff",
    "w936807": "image_containsTail_iff", "v481252": "image",
    "w200879": "image_initialBlock_le", "w952789": "eventually_stabilizes_initialBlock",
    "w103036": "levelSpan_full", "w232462": "levelSpan_zero", "w582036": "levelSpan_mono",
    "w713904": "reduce_frameVector_ne_zero", "w201716": "isFrameVector_iff_reduce_ne_zero",
    "w601781": "isFrameVector_frameVector", "w384319": "mem_framePrefix",
    "w105346": "levelSpan_le_framePrefix", "w359324": "extend_prefix_by_zero",
    "w292403": "extend_prefix_with_tail", "w530420": "recover_prefix",
    "w845551": "framePrefix_succ", "w679061": "framePrefix_two",
    "w849368": "twistedPlane_eq_prefix", "w623541": "plane_eq_prefix",
    "v941511": "relIndex_ne_zero", "w424097": "logIndex_eq_zero_of_le",
    "w836639": "logIndex_inf", "w874460": "logIndex_sup_left", "w069449": "logIndex_add",
    "w125596": "logIndex_modular", "w553034": "logIndex_frameVector_span",
    "w832138": "logIndex_framePrefix", "w573973": "logIndex_levelSpan",
    "w679818": "logIndex_split",
}
SHARED = {
    "w357961": "LinearSystems",
    "w560388": "Coordinates.GaussianGrid.BlockSubmodule.RawFrameSplitting",
    "w389867": "FrameBoxes", "w617383": "BlockVector", "w234091": "BlockFrame",
    "w943200": "BlockSubmodule", "v099498": "frameVector", "v663444": "basisVector",
    "v930599": "framePrefix", "w278090": "frameTail", "v534788": "pow_eq_zero_of_ge",
    "w541646": "full_pow_dvd_iff", "w011503": "pow_dvd_pow_mul_iff",
    "w267035": "pow_ne_zero_of_le", "w230817": "digit_zero_eq_zero_iff",
    "w382320": "addOrderOf_complementary_pow", "v936090": "mem_divisibilityBox",
    "w426821": "sup_boxes", "w975285": "isCompl_spans", "w342276": "frameTail_eq_box",
    "w941024": "framePrefix_eq_box", "w719597": "full_prefix_eq_span",
    "w484661": "exists_twisted_frame", "v265048": "DiagonalIn", "v642264": "levelSpan",
    "w135277": "reduceModPrime", "w231743": "SupportedBelow", "w339841": "logIndex",
    "w415338": "ContainsTail", "w480725": "Admissible", "w666990": "finiteBasisChanges",
    "w788448": "twistedPlane", "w858603": "AvoidsOrContains",
    "w902114": "eventually_supportedBelow", "w911203": "extend_single_vector",
    "hyp": "frameHyperplane", "w174628": "hzero", "w264994": "span_eq_multiples",
    "w391512": "sumLengths", "w566051": "offZero", "w641148": "hge",
    "w821279": "disjointParts", "w990904": "stable",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w080701\n", "")
    text = text.replace("w080701.v099498", "frameVector")
    # Use the common BlockFrame.image in terms. In declaration names
    # v481252 is the theorem asserting that a condition survives this map.
    text = text.replace("v481252", "BlockFrame.image").replace(".BlockFrame.image", ".v481252")
    # Qualify field notation since the replay lives in a nested namespace.
    text = text.replace("h'.mono le_sup_right", "w415338.mono h' le_sup_right")
    text = text.replace("h.mono le_sup_left", "w415338.mono h le_sup_left")
    text = text.replace("(w810339 g d).mono", "w415338.mono (w810339 g d)")
    text = text.replace("h.v467638", "(w415338.v467638 h)")
    text = text.replace("have low :", "have lower :").replace("mono low high", "mono lower high")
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
            raise ValueError("Check frame splitting ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
