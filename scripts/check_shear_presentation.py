"""Compare the elementary generators and the presentation of SL₂ over a field."""
import re

from check_abc import CHECK_PAIRS, checked_pairs, original


def shear_presentation_comparisons(directory):
    """Compare the presentation, including the attributed entry simplifiers."""
    module = "P.M01480"
    pairs = checked_pairs(lambda m: original(directory, m), "abc-shear-presentation.tsv", (module,))
    prefix = "RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame.Presentation"
    # The declaration index skips @[simp] lines. Compare these twelve
    # entry formulas separately in order of appearance (lower, upper, torus).
    entries = re.findall(r"^@\[simp\] private theorem (w\d+) ", original(directory, module, (32, 43)), re.M)
    if len(entries) != 12 or len(set(entries)) != 12:
        raise ValueError("Expected the twelve distinct shear and torus entry simplifiers")
    for i, source in enumerate(entries):
        matrix = ("lower", "upper", "torus")[i // 4]
        pairs.append(f"(`w357961.w080701.{source}, `{prefix}.{matrix}{i // 2 % 2}{i % 2})")

    # Replay the presentation under the shared predicate after checking
    # the two constructors. Spell out calls to the private helpers since
    # field notation would look them up under the reading namespace.
    tail = original(directory, module, (125, 337)).replace("v281166 u v", "Relations u v")
    # Keep the original Weyl word in the rewrite rules. The two versions
    # are definitionally equal but simp, rw and group need the same head.
    for field in ("w405770", "w315343", "w079744", "w365731", "w234738"):
        tail = tail.replace(f"R.{field}", f"(archivedRelations R).{field}")
    tail = re.sub(r"\bR\.([wv]\d{6})\b", r"(v281166.\1 R)", tail)
    return "\n".join([
        f"open {prefix} (Relations)",
        original(directory, module, (9, 123)),
        """private theorem archivedRelations {F G : Type} [Field F] [Group G] {u v : F → G}
    (r : Relations u v) : v281166 u v :=
  ⟨r.lower_add, r.upper_add, r.swap_lower, r.swap_upper, r.torus_mul⟩

example {F G : Type} [Field F] [Group G] (u v : F → G) :
    v281166 u v ↔ Relations u v := by
  constructor
  · exact fun r => ⟨r.w405770, r.w315343, r.w079744, r.w365731, r.w234738⟩
  · exact archivedRelations""",
        tail, "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {"abc-shear-presentation": shear_presentation_comparisons}
