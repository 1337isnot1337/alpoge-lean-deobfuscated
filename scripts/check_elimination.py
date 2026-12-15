"""Compare standalone elimination lemmas with their project 11 sources."""

from check_abc import CHECK_PAIRS, ROOT, checked_pairs, original


POLYNOMIAL_MODULES = (
    "P.M13026", "P.M19226", "P.M20280", "P.M31342", "P.M37136", "P.M39999",
    "P.M55705", "P.M66337", "P.M72643", "P.M85644", "P.M90617",
)


def polynomial_comparisons(directory):
    """Standalone elimination lemmas and their fourteen supporting predicates."""
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "abc-polynomial.tsv", POLYNOMIAL_MODULES)
    prelude = checked_pairs(source, "abc-polynomial-definitions.tsv")
    parts = [
        "section",
        original(directory, "P.M90124", (3, 40), (78, 95), (99, 102)),
        "end\nend",
    ]
    for module in POLYNOMIAL_MODULES:
        # Isolate the namespace opens, including Polynomial vs MvPolynomial.
        if module == "P.M19226":
            # Share the nominal predicate only after comparing all three
            # fields, including its binders, under the single record rename.
            record = original(directory, module, (101, 104)).strip()
            path = ROOT / "RationalAbc/Elimination/SaturatedIterateDeterminant.lean"
            expected = record.replace("structure w279396", "structure PolynomialDerivationPreservesDegree")
            if path.read_text(encoding="utf-8").count(expected) != 1:
                raise ValueError("P.M19226 operator record differs from the reading")
            parts.extend([
                original(directory, module, (6, 100)),
                "abbrev w279396 (T : A[X] →+ A[X]) : Prop := "
                "RationalAbcReading.Elimination.PolynomialDerivationPreservesDegree T",
                original(directory, module, (106, 209)),
            ])
        elif module == "P.M37136":
            # Keep the archived statements. Use the reading's proof steps for
            # ideal membership and the expansion of the lower-weight tail.
            parts.extend([
                "section", original(directory, module, (2, 59)),
                "  · convert (Ideal.add_mem _ w736285 w671410) using 1\n    ring",
                original(directory, module, (62, 67)),
                "  convert (Ideal.mul_mem_left _ (-1) w736285) using 1\n  ring",
                original(directory, module, (69, 100)),
                """    have hsum_eq : (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) = monomial β' c * H := by
      simp_rw [← monomial_mul_monomial]
      rw [← Finset.mul_sum, ← H.as_sum]
    rw [hsum_eq, show H = G v - X v ^ a v from rfl]
    calc
      monomial β c = monomial β' c * X v ^ a v := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hβ]
      _ = _ := by ring""",
                original(directory, module, (103, 131)), "end\nend",
            ])
        elif module == "P.M66337":
            parts.extend([original(directory, module, (6, 144)), "end"])
        else:
            parts.extend(["section", source(module).split("\n", 1)[1], "end\nend"])
    parts.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(prelude)))
    parts.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(parts)


WITT_SUPPORT_MODULES = (
    "P.M30838", "P.M36259", "P.M59446", "P.M44334", "P.M62557", "P.M86852",
)


def witt_support_comparisons(directory):
    """Product weights, irreducible factors, carries, closed support and one-slot grids."""
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "abc-witt-support.tsv", WITT_SUPPORT_MODULES)
    prelude = checked_pairs(source, "abc-witt-predicates.tsv")
    parts = [
        "noncomputable section",
        # Coordinate polynomial ring and expansion, translation and evaluation.
        original(directory, "P.M36453", (8, 36), (40, 43), (46, 46), (55, 89), (93, 93), (106, 106)),
        original(directory, "P.M01690", (8, 11), (277, 277)),
        original(directory, "P.M44118", (9, 16), (37, 39), (358, 358)),
        # The addition carry only needs the subring and first-coefficient lemmas.
        original(directory, "P.M14500", (7, 30), (43, 43)),
        original(directory, "Q.M31110", (7, 7), (60, 62), (94, 101), (142, 144), (62, 62), (147, 147), (230, 284)),
        # Compare the actual supporting predicates separately from the six full files.
        "section",
        original(directory, "P.M00775", (4, 10), (15, 20), (38, 46), (70, 81), (86, 86), (108, 108)),
        "end\nend",
    ]
    for module in WITT_SUPPORT_MODULES:
        if module == "P.M59446":
            parts.append(original(directory, module, (7, 54)))
        else:
            count = 2 if module == "P.M44334" else 1
            parts.extend(["section", source(module).split("\n", count)[-1], "end\nend"])
    parts.extend([
        "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(prelude)),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])
    return "\n".join(parts)


GRID_MODULES = ("P.M17311", "P.M93701", "P.M58460", "P.M78561")


def grid_comparisons(directory):
    """Replay the four grid proofs. Discharge supporting headers with the reading."""
    def source(module):
        return original(directory, module)

    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    def supporting(module, first, last, proof):
        header = excerpt(module, (first, last)).rstrip()
        if not header.startswith("theorem ") or not header.endswith(" := by"):
            raise ValueError(f"Unexpected supporting theorem {module}:{first}")
        return header + "\n  exact RationalAbcReading." + proof

    pairs = checked_pairs(source, "abc-grid.tsv", GRID_MODULES)
    predicates = checked_pairs(source, "abc-grid-predicates.tsv")
    parts = [
        "noncomputable section",
        excerpt("P.M36453", (8, 38), (40, 47), (55, 95), (106, 106)),
        excerpt("P.M01690", (8, 11), (277, 277)),
        excerpt("P.M28689", (8, 14), (66, 66)),
        # The original derivative product rule and the meaning of translation.
        excerpt("P.M44118", (9, 12)),
        supporting("P.M44118", 157, 157, "Auxiliary.derivative_zero"),
        supporting("P.M44118", 171, 172, "Certificates.derivative_mul I Q R"),
        supporting("P.M44118", 249, 249, "LocalEstimate.translate_zero"),
        supporting("P.M44118", 254, 254, "LocalEstimate.translate_add y y' Q"),
        supporting("P.M44118", 277, 278, "LocalEstimate.support_translate ha"),
        "end w357961.w560388.w846893",
        excerpt("P.M29515", (7, 14)),
        supporting("P.M29515", 48, 49, "Certificates.derivative_mem_derivativeIdeal h I"),
        "end w357961.w560388.w846893.w846084",
        # The elementary weight lemmas are replayed with their original proofs.
        excerpt("P.M28137", (8, 26), (34, 72), (87, 104), (113, 116), (152, 152)),
        supporting("P.M28137", 181, 181, "Certificates.derivative_weightAtMost I h"),
        supporting("P.M28137", 197, 198, "LocalEstimate.mem_translatedWeightAbove_iff_vanish"),
        supporting("P.M28137", 209, 210, "Elimination.derivative_vanishingAt I h"),
        "end ring\nend w357961.w560388.w846893",
        # Keep evaluation, weight and transport at their original ring generality.
        excerpt("P.M04901", (7, 7)),
        "open MvPolynomial",
        excerpt("P.M04901", (10, 10), (89, 95)),
        supporting("P.M04901", 97, 98, "Elimination.grid_substitution_eval (Ξ := Ξ) hn z R"),
        excerpt("P.M04901", (112, 112)),
        supporting("P.M04901", 130, 131, "Elimination.grid_substitution_weight (Ξ := Ξ) hn w943557 hR"),
        supporting("P.M04901", 151, 153, "Elimination.grid_substitution_vanishing (Ξ := Ξ) hn ω hR"),
        "end w357961.w560388.w846893.w600693",
        excerpt("P.M18430", (3, 3), (7, 7), (13, 32), (47, 47)),
        "end",
        excerpt("P.M00775", (4, 7), (15, 16), (34, 36), (58, 62), (70, 81), (90, 92), (108, 108)),
        "end",
    ]
    for module in GRID_MODULES:
        num_imports = 1 if module == "P.M93701" else 2
        parts.extend(["section", source(module).split("\n", num_imports)[-1], "end\nend"])
    parts.extend([
        "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(predicates)),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])
    return "\n".join(parts)


LEVEL_MODULES = ("P.M26972", "P.M82888", "P.M55106")


def level_comparisons(directory):
    """Replay homogeneous lifts, omitted coordinates and the characteristic-p obstruction."""
    def source(module):
        return original(directory, module)

    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    def supporting(module, first, last, proof):
        header = excerpt(module, (first, last)).rstrip()
        if not header.startswith("theorem ") or not header.endswith(" := by"):
            raise ValueError(f"Unexpected supporting theorem {module}:{first}")
        return header + "\n  exact RationalAbcReading." + proof

    pairs = checked_pairs(source, "abc-level.tsv", LEVEL_MODULES)
    predicates = checked_pairs(source, "abc-level-predicates.tsv")
    # In the reading the variable index and field binders are grouped together.
    # Check the entire statement under that binder permutation in both directions.
    name = "w357961.w560388.w846893.w846084.w885402"
    reading = "RationalAbcReading.Elimination.dvd_exponent_of_pderiv_zero"
    pair = f"(`{name}, `{reading})"
    pairs[pairs.index(pair)] = f"(`{name}, `w357961.w560388.w846893.w846084.permutedExponent)"
    header = excerpt("P.M82888", (38, 39)).replace("theorem w885402 ", "theorem permutedExponent ")
    parts = [
        "noncomputable section",
        excerpt("P.M36453", (8, 38), (40, 47), (55, 95), (106, 106)),
        excerpt("P.M01690", (8, 11), (277, 277)),
        excerpt("P.M28689", (8, 14), (66, 66)),
        excerpt("P.M28137", (8, 13), (23, 26), (46, 47), (52, 54), (87, 88), (94, 94), (352, 352), (436, 436)),
        excerpt("P.M29515", (7, 14), (23, 25), (32, 33)),
        supporting("P.M29515", 62, 62, "Certificates.derivative_pow_mem I k Q"),
        supporting("P.M29515", 69, 70, "Certificates.derivative_pow_exactWeight I k h"),
        "end w357961.w560388.w846893.w846084",
        excerpt("P.M44118", (9, 12), (78, 78)),
        supporting("P.M44118", 294, 297, "Elimination.first_derivative_variable v u"),
        supporting("P.M44118", 317, 318, "Elimination.first_derivative_partial_sum v Q"),
        supporting("P.M44118", 340, 342, "Elimination.partial_zero_of_first_derivatives_zero (p := p) h v w573381"),
        "end w357961.w560388.w846893",
        excerpt("P.M62172", (10, 13), (56, 56)),
        supporting("P.M62172", 95, 97, "Elimination.witt_derivative_prime_shift (p := p) (K := K) l i s hi"),
        "end w357961.w560388.w846893",
        excerpt("P.M14500", (7, 30), (43, 43)),
        excerpt("P.M21827", (7, 101)),
        excerpt("P.M08473", (8, 11), (34, 45), (69, 72), (132, 132)),
        excerpt("P.M58801", (9, 12), (17, 18), (162, 162)),
        "section",
        excerpt("P.M00775", (4, 7), (48, 50), (64, 68), (108, 108)),
        "end\nend",
        "section", source("P.M26972").split("\n", 5)[-1], "end\nend",
        excerpt("P.M82888", (7, 123)),
        excerpt("P.M82888", (7, 13)),
        header + f"\n  exact {reading} (p := p) h ha",
        "end supported\nend w357961.w560388.w846893.w846084",
        f"""
open MvPolynomial in
theorem originalExponent {{p : ℕ}} {{σ K : Type}} [Field K] [CharP K p]
    {{y : σ}} {{Q : MvPolynomial σ K}} (h : pderiv y Q = 0)
    {{a : σ →₀ ℕ}} (ha : a ∈ Q.support) : p ∣ a y :=
  {name} (p := p) h ha
""",
        "section", source("P.M55106").split("\n", 2)[-1], "end\nend",
        "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(predicates + pairs + [f"(`originalExponent, `{reading})"])),
    ]
    return "\n".join(parts)


DETERMINANT_MODULES = ("P.M64897", "P.M53441", "P.M28689")


def determinant_comparisons(directory):
    """Isolate the top variable, conjugate derivatives and eliminate by determinant."""
    def source(module):
        return original(directory, module)

    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    def supporting(module, first, last, proof):
        header = excerpt(module, (first, last)).rstrip()
        if not header.startswith("theorem ") or not header.endswith(" := by"):
            raise ValueError(f"Unexpected supporting theorem {module}:{first}")
        return header + "\n  exact RationalAbcReading." + proof

    pairs = checked_pairs(source, "abc-determinant.tsv", DETERMINANT_MODULES)
    # The reading of P.M64897:99 drops primality. Check it at the complete
    # source signature while keeping the real reading name in the axiom audit.
    ns = "w357961.w560388.w846893.w425627"
    reading = "RationalAbcReading.Elimination.monomial_mem_exactWeight_of_eq"
    adapted = f"(`{ns}.w636129, `{reading})"
    pairs[pairs.index(adapted)] = f"(`{ns}.w636129, `{ns}.monomialAtPrime)"
    prime = supporting("P.M64897", 99, 99, "Elimination.monomial_mem_exactWeight_of_eq h c")
    prime = prime.replace("theorem w636129 ", "theorem monomialAtPrime ")

    # The predicate occurs in the conclusion of P.M53441:69. Compare
    # the three fields before sharing the type, just as in the polynomial suite.
    record = excerpt("P.M19226", (101, 104)).strip()
    path = ROOT / "RationalAbc/Elimination/SaturatedIterateDeterminant.lean"
    expected = record.replace("structure w279396", "structure PolynomialDerivationPreservesDegree")
    if path.read_text(encoding="utf-8").count(expected) != 1:
        raise ValueError("P.M19226 operator record differs from the reading")
    return "\n".join([
        "noncomputable section",
        excerpt("P.M36453", (8, 38), (40, 47), (55, 95), (106, 106)),
        excerpt("P.M28137", (8, 26), (34, 72), (87, 88), (94, 100), (117, 120), (152, 152)),
        supporting("P.M28137", 185, 185, "Certificates.derivative_exactWeight I h"),
        "end ring\nend w357961.w560388.w846893",
        excerpt("P.M44118", (9, 12)),
        supporting("P.M44118", 294, 297, "Elimination.first_derivative_variable v u"),
        supporting("P.M44118", 317, 318, "Elimination.first_derivative_partial_sum v Q"),
        "end w357961.w560388.w846893",
        excerpt("P.M62172", (10, 13), (56, 56)),
        supporting("P.M62172", 95, 97, "Elimination.witt_derivative_prime_shift (p := p) (K := K) l i s hi"),
        supporting("P.M62172", 106, 107, "Elimination.derivative_pow_mem_slot_span (p := p) (K := K) I k"),
        "end w357961.w560388.w846893",
        excerpt("P.M19226", (6, 7), (98, 100)),
        "abbrev w279396 (T : A[X] →+ A[X]) : Prop := "
        "RationalAbcReading.Elimination.PolynomialDerivationPreservesDegree T",
        excerpt("P.M19226", (106, 106)),
        supporting("P.M19226", 136, 136, "Elimination.PolynomialDerivationPreservesDegree.iterate_natDegree_le h f i"),
        supporting("P.M19226", 150, 151, "Elimination.det_mem_iterate_span w573381"),
        excerpt("P.M19226", (163, 163)),
        supporting("P.M19226", 199, 201, "Elimination.PolynomialDerivationPreservesDegree.det_ne_zero h hT hf hp"),
        excerpt("P.M19226", (207, 209)),
        excerpt("P.M64897", (8, 135)),
        excerpt("P.M64897", (8, 9), (92, 92), (98, 98)),
        prime, "end w357961.w560388.w846893.w425627",
        excerpt("P.M53441", (7, 123)),
        excerpt("P.M28689", (8, 66)),
        "end", CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


CHARACTER_MODULES = ("P.M81871", "P.M42112")


def character_source(directory):
    """Witt variables, integer coefficients and one-coordinate test families."""
    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    def supporting(first, last, proof):
        header = excerpt("P.M44118", (first, last)).rstrip()
        if not header.endswith(" := by"):
            raise ValueError(f"Unexpected supporting theorem P.M44118:{first}")
        return header + "\n  exact RationalAbcReading." + proof

    return "\n".join([
        excerpt("P.M36453", (8, 38), (40, 49), (55, 95), (106, 106)),
        excerpt("P.M14500", (7, 30), (43, 43)),
        excerpt("P.M44118", (9, 16), (25, 31), (48, 61), (78, 78), (86, 89)),
        supporting(137, 138, "Auxiliary.evalWitt_add x η Q hs"),
        supporting(142, 143, "Certificates.evalWitt_derivative x I Q"),
        excerpt("P.M44118", (168, 169)),
        supporting(176, 177, "Certificates.support_derivative ha"),
        supporting(228, 228, "Elimination.witt_derivative_commute I J"),
        supporting(233, 234, "Elimination.derivative_map_ringHom f I Q"),
        "end w357961.w560388.w846893",
        excerpt("P.M81871", (7, 109)),
        "namespace w548559.w582300",
        "variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]",
        excerpt("Q.M54411", (16, 29)), "end w548559.w582300",
        excerpt("P.M42112", (7, 90)),
    ])


def character_comparisons(directory):
    """Compare the integer structure constants and the single-coordinate families."""
    def source(module):
        return original(directory, module)

    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    pairs = checked_pairs(source, "abc-character.tsv", CHARACTER_MODULES)
    ns = "w357961.w560388.w846893.w769929"
    target = "RationalAbcReading.Elimination"

    def adapter(module, first, last, reading, args, *, family=False):
        # Keep the archived parameter order, including section instances.
        header = excerpt(module, (first, last)).rstrip()
        if not header.startswith("theorem ") or not header.endswith(" := by"):
            raise ValueError(f"Unexpected theorem {module}:{first}")
        name = header.split()[1]
        pair = f"(`{ns}.{name}, `{target}.{reading})"
        pairs[pairs.index(pair)] = f"(`{ns}.{name}, `{ns}.replay_{name})"
        proof = "  simp only [family_eq]\n" if family else ""
        return header.replace("theorem ", "theorem replay_", 1) + f"\n{proof}  exact {target}.{reading} {args}"

    # P.M81871:13 quantifies over p before the index, the reading after.
    coeff = f"(`{ns}.v081207, `{target}.integerDerivativeCoefficient)"
    pairs[pairs.index(coeff)] = f"(`{ns}.v081207, `{ns}.replay_coefficient)"
    # P.M42112:29 uses shifted Teichmüller vectors. Equality of the two
    # functions is proved below, since definitional equality is too strong.
    pairs.remove(f"(`{ns}.w622935, `{target}.singleCoordinateFamily)")
    return "\n".join([
        "noncomputable section",
        character_source(directory),
        excerpt("P.M81871", (7, 12)),
        f"def replay_coefficient (I J L : v174850 dep) : ℤ := {target}.integerDerivativeCoefficient p I J L",
        excerpt("P.M81871", (42, 45)),
        adapter("P.M81871", 46, 47, "eval_polynomial_sum", "z Q hs"),
        adapter("P.M81871", 52, 53, "eval_monomial_map_family", "(B := B) (S := S) y I"),
        adapter("P.M81871", 56, 56, "eval_zero_family_constantCoeff", "(p := p) (S := S) Q"),
        adapter("P.M81871", 81, 82, "witt_multiplicativity_of_derivative_eigen", "(T := T) h x y"),
        "end points", f"end {ns}",
        excerpt("P.M42112", (7, 10)),
        f"""
theorem family_eq {{S : Type}} [CommRing S] (l : ι) (i : ℕ) (τ : S) :
    w622935 p l i τ = {target}.singleCoordinateFamily p l i τ := by
  funext l'
  ext j
  rw [w062049, {target}.coeff_singleCoordinateFamily]

example : @w622935 = @{target}.singleCoordinateFamily := by
  funext ι₀ decι p₀ hp S₀ ringS l i τ
  exact family_eq l i τ
""",
        adapter("P.M42112", 31, 32, "coeff_singleCoordinateFamily", "l l' i j τ", family=True),
        adapter("P.M42112", 39, 40, "prime_nsmul_singleCoordinateFamily", "l i τ", family=True),
        adapter("P.M42112", 50, 51, "eval_singleCoordinate_expand", "v m T", family=True),
        adapter("P.M42112", 71, 74, "coeff_prime_shift", "h0 h v s", family=True),
        adapter("P.M42112", 80, 81, "eval_above_depth", "l τ T", family=True),
        f"end {ns}", "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


REPRESENTATION_MODULES = ("P.M21505", "P.M62172")


def operator_comparisons(directory):
    """Replay finite operator families and their prime shift, including both records."""
    def source(module):
        return original(directory, module)

    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    def supporting(first, last, proof):
        header = excerpt("P.M44118", (first, last)).rstrip()
        if not header.endswith(" := by"):
            raise ValueError(f"Unexpected supporting theorem P.M44118:{first}")
        return header + "\n  exact RationalAbcReading." + proof

    pairs = checked_pairs(source, "abc-operators.tsv", REPRESENTATION_MODULES)
    ns = "w357961.w560388.w846893"
    target = "RationalAbcReading.Elimination"
    # The two multiplicativity records are compared fieldwise in both
    # directions. Their instances in hypotheses and conclusions are transported.
    pairs.remove(f"(`{ns}.w190906, `{target}.WittMultiplicativePolynomial)")

    def adapter(module, first, last, reading, proof):
        text = excerpt(module, (first, last)).strip()
        header = text.removesuffix(" where").partition(" :=")[0]
        name = header.split()[1]
        prefix = ns + (".w769929" if module == "P.M21505" else "")
        pair = f"(`{prefix}.{name}, `{target}.{reading})"
        alias = f"fromReading{first}"
        pairs[pairs.index(pair)] = f"(`{prefix}.{name}, `{prefix}.{alias})"
        return header.replace(" " + name + " ", " " + alias + " ", 1) + " :=\n  " + proof

    def convolution(first, last, reading, args):
        return adapter("P.M21505", first, last, reading,
                       f"{reading} ((representationEquiv (p := p) (K := K) t).mp h) {args}")

    def character(first, last, reading, args):
        name = "WittMultiplicativePolynomial." + reading
        return adapter("P.M62172", first, last, name, name + " " + args)

    def representation(first, last, reading, args):
        name = "WittOperatorRepresentation." + reading
        return adapter("P.M62172", first, last, name, name + " " + args)

    code = "\n".join([
        "noncomputable section",
        character_source(directory),
        excerpt("P.M44118", (9, 13)),
        supporting(157, 157, "Auxiliary.derivative_zero"),
        excerpt("P.M44118", (180, 184)),
        supporting(213, 215, "Certificates.derivative_comp I J"),
        supporting(242, 243, "LocalEstimate.eval_translate y x Q"),
        supporting(254, 254, "LocalEstimate.translate_add y y' Q"),
        supporting(268, 269, "LocalEstimate.coeff_translate y I Q"),
        f"end {ns}",
        excerpt("P.M28137", (8, 26), (34, 91), (352, 352), (436, 436)),
        excerpt("P.M62496", (7, 10), (25, 38)),
        """
open RationalAbcReading.Elimination
omit [DecidableEq ι] in
example (t : v174850 dep →₀ E) (y : w300491 p ι K) :
    val t y = operatorValue (p := p) (K := K) t y := rfl
example (t : v174850 dep →₀ E) (S : (ι → ℕ) → Prop) :
    w189907 p K t S = operatorDegreeSpan p K t S := rfl
omit [DecidableEq ι] in
theorem representationEquiv (t : v174850 dep →₀ E) :
    w710721 p K t ↔ WittOperatorRepresentation p K t :=
  ⟨fun h => ⟨h.zero, h.add⟩, fun h => ⟨h.zero, h.add⟩⟩
end w357961.w560388.w846893
""",
        excerpt("P.M21505", (8, 156)),
        excerpt("P.M62172", (10, 119)),
        "open RationalAbcReading.Elimination",
        excerpt("P.M21505", (8, 11), (25, 26), (65, 65)),
        convolution(67, 68, "translate_dualCoefficientPolynomial", "φ y"),
        convolution(73, 74, "derivative_dualCoefficientPolynomial", "φ J"),
        convolution(79, 79, "operator_representation_convolution", "I J"),
        "end rep",
        excerpt("P.M21505", (90, 91)),
        adapter("P.M21505", 143, 143, "strict_operator_representation",
                "(representationEquiv (p := p) (K := K) _).mpr (strict_operator_representation N)"),
        excerpt("P.M21505", (154, 156)),
        excerpt("P.M62172", (10, 13), (20, 20)),
        adapter("P.M62172", 21, 21, "coefficientDegreeSpan", "coefficientDegreeSpan p K T w"),
        excerpt("P.M62172", (24, 25)),
        """
theorem multiplicativeEquiv (F : v129527 A dep) :
    w190906 p F ↔ WittMultiplicativePolynomial p F :=
  ⟨fun h => ⟨h.zero, h.add⟩, fun h => ⟨h.zero, h.add⟩⟩
""",
        character(27, 27, "derivative_eigen", "((multiplicativeEquiv T).mp h) I"),
        character(30, 31, "mul_mem_coefficientDegreeSpan", "K ((multiplicativeEquiv T).mp h) hx hy"),
        character(39, 40, "coeff_frobenius_shift", "hp ((multiplicativeEquiv T).mp h) l i s hi"),
        character(48, 49, "coeff_top_frobenius_zero", "hp ((multiplicativeEquiv T).mp h) v w573381 hs"),
        excerpt("P.M62172", (54, 56)),
        representation(58, 58, "coefficients_commute", "((representationEquiv t).mp h) I J"),
        representation(62, 63, "mul_mem_operatorDegreeSpan", "((representationEquiv t).mp h) hS hx hy"),
        adapter("P.M62172", 69, 71, "WittOperatorRepresentation.exists_multiplicative_polynomial", """by
    obtain ⟨A, _, _, f, T, hf, hT, hc, he⟩ :=
      WittOperatorRepresentation.exists_multiplicative_polynomial
        ((representationEquiv (p := p) (K := K) t).mp h)
    exact ⟨A, inferInstance, inferInstance, f, T, hf, (multiplicativeEquiv T).mpr hT, hc, he⟩"""),
        adapter("P.M62172", 91, 92, "exists_strict_operator_representation", """by
    obtain ⟨u, hu, hd, he⟩ :=
      exists_strict_operator_representation (p := p) (K := K) (dep := dep) N
    exact ⟨u, ⟨hu.zero, hu.add⟩, hd, he⟩"""),
        # The reading drops [Infinite K]. Apply it at the original signature.
        adapter("P.M62172", 106, 107, "derivative_pow_mem_slot_span",
                "derivative_pow_mem_slot_span (p := p) (K := K) I k"),
        f"end {ns}", "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])
    # The strict-space endomorphism ring has both a linear-map zero and
    # a ring zero. Make the implicit coefficient ring explicit, as in
    # the readings of P.M21505:133,143 and P.M62172:91.
    ring = "(E := Module.End K (w722469 p dep K N))"
    for arg in ("(v675756 p dep K N) y Q", "t y Q"):
        code = code.replace(f"val {arg}", f"val (p := p) (K := K) {ring} {arg}")
    for arg in ("(v675756 p dep K N)", "t ∧"):
        code = code.replace(f"w710721 p K {arg}", f"w710721 p K {ring} {arg}")
    head = "representationEquiv (p := p) (K := K)"
    code = code.replace(f"{head} _)", f"{head} (dep := dep) {ring} _)")
    return code


def substitution_comparisons(directory):
    """Check the archived substitution and all fourteen P.M04901 theorem headers."""
    module = "P.M04901"

    def source(name):
        return original(directory, name)

    def excerpt(*ranges):
        return original(directory, module, *ranges)

    pairs = checked_pairs(source, "abc-substitution.tsv", (module,))
    ns = "w357961.w560388.w846893.w600693"
    target = "RationalAbcReading.Elimination"

    def proof(first, last, ref):
        header = excerpt((first, last)).rstrip()
        if not header.endswith(" := by"):
            raise ValueError(f"Unexpected P.M04901 header at {first}")
        return header + "\n  exact RationalAbcReading." + ref

    def reordered(first, last, reading, args):
        header = excerpt((first, last)).partition(" :=")[0]
        name = header.split()[1]
        row = f"(`{ns}.{name}, `{target}.{reading})"
        pairs[pairs.index(row)] = f"(`{ns}.{name}, `{ns}.replay_{name})"
        return header.replace(" " + name + " ", " replay_" + name + " ", 1) + f" :=\n  {target}.{reading} {args}"

    # Use the same three-field nominal filtration as the weighted-count replay.
    shape = original(directory, "Q.M32042", (17, 20)).replace("w560912", "Filtration")
    if shape not in (ROOT / "RationalAbc/Weights/Filtration.lean").read_text(encoding="utf-8"):
        raise ValueError("The filtration differs from Q.M32042")
    return "\n".join([
        "noncomputable section",
        "namespace w548559",
        "abbrev w560912 (S : Type*) [CommRing S] := RationalAbcReading.WeightedCount.Support.Filtration S",
        original(directory, "Q.M32042", (35, 36)),
        "example : @w265716 = @RationalAbcReading.WeightedCount.Support.DegreeBound := rfl",
        "end w548559",
        original(directory, "P.M36453", (8, 38), (40, 47), (55, 95), (106, 106)),
        original(directory, "P.M14500", (7, 43)),
        original(directory, "P.M44118", (9, 31), (41, 46), (358, 358)),
        original(directory, "P.M28137", (8, 26), (34, 72), (87, 94), (152, 152), (244, 262), (352, 352), (436, 436)),
        original(directory, "P.M19792", (8, 9), (17, 19)),
        f"end {ns}",
        excerpt((7, 13)),
        excerpt((15, 15)).partition(" :=")[0] + " := RationalAbcReading.Membership.intCast_degreeBound c",
        proof(19, 20, "Membership.weight_of_totalDegree hm hγ hu hP"),
        proof(36, 38, "Elimination.weight_of_aeval_difference hm hγ hc hu P"),
        excerpt((56, 79)),
        proof(81, 82, "Elimination.frobeniusFamily_weight k x l h hj"),
        reordered(63, 64, "integer_witt_aeval", "(p := p) (S := S) z P"),
        reordered(77, 78, "frobeniusFamily_coeff", "k x l j"),
        reordered(81, 82, "frobeniusFamily_weight", "k x l h hj"),
        excerpt((87, 93)),
        excerpt((91, 91)), reordered(92, 92, "gridSubstitution", "p n K dep Ξ"),
        excerpt((95, 110)),
        reordered(97, 98, "grid_substitution_eval", "(Ξ := Ξ) hn z R"),
        excerpt((112, 128)),
        # The original introduces dep before the two instances on ι.
        "omit [CharP K p] in",
        reordered(115, 116, "grid_scaled_slot_sum", "(p := p) hn a"),
        proof(130, 131, "Elimination.grid_substitution_weight (Ξ := Ξ) hn w943557 hR"),
        proof(151, 153, "Elimination.grid_substitution_vanishing (Ξ := Ξ) hn ω hR"),
        reordered(130, 131, "grid_substitution_weight", "(Ξ := Ξ) hn w943557 hR"),
        reordered(151, 153, "grid_substitution_vanishing", "(Ξ := Ξ) hn ω hR"),
        f"end {ns}", "end", CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def complement_comparisons(directory):
    """Replay P.M36572 and prove both directions for its nominal shift predicate."""
    def source(module):
        return original(directory, module)

    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    def supporting(module, first, last, proof):
        header = excerpt(module, (first, last)).rstrip()
        if not header.endswith(" := by"):
            raise ValueError(f"Unexpected supporting theorem {module}:{first}")
        return header + "\n  exact RationalAbcReading." + proof

    pairs = checked_pairs(source, "abc-complement.tsv", ("P.M36572",))
    row = "(`w439130.w846084.w417270, `RationalAbcReading.Elimination.translation_on_complement)"
    pairs[pairs.index(row)] = "(`w439130.w846084.w417270, `w439130.w846084.translatedShift)"
    return "\n".join([
        "noncomputable section",
        excerpt("P.M36453", (8, 38), (40, 47), (55, 95), (106, 106)),
        excerpt("P.M01690", (8, 11), (277, 277)),
        excerpt("P.M14500", (7, 30), (43, 43)),
        excerpt("P.M59446", (7, 7)), "open MvPolynomial",
        excerpt("P.M59446", (10, 15)),
        supporting("P.M59446", 31, 32, "Elimination.carry_linear_coeff_zero w573381"),
        supporting("P.M59446", 39, 39, "Elimination.carry_coeff_supported u I"),
        excerpt("P.M59446", (46, 54)),
        excerpt("P.M44118", (9, 16), (48, 61), (78, 78), (86, 89)),
        supporting("P.M44118", 142, 143, "Certificates.evalWitt_derivative x I Q"),
        supporting("P.M44118", 157, 157, "Auxiliary.derivative_zero"),
        excerpt("P.M44118", (168, 169)),
        supporting("P.M44118", 176, 177, "Certificates.support_derivative ha"),
        excerpt("P.M44118", (294, 309), (358, 358)),
        "section",
        excerpt("P.M90124", (3, 8), (42, 46), (102, 102)), "end\nend",
        "section",
        excerpt("P.M00775", (4, 10), (22, 26), (108, 108)), "end\nend",
        "section", source("P.M36572").split("\n", 2)[-1], "end\nend",
        """
namespace w439130.w846084
open RationalAbcReading.Elimination
example : @w548576 = @NaturalWeightBound := rfl
example : @v696127 = @ClosedCoordinateSupport := rfl

theorem shift_iff {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) :
    w473735 w f τ ↔ ComplementShift w f τ :=
  ⟨fun h => ⟨h.base, h.lead, h.total⟩, fun h => ⟨h.base, h.lead, h.total⟩⟩

theorem translation_iff : w479054 ↔ TranslationOnComplement := by
  constructor
  · intro h p hp K hK r n S hS
    obtain ⟨τ, hτ, hc⟩ := h p K r n S hS
    exact ⟨τ, (shift_iff _ _ _).mp hτ, hc⟩
  · intro h p hp K hK r n S hS
    obtain ⟨τ, hτ, hc⟩ := h p K r n S hS
    exact ⟨τ, (shift_iff _ _ _).mpr hτ, hc⟩

theorem translatedShift : w479054 := translation_iff.mpr translation_on_complement
end w439130.w846084
end
""",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


REMOVAL_MODULES = ("P.M81542", "P.M21694", "P.M04806", "P.M63074")


def removal_prelude(directory):
    """The coordinate, derivative and elimination definitions used in both branches."""
    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    return [
        "noncomputable section",
        excerpt("P.M36453", (8, 38), (40, 47), (55, 95), (106, 106)),
        excerpt("P.M01690", (8, 11), (277, 277)),
        excerpt("P.M28689", (8, 14), (66, 66)),
        excerpt("P.M58801", (9, 12), (17, 18), (162, 162)),
        excerpt("P.M18430", (3, 7), (13, 39), (47, 47)), "end",
    ]


def removal_comparisons(directory):
    """Replay the four full proofs using the archived statements of the shared lemmas."""
    def source(module):
        return original(directory, module)

    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    def supporting(module, first, last, proof):
        header = excerpt(module, (first, last)).rstrip()
        if not header.endswith(" := by"):
            raise ValueError(f"Unexpected supporting theorem {module}:{first}")
        return header + "\n  exact RationalAbcReading." + proof

    pairs = checked_pairs(source, "abc-removal.tsv", REMOVAL_MODULES)
    predicates = checked_pairs(source, "abc-removal-predicates.tsv")
    parts = removal_prelude(directory) + [
        excerpt("P.M44118", (9, 12)),
        supporting("P.M44118", 157, 157, "Auxiliary.derivative_zero"),
        supporting("P.M44118", 233, 234, "Elimination.derivative_map_ringHom f I Q"),
        "end w357961.w560388.w846893",
        excerpt("P.M28137", (8, 13), (23, 26), (46, 47), (51, 54), (87, 90), (94, 94), (152, 152)),
        supporting("P.M28137", 181, 181, "Certificates.derivative_weightAtMost I h"),
        "end ring\nend w357961.w560388.w846893",
        excerpt("P.M29515", (7, 25), (32, 33)),
        supporting("P.M29515", 48, 49, "Certificates.derivative_mem_derivativeIdeal h I"),
        excerpt("P.M29515", (91, 94)),
        supporting("P.M29515", 109, 111, "Certificates.component_mem_span hQ h B"),
        "end w357961.w560388.w846893.w846084",
        "section", excerpt("P.M90124", (3, 8), (83, 95), (102, 102)), "end\nend",
        "section", excerpt("P.M00775", (4, 20), (28, 68), (83, 83), (87, 89), (93, 94), (108, 108)), "end\nend",
    ]
    for module in REMOVAL_MODULES:
        imports = 2 if module in ("P.M81542", "P.M04806") else 1
        parts.extend(["section", source(module).split("\n", imports)[-1], "end\nend"])
    parts.extend([
        "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(predicates + pairs)),
    ])
    return "\n".join(parts)


def relations_prelude(directory):
    """Transport both nominal propositions before using their shared fields."""
    def lines(first, last):
        return original(directory, "P.M90124", (first, last))

    return [
        "section", lines(3, 60),
        """
open RationalAbcReading.Elimination (ComplementShift EliminationData)

theorem shift_iff {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) :
    w473735 w f τ ↔ ComplementShift w f τ :=
  ⟨fun h => ⟨h.base, h.lead, h.total⟩, fun h => ⟨h.base, h.lead, h.total⟩⟩

example {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ) :
    w444436 w f τ U a γ g ↔ EliminationData w f τ U a γ g :=
  ⟨fun h => ⟨(shift_iff _ _ _).mp h.shift, h.fg, h.w384247, h.lt, h.box, h.w537560⟩,
   fun h => ⟨(shift_iff _ _ _).mpr h.shift, h.fg, h.weightBound, h.lt, h.box, h.hasWitness⟩⟩
""",
        lines(62, 102).replace("w444436", "EliminationData"), "end\nend",
    ]


def box_norm_comparisons(directory):
    """The predicate module and the determinant proof on the box basis."""
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "abc-box-norm.tsv", ("P.M90124", "P.M78287"))
    return "\n".join(relations_prelude(directory) + [
        # Make the quotient action, quotient algebra map and ideal explicit.
        "section", "set_option maxHeartbeats 1600000", original(directory, "P.M78287", (3, 54)),
        "  change Ideal.Quotient.mk (Ideal.span (Set.range G)) (c i • monomial (w294565 a i) (1 : B)) = _",
        "  rw [smul_eq_C_mul, C_mul_monomial, mul_one]",
        original(directory, "P.M78287", (57, 244)).replace(".w384247", ".weightBound"),
        "    change Ideal.Quotient.mk (Ideal.span (Set.range G)) (C M) = _",
        """    have hz' : Ideal.Quotient.mk (Ideal.span (Set.range G)) z = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [w624850, map_add, map_mul, hz', add_zero]""",
        original(directory, "P.M78287", (248, 282)),
        """    have cancel {A : Type} [CommRing A] (J : Ideal A) (x y : A)
        (hx : x ∈ J) (hxy : x - y ∈ J) : y ∈ J := by
      simpa only [sub_sub_cancel] using J.sub_mem hx hxy
    have h₂ := cancel (A := MvPolynomial φ (Polynomial (MvPolynomial σ K))) I
      (g₀ * monomial (w294565 a i) 1) (R i) h₁ (w477261 (w465604 i))
    exact h₂ _ hi'""",
        original(directory, "P.M78287", (286, 296)),
        """    have hprod := Ideal.prod_mem_prod (R := Polynomial (MvPolynomial σ K))
      (s := Finset.univ.filter fun i => weight (w ∘ f) (w294565 a (π i)) ≤ δ)
      (I := fun _ => J') (x := fun i => (R i).coeff (w294565 a (π i)))
      (fun i hi => w800715 _ _ (Finset.mem_filter.mp hi).2)
    rw [Finset.prod_const, hc] at hprod
    exact hprod""",
        original(directory, "P.M78287", (299, 337)), "end\nend",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def support_power_comparisons(directory):
    """Replay the count and the derivative-ideal argument on a closed support."""
    def source(module):
        return original(directory, module)

    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    parts = removal_prelude(directory) + relations_prelude(directory)
    pairs = checked_pairs(source, "abc-support-power.tsv", ("P.M71548",))
    parts.extend([
        excerpt("P.M28137", (8, 13), (23, 26), (46, 47), (51, 54), (73, 73)),
        "  exact RationalAbcReading.Elimination.finite_normalized_weight_sublevel γ",
        excerpt("P.M28137", (87, 88), (152, 152), (181, 181)),
        "  exact RationalAbcReading.Certificates.derivative_weightAtMost I h",
        "end ring\nend w357961.w560388.w846893",
        excerpt("P.M29515", (7, 18), (23, 25), (32, 33), (48, 49)),
        "  exact RationalAbcReading.Certificates.derivative_mem_derivativeIdeal h I",
        "end w357961.w560388.w846893.w846084",
        excerpt("P.M58801", (9, 12), (20, 21), (162, 162)),
        excerpt("P.M19582", (9, 15)),
        "  RationalAbcReading.Elimination.finite_weight_sublevel hw T",
        excerpt("P.M19582", (18, 20)),
        "  exact RationalAbcReading.Elimination.weighted_simplex_lower_bound hw hT",
        "end count\nend w357961.w560388.w846893",
        "section",
        excerpt("P.M00775", (4, 13), (22, 32), (85, 85), (108, 108))
        .replace("w473735", "RationalAbcReading.Elimination.ComplementShift"),
        "end\nend",
        "section", excerpt("P.M71548", (6, 148))
        .replace("w444436", "RationalAbcReading.Elimination.EliminationData"),
        "end\nend", "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])
    return "\n".join(parts)


def leading_coefficient_comparisons(directory):
    """Replay the reduction, localization and leading-coefficient proofs."""
    def source(module):
        return original(directory, module)

    modules = ("P.M07592", "P.M90908", "P.M79590")
    pairs = checked_pairs(source, "abc-leading-coefficient.tsv", modules)
    parts = relations_prelude(directory)
    # The weighted filtration is independently compared in abc-polynomial.
    for module in ("P.M72643", *modules):
        imports = 3 if module == "P.M79590" else 1
        body = source(module).split("\n", imports)[-1].replace(".w537560", ".hasWitness")
        if module == "P.M90908":
            # Factor out the general ring map before specializing to the fraction field.
            body = body.replace("theorem w008660", """-- P.M90908:200–232. Clear the ideal membership first and take the
-- constant coefficient in the outer variables. The resulting polynomial
-- has leading coefficient equal to the denominator by monicity.
private theorem clear_monic_ideal_relation {A B : Type} [CommRing A] [CommRing B] [IsDomain B]
    (g : A →+* B) (hg : Function.Injective g) (D : Submonoid A)
    (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b)
    (G : Set (MvPolynomial φ (Polynomial A))) (p : Polynomial B) (hp : p.Monic)
    (hmem : (C p : MvPolynomial φ (Polynomial B)) ∈
      Ideal.span (MvPolynomial.map (Polynomial.mapRingHom g) '' G)) :
    ∃ M : Polynomial A, M.leadingCoeff ∈ D ∧ (C M : MvPolynomial φ (Polynomial A)) ∈ Ideal.span G := by
  have hmv := w305000 (ι := φ) (Polynomial.mapRingHom g)
    (D.map Polynomial.C) (w985322 g D h)
  obtain ⟨d, hd, x, hx, e⟩ := w545492
    (MvPolynomial.map (Polynomial.mapRingHom g)) _ hmv G (y := C p) hmem
  obtain ⟨d₁, ⟨d₀, hd₀, rfl⟩, rfl⟩ := hd
  rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C, ← map_mul] at e
  set M := x.coeff 0
  have hcleared : M.map g = Polynomial.C (g d₀) * p := by
    have h0 := congrArg (fun y : MvPolynomial φ (Polynomial B) => y.coeff 0) e
    simpa [M, MvPolynomial.coeff_map] using h0
  have hconstant : x = C M := by
    apply MvPolynomial.map_injective (Polynomial.mapRingHom g) (Polynomial.map_injective _ hg)
    rw [e, MvPolynomial.map_C, Polynomial.coe_mapRingHom, hcleared]
  have hlc : M.leadingCoeff = d₀ := by
    apply hg
    have h1 := Polynomial.leadingCoeff_map_of_injective hg M
    rw [hcleared, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hp.leadingCoeff, mul_one] at h1
    exact h1.symm
  exact ⟨M, hlc.symm ▸ hd₀, hconstant ▸ hx⟩

theorem w008660""")
            body = body.replace(original(directory, module, (200, 237)).rstrip(), """  obtain ⟨M, ⟨q, hq, hqM⟩, hM⟩ := clear_monic_ideal_relation
    (w395565 f (K := K)).toRingHom (w233797 f)
    (w727461 f K) (w955377 f) G p hp hmem
  refine ⟨M, ?_, ?_, hM⟩
  · rw [← hqM]
    exact fun h0 => nonZeroDivisors.ne_zero hq
      (rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm))
  · rw [← hqM, supported_eq_range_rename]
    exact (AlgHom.mem_range _).mpr ⟨q, rfl⟩""")
        if module == "P.M07592":
            # The kernel has rank at most one. Pull the argument out of the
            # nested polynomial ring while retaining rank-nullity and the same generator.
            body = body.replace("theorem w444247", """-- Rank-nullity leaves at most one new generator in the kernel.
-- Work with the underlying vectors so subsequent spans use a single carrier.
private theorem kernel_generator_of_rank {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (π : A →ₗ[K] B) (V : Submodule K A)
    [FiniteDimensional K V] (n : ℕ) (hr : Module.finrank K V ≤ n + 1)
    (hi : Module.finrank K (V.map π) = n) :
    ∃ w ∈ V, π w = 0 ∧ ∀ x ∈ V, π x = 0 → ∃ d : K, d • w = x := by
  have hk : Module.finrank K (LinearMap.ker (π.domRestrict V)) ≤ 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥V) (V₂ := B) (π.domRestrict V)
    rw [LinearMap.range_domRestrict, hi] at h
    omega
  obtain ⟨w, hw⟩ := (finrank_le_one_iff (K := K) (V := ↥(LinearMap.ker (π.domRestrict V)))).mp hk
  refine ⟨w.val.val, w.val.property, w.property, ?_⟩
  intro x hx hx0
  obtain ⟨d, hd⟩ := hw ⟨⟨x, hx⟩, hx0⟩
  exact ⟨d, congrArg (fun z : LinearMap.ker (π.domRestrict V) => z.val.val) hd⟩

theorem w444247""")
            body = body.replace(original(directory, module, (99, 106)).rstrip(), """  obtain ⟨w, hwMem, hw0, hw⟩ := kernel_generator_of_rank π V' (Fintype.card φ) w715621
    (by rw [w826206, w890727, w573931])
  obtain ⟨-, f₀, hf₀, hwf⟩ := w022271 (w527709 hwMem)""")
            body = body.replace(original(directory, module, (118, 126)).rstrip(), """    have hrk : π (y - ∑ v, c v • q v) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, w022775]
      rw [hc, sub_self]
    obtain ⟨d, hd'⟩ := hw _ hr hrk""")
            body = body.replace("      abel", "      exact (sub_add_cancel _ _).symm")
        parts.extend(["section", "set_option maxHeartbeats 1600000", body, "end\nend"])
    parts.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(parts)


def elimination_assembly_comparisons(directory):
    """Supply the 27 named providers at their original types and replay both assemblies."""
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "abc-elimination.tsv", ("P.M00775", "P.M85002"))
    parts = removal_prelude(directory) + relations_prelude(directory)
    parts.extend([
        "section",
        original(directory, "P.M00775", (4, 108))
        .replace("w473735", "RationalAbcReading.Elimination.ComplementShift"),
        "end\nend", "namespace w439130.w846084",
    ])
    providers = (
        ("P.M13026", 7, "polynomial_dependence"),
        ("P.M20280", 288, "reduce_subspace_preserving_image"),
        ("P.M31342", 216, "unique_box_remainder"),
        ("P.M37136", 125, "weighted_remainder_bound"),
        ("P.M85644", 7, "divisor_preserves_support"),
        ("P.M39999", 54, "eliminate_variable_from_pair"),
        ("P.M79590", 351, "construct_leading_coefficient_relation"),
        ("P.M78287", 185, "determinant_ideal_power"),
        ("P.M55705", 58, "reduce_ideal_powers"),
        ("P.M90617", 141, "descend_from_ideal_power"),
        ("P.M44334", 26, "derivative_preserves_closed_support"),
        ("P.M36572", 70, "translation_on_complement"),
        ("P.M71548", 40, "power_bound_for_closed_support"),
        ("P.M17311", 28, "ideal_power_derivative_bound"),
        ("P.M86852", 58, "product_weight_extremes"),
        ("P.M30838", 24, "extract_irreducible_factor"),
        ("P.M55106", 22, "nonzero_level_zero_derivative"),
        ("P.M81542", 37, "remove_higher_coordinate"),
        ("P.M21694", 88, "reduce_to_level_zero"),
        ("P.M26972", 151, "homogeneous_lift_from_level_zero"),
        ("P.M62557", 34, "one_slot_grid_vanishing"),
        ("P.M36259", 118, "slice_commutes_with_translation"),
        ("P.M93701", 46, "one_slot_zero_criterion_of_reduction"),
        ("P.M58460", 43, "multislot_zero_criterion_of_one_slot"),
        ("P.M78561", 9, "grid_extension"),
        ("P.M04806", 26, "elimination_over_algebraically_closed"),
        ("P.M63074", 99, "descend_elimination_to_base_field"),
    )
    for module, line, term in providers:
        header = original(directory, module, (line, line)).rstrip()
        if not header.startswith("theorem ") or not header.endswith(" := by"):
            raise ValueError(f"Unexpected theorem statement {module}:{line}")
        parts.append(header + "\n  exact RationalAbcReading.Elimination." + term)
    parts.extend([
        "end w439130.w846084",
        original(directory, "P.M85002", (29, 42)), "end\nend",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])
    return "\n".join(parts)


SUITES = {
    "abc-elimination": elimination_assembly_comparisons,
    "abc-leading-coefficient": leading_coefficient_comparisons,
    "abc-box-norm": box_norm_comparisons,
    "abc-support-power": support_power_comparisons,
    "abc-removal": removal_comparisons,
    "abc-polynomial": polynomial_comparisons,
    "abc-witt-support": witt_support_comparisons,
    "abc-grid": grid_comparisons,
    "abc-level": level_comparisons,
    "abc-determinant": determinant_comparisons,
    "abc-character": character_comparisons,
    "abc-complement": complement_comparisons,
    "abc-substitution": substitution_comparisons,
    "abc-operators": operator_comparisons,
}
