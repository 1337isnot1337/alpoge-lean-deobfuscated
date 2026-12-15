# Effective Roth dependency coverage

The [final corollary](../EffectiveRoth.lean#L180-L185) has one remaining hypothesis, uniform prime selection. It uses the [standalone elimination proof](../RationalAbc/Elimination/Assembly.lean#L83) to discharge the other argument of the [two-input reduction](../EffectiveRoth.lean#L168-L177). To see how they enter, start with the [restricted selection theorem](../EffectiveRoth.lean#L152-L163). Follow the [witness construction](../EffectiveRoth.lean#L129-L147) and the [comparison of cutoffs](ExplicitCutoff.lean#L283) separately.

[The combined proof](../Notes/SharedSelection/Check.lean#L47-L71) supplies prime selection from the renamed library and concludes the published statement. [Read how the two formulations match](../Notes/SharedSelection/README.md).

The [checker](../scripts/check_roth.py) builds the teaching proof, inspects 90 declarations for unexpected axioms and compares the selected original declarations. See [how to reproduce the checks](../CONTRIBUTING.md#report-what-you-checked).

## How the two inputs enter the standalone reduction

| Input | Archived use | Reading and next step |
| --- | --- | --- |
| Elimination | P.M85002 lines 32–40 supplies `elim` to P.M61144 lines 7–22, specialized to two variables, depth `m = n − 1` and degree parameter `N + 1`. | `EffectiveRothReading.eliminationBound` makes the specialization. The proof `RationalAbcReading.Elimination.elimination` has the required type `RationalAbcReading.Certificates.Elimination`. The optional integration obtains the archived proposition via `Original.Elimination.eliminate` with upstream imports. |
| Prime selection | P.M51623 lines 32–33 combines P.M95433 line 17 with P.M02305 line 28 and P.M98521 line 65. P.M00090 lines 101–107 requests only sizes 3, 1, 2, two stages and level `witnessLevel n d t`. | `effective_roth_of_elimination_and_selection` accepts this restricted selector. The uniform corollary uses the same `UniformFiniteBound` as rational abc. The optional integration uses `Original.uniformSelection`, with the archived terminal predicate. |

P.M57823 lines 22–26 and P.M75506 lines 158–167 supply the witness family. P.M00090 lines 98–142 and P.M45653 lines 9–15 finish the explicit bound. The reading constructs the witnesses and proves the cutoff inequality independently of the conclusion of rational abc. Connecting the optional integration would require checking both original predicates against the standalone versions.

## What remains to compare

The import trees contain 2,564 modules for [Effective Roth](../Edition/Statements/EffectiveRothProved.lean) and 2,511 for [rational abc](../Edition/Statements/AbcInequalityRationalsProved.lean), including 2,509 shared modules. The difference below contains 53 `P` modules and two statement modules. Numeric labels omit `P.M`.

Each comparison counts a distinct archive declaration identified by module and line. The 248 direct pairs plus one specialization of `w546622` represent 247 different sources. Two readings for each of `w053542` and `w428036` explain the duplicate pairs. Of these sources, 23 are shared with rational abc. The other 224 occur below. Additional examples, logical equivalences, and axiom audits are excluded from this count.

| Scope | Modules | Paired / total | Outside pairs | Modules in project 11 |
| --- | ---: | ---: | ---: | --- |
| Every declaration paired | 17 | 123/123 | 0 | 02479, 07083, 11173, 13979, 16800, 29167, 30137, 33124, 38082, 42982, 69746, 71398, 74519, 74725, 85093, 94612, 95651 |
| Some paired | 10 | 101/174 | 73 | 05058 (5/21), 10391 (17/24), 21204 (10/17), 40701 (16/19), 45235 (6/7), 45653 (1/2), 75506 (17/24), 79108 (20/22), 97282 (7/35), Statements.EffectiveRoth (2/3) |
| Transfer and evaluation | 5 | 0/72 | 72 | 06306, 09481, 18118, 87120, 92421 |
| Counting and auxiliary witnesses | 4 | 0/61 | 61 | 06143, 09670, 48899, 49390 |
| Ideal arithmetic and separation | 4 | 0/60 | 60 | 22246, 41817, 47548, 53972 |
| Witness assembly and elimination | 7 | 0/32 | 32 | 10971, 22415, 27913, 36574, 46983, 57823, 61144 |
| Bounds and final application | 3 | 0/37 | 37 | 00090, 02079, 02176 |
| Alternate branches | 4 | 0/30 | 30 | 26213, 64819, 68965, 74175 |
| Public wrapper | 1 | 0/3 | 3 | Statements.EffectiveRothProved |
| Total | 55 | 224/592 | 368 | 412 theorems, 177 definitions, 2 abbreviations, 1 structure |

A zero means no direct pair in this checker. For example, the conditional theorem for P.M61144 is applied at the archived type in an example. P.M79108 uses transport between two seven-field structures. The published wrapper already has a separate entry-point reading. The 368 declarations outside the pairs cannot be treated as 368 missing proofs.

The four alternate modules have no explicit module citation in the 38 standalone Lean files. P.M26213 and P.M74175 feed P.M68965, used in P.M57823 lines 28–43 for other cutoff and computability results. P.M74175 also feeds P.M02079 line 50. The cubic statements in P.M64819 are referenced in P.M05058 line 60 and P.M02079 lines 147 and 153. These paths are separate from the explicit threshold application. Other partially paired modules also contain alternatives such as P.M75506 lines 118–120, 127–132 and 147–156.
