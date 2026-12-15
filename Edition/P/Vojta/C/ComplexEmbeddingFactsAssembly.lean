/- Reading edition
Packages the complex embedding facts, namely existence of complex shadows, solvability for
comparable tuples, algebraic solutions, transcendental prepending, and an encoding of
algebraicity by codes.
-/

import P.Vojta.D.DenominatorsAndTranscendentalAvoidance
import P.Vojta.C.CountableFieldComplexShadows
namespace ArithmeticCore.Vojta
open ComplexShadow

theorem embedding_facts_hold : EmbeddingFactsStatement := fun jump_iterate_property =>
  { embed := exists_complex_shadow
    shadow := solvable_of_mutuallyComparable
    witness := exists_algebraic_solution
    free := mutuallyComparable_prepend_transcendental
    relation := isAlgebraic_iff_exists_code jump_iterate_property.code
    avoid := exists_transcendental_avoiding }

end ArithmeticCore.Vojta
