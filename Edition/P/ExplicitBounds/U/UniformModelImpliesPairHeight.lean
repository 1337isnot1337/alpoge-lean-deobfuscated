/- Reading edition
Specializes the uniform model pair height conjecture at each degree to obtain the ordinary
pair height conjecture.
-/

import P.AdditionalResults.A.AbcAndUniformHeightStatements
import P.AdditionalResults.A.ArithmeticPairHeightConjectures

namespace ArithBounds

open StatementData

theorem pair_height_of_uniform_model (h : UniformModelPairHeightConjecture) : PairHeightConjecture :=
  fun P m k N f hf d ε hε =>
    let ⟨U, hU⟩ := h P m k N f hf ε hε
    let ⟨C, hC⟩ := hU d
    ⟨U, C, hC⟩

end ArithBounds
