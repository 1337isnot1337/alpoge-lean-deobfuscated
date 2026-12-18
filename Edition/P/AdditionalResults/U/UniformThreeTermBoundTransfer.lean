/- Reading edition
Applies the three-term bound for distinct inputs to transfer a uniform estimate while
retaining the original constant and its positivity.
-/

import P.UniformPoints.A.AutomorphicZilberPinkAssembly
import P.UniformPoints.C.ComplexTransferForPolynomialLoci

set_option autoImplicit false
theorem UniformPoints2.LocalChartRetraction.uniform_bound_of_three_term_distinct : UniformPoints2.complexFormsTransfer := fun ⟨c, hc, H⟩ => ⟨c, hc, fun σ _ _ _ _ ι κ _ _ _ π q w l =>
  UniformPoints2.LocalChartRetraction.control_image_basicLocallyClosedSet_of_complex π (fun α q w => H σ ι κ α π q w l) q w⟩
