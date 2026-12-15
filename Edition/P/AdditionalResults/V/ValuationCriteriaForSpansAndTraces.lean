/- Reading edition
Derives eventual containment of powers of coordinate spans and a polynomial degree bound
for field traces from valuation inequalities.
-/

import P.AdditionalResults.F.FrameAndValuationBoundStatements
import P.AdditionalResults.Q.QuadraticSaturationSubmodules
set_option autoImplicit false
namespace DerivationHeights.Frame2
open Submodule
theorem eventually_span_pow_add_le_mul : SpanPowerContainment := fun _ _ _ _ _ _ _ _ _ x X s _ h k => LinearIndependence.eventually_span_pow_add_le_mul fun j => LinearIndependence.one2 _ (span_le.2 (Set.range_subset_iff.2 k)) fun O o z => by
  obtain ⟨i, -, q⟩ := (Finset.le_sup_iff (pow_pos (O.valuation.pos_iff.2 z) s)).1
    ((pow_le_pow_left' (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ j)) s).trans (h O o))
  exact ⟨X i, subset_span ⟨i, rfl⟩, q⟩
theorem trdeg_quotient_ker_eq2 : traceDegreeBoundOfValuation := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j i t h => LinearIndependence.trdeg_quotient_ker_eq2 i t fun O o _ a b =>
  (h O o).trans (pow_le_pow_left' (max_le a (Finset.sup_le fun i _ => b i)) j)
end DerivationHeights.Frame2
