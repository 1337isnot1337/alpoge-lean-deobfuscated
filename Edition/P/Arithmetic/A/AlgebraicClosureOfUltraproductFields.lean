/- Reading edition
Establishes algebraic closedness of an ultraproduct field by lifting polynomials to the
component fields and using the existence of roots.
-/

import P.Arithmetic.H.HeightComparisonHypothesisLadder

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

open Polynomial in
theorem is_alg_closed_ultraproduct (_ : HypWithComparison) : UltraproductAlgClosed := by
  intro 𝒰 E _ K _ e he hE
  refine IsAlgClosed.of_exists_root K fun p hp hi => ?_
  obtain ⟨r, rfl, d, m⟩ := lifts_and_natDegree_eq_and_monic (f := e) (p := p)
    ((lifts_iff_coeff_lifts _).2 fun n => he.1 _) hp
  have : ∀ k, ∃ x, (r.map (Pi.evalRingHom E k)).IsRoot x := fun k => IsAlgClosed.exists_root _ (by
    rw [m.degree_map, degree_eq_natDegree m.ne_zero, d]
    exact_mod_cast hi.natDegree_pos.ne')
  choose x hx using this
  refine ⟨e x, ?_⟩
  have : r.eval x = 0 := funext fun k => by
    have := hx k
    rwa [IsRoot.def, show x k = Pi.evalRingHom E k x from rfl, eval_map_apply] at this
  rw [eval_map_apply, this, map_zero]

end ArithmeticCore.Pipeline.Localization5
