/- Reading edition
Instantiates the statement that, outside a finite exceptional set of size at most 2m³+m, a
split generic fibre of a curve polynomial has exactly the expected number of points.
-/

import Mathlib
import P.AdditionalResults.A.ArithmeticAndBivariateIngredientStatements
import P.AdditionalResults.S.SmoothFibresOfPlaneCurves

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Polynomial

namespace C

theorem generic_fibre_card_eq_degree : TwoEmbeddingInterpolation.Resultant3.generic_split_fiber_card := by
  intro L _ _ m point hMeas
  classical
  obtain ⟨⟨hfin, hcard⟩, hSpec⟩ := TwoEmbeddingInterpolation.generic_split_fiber_card hMeas
  have hPointNe : point ≠ 0 := hMeas.1.ne_zero
  have hlc : point.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hPointNe
  refine ⟨point.leadingCoeff.roots.toFinset ∪ hfin.toFinset.image Prod.fst, ?_, ?_⟩
  · have h1 : point.leadingCoeff.roots.toFinset.card ≤ m :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((C.xDegree_le_iff.mp le_rfl point.natDegree).trans hMeas.2.2.1))
    have h2 : (hfin.toFinset.image Prod.fst).card ≤ 2 * m ^ 3 :=
      Finset.card_image_le.trans (by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard)
    have := Finset.card_union_le point.leadingCoeff.roots.toFinset (hfin.toFinset.image Prod.fst)
    omega
  · intro x hx hxNotMem
    rw [Finset.mem_union, not_or] at hx
    have hLcEval : point.leadingCoeff.eval x ≠ 0 := fun h0 =>
      hx.1 (Multiset.mem_toFinset.2 ((mem_roots hlc).2 h0))
    have hno : ∀ y, (x, y) ∈ zeroLocus3 point → (x, y) ∉ zeroLocus3 (derivative point) := fun y h1 h2 =>
      hx.2 (Finset.mem_image.2 ⟨(x, y), (Set.Finite.mem_toFinset hfin).2 ⟨h1, h2⟩, rfl⟩)
    have hfne : eval2 point x ≠ 0 := C.map_eval_ne_zero hMeas x
    have hFiberEq : (↑(periodPoints2 point x) : Set L) = {y : L | (x, y) ∈ zeroLocus3 point} := by
      ext y
      rw [Finset.mem_coe]
      unfold periodPoints2
      rw [Multiset.mem_toFinset, mem_roots hfne, IsRoot.def]
      unfold eval2
      rw [map_evalRingHom_eval]
      exact Iff.rfl
    rw [← Set.ncard_coe_finset, hFiberEq]
    exact hSpec x hLcEval hxNotMem hno

end C

end TwoEmbeddingInterpolation
