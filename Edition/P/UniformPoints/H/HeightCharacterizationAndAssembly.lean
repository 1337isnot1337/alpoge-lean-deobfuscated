/- Reading edition
Characterizes when a height is bounded by a value group element through coordinate
valuations and uses this to assemble an eventual statement on complex points.
-/

import P.UniformPoints.G.GaussValuationsAndChartPlaces
import P.UniformPoints.I.IndependentHeightControllingElements
set_option autoImplicit false
namespace UniformPoints2.TranscendenceHeights
open Set

theorem ht_le_of_forall_valuation_le {K ι : Type} [Field K] [Fintype ι] {b : ι → K} {O : ValuationSubring K} {γ : O.ValueGroup} : UniformBounds2.ht b O ≤ γ ↔ 1 ≤ γ ∧ ∀ i, O.valuation (b i) ≤ γ :=
  max_le_iff.trans (and_congr_right' (Finset.sup_le_iff.trans ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩))

theorem generic_point_principle_of_framework : UniformPoints2.heightNoetherNormalization := by
  intro k K _ _ _ _ ι _ ξ
  obtain ⟨n, l, y, a1, a2, a3⟩ := exists_indep_height_control (k := k) ξ
  refine ⟨n, l, y, a1, a2, fun O hO => ?_, fun i => int _ _ fun O h => (O.valuation_le_one_iff _).1 (a3 O (fun a => h _ (Subalgebra.algebraMap_mem _ a)) 1 le_rfl
    (fun j => (O.valuation_le_one_iff _).2 (h _ (Algebra.subset_adjoin ⟨j, rfl⟩))) i)⟩
  have hXiCoord := (ht_le_of_forall_valuation_le (b := ξ) (O := O)).1 le_rfl
  have hYCoord := (ht_le_of_forall_valuation_le (b := y) (O := O)).1 le_rfl
  exact le_antisymm (ht_le_of_forall_valuation_le.2 ⟨hYCoord.1, a3 O hO _ hYCoord.1 hYCoord.2⟩) (ht_le_of_forall_valuation_le.2 ⟨hXiCoord.1, fun j => valuation_le_of_mem_span O hO hXiCoord.2 (a2 j)⟩)

end UniformPoints2.TranscendenceHeights
