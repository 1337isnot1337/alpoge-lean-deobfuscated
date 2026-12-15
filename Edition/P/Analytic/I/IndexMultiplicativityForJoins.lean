/- Reading edition
Proves in a commutative group that the index of H ⊔ U times the relative index of H inside
U equals the index of H.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem index_sup_mul_index_subgroupOf {G : Type*} [CommGroup G] (H U : Subgroup G) :
    (H ⊔ U).index * (H.subgroupOf U).index = H.index := by
  have h := Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ U)
  rw [Subgroup.relIndex_sup_left] at h
  rw [mul_comm]
  exact h

end

end Deduction2.ZetaDivisibility.CoverStatement
