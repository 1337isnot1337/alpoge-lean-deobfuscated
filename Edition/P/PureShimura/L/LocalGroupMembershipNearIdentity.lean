/- Reading edition
Proves that lattice automorphisms over a local ring congruent to the identity modulo the
maximal ideal belong to the weight-graded group, using a uniform bound constant.
-/

import P.PureShimura.C.CongruentToOneLiesInGroup
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodRingConstantBound
import P.PureShimura.F.FrobeniusLiftStripStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction25
open Matrix
theorem mem_group_of_near_one : ResidueTrivialInGroup := fun _ _ _ σ => by
  obtain ⟨c, c0, c1⟩ := σ.exists_good_ring_bound
  refine ⟨c, c0, fun Λ A _ _ ok g a h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  refine γ.lift δ (IsLocalRing.residue A) IsLocalRing.residue_surjective a.1.2 (mul_nonsing_inv _ (TriBits.bounded_det2 a))
    (fun i j b => by_contra fun z => b (a.2 i j z)) (fun i j b => by_contra fun z => b ((TriBits.nonsing_inv a).2 i j z)) ?_
  have : (IsLocalRing.residue A).mapMatrix (g - 1) = 0 := Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
  rw [map_sub, map_one, sub_eq_zero] at this
  rw [this]
  exact one_mem _
end PureShimura2.LatticeModel.Reduction25
