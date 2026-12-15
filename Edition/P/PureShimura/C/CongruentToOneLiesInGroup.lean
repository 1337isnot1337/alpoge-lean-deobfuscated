/- Reading edition
Proves that lattice automorphisms over local rings congruent to the identity modulo the
maximal ideal lie in the designated group, using a mapped lift constant.
-/

import P.PureShimura.F.FrobeniusLiftsAndPowerSeriesStrips
import P.PureShimura.W.WeightSupportedMatricesAndGoodPrimes
import P.PureShimura.C.ChevalleyGroupBruhatDecomposition

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction25
open Matrix

theorem congruent_to_one_in_group : CongruentToOneInGroup2 := fun _ _ _ σ => by
  obtain ⟨c, c0, c1⟩ := σ.std_properties
  refine ⟨c, c0, fun Λ A _ _ ok g a h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  refine γ.lift δ (IsLocalRing.residue A) IsLocalRing.residue_surjective a.1.2 (mul_nonsing_inv _ (TriBits.bounded_det2 a))
    (fun i j b => by_contra fun z => b (a.2 i j z)) (fun i j b => by_contra fun z => b ((TriBits.nonsing_inv a).2 i j z)) ?_
  have : (IsLocalRing.residue A).mapMatrix (g - 1) = 0 := Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
  rw [map_sub, map_one, sub_eq_zero] at this
  rw [this]
  exact one_mem _

end PureShimura2.LatticeModel.Reduction25
