/- Reading edition
Shows that above an explicit tower-bounded threshold c, invertibility of c! in a ring
guarantees the Cartan, strong and control structural conditions, with bounds on weight
coordinates and determinants.
-/

import P.SpecialPoints.W.WeightInductionAndMatchedBases
import P.SpecialPoints.U.UniformGradedLieGrowthBounds

set_option autoImplicit false
namespace PureShimuraBounds2.FiniteGrowthAlgebra
open Matrix PureShimura2 PureShimura2.FiniteGrowthAlgebra
open Transfer4 (WeightedLieData)
open SecondAuxIndex (AdmissibleRing)
variable {n l R : ℕ} {H : WeightedLieData n l} (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem exists_cartan_unit_bound : ∃ c ≤ AuxiliaryBounds R 3, 0 < c ∧ (∀ {i j m ν}, LocalPowers H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → IsGoodRing H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), natAbs_le_fieldConstruction s h, fun _ e A _ u => (structure_of_factorial_unit σ s h e A u).1⟩
theorem exists_factorial_unit_bound : ∃ c ≤ AuxiliaryBounds R 3, 0 < c ∧ ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → IsGoodRing H A ∧ AdmissibleRing H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), fun _ e A _ u => (structure_of_factorial_unit σ s h e A u).imp_right And.left⟩
theorem exists_strong_unit_bound : ∃ c ≤ AuxiliaryBounds R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → AdmissibleRing H A :=
  ⟨_, le_rfl, fun _ e A _ u => (structure_of_factorial_unit σ s h e A u).2.1⟩
theorem exists_control_unit_bound : ∃ c ≤ AuxiliaryBounds R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → ControlAssignment H A :=
  ⟨_, le_rfl, fun _ e A _ u => (structure_of_factorial_unit σ s h e A u).2.2⟩
omit s in
theorem weight_coord_bounded {i j m ν} (c : LocalPowers H i j m ν) (k) : AbsLePow R 1 (ν k) := by
  obtain ⟨a, e⟩ := σ.base.1 k
  have := c.rowSchedule a
  rw [e, single_one_dotProduct] at this
  rw [AbsLePow, pow_one]; omega
theorem det_scaled_bound {c} {V : Matrix (Fin l) (Fin l) ℤ} (a : c ≤ AuxiliaryBounds R 3) (b : ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ LocalPowers H i j m (V k)) :
    c * V.det.natAbs ≤ AuxiliaryBounds R 4 := (Nat.mul_le_mul a ((bounded_det4 h ((rank_le_dim σ).trans s.1) fun k j => let ⟨_, _, _, _, d⟩ := b k; weight_coord_bounded σ h d j).slotDegree h
      (by nlinarith [Nat.mul_le_mul h h]))).trans ((sq _).symm.trans_le (tower_pow_le (e := 1) h (by rw [pow_one]; omega)))

end PureShimuraBounds2.FiniteGrowthAlgebra
