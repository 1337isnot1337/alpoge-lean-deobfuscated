/- Reading edition
Shows that filtration reduction acts stepwise, preserves first moments and norms,
increases Gram pairings weakly and does not increase distances.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
import P.Auxiliary.F.FiltrationPairingAndOpposites
import P.Filtrations.V.ValuationPreservingLatticeMapTransfer

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace ZeroEstimates.Field.ReductionData6
open AuxiliaryTheory MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

@[simp] theorem step_reduce (y : M.F) (a : ℝ) : (Z.restrictValue y).step a = Z.red (y.step a) :=
  Filtration2.step_map _ _ _ y a

theorem degree_reduce (y : M.F) : (Z.restrictValue y).mean2 = y.mean2 ∧ norm2 (Z.restrictValue y) = norm2 y := by
  have hn : norm2 (Z.restrictValue y) = norm2 y :=
    (Filtration2.inner_le_map_and_norm_map (Z.red (κ := Unit)) (fun S => Z.dim_red S) Z.red_top y y).2
  refine ⟨?_, hn⟩
  have hip : pairing2 (Z.restrictValue y) (Z.restrictValue y) ≤ pairing2 y y := by
    unfold pairing2
    rw [dist_self, dist_self, hn]
  have hl : Filtration2.jointMeasure (Z.restrictValue y) (Z.restrictValue y) = Filtration2.jointMeasure y y :=
    Filtration2.FiltrationGeometry.joint_measure_map_of_inner_le (Z.red (κ := Unit)) (fun S => Z.dim_red S) Z.red_top hip
  simp only [Filtration2.mean2, Filtration2.extendedGroupLaw, hl]

theorem inner_le_inner_reduce (x y : M.F) : pairing2 x y ≤ pairing2 (Z.restrictValue x) (Z.restrictValue y) :=
  (Filtration2.inner_le_map_and_norm_map (Z.red (κ := Unit)) (fun S => Z.dim_red S) Z.red_top x y).1

theorem reduceFiltration_dist_le (y y' : M.F) : dist (Z.restrictValue y) (Z.restrictValue y') ≤ dist y y' := by
  have h := (Filtration2.lipschitz_map (Z.red (κ := Unit)) (fun S => Z.dim_red S) Z.red_top).dist_le_mul y y'
  rw [NNReal.coe_one, one_mul] at h
  exact h

end ZeroEstimates.Field.ReductionData6
