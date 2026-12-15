/- Reading edition
Combines parallel-transport uniqueness, pullback compatibility and gauge normal-form
inputs to produce, at a chosen uniformity level, the transport structure needed for every
chart and prime.
-/

import P.PureShimura.A.AdicTransportBasicLemmas
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.I.IsogenyAndFrobeniusAxioms
import P.PureShimura.C.CrystalChartTransportAxioms
import P.PureShimura.L.LargePrimeNormalizationBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Witness
open Matrix TriBits Filter
open Transfer4 (WeightedLieData)
variable {n l m m' p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : LocalAlgebraicChart n m R} {a' : LocalAlgebraicChart n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : SquareMatrix n A} {π : A}
theorem core_structure_of_uniqueness (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) : forAllLargePrimesWeight (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ H μ Λ _ => KeyAssumptions p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := normalized_inputs_for_large_primes s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨thirdConst, -, h3⟩ := hgZero2 n l H s
  exact ⟨c0 + c1 + c2 + thirdConst, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
variable (K : KeyAssumptions p H μ Λ) (o : a.withinBounds p H μ Λ) (d : isChartPlace p I π)
include K o d
omit K o d
variable {D : Datum2} {C : D.ThetaFamilyData} [Fact p.Prime] (e : Environment D C p) {M : ℕ} {c : normProduct.GaussianRayAgreement e.w C e.s M}
omit e in
theorem transport_package_of_inputs (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) : LiftAdmissibleAndUnique := fun D C g _ => (core_structure_of_uniqueness ty nat hgZero2 _ _ g.H g.hH.1).imp_of_const fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨exists_frobeniusLift e m, fun φ f => ⟨selectedChart_withinBounds e m f, fun φ' f' A _ ψ x G => crystal_condition_indep_of_lift e (h.2 ⊤ p _ Fact.out c (coe_add_le_add2 e.toTaggedSlotIndex)) m f f'⟩⟩⟩
end PureShimura2.LatticeModel.Witness
