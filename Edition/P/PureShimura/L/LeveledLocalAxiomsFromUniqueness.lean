/- Reading edition
Derives the leveled local axioms from transport, Frobenius and gauge uniqueness inputs,
then combines them with power-series lifts to extend Frobenius structures at a leveled
stage.
-/

import P.PureShimura.A.AugmentationIdealAndChartAxioms
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.CrystalChartTransportAxioms
import P.PureShimura.L.LargePrimeWeightStatementIntro
import P.PureShimura.L.LevelStatementCombination
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix MvPowerSeries
open Transfer4 (WeightedLieData)
variable {n l p m : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A R : Type} [CommRing A] [CommRing R] {a : LocalAlgebraicChart n m R}
theorem leveled_local_axioms_of_uniqueness (ty : ParallelTransportUnique) (fb : FrobeniusStructureUnique) (hgZero2 : GaugeNormalFormUnique) : forAllLargePrimesWeight (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ H μ Λ _ => AutomorphyHypothesis p H μ Λ := PureShimura2.LatticeModel.forAllLargePrimesWeight.up (
  leveled_statement_combine ty (leveled_statement_combine fb (leveled_statement_combine hgZero2 (leveled_of_normalized_primes fun _ _ _ _ _ _ _ hp o E hgZero2 fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (hgZero2 m R a k A I π x h).1⟩⟩))))
namespace AutomorphyHypothesis
variable (W : AutomorphyHypothesis p H μ Λ) (o : a.withinBounds p H μ Λ)
include W
include o
end AutomorphyHypothesis
theorem leveled_power_series_extension (ty : ParallelTransportUnique) (fb : FrobeniusStructureUnique) (hgZero2 : GaugeNormalFormUnique) (hOrderAux : PowerSeriesLiftProperties) : FrobeniusDeformationUnique := PureShimura2.LatticeModel.forAllAdmissibleCharts.up ( leveled_statement_combine (leveled_local_axioms_of_uniqueness ty fb hgZero2) (leveled_of_normalized_primes fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn k1_2 c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (gateInput_map2 wn _) k1_2 c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.existsUnique_lift_gradedFamily o hOrderAux w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨hYFirst, y2, hYThird, hYFinal⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨gauge_data_map ⟨hYFirst, y2, hYThird⟩ constantCoeff (lift_comp_constantCoeff hOrderAux hp w).symm, hYFinal⟩)
  exact u' y ⟨⟨hYFirst, y2, hYThird⟩, this⟩))
end PureShimura2.LatticeModel.TriBits
