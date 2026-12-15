/- Reading edition
Shows some constant satisfies all degree estimate conditions by checking that each
condition holds eventually for large constants and intersecting these eventual filters.
-/

module
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
public import P.Auxiliary.G.GenericFiberAdditivityForDisjointSupports
public import P.Auxiliary.A.AdmissibleScaleExistenceCriteria
import P.Auxiliary.M.MidpointSplittingDefectBound
import P.Auxiliary.E.EventualDegreeBoundProperty
import P.Auxiliary.D.DisjointPrimeEvaluationEstimatesPart2
import P.Auxiliary.E.EventualDegreeConditionFromDefect
import P.Auxiliary.C.CubicLogarithmicConstantBound

@[expose] public section

open Filter
namespace AuxiliaryTheory.DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem exists_degreeEstimates : ∃ C, d.DegreeEstimates C := by
  have h : ∀ᶠ C in atTop, d.DegreeEstimates C := by
    filter_upwards [eventually_ge_atTop 0, d.eventually_discretizationBound, d.box_estimate_of_components, d.eventually_disjointBlockDegreeBound,
      d.eventually_evaluation_degree_bound, d.eventually_local_evaluation_bounds, d.eventually_good_reduction_bound, d.eventually_nodeEvaluationBound, d.eventually_valuationPairingLowerBound,
      d.eventually_fourPointAbcBound] with C h0 hp hb hTagSpec hfh htf hgr hn hc ha
    exact ⟨h0, hp, hb, hTagSpec, hfh, htf, hgr, hn, hc, ha⟩
  exact h.exists

end AuxiliaryTheory.DegreeTheory
