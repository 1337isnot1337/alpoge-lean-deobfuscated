/- Reading edition
Shows that an abelian variety has good reduction at a place when it admits a coordinate
group law integral over the local valuation ring with irreducible uniformizer, using
finiteness of the residue field.
-/

import P.Periods.I.IntegralModelFromAffineCharts
import P.Periods.E.ExtendingGroupLawsOverValuationRings
import P.Periods.G.GroupStructureFromGenericDivision
import P.Periods.H.HomogenizationAndReducedSpecialFibers
import P.Periods.S.SmoothnessFromReducedGroupFibres

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField CategoryTheory

theorem good_reduction_of_local_group_law : ModelFromLocalLaw := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (valuationSubringOfPlace w)) := by
    rw [valuationSubringOfPlace, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := exists_integral_model_over_valuation c (valuationSubringOfPlace w)
  obtain ⟨d, hd⟩ := h.exists_generic_division_of_chart_law law
  obtain ⟨_, k⟩ := h.exists_group_of_generic_division hd
  exact ⟨Grp.mk G, h.proper, h.contDiff_mollify (h.isReduced_special_fiber hπ law), k⟩

end PeriodLatticeRealization
