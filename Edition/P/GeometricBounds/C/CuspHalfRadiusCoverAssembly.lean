/- Reading edition
Uses finite cover sheet properties and a half-radius shrinking of cusp charts on a
one-dimensional cover to prove a bundled property for functions on the cover.
-/

import P.GeometricBounds.H.HolomorphicFiberIntegrationFormula
import P.GeometricBounds.C.CuspDecompositionOfFiberIntegrals

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

theorem cusp_half_radius_assembly : CuspMassFromMeasureFacts := by
  intro sh _ X _ C k β e σ r hC h g hg
  have hρ : 0 < r / 2 := half_pos h.1
  have hρr : r / 2 ≤ r := half_le_self h.1.le
  have key := fun i => FiberIntegration.complex_fiber_sum_area_formula (f := puiseuxCoord (β i) (e i))
    (h := fun s => (g (σ i s) : ℝ≥0∞)) (CurveData3.is_open_punctured_power_disk (e i) (r / 2))
    (fun s hs => (CurveData3.differentiable_at_branch_map _ _ hs.1).differentiableWithinAt)
    (fun s hs => CurveData3.deriv_branch_map_ne_zero _ (h.2.2.1 i).1 hs.1)
    (ENNReal.continuous_coe.comp_continuousOn (hg.comp ((h.2.2.1 i).2.2.1.mono (CurveData3.punctured_power_disk_mono _ hρr))
      fun s hs => ((h.2.2.1 i).2.2.2 s (CurveData3.punctured_power_disk_mono _ hρr hs)).1))
  have hm := (CurveData3.is_open_cusp_neighborhood C.Δ (r / 2)).measurableSet
  rw [FiberIntegration.mass_eq_lintegral_fiber_tsum, ← lintegral_add_compl _ hm, ← lintegral_indicator hm, ENNReal.add_lt_top,
    and_iff_left (FiberIntegration.lintegral_fiber_off_cusps_lt_top sh hC hρ hg),
    lintegral_congr (FiberIntegration.indicator_fiber_sum_eq_cusp_sum h hρ hρr fun x => g x),
    lintegral_finsetSum _ fun i _ => (key i).1, ENNReal.sum_lt_top]
  simp only [Finset.mem_univ, forall_const, fun i => (key i).2]

end ArithmeticCore.MilnorWood2.ChartCover2
