/- Reading edition
Derives from projective geometry inputs that the squared norm of the relevant section
equals the corresponding integral, using frames of logarithmic derivations at chosen
points.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
theorem norm_sq_eq_integral_of_inputs : ProjectiveGeometryInputs → normSquaredEqIntegral := by
  intro o σ J J' _ _ D hD p U G G' P hc y hy
  obtain ⟨-, h1, h2⟩ := hD (G' y) (o.holomorphicCharts _ _ _ _ 0 0 J' U G' hc.top y hy)
  have t := (h2 (G y) (P y) (hc.patch y hy)).1.1
  obtain ⟨b, -, ι, fr, -, h⟩ := h1 _ rfl
  obtain ⟨-, hHolo, -, hFrame, hSmooth⟩ := o.HolomorphicFrameSmoothness _ _ D.𝒢 _ (D.K (G' y)) _ t
  obtain ⟨-, -, -, -, -, -, -, hSpec, -, -, hRegular⟩ := o.filtrationModule _ _ ((o.modelsExist _ _ D.𝒢 _).2 (D.K (G' y))).1 _ b fr
  refine ⟨(o.CanonicalVolumeDensity _ _ D.𝒢 _ (D.K (G' y)) _ t).1, ?_⟩
  rw [iteratedFamilyDerivative, h (P y) 0 _ (fun i => i.elim0) fun i => i.elim0, LinearIsometry.norm_map, ← hSmooth, ← Completion.norm_coe ((D.K (G' y)).top _),
    ← (hSpec _).2.1 (hRegular _ hHolo hFrame), SectionHilbertModel.wordCoords, List.ofFn_zero, List.map_nil, List.prod_nil, one_mulVec]
  exact EuclideanSpace.norm_sq_eq _

end ProjectiveVarieties2.OperatorModel
