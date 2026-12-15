/- Reading edition
Proves the filtered shifted property of a graded family remains true when its radius
parameter is enlarged.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.FilteredShiftedMono

open ZeroEstimates AuxiliaryTheory MetricCone ZetaTheory.TransferCertificate

theorem filteredShifted_mono_radius {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {R R' o : ℝ} (h : HasUniformBoundedApproximation y R o)
    (hR : R ≤ R') : HasUniformBoundedApproximation y R' o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd⟩

end ZetaTheory.SieveParams.FilteredShiftedMono
