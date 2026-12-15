/- Reading edition
Assembles the core foundations package with an additional hypothesis to derive a counting
statement, by extracting a constant from a bound hypothesis and then producing suitable
algebraic data with controlled valuations.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.Varieties.D.DerivationWordFiltration

noncomputable section

open Submodule Set

namespace ProjectiveVarieties2.K

theorem count_of_core_and_closed_bound : ImportedAssumptions → HilbertGrowthBound → Count2 := by
  intro o hH k E _ _ _ _ n r z D η hF _ hClosed4 hBound f
  obtain ⟨C, hC⟩ := hBound
  obtain ⟨A, hA, -, hz, δ, hδ⟩ := o.bounded_images_form_sublattice k E (Fin r) (range z) η hF.fg (finite_range z)
  obtain ⟨l, c, x, h1, h2⟩ := DifferentialWordFiltration.exists_generating_span_closed z η A hA (fun i => hz ⟨i, rfl⟩) fun i a ha => by
    have h := (δ i ⟨a, ha⟩).2
    rw [hδ] at h
    exact h
  obtain ⟨H, hH2⟩ := hH k E n l x (by simpa using hF.tb.cardinalMk_eq_trdeg.symm)
  have hW : (1 : E) ∈ span k (range (SmoothHypersurfaces2.one2 x)) := subset_span ⟨0, rfl⟩
  refine DifferentialWordFiltration.exists_differential_polynomial_relation z hF.tb.1 η hClosed4 (span k (range (SmoothHypersurfaces2.one2 z))) (span k (range (SmoothHypersurfaces2.one2 x))) (subset_span ⟨0, rfl⟩)
    (fun i => subset_span ⟨i.succ, rfl⟩) (z ∘ f) (fun i => subset_span ⟨(f i).succ, rfl⟩) hW
    (fg_span (finite_range _)) c H C (span_le.2 ?_) h2 hH2 hC
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun i => h1 i) i
  exact DifferentialWordFiltration.pow_mono_of_one_mem hW (Nat.zero_le c) (by rw [pow_zero]; exact Submodule.one_le.1 le_rfl)

end ProjectiveVarieties2.K
