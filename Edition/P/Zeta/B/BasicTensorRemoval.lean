/- Reading edition
Shows that a nondegenerate pair of weighted simplex data and modular labels can be
replaced by suitable level vectors, removing a basic tensor factor from the joint law.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.BasicTensorRemoval

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem remove_basic_tensor {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : SampleDomain → weightedSimplex 𝓔 N) (D : SampleDomain → (CoordIndex2 κ m → ZMod N₁))
    (h : Uniform2 (fun o => (X₀ o, D o))) :
    ∃ B' : SampleDomain → ResidueBox (κ := κ) Q, Uniform2 (fun o => (X₀ o, D o, B' o)) := by
  obtain ⟨E, hE, hind⟩ := exists_nondegenerate_indep (ResidueBox (κ := κ) Q) h.1
  have hP : Uniform2 (pair2 (fun o => (X₀ o, D o)) E) := nondegenerate_pair_iff.mpr ⟨h, hE, hind.symm⟩
  exact ⟨E, nondegenerate_comp_equiv hP (Equiv.prodAssoc _ _ _)⟩

end ZetaTheory.Filter.BasicTensorRemoval
