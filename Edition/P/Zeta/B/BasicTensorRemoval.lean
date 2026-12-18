/- Reading edition
Proves that a uniform pair can be extended by a residue box variable. Given
`X₀` valued in `weightedSimplex 𝓔 N` and modular labels `D` with
`Uniform2 (fun o => (X₀ o, D o))`, there is `B'` valued in `ResidueBox Q` with
`Uniform2 (fun o => (X₀ o, D o, B' o))`. Nothing is removed or replaced.
Names left unchanged: `remove_basic_tensor` removes no tensor, and
`weightedSimplex` states no simplex condition in this file.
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
