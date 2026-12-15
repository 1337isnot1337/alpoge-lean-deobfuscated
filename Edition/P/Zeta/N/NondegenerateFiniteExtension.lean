/- Reading edition
Extends a nondegenerate map to a jointly nondegenerate pair with a second coordinate
taking values in any nonempty finite type.
-/

module
public import P.Zeta.M.ModularVectorCouplingsAndTranslations

@[expose] public section

noncomputable section
open MeasureTheory
namespace ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem exists_nondegenerate_pair_extension {Γ Θ : Type} [Fintype Γ] [Fintype Θ] [Nonempty Θ] (Z : SampleDomain → Γ) (hDataZ : Uniform2 Z) :
    ∃ W : SampleDomain → Θ, Uniform2 (fun ω => (Z ω, W ω)) := by
  obtain ⟨W, hW, hI⟩ := ZetaTheory.RealizationSystem.exists_nondegenerate_indep_family (σ := Unit) (Γ := fun _ => Γ) (fun _ => Z)
    (fun _ => hDataZ.1) Θ
  refine ⟨W, nondegenerate_pair_iff.mpr ⟨hDataZ, hW, hDataZ.1, hW.1, fun c z => ?_⟩⟩
  have h := hI.2.2 (fun _ => c) z
  simp only [funext_iff, forall_const] at h
  exact h

end ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates

end
