/- Reading edition
Establishes additive squared distances, additive Gram pairings, and coordinatewise box
addition for independent stabilizer-fixed families in the fixed polar of a number field
model.
-/

module
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem independent_boxSum_identities (h : LocalExpansionData L) {σ : Type} [Fintype σ] {Γ : σ → Type} {coordMaps3 : ∀ α, SampleDomain → Γ α} (hI : mutuallyIndep coordMaps3)
    {x x' : σ → h.W.M.F} (hx : ∀ α, Invariant2 (coordMaps3 α) (x α) ∧ InFixedPolar (x α))
    (hx' : ∀ α, Invariant2 (coordMaps3 α) (x' α) ∧ InFixedPolar (x' α)) :
    dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      pairing2 (coneSum Finset.univ x) (coneSum Finset.univ x') = ∑ α, pairing2 (x α) (x' α) ∧
      coneSum Finset.univ x ⊞₂ coneSum Finset.univ x' = coneSum Finset.univ fun α => x α ⊞₂ x' α := by
  haveI : h.W.IsDense := h.isDense
  have hcone : ∀ α, IsBoxCone {y : h.W.M.F | Invariant2 (coordMaps3 α) y ∧ InFixedPolar y} := by
    intro α
    refine ⟨⟨fun g _ => action_zero g, fun p _ => by simp⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, h.polar_weighted_box.2.2 c y hm⟩
      rw [smul_comm, hy g hg]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, h.polar_weighted_box.2.1 y z hm hz'⟩
      rw [smul_box2, hy g hg, hz g hg]
  have hN : ∀ α, ∀ y ∈ {y : h.W.M.F | Invariant2 (coordMaps3 α) y ∧ InFixedPolar y}, InFixedPolar y ∧ Invariant2 (coordMaps3 α) y :=
    fun α y hy => ⟨hy.2, hy.1⟩
  have h0 : Invariant2 (fun _ : SampleDomain => ()) (0 : h.W.M.F) := fun g _ => action_zero g
  obtain ⟨-, hd, hip, hRest⟩ := indep_sum_with_extra_factor (W := h.W) hI (FiniteProbability.indep_const_unit (Loc.stack hI.1)) hcone hN hx hx' h0 h0
  simp only [box_zero, dist_self, inner_zero_right2] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, hRest⟩

end ZeroEstimates.Field.Quantitative2
