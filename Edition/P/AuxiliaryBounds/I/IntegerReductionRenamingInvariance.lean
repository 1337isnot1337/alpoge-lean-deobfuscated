/- Reading edition
Shows near residue approximation is preserved under renaming, and that the distance from a
reduced point to a weighted support point is invariant when acting by a renaming and its
inverse.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.N.NondegenerateModApproxBasics
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone

theorem IsApproximateReduction.rename2 {m : ℕ} [NeZero m] {τ : ℝ} {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (h : IsApproximateReduction τ E V) (hV : Loc V)
    (g : RenamingGroup) : IsApproximateReduction τ (rename2 g E) (rename2 g V) := by
  refine ⟨h.1.rename2 g, ?_⟩
  have hA : Loc fun ω => E ω ≠ project2 m V ω := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, hJ⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := hJ fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [project2, h1, h2]
  have e : (fun ω => AuxiliaryTheory.PrimeCoordinates.rename2 g E ω ≠ project2 m (AuxiliaryTheory.PrimeCoordinates.rename2 g V) ω) =
      AuxiliaryTheory.PrimeCoordinates.rename2 g (fun ω => E ω ≠ project2 m V ω) := rfl
  rw [e, prob_rename g hA]
  exact h.2

theorem Setup2.dist_reduce_smul_eq (w : Setup2) (P : Nat.Primes) (g : RenamingGroup) (y : w.A.M.F) {γ : ℝ → ℝ≥0}
    (hγ : isAdmissibleWeight (P : ℕ) (cut2 P γ)) {e : SampleDomain → ZMod (P : ℕ)} (he : Uniform2 e) :
    dist (w.A.restrictValue P (g • y)) (w.digitCone P γ e) = dist (w.A.restrictValue P y) (w.digitCone P γ (rename2 g⁻¹ e)) := by
  have hb : g⁻¹ • w.digitCone P γ e = w.digitCone P γ (rename2 g⁻¹ e) := by
    unfold Setup2.digitCone
    rw [← Core.shift_increment_renaming_smul2, (w.digits P).eqv _ hγ g⁻¹ e he]
  rw [reduce_smul_action, ← smul_inv_smul g (w.digitCone P γ e), hb, _root_.dist_smul]

end ZeroEstimates
