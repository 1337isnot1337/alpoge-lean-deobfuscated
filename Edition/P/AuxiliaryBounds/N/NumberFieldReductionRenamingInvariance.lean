/- Reading edition
Shows near residue approximation over a number field is preserved by renaming, reduction
at good primes commutes with the renaming action, and hence distances to weighted support
points are invariant.
-/

module
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.N.NearResiduesCountingFacts
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nearResidues.rename2 {w : Setup2 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} {V : SampleDomain → 𝓞 L} (h : w.nearResidues P n τ E V) (hV : Loc V) (g : RenamingGroup) :
    w.nearResidues P n τ (rename2 g E) (rename2 g V) := by
  refine ⟨h.1.rename2 g, ?_⟩
  have hA : Loc fun ω => E ω ≠ w.primePowerReduction P n (V ω) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, hJ⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := hJ fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun ω => AuxiliaryTheory.PrimeCoordinates.rename2 g E ω ≠ w.primePowerReduction P n (AuxiliaryTheory.PrimeCoordinates.rename2 g V ω)) =
      AuxiliaryTheory.PrimeCoordinates.rename2 g (fun ω => E ω ≠ w.primePowerReduction P n (V ω)) := rfl
  rw [e, prob_rename g hA]
  exact h.2

private theorem reduce_smul_comm (w : Setup2 L) (P : Nat.Primes) (hP : P ∈ w.SubFamily) (g : RenamingGroup) (y : w.W.M.F) :
    w.reduce2 P (g • y) = g • w.reduce2 P y := by
  simp only [Setup2.reduce2, dif_pos hP, LocalExpansionData.restrictValue, ReductionData6.restrictValue]
  refine Filtration2.ext_of_dense (D := Set.univ) dense_univ fun a _ => ?_
  rw [Filtration2.step_map, EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_step, EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_step,
    Filtration2.step_map]
  simp only [w.approx9]
  exact w.map_renaming_eq_action P (w.hPrimeCondition4 P hP) (w.ι P hP) g (y.step a)

theorem dist_smul_weighted_support_eq (w : Setup2 L) (P : Nat.Primes) (hP : P ∈ w.SubFamily) (g : RenamingGroup) (y : w.W.M.F)
    {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight (P : ℕ) (cut2 P γ)) {e : SampleDomain → ZMod (P : ℕ)} (he : Uniform2 e) :
    dist (w.reduce2 P (g • y)) (w.toBase5.digitCone P γ e) = dist (w.reduce2 P y) (w.toBase5.digitCone P γ (rename2 g⁻¹ e)) := by
  have hb : g⁻¹ • w.toBase5.digitCone P γ e = w.toBase5.digitCone P γ (rename2 g⁻¹ e) := by
    unfold ZeroEstimates.Setup2.digitCone
    rw [← Core.shift_increment_renaming_smul2, (w.toBase5.digits P).eqv _ hγ g⁻¹ e he]
  rw [reduce_smul_comm w P hP g y, ← smul_inv_smul g (w.toBase5.digitCone P γ e), hb]
  exact _root_.dist_smul g _ _

end Setup2

end ZeroEstimates.Field.Quantitative2
