/- Reading edition
Shows stabilizer-fixed polar elements form a subcone, proves Pythagorean squared-distance
and additivity identities for box sums over mutually independent variables, and equates
box sums of independent partition elements to their joint partition element.
-/

module
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.L.LocalToGlobalApproximationDistance
public import P.ZeroEstimates.L.LocalExpansionHeightDefinitions
public import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)
variable {κ : Type} [Fintype κ] {Γ : κ → Type} {vars2 : ∀ k, SampleDomain → Γ k}

namespace LocalExpansion2

theorem fixed_polar_set_tangent_realization {Γ' : Type} (Z : SampleDomain → Γ') : IsBoxCone {x : h.W.M.F | Invariant2 Z x ∧ InFixedPolar x} := by
  refine ⟨⟨ImportedChain.fixedByStabilizer_zero Z, ?_⟩, fun c x hx => ⟨TowerApproximation.fixed_smul hx.1 c, hx.2.smul c⟩,
    fun x hx y hy => ⟨TowerApproximation.fixed_box hx.1 hy.1, h.toExt.polar_weighted_box.2.1 x y hx.2 hy.2⟩⟩
  exact (fixed_polar_iff_fixed_proj_eq_zero (0 : h.W.M.F)).2 (by simpa using (h.toExt.fixed_proj_properties 0 0 0 1).2.2.1)

theorem box_sum_dist_sq_and_box_add (hX : mutuallyIndep vars2) {x x' : κ → h.W.M.F} (hx : ∀ k, Invariant2 (vars2 k) (x k) ∧ InFixedPolar (x k))
    (hx' : ∀ k, Invariant2 (vars2 k) (x' k) ∧ InFixedPolar (x' k)) :
    dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      coneSum Finset.univ x ⊞₂ coneSum Finset.univ x' = coneSum Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.toExt.isDense
  obtain ⟨-, hd, -, hb⟩ := indep_sum_with_extra_factor (W := h.W) (Z' := fun _ : SampleDomain => ()) hX
    (FiniteProbability.indep_const_unit (Loc.stack hX.1)) (fun k => fixed_polar_set_tangent_realization h (vars2 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ImportedChain.fixedByStabilizer_zero _) (ImportedChain.fixedByStabilizer_zero _)
  exact ⟨by simpa using hd, hb⟩

end LocalExpansion2

open LocalExpansion2

theorem box_sum_box_add_comm (hX : mutuallyIndep vars2) (a b : κ → h.W.M.F) (ha : ∀ k, Invariant2 (vars2 k) (a k) ∧ InFixedPolar (a k))
    (hb : ∀ k, Invariant2 (vars2 k) (b k) ∧ InFixedPolar (b k)) :
    coneSum Finset.univ a ⊞₂ coneSum Finset.univ b = coneSum Finset.univ fun k => a k ⊞₂ b k := by
  exact (box_sum_dist_sq_and_box_add h hX ha hb).2

theorem box_sum_dist_sq_eq_sum (hX : mutuallyIndep vars2) (x x' : κ → h.W.M.F) (hx : ∀ k, Invariant2 (vars2 k) (x k) ∧ InFixedPolar (x k))
    (hx' : ∀ k, Invariant2 (vars2 k) (x' k) ∧ InFixedPolar (x' k)) :
    dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (box_sum_dist_sq_and_box_add h hX hx hx').1

theorem finset_box_sum_partition_eq_joint {Δ : κ → Type} {V : ∀ k, SampleDomain → Δ k} (hV : mutuallyIndep V) (hL : ∀ k, Loc (V k)) :
    coneSum Finset.univ (fun k => partitionValue h.W (V k)) = partitionValue h.W (fun ω k => V k ω) := by
  rw [← mix_rows_one_eq_partition_element h.W hV hL]
  simp [mixRows]

end ZeroEstimates.Field.Quantitative2
