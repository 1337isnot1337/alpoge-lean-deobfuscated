/- Reading edition
Proves immersion points are nonzero, x̄·x ≠ 0 for nonzero vectors, equal rank-one
projectors give proportional vectors, and homogeneity scaling, yielding the chart lift
compatibility property.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework
import P.Varieties.A.AnalyticReparametrizationOfConeCurves

set_option autoImplicit false

open MvPolynomial Filter Topology
open Matrix hiding vec
open scoped ComplexOrder
open SmoothHypersurfaces2

namespace ProjectiveVarieties2.OperatorModel
namespace commutatorTerm2
variable {n N : ℕ}

theorem nz {p : E n → E N} {y : E n} (h : IsConeImmersionAt p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by simp [z])).1

theorem herm_inner_self_ne_zero {x : E N} (h : x ≠ 0) : pairing2 x x ≠ 0 := fun z => h (dotProduct_star_self_eq_zero.1 z)

theorem eq_smul_of_projector_eq {x z : E N} (hx : x ≠ 0) (e : projectorMatrix x = projectorMatrix z) : ∃ t : ℂ, x = t • z := by
  refine ⟨pairing2 z x / pairing2 z z, _root_.funext fun i => ?_⟩
  have k : ∀ u : E N, ∑ j, projectorMatrix u i j * x j = pairing2 u x / pairing2 u u * u i := fun u => by
    show ∑ j, u i * star (u j) / pairing2 u u * x j = (∑ j, star (u j) * x j) / pairing2 u u * u i
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have := k x
  rw [e, k z, div_self (herm_inner_self_ne_zero hx), one_mul] at this
  exact this.symm

theorem jacobian_apply_smul {J : Type} {G : J → ComplexPolynomial N} {d : ℕ} (hg : ∀ j, (G j).IsHomogeneous d) (r : ℂ) (z w : E N) :
    dirDerivAt G (r • z) w = r ^ (d - 1) • dirDerivAt G z w := by
  refine _root_.funext fun j => ?_
  show ∑ i, _ = r ^ (d - 1) * ∑ i, _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [eval_smul_of_isHomogeneous26 (hg j).pderiv, mul_assoc]

end commutatorTerm2
open commutatorTerm2

theorem lift_chart_compatibility_holds : liftChartCompatibility := by
  intro n N d J M _ G ε c c' p p' x
  refine ⟨fun h => ⟨⟨h.1, h.2.mono fun y q => ⟨q.1, q.2.2.1⟩⟩, ?_⟩, fun h h' => ?_⟩
  · filter_upwards [c.open_target.mem_nhds (c.map_source h.1), h.2.eventually_nhds] with y m q
    refine ⟨c.map_target m, ?_⟩
    rw [c.right_inv m]
    exact q
  have s1 : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source h.1)
  have li := c.left_inv h.1
  have hContAt : ContinuousAt (c' ∘ c.symm) (c x) := ContinuousAt.comp_of_eq (c'.continuousAt h'.1) s1 li
  have t0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' li
  have tt : Tendsto (c' ∘ c.symm) (𝓝 (c x)) (𝓝 (c' x)) := by
    rw [← t0]
    exact hContAt
  have sr : ∀ᶠ y in 𝓝 (c x), c.symm y ∈ c'.source := s1.eventually_mem (by
    rw [li]
    exact c'.open_source.mem_nhds h'.1)
  have i0 := h.2.self_of_nhds.1
  have hOneLeI := (tt.eventually h'.2).self_of_nhds.1
  obtain ⟨a, r, b, hRelZero, e⟩ := analyticAt_of_proportional_immersion (τ := c' ∘ c.symm) i0.1 (nz i0) hOneLeI.1 hOneLeI.2 hContAt (by
    filter_upwards [h.2, tt.eventually h'.2, sr] with y q q' m
    exact eq_smul_of_projector_eq (nz q.1) (q.2.trans ((congrArg ε (c'.left_inv m).symm).trans q'.2.symm)))
  refine ⟨fun hg k => ⟨h.1, ?_⟩, a, fun y => (r y)⁻¹, b.inv hRelZero, ?_⟩
  · filter_upwards [h.2, tt.eventually k.2, a.eventually_analyticAt, b.eventually_analyticAt, e.eventually_nhds,
      b.continuousAt.eventually_ne hRelZero] with y q q' a' b' e' n0
    have e0 := e'.self_of_nhds
    refine ⟨q.1, ⟨nz q.1, fun j => by rw [e0, eval_smul_of_isHomogeneous26 (hg j), q'.2.1.2 j, mul_zero]⟩, q.2, fun w => ?_⟩
    rw [← tangent_condition_transfer q.1.2 q'.1.1 a' b' n0 e' w, ← q'.2.2.2 w, e0, jacobian_apply_smul hg, smul_eq_zero_iff_right (pow_ne_zero _ n0)]
  · filter_upwards [e, b.continuousAt.eventually_ne hRelZero] with y e' n0
    refine ⟨inv_ne_zero n0, ?_⟩
    rw [e', smul_smul, inv_mul_cancel₀ n0, one_smul]
    rfl

end ProjectiveVarieties2.OperatorModel
