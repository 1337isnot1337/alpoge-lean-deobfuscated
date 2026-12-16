/- Reading edition
Every ArithmeticModel admits a DegreeTheory. Take f from exists_invariant_solution
and define deg S as f (submoduleClass S h) for generated S, and zero otherwise.
-/

module

public import P.Auxiliary.C.ConeInputHeightAxioms
import P.Auxiliary.I.InvariantLinearConstraintSolution

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ArithmeticModel GeneratedSubmoduleCone

theorem degreeTheory_nonempty (A : ArithmeticModel) : Nonempty (DegreeTheory A) := by
  classical
  obtain ⟨f, hG, φ, hφ, hPhiCondition⟩ := exists_invariant_solution A
  refine ⟨{
    deg := fun S => if h : A.Generated S then f (submoduleClass S h) else 0
    summable := fun t S h => matrix_cost_ne_top_of_generated t h
    nonpos := fun S h => ?_
    blockSum := fun S S' h h' => ?_
    reindex := fun e S h => ?_
    act := fun g _ _ S h => ?_
    step := fun U hU => ?_
    degree_image_lower_bound := fun g S h hg => ?_
    cut := fun S h => ?_ }⟩
  · have := hPhiCondition _ _ (.neg (submoduleClass S h))
    rw [map_neg, hφ] at this
    rw [dite_eq_left h]
    linarith
  · have h₁ := hPhiCondition _ _ (.add (submoduleClass S h) (submoduleClass S' h'))
    have h₂ := hPhiCondition _ _ (.sub (submoduleClass S h) (submoduleClass S' h'))
    simp only [map_sub, map_add, hφ] at h₁ h₂
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left (generated_direct_sum h h'), class_directSum h h']
    linarith
  · rw [dite_eq_left h, dite_eq_left (generated_map _ h), class_reindex e h]
  · rw [dite_eq_left h, dite_eq_left (generated_action g h), ← smul_class g h, hG]
  · rw [dite_eq_left (generated_of_mem hU), ← hφ]
    exact hPhiCondition _ _ (.step hU)
  · have := hPhiCondition _ _ (.injectiveImage hg h)
    rw [map_sub, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (generated_map _ h)]
    linarith
  · have := hPhiCondition _ _ (.cut h)
    rw [map_sub, map_add, hφ, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (generated_map _ h), dite_eq_left (generated_comap _ h)]
    linarith

end AuxiliaryTheory
