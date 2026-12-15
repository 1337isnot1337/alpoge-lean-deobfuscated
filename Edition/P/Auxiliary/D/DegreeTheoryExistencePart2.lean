/- Reading edition
Proves that every cone input admits a degree theory by assembling a degree function on
submodules defined via an auxiliary functional on generated submodules.
-/

module

public import P.Auxiliary.C.ConeInputHeightAxiomsPart2
import P.Auxiliary.I.InvariantFunctionalFromConstraints

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ArithmeticModel GeneratedSubmoduleCone

theorem degreeTheory_nonempty (A : ArithmeticModel) : Nonempty (DegreeTheory A) := by
  classical
  obtain ⟨f, hf, φ, hφ, hr⟩ := exists_jacobian_solution A
  refine ⟨{
    deg := fun S => if h : A.Generated S then f (weightLevelSet S h) else 0
    summable := fun t _ => matrix_cost_ne_top_of_generated t
    nonpos := fun S h => by
      have := hr _ _ (.neg (weightLevelSet S h)); rw [map_neg, hφ] at this; simp only [dif_pos h]; linarith
    blockSum := fun S S' h h' => by
      have := hr _ _ (.add (weightLevelSet S h) (weightLevelSet S' h'))
      have := hr _ _ (.sub (weightLevelSet S h) (weightLevelSet S' h'))
      simp only [map_sub, map_add, hφ] at *
      simp only [dif_pos h, dif_pos h', dif_pos (generated_direct_sum h h'), class_directSum h h']; linarith
    reindex := fun e S h => by simp only [dif_pos h, dif_pos (generated_map _ h), class_reindex e h]
    act := @fun g _ _ S h => by simp only [dif_pos h, dif_pos (generated_action g h), ← smul_class g h, hf]
    step := fun U hU => by simpa only [dif_pos (generated_of_mem hU), hφ] using hr _ _ (.step hU)
    commutant_bound_of_pow_sub := fun g S h hg => by
      have := hr _ _ (.commutant_bound_of_pow_sub hg h); rw [map_sub, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (generated_map _ h)]; linarith
    cut := fun S h => by
      have := hr _ _ (.cut h); rw [map_sub, map_add, hφ, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (generated_comap _ h), dif_pos (generated_map _ h)]; linarith }⟩

end AuxiliaryTheory
