/- Reading edition
Constructs a complex inner product space of vector-valued sequences whose squared norms
are summable against every polynomial weight in the total index.
-/

import P.Hypersurfaces.L.LadderOperatorsAndPerturbationBounds

set_option autoImplicit false
noncomputable section

namespace SmoothHypersurfaces2.OperatorModel

namespace Weighted3
variable {κ V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (w : ℕ → κ → ℝ) (hw : ∀ j a, 0 ≤ w j a)

def weightedSummableSubmodule : Submodule ℂ (lp (fun _ : κ => V) 2) where
  carrier := {u | ∀ j, Summable fun a => w j a * ‖u a‖ ^ 2}
  zero_mem' := fun j => by simp [summable_zero]
  add_mem' := fun {u v} hu hWitness j => by
    refine Summable.of_nonneg_of_le (fun a => mul_nonneg (hw j a) (sq_nonneg _)) (fun a => ?_) (((hu j).add (hWitness j)).mul_left 2)
    have h1 : ‖(u + v) a‖ ≤ ‖u a‖ + ‖v a‖ := norm_add_le (u a) (v a)
    have h2 : ‖(u + v) a‖ ^ 2 ≤ 2 * (‖u a‖ ^ 2 + ‖v a‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by nlinarith [sq_nonneg (‖u a‖ - ‖v a‖)])
    exact (mul_le_mul_of_nonneg_left h2 (hw j a)).trans_eq (by ring)
  smul_mem' := fun c u hu j => by
    refine ((hu j).mul_left (‖c‖ ^ 2)).congr fun a => ?_
    have : ‖(c • u) a‖ = ‖c‖ * ‖u a‖ := norm_smul c (u a)
    rw [this]
    ring

def co : weightedSummableSubmodule (V := V) w hw →ₗ[ℂ] κ → V where
  toFun u := fun a => u.1 a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Weighted3

theorem exists_weighted_coefficient_space : RapidDecaySpaceExists := by
  intro ι V _ _ _ _
  have hw : ∀ (j : ℕ) (α : ι → ℕ), 0 ≤ (1 + ∑ i, (α i : ℝ)) ^ j := fun j α => by positivity
  refine ⟨Weighted3.weightedSummableSubmodule (V := V) _ hw, inferInstance, inferInstance, Weighted3.co _ hw, fun u v => lp.hasSum_inner u.1 v.1, fun f => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨u, rfl⟩
    exact u.2
  · have m : Memℓp f 2 := memℓp_gen (by simpa using h 0)
    exact ⟨⟨⟨f, m⟩, h⟩, rfl⟩

end SmoothHypersurfaces2.OperatorModel
