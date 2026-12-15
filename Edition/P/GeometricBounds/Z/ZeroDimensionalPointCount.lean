/- Reading edition
Shows the space of functions supported on a finite set has dimension equal to its
cardinality, and deduces that weighted sections on a zero-dimensional cover have dimension
equal to the sheet count.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

namespace zero_dim_point_count_holds

variable {X : Type}

def supportedFunctions (s : Set X) : Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ x ∉ s, f x = 0}
  add_mem' := by
    intro f g hf hg x hx
    simp [hf x hx, hg x hx]
  zero_mem' := by
    intro x _
    rfl
  smul_mem' := by
    intro c f hf x hx
    simp [hf x hx]

def supportedFunctionsEquiv (s : Set X) : supportedFunctions s ≃ₗ[ℂ] (s → ℂ) := by
  classical
  exact
    { toFun := fun f x => f.1 x
      invFun := fun g => ⟨fun x => if h : x ∈ s then g ⟨x, h⟩ else 0, by
        intro x hx
        simp [hx]⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl
      left_inv := by
        intro f
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ s
        · simp [hx]
        · simp only [hx, dite_false]
          exact (f.2 x hx).symm
      right_inv := by
        intro g
        funext x
        simp }

theorem finrank_supported_eq_ncard (s : Set X) (hs : s.Finite) : Module.finrank ℂ (supportedFunctions s) = s.ncard := by
  have := hs.fintype
  rw [(supportedFunctionsEquiv s).finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

end zero_dim_point_count_holds

theorem zero_dim_point_count_holds : SectionDimensionFromEstimates := by
  intro _ X _ U φ hU
  have hFibreEq : ∀ ξ, U.stableLead ξ = U.Ω := by
    intro ξ
    ext x
    simp only [BranchedDomain.stableLead, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  have hfin : U.Ω.Finite := by
    have := hU.2.2.2 0
    rwa [hFibreEq] at this
  have hadj : U.bergmanSpaceWithPotential φ = (zero_dim_point_count_holds.supportedFunctions U.Ω : Set (X → ℂ)) := by
    ext f
    constructor
    · intro hf
      exact hf.2.1
    · intro hf
      refine ⟨?_, hf, ?_⟩
      · intro O σ _
        exact (differentiable_of_subsingleton (𝕜 := ℂ)).differentiableOn
      · unfold BranchedDomain.mass2
        have hconst : ∀ ξ : ComplexVec 0, (∑' x : U.stableLead ξ,
            ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
            ∑' x : U.stableLead 0, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
          intro ξ
          rw [Subsingleton.elim ξ 0]
        simp_rw [hconst]
        rw [lintegral_const]
        refine ENNReal.mul_lt_top ?_ ?_
        · have : Fintype (U.stableLead 0) := (hU.2.2.2 0).fintype
          rw [tsum_fintype]
          refine ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
          exact ENNReal.pow_lt_top enorm_lt_top
        · simp [MeasureTheory.volume_pi]
  have hWeightCard : U.indexWeight = U.Ω.ncard := by
    unfold BranchedDomain.indexWeight
    simp_rw [hFibreEq]
    exact ciSup_const
  unfold dim
  rw [hadj, Submodule.span_eq, zero_dim_point_count_holds.finrank_supported_eq_ncard _ hfin, hWeightCard]

end ArithmeticCore.MilnorWood2.Count2
