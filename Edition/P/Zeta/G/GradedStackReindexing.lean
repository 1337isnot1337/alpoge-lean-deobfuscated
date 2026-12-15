/- Reading edition
Proves that reindexing a finite stack of graded families and its nondegenerate input by
the same equivalence preserves its evaluation.
-/

module

public import P.Zeta.G.GradedFamilyConstructions
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.StackReindexing

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

variable {w : ZeroEstimates.Setup2}

theorem stack_eval_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {Γ : ι → Type} [∀ i, Fintype (Γ i)] (F : ∀ i, StructuralData w (Γ i)) (X : SampleDomain → ∀ i, Γ i) (hX : Uniform2 X) :
    (StructuralData.stack fun k : κ => F (e.symm k)).Y (fun o => Equiv.piCongrLeft' Γ e (X o)) = (StructuralData.stack F).Y X := by
  classical
  show StructuralData.lowerProfile (fun k : κ => F (e.symm k)) (fun o => Equiv.piCongrLeft' Γ e (X o)) = StructuralData.lowerProfile F X
  unfold StructuralData.lowerProfile
  have hIndepIff := (nondegenerate_family_iff (E := fun α o => X o α)).1 hX
  have hN : ∀ α, InFixedPolar ((F α).Y fun o => X o α) ∧ Invariant2 (fun o => X o α) ((F α).Y fun o => X o α) := fun α =>
    ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((F α).mean _ (hIndepIff.1 α)), (F α).fix _ (hIndepIff.1 α)⟩
  obtain ⟨K, hK, hKSpec, -⟩ := exists_flatSubcone_of_indep hIndepIff.2 hN
  conv_rhs => rw [← Finset.map_univ_equiv e.symm]
  rw [DigitPartitionGeometry.cone_sum_map hK e.symm.toEmbedding (fun i _ => hKSpec _)]
  rfl

end ZetaTheory.DefectVanishesOn.StackReindexing
