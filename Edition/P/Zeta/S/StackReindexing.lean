/- Reading edition
Shows evaluating a stacked structural family is unchanged when the index type is
reindexed along an equivalence and the nondegenerate input is reindexed accordingly.
Warning: the namespace name towerOutputBound states no bound. The theorem is an
equality of evaluations.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem stack_eval_reindex {Γ : σ → Type} [∀ α, Fintype (Γ α)] (d : σ' ≃ σ) (F : ∀ α, StructuralData w (Γ α))
    (Z : SampleDomain → ∀ α, Γ α) (hDataZ : Uniform2 Z) :
    (StructuralData.stack F).Y Z = (StructuralData.stack fun a => F (d a)).Y fun o a => Z o (d a) := by
  obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun α o => Z o α)).mp hDataZ
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hI (x := fun α => (F α).Y fun o => Z o α)
    fun α => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((F α).mean _ (hU α)), (F α).fix _ (hU α)⟩
  show coneSum Finset.univ (fun α => (F α).Y fun o => Z o α) =
    coneSum Finset.univ fun a => (F (d a)).Y fun o => Z o (d a)
  have h := boxSum_comp_injective hK (fun α => (F α).Y fun o => Z o α) hmem d Finset.univ
    fun i _ j _ hij => d.injective hij
  rw [Finset.image_univ_of_surjective d.surjective] at h
  exact h.symm

end ZetaTheory.SieveParams.towerOutputBound
