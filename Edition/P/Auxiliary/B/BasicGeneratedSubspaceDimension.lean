/- Reading edition
Defines subspaces generated from basic subspaces by images and kernels of rational
matrices, and shows tensor dimension multiplicativity extends from these basic generated
subspaces to all generated subspaces.
-/

module

public import P.Auxiliary.G.GaussianFiltrationModelAxiomsPart2
import P.Auxiliary.T.TensorSubmoduleDimensionMultiplicativity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

inductive BasicGenerated {M : FiniteRankModel.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → BasicGenerated B ι (⨆ k, SubmoduleModel.Sub.mapVector (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ)
      (U : ι → M.Sub Unit) : (∀ i, U i ∈ B ∨ U i = ⊤) →
      BasicGenerated B ι ((⨆ i, SubmoduleModel.Sub.mapVector (Pi.single i 1) (U i)) ⊓ SubmoduleModel.Sub.comap2 v ⊥)

section
variable {M : FiniteRankModel.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ]
  {U : J → M.Sub Unit}

private theorem stack_map_eq_iSup (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (SubmoduleModel.Sub.stack U).map t = (⨆ j, SubmoduleModel.Sub.mapVector (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (FiniteRankModel.iSup_scaled_eq_map (fun i j => t i ((), j)) U).symm

private theorem basicGenerated_stack_inf_comap (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    BasicGenerated B (Unit × J) (SubmoduleModel.Sub.stack U ⊓ SubmoduleModel.Sub.comap2 t ⊥) := by
  classical
  have e : SubmoduleModel.Sub.stack U = ⨆ p : Unit × J, SubmoduleModel.Sub.mapVector (Pi.single p 1) (U p.2) := by
    rw [iSup_prod, iSup_unique, ← SubmoduleModel.Sub.map_one2 (SubmoduleModel.Sub.stack U), stack_map_eq_iSup]
    simp only [Matrix.one_apply, ← Pi.single_apply]
  rw [e]
  exact .ker t (fun p => U p.2) fun p => hU p.2

private theorem multiplicative_of_basicGenerated {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), BasicGenerated B ρ S → SubFamily2.TensorDimMultiplicative T S)
    {S : M.Sub ι} (hS : SubmoduleModel.Generated B ι S) :
    SubFamily2.TensorDimMultiplicative T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.exists_gaussian_dim
  exact SubFamily2.multiplicative_map_inf_kernel (fun t => by rw [stack_map_eq_iSup]; exact h _ (.sum _ U hU))
    (fun t => h _ (basicGenerated_stack_inf_comap hU t)) k p

end

theorem dim_mul_of_basicGenerated {M : FiniteRankModel.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), BasicGenerated B ι S →
      BasicGenerated B' κ T → FiniteRankModel.size2 (M := M) (S.vectorTimesRow T) = FiniteRankModel.size2 S * FiniteRankModel.size2 T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : SubmoduleModel.Generated B ι S)
    (hT : SubmoduleModel.Generated B' κ T) : FiniteRankModel.size2 (M := M) (S.vectorTimesRow T) = FiniteRankModel.size2 S * FiniteRankModel.size2 T := by
  have h1 : ∀ {ρ : Type} [Fintype ρ] (T' : M.Sub ρ), BasicGenerated B' ρ T' →
      SubFamily2.TensorDimMultiplicative S T' := fun T' hT' => by
    rw [SubFamily2.TensorDimMultiplicative, SubFamily2.dim_tensor_comm, mul_comm]
    exact multiplicative_of_basicGenerated (fun S' hS' => h S' T' hS' hT') hS
  rw [← SubFamily2.dim_tensor_comm, mul_comm]
  exact multiplicative_of_basicGenerated h1 hT

end AuxiliaryTheory.PlanarValuation
