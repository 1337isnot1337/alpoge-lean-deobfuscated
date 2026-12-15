/- Reading edition
Introduces stacked truncated inverse symmetric power matrices and sigma subobjects,
computing dimensions additively and proving a limit formula for dimension growth of comaps
through these matrices.
-/

module
public import P.Auxiliary.T.TruncatedFamiliesOfSaturatedGradings
import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace Truncation
open SubmoduleModel.Sub FiniteRankModel
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (𝔟 : SaturatedFamily M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def stackedTruncMatrix (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => truncInvSymPow (g i.1) (q i.1) e i.2 j

abbrev sigmaSub (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := blockProduct (fun v => Sigma.mk v) Λ

theorem dim_sigmaSub (Λ : ∀ v, M.Sub (Fin (q v))) : size2 (sigmaSub q Λ) = ∑ v, size2 (Λ v) :=
  dim_blockProduct_eq_sum (f := fun v => Sigma.mk v) ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ Λ

theorem comap_sigmaSub_stacked (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (sigmaSub q Λ).comap2 (stackedTruncMatrix g q e) = ⨅ v, (Λ v).comap2 (truncInvSymPow (g v) (q v) e) := by
  rw [sigmaSub, blockProduct, FiniteRankModel.comap_iInf2]
  refine iInf_congr fun v => ?_
  rw [SubmoduleModel.Sub.comap_comap2]
  congr 1
  ext i j
  simp [selectionMatrix, stackedTruncMatrix, Matrix.mul_apply]

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem map_stackedTrunc_le (e : ℕ) : (𝔟.b e).map (stackedTruncMatrix g q e) ≤ sigmaSub q fun v => 𝔟.jets (g v) (q v) := by
  refine map_le_blockProduct _ fun v => ?_
  change (𝔟.b e).map (truncInvSymPow (g v) (q v) e) ≤ _
  rw [map_jet_eq_comap_map_trunc (hg v)]
  exact le_iSup (fun e => ((𝔟.b e).comap2 (symPowMatrix (g v) e)).map (trunc K (q v) e)) e

private theorem first_row_ne_zero (v : Fin k) : (g v 0 0, g v 0 1) ≠ 0 :=
  fun h => hg v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

theorem exactComap_linearFormProduct : ExactPolynomialComap 𝔟.b (∏ v, linearForm (g v) 0 ^ q v) (∑ v, q v) :=
  ExactPolynomialComap.abelianProd _ fun v => ExactPolynomialComap.pow (ExactPolynomialComap.ratio_scalar_descends 𝔟.sat (first_row_ne_zero hg v)) (q v)

theorem linearFormProduct_ne_zero : ∏ v, linearForm (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => first_row_ne_zero hg v <| by
    simpa [linearForm, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)

variable (pairwise_first_rows_independent : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include pairwise_first_rows_independent

theorem dim_inf_comap_sub_eq (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    size2 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.comap2 (stackedTruncMatrix g q _)) - size2 (𝔟.b e) =
      size2 (M := M) ((𝔟.b (e + ∑ v, q v)).map (stackedTruncMatrix g q _) ⊓ T) := by
  have hP := exactComap_linearFormProduct 𝔟 q hg
  have hSubBotEq : SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (stackedTruncMatrix g q (e + ∑ v, q v)) ⊥ =
      SubmoduleModel.Sub.map (multMatrix (∏ v, linearForm (g v) 0 ^ q v) e _) ⊤ := (distinct_chart_jet_matrix g hg pairwise_first_rows_independent q e).2
  have hlen := dim_eq_map_add_comap_of_exact (comap_multMatrix_bot (linearFormProduct_ne_zero q hg) e _ hP.deg) hSubBotEq
    (𝔟.b (e + ∑ v, q v) ⊓ T.comap2 (stackedTruncMatrix g q _))
  have htop : (T.comap2 (stackedTruncMatrix g q (e + ∑ v, q v))).comap2 (multMatrix (∏ v, linearForm (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (SubmoduleModel.Sub.map_le_iff_le_comap2.1 (hSubBotEq ▸ SubmoduleModel.Sub.comap_mono2 _ bot_le))
  rw [SubmoduleModel.Sub.map_inf_comap, SubmoduleModel.Sub.comap_inf2, htop, inf_top_eq, hP.comap_eq e _ rfl] at hlen
  linarith

theorem tendsto_dim_distinct_jet_constraints (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => size2 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).comap2 (truncInvSymPow (g v) (q v) _)) -
      size2 (𝔟.b e)) atTop (𝓝 (∑ v, size2 (M := M) (𝔟.jets (g v) (q v) ⊓ Λ v))) := by
  set S := sigmaSub q fun v => 𝔟.jets (g v) (q v)
  set A := fun e => (𝔟.b (e + ∑ v, q v)).map (stackedTruncMatrix g q _)
  have hA : ∀ e, size2 (A e) = size2 (𝔟.b (e + ∑ v, q v)) - size2 (𝔟.b e) := fun e => by
    simpa [A] using (dim_inf_comap_sub_eq 𝔟 q hg pairwise_first_rows_independent e ⊤).symm
  have hS : size2 S = ((∑ v, q v : ℕ) : ℝ) * 𝔟.growthRate := by simp [S, dim_sigmaSub, val_jet 𝔟 (hg _), Finset.sum_mul]
  have h1 : Tendsto (fun e => size2 S - size2 (A e)) atTop (𝓝 0) := by
    simp_rw [hA, hS, ← sub_self (((∑ v, q v : ℕ) : ℝ) * 𝔟.growthRate)]
    exact tendsto_const_nhds.sub (tendsto_value_shift_sub 𝔟 _)
  have hlim : ∑ v, size2 (M := M) (𝔟.jets (g v) (q v) ⊓ Λ v) = size2 (S ⊓ sigmaSub q Λ) := by
    rw [← dim_sigmaSub]
    exact (congrArg size2 (blockProduct_inf_blockProduct _ _ _)).symm
  simp_rw [← comap_sigmaSub_stacked, dim_inf_comap_sub_eq 𝔟 q hg pairwise_first_rows_independent, hlim]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun e => size2 (S ⊓ sigmaSub q Λ) - (size2 S - size2 (A e)))
    (by simpa using tendsto_const_nhds.sub h1) tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have : size2 (S ⊓ sigmaSub q Λ) - size2 (A e ⊓ sigmaSub q Λ) ≤ size2 S - size2 (A e) := by
      simpa only [FiniteRankModel.val_eq_dim, inf_comm (sigmaSub q Λ)] using
        ValuedLattice.val_inf_sub_le_of_le (sigmaSub q Λ) (map_stackedTrunc_le 𝔟 q hg (e + ∑ v, q v))
    linarith
  · exact dim_strictMono.monotone (inf_le_inf_right _ (map_stackedTrunc_le 𝔟 q hg (e + ∑ v, q v)))

end Truncation
end LocalModels
end AuxiliaryTheory
