/- Reading edition
Proves branch subspaces are monotone and full for the top family, bounds images of
multiplication matrices in branches, and shows vectors killed by triangular or pairwise
symmetric power actions vanish.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.T.TransformedFamilyShiftStability
public import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities
public import P.Auxiliary.B.BlockProductsAndDimension
public import P.Auxiliary.P.PolynomialCoefficientMatrices
public import P.Auxiliary.F.FilteredWindowShiftRelations
public import P.ZeroEstimates.B.BranchSpaceComapUnderLinearForms

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter.DoublingDecomposition

open AuxiliaryTheory

namespace ColumnSplit

section DimensionTheory5
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem transformed_family_mono {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    LocalModels.Determinant2.transformedFamily U e ≤ LocalModels.Determinant2.transformedFamily U' e := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  simp only [LocalModels.Determinant2.transformedFamily] at hx ⊢
  rw [LocalModels.mem_sigmaTensor_iff] at hx ⊢
  exact fun j => SubmoduleModel.Sub.le_iff_pointwise.mp (hU j) (hx j)

theorem branchSpace_mono (g : Matrix (Fin 2) (Fin 2) K) {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    LocalModels.Determinant2.branchSpace g U e ≤ LocalModels.Determinant2.branchSpace g U' e :=
  SubmoduleModel.Sub.map_mono2 _ (transformed_family_mono hU e)

theorem branchSpace_top {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    LocalModels.Determinant2.branchSpace g (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
  have hf : LocalModels.Determinant2.transformedFamily (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
    apply top_unique
    rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro x _
    simp only [LocalModels.Determinant2.transformedFamily]
    rw [LocalModels.mem_sigmaTensor_iff]
    intro j
    rw [SubmoduleModel.Sub.val_top]
    exact Submodule.mem_top
  show (LocalModels.Determinant2.transformedFamily _ e).map (LocalModels.symPowMatrix g e) = ⊤
  rw [hf, LocalModels.BoundedSubmoduleSystem.map_symPow_eq_comap_inv hg, SubmoduleModel.Sub.comap_top2]

theorem transformedFamily_eq_bot {U : ℕ → M.Sub Unit} {q : ℕ} (hU : ∀ j < q, U j = ⊥) :
    LocalModels.Determinant2.transformedFamily U q = ⊥ := by
  apply le_bot_iff.mp
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  simp only [LocalModels.Determinant2.transformedFamily] at hx
  rw [LocalModels.mem_sigmaTensor_iff] at hx
  rw [SubmoduleModel.Sub.val_bot2, Submodule.mem_bot]
  funext j
  have := hx j
  rw [hU j j.2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot] at this
  exact congrFun this ()

theorem map_top_multMatrix_le_branch {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit} {m e e' e'' : ℕ}
    (hU : ∀ j, U (j + m) = ⊤) (Q : K[X]) (hQ : Q.natDegree + e ≤ e') (he : e'' = e' + m) :
    (⊤ : M.Sub (Fin e)).map (LocalModels.multMatrix (LocalModels.linearForm g 0 ^ m * Q) e e'') ≤ LocalModels.Determinant2.branchSpace g U e'' := by
  rw [← LocalModels.Truncation.mulMatrix_mul_mulMatrix (LocalModels.linearForm g 0 ^ m) hQ e'', ← SubmoduleModel.Sub.map_map2]
  refine (SubmoduleModel.Sub.map_mono2 _ le_top).trans ?_
  rw [SubmoduleModel.Sub.map_le_iff_le_comap2, ZeroEstimates.comap_mult_pow_self_branch_space hg m U e' e'' he]
  have : (fun j => U (j + m)) = fun _ => ⊤ := funext hU
  rw [this, branchSpace_top hg]

theorem eq_zero_of_triangular_action {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j : Fin n, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (x : Fin n → M.W) (hx : act2 M.W B x = 0) : x = 0 := by
  have hDetUnit : IsUnit B.det := by
    rw [Matrix.det_of_lowerTriangular B (by intro i j hij; exact hB i j (OrderDual.toDual_lt_toDual.mp hij))]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  calc x = act2 M.W (B⁻¹ * B) x := by rw [Matrix.nonsing_inv_mul B hDetUnit, arithmeticAction_one_apply]
    _ = 0 := by rw [arithmeticAction_mul_apply, hx, map_zero]

theorem eq_zero_of_pairwise_kernels {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (pairwise_first_rows_independent : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q N : ℕ)
    (hN : N = 0 + ∑ _v : Fin k, q) (x : Fin N → M.W) (hx : ∀ v, act2 M.W (LocalModels.truncInvSymPow (g v) q N) x = 0) :
    x = 0 := by
  subst hN
  obtain ⟨-, hGradedAux⟩ := LocalModels.distinct_chart_jet_matrix (M := M) g hg pairwise_first_rows_independent (fun _ => q) 0
  have hSigmaIndexRelation : act2 M.W (fun (i : Σ _v : Fin k, Fin q) (j : Fin (0 + ∑ _v : Fin k, q)) =>
      LocalModels.truncInvSymPow (g i.1) q (0 + ∑ _v : Fin k, q) i.2 j) x = 0 := by
    funext ⟨v, i⟩
    have := congrFun (hx v) i
    simp only [arithmeticAction_apply, Pi.zero_apply] at this ⊢
    exact this
  have key : ∀ S T : M.Sub (Fin (0 + ∑ _v : Fin k, q)), S = T → x ∈ S.1 → x ∈ T.1 := fun S T e hS => e ▸ hS
  have hm := key _ _ hGradedAux (SubmoduleModel.Sub.mem_comap2.mpr (by rw [SubmoduleModel.Sub.val_bot2, Submodule.mem_bot]; exact hSigmaIndexRelation))
  rw [SubmoduleModel.Sub.mem_map2] at hm
  obtain ⟨y, -, rfl⟩ := hm
  funext j
  simp [arithmeticAction_apply]

end DimensionTheory5

end ColumnSplit

end ZetaTheory.GridApproximation.Scatter.DoublingDecomposition
