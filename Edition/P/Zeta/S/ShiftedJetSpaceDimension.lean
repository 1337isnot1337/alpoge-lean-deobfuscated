/- Reading edition
Proves the modular dimension identity and evaluates multiplication-by-Xᵏ matrices
coordinatewise. Concludes that shifting preserves the dimension drop dim A − dim(A ⊓ B)
when k + 2R ≤ q.
-/

module
public import P.Zeta.S.ShiftedJetSpaceDefinition
import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
import P.Auxiliary.F.FiltrationConeAndOppositePairs
import P.Auxiliary.M.MatrixActionOnModuleTuples
import P.Auxiliary.B.BlockProductsAndDimension
import P.Auxiliary.S.SaturatedFamilyJetPairingLimits
import P.ZeroEstimates.B.BranchSpaceComapUnderLinearForms

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.JetComparison.Preliminaries

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

namespace SubmoduleBounds

theorem dim_sup_add_dim_inf2 {ι : Type} [Fintype ι] (X Y : M.Sub ι) :
    FiniteRankModel.size2 (X ⊔ Y) + FiniteRankModel.size2 (X ⊓ Y) = FiniteRankModel.size2 X + FiniteRankModel.size2 Y := by
  have e := ValuedLattice.val_sup_add_val_inf2 X Y
  rw [FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim] at e
  exact e

theorem multMatrix_X_pow_apply_shift {radius8 k q : ℕ} (x : Fin (2 * radius8) → M.W) (i : Fin (2 * radius8)) (hi : (i : ℕ) + k < q) :
    act2 M.W (multMatrix ((X : K[X]) ^ k) (2 * radius8) q) x ⟨(i : ℕ) + k, hi⟩ = x i := by
  rw [arithmeticAction_apply]
  simp only [multMatrix, ← pow_add, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · rw [if_pos (by omega), one_smul]
  · intro b _ hb
    have : (i : ℕ) + k ≠ k + (b : ℕ) := fun e => hb (Fin.ext (by omega))
    rw [if_neg this, zero_smul]
  · simp

theorem multMatrix_X_pow_apply_eq_zero {radius8 k q : ℕ} (x : Fin (2 * radius8) → M.W) (j : Fin q) (hj : k + 2 * radius8 ≤ (j : ℕ)) :
    act2 M.W (multMatrix ((X : K[X]) ^ k) (2 * radius8) q) x j = 0 := by
  rw [arithmeticAction_apply]
  simp only [multMatrix, ← pow_add, coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (j : ℕ) ≠ k + (i : ℕ) := by have := i.isLt; omega
  rw [if_neg this, zero_smul]

theorem comap_multMatrix_bot2 {radius8 k q : ℕ} (hSizeLe16 : k + 2 * radius8 ≤ q) :
    SubmoduleModel.Sub.comap2 (multMatrix ((X : K[X]) ^ k) (2 * radius8) q) (⊥ : M.Sub (Fin q)) = ⊥ := by
  ext x
  rw [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot, Submodule.mem_bot]
  constructor
  · intro h
    funext i
    have hi : (i : ℕ) + k < q := by have := i.isLt; omega
    rw [← multMatrix_X_pow_apply_shift x i hi, h]
    rfl
  · intro h
    rw [h]
    funext j
    rw [arithmeticAction_apply]
    simp

theorem map_top_inf_zeroStep_eq_bot {radius8 k q : ℕ} :
    (⊤ : M.Sub (Fin (2 * radius8))).map (multMatrix ((X : K[X]) ^ k) (2 * radius8) q) ⊓
      (shiftedJetFiltration (0 : M.F) q).step ((k + 2 * radius8 : ℕ) : ℝ) = ⊥ := by
  ext y
  rw [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot, shiftedJetFiltration_step,
    ZeroEstimates.mem_prod_sub_iff]
  constructor
  · rintro ⟨⟨x, -, rfl⟩, hT⟩
    funext j
    by_cases hj : k + 2 * radius8 ≤ (j : ℕ)
    · exact multMatrix_X_pow_apply_eq_zero x j hj
    · have hpos : ¬ (((k + 2 * radius8 : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≤ 0) := by
        have : ((j : ℕ) : ℝ) < ((k + 2 * radius8 : ℕ) : ℝ) := by exact_mod_cast (show (j : ℕ) < k + 2 * radius8 by omega)
        linarith
      have h := hT j
      rw [Filtration2.zero_step, if_neg hpos, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot] at h
      exact congrFun h ()
  · intro h
    subst h
    refine ⟨⟨0, Submodule.zero_mem _, ?_⟩, fun j => ?_⟩
    · funext j
      rw [arithmeticAction_apply]
      simp
    · exact Submodule.zero_mem _

theorem dim_sup_zeroStep_of_le {radius8 k q : ℕ} {Y : M.Sub (Fin q)}
    (hY : Y ≤ (⊤ : M.Sub (Fin (2 * radius8))).map (multMatrix ((X : K[X]) ^ k) (2 * radius8) q)) :
    FiniteRankModel.size2 (Y ⊔ (shiftedJetFiltration (0 : M.F) q).step ((k + 2 * radius8 : ℕ) : ℝ)) =
      FiniteRankModel.size2 Y + FiniteRankModel.size2 ((shiftedJetFiltration (0 : M.F) q).step ((k + 2 * radius8 : ℕ) : ℝ)) := by
  have e := dim_sup_add_dim_inf2 Y ((shiftedJetFiltration (0 : M.F) q).step ((k + 2 * radius8 : ℕ) : ℝ))
  have hb : Y ⊓ (shiftedJetFiltration (0 : M.F) q).step ((k + 2 * radius8 : ℕ) : ℝ) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf_right _ hY).trans (map_top_inf_zeroStep_eq_bot (radius8 := radius8) (k := k) (q := q)).le)
  rw [hb, FiniteRankModel.dim_bot] at e
  linarith

end SubmoduleBounds

theorem shiftedJetSpace_dim_diff_eq {radius8 k q : ℕ} (hSizeLe16 : k + 2 * radius8 ≤ q) (A B : M.Sub (Fin (2 * radius8))) :
    FiniteRankModel.size2 (shiftedJetSpace q radius8 k A) - FiniteRankModel.size2 (shiftedJetSpace q radius8 k A ⊓ shiftedJetSpace q radius8 k B) =
      FiniteRankModel.size2 A - FiniteRankModel.size2 (A ⊓ B) := by
  set φ := multMatrix ((X : K[X]) ^ k) (2 * radius8) q
  set T := (shiftedJetFiltration (0 : M.F) q).step ((k + 2 * radius8 : ℕ) : ℝ)
  have hU : ∀ C : M.Sub (Fin (2 * radius8)), C.map φ ≤ (⊤ : M.Sub (Fin (2 * radius8))).map φ :=
    fun C => SubmoduleModel.Sub.map_mono2 φ le_top
  have hModuleAux := SubmoduleBounds.comap_multMatrix_bot2 (M := M) hSizeLe16
  have e1 := SubmoduleBounds.dim_sup_add_dim_inf2 (shiftedJetSpace q radius8 k A) (shiftedJetSpace q radius8 k B)
  have hsup : shiftedJetSpace q radius8 k A ⊔ shiftedJetSpace q radius8 k B = (A ⊔ B).map φ ⊔ T := by
    simp only [shiftedJetSpace]
    rw [SubmoduleModel.Sub.map_sup2]
    rw [sup_sup_sup_comm, sup_idem]
  rw [hsup] at e1
  have e2 := SubmoduleBounds.dim_sup_zeroStep_of_le (hU (A ⊔ B))
  have hDimBEqMapDimAddDimT : FiniteRankModel.size2 (shiftedJetSpace q radius8 k B) = FiniteRankModel.size2 (B.map φ) + FiniteRankModel.size2 T := SubmoduleBounds.dim_sup_zeroStep_of_le (hU B)
  have hDimPairAB := SubmoduleBounds.dim_sup_add_dim_inf2 A B
  rw [Truncation.dim_map_of_comap_bot hModuleAux] at e2 hDimBEqMapDimAddDimT
  linarith

end ZetaTheory.Probabilistic.JetComparison.Preliminaries
