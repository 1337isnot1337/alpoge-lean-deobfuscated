/- Reading edition
Records basic facts about cell decompositions and graded jet spaces, including scalar
multiplication of cell data, independence from matching data, and transport of jet spaces
under the action of 2×2 invertible matrices.
-/

module
public import P.Auxiliary.G.GradedJetSpaceOfSaturatedFamilies
public import P.Auxiliary.U.UnitSubspaceSubmoduleMembership

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.LevelMap
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem det_ne_zero2 (s : OnePoint K) : (chartMatrix s).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero

theorem smul_fst_filtration (c : CellDecomposition M) (n : ℕ) : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem smul_snd_filtration (c : CellDecomposition M) (n : ℕ) : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

theorem nat_smul_translate {n : ℕ} (hn : n ≠ 0) (x : M.F) (a : ℝ) :
    (n : ℝ≥0) • x.translate2 a = ((n : ℝ≥0) • x).translate2 (n * a) := by
  have h0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  ext b
  rw [Filtration2.smul_step_of_ne_zero h0, Filtration2.step_translate, Filtration2.step_translate, Filtration2.smul_step_of_ne_zero h0]
  push_cast
  field_simp

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {c c' : CellDecomposition M}
include hg

theorem gradedJetSpace_congr2 (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.gradedJetSpace g c' = 𝔟.gradedJetSpace g c :=
  SaturatedFamily.gradedJetSpace_translate hg 𝔟 c hg (a := 1) (one_smul _ _).symm c' 0 (by simp [hz]) (by simp [hz'])

omit hg in
theorem gradedJetSpace_changeCoordinates [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : CellDecomposition M) :
    (𝔟.changeCoordinates γ).gradedJetSpace (chartMatrix s) c = 𝔟.gradedJetSpace (chartMatrix (γ • s)) c := by
  have hDetNeZero := (γ.isUnit.map Matrix.detMonoidHom).ne_zero
  have hγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by rwa [← Matrix.det_fin_two]
  have h1 : -(γ 1 0 * γ 0 1) + γ 0 0 * γ 1 1 ≠ 0 := by rwa [neg_add_eq_sub, mul_comm (γ 1 0)]
  have h2 : -(γ 1 0 * γ 0 1) + γ 1 1 * γ 0 0 ≠ 0 := by
    rwa [neg_add_eq_sub, mul_comm (γ 1 0), mul_comm (γ 1 1)]
  obtain ⟨a, ha⟩ : ∃ a : K,
      chartMatrix s 0 = a • (chartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 := by
    cases s with
    | infty =>
      rw [OnePoint.smul_infty_eq_ite]
      by_cases h : γ 1 0 = 0
      · have : γ 1 1 ≠ 0 := fun h' => hγ (by simp [h, h'])
        refine ⟨(γ 1 1)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [chartMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h, this]
      · refine ⟨-γ 1 0 / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [chartMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
          field_simp
        linear_combination -(mul_inv_cancel₀ h1)
    | coe k =>
      rw [OnePoint.smul_some_eq_ite]
      by_cases h : γ 1 0 * k + γ 1 1 = 0
      · have ht : γ 1 1 = -(γ 1 0 * k) := by linear_combination h
        have : γ 1 0 ≠ 0 := fun h' => hγ (by simp [ht, h'])
        refine ⟨(γ 1 0)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [chartMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ht, this]
      · have hk : k * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
        refine ⟨(γ 1 0 * k + γ 1 1) / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [chartMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
          field_simp
        exacts [by linear_combination -(mul_inv_cancel₀ h2), by linear_combination k * mul_inv_cancel₀ h2]
  rw [← SaturatedFamily.gradedJetSpace_changeCoordinates (det_ne_zero2 (γ • s)) 𝔟 c γ]
  exact SaturatedFamily.gradedJetSpace_translate (by rw [Matrix.det_mul]; exact mul_ne_zero (det_ne_zero2 _) hDetNeZero) _ c (det_ne_zero2 s) ha c 0
    (by simp) (by simp)

end LocalModels.LevelMap
end AuxiliaryTheory
