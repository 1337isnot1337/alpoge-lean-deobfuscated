/- Reading edition
Computes dimensions of Frobenius pullbacks of saturated families as residue sums, showing
growth rate and finite degree are preserved, degree scales by q, and generic fibers and
jets correspond under the Frobenius map.
-/

module
public import P.Auxiliary.T.TruncatedFamiliesOfSaturatedGradings
public import P.Auxiliary.R.ResidueClassPullbackOfGradedFamilies

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace Truncation
open SubmoduleModel.Sub FiniteRankModel
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (𝔟 : SaturatedFamily M) (Λ : FrobeniusData K)

theorem dim_pull_eq_sum (e : ℕ) : size2 ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, size2 (𝔟.b (residueCount Λ.q r e)) :=
  dimension_pull Λ.q_pos 𝔟.b e

theorem dim_pull_succ_sub (e : ℕ) :
    size2 ((𝔟.pull Λ).b (e + 1)) - size2 ((𝔟.pull Λ).b e) = size2 (𝔟.b (e / Λ.q + 1)) - size2 (𝔟.b (e / Λ.q)) := by
  rw [dim_pull_eq_sum, dim_pull_eq_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (Finset.mem_univ _)]
  · obtain ⟨h₁, h₂⟩ := (residue_count_succ_cases Λ.q_pos ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ e).1 rfl
    rw [h₁, h₂]
  · intro r _ hr
    rw [(residue_count_succ_cases Λ.q_pos r e).2 hr, sub_self]

theorem growthRate_pull : (𝔟.pull Λ).growthRate = 𝔟.growthRate := by
  have hs : Function.Surjective (· / Λ.q) := fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩
  unfold SaturatedFamily.growthRate
  simp only [dim_pull_succ_sub]
  exact hs.iSup_comp fun m => size2 (𝔟.b (m + 1)) - size2 (𝔟.b m)

theorem pull_defect_at_multiple (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).growthRate - size2 ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.growthRate - size2 (𝔟.b m)) := by
  rw [growthRate_pull, dim_pull_eq_sum, Finset.sum_congr rfl fun r _ => by rw [residue_count_mul r.2 m]]
  simp
  ring

theorem hasFiniteDegree_pull_iff : (𝔟.pull Λ).HasFiniteDegree ↔ 𝔟.HasFiniteDegree := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / Λ.q, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [le_div_iff₀ hq, mul_comm, ← pull_defect_at_multiple]
    exact hC ⟨_, rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨Λ.q * C, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact ((𝔟.pull Λ).monotone_growth_deficit (Nat.le_mul_of_pos_left e Λ.q_pos)).trans <|
      (pull_defect_at_multiple 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hC ⟨e, rfl⟩) hq.le)

theorem pull_degree_eq : (𝔟.pull Λ).degree4 = Λ.q * 𝔟.degree4 := by
  by_cases h : 𝔟.HasFiniteDegree
  · exact tendsto_nhds_unique ((((hasFiniteDegree_pull_iff 𝔟 Λ).2 h).tendsto_pairing.comp
      (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)).congr (pull_defect_at_multiple 𝔟 Λ))
      (h.tendsto_pairing.const_mul _)
  · unfold SaturatedFamily.degree4
    rw [Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (hasFiniteDegree_pull_iff 𝔟 Λ).1 h), mul_zero]

theorem evalRow_submatrix_stepIndex (p : K × K) (e : ℕ) (r : Fin Λ.q) : (evalRow p e).submatrix id (stepIndex e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (residueCount Λ.q r e - 1))) • evalRow (Λ.φ p.1, Λ.φ p.2) (residueCount Λ.q r e) := by
  ext u j
  have hj : (j : ℕ) < residueCount Λ.q r e := j.2
  have hlast : Λ.q * (residueCount Λ.q r e - 1) + r < e := (lt_residue_count_iff r.2).1 (by omega)
  have hmul : Λ.q * (j : ℕ) ≤ Λ.q * (residueCount Λ.q r e - 1) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : e - 1 - (Λ.q * (j : ℕ) + r) = (e - 1 - r - Λ.q * (residueCount Λ.q r e - 1)) + Λ.q * (residueCount Λ.q r e - 1 - j) := by
    rw [Nat.mul_sub_left_distrib _ _ (j : ℕ)]
    omega
  simp only [Matrix.submatrix_apply, evalRow, stepIndex, Matrix.smul_apply, smul_eq_mul, Λ.hPointwiseEq3]
  rw [e₂, pow_add, pow_add, pow_mul, pow_mul]
  ring

theorem up_add_eq_up_comp {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).eval2 p = 𝔟.eval2 (Λ.φ p.1, Λ.φ p.2) := by
  refine eq_of_le_of_dim_le2 ?_ (le_of_eq (by rw [SaturatedFamily.dim_eval_eq_growthRate _ hp, SaturatedFamily.dim_eval_eq_growthRate _ (frobenius_pair_ne_zero Λ hp), growthRate_pull]))
  refine iSup_le fun e => ?_
  rw [show (𝔟.pull Λ).b e = _ from pull_eq_reindexed_stack 𝔟.b e]
  refine map_blockProduct_le (step_index_bijective Λ.q_pos e) fun r => ?_
  rw [evalRow_submatrix_stepIndex]
  exact (SubmoduleModel.Sub.map_smul_matrix_le _ _ _).trans (le_iSup_of_le _ le_rfl)

theorem linearForm_pow_eq_expand (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : linearForm g i ^ Λ.q = expand K Λ.q (linearForm (g.map Λ.φ) i) := by
  simpa [linearForm] using linear_pow_eq_expand_frobenius Λ _ _

theorem trunc_symPowMatrix_residue_block (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * symPowMatrix g (Λ.q * m)).submatrix (stepIndex n r') (stepIndex _ r) =
      (linearForm g 0 ^ (r : ℕ) * linearForm g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (residueCount Λ.q r' n) (residueCount Λ.q r (Λ.q * m)) * symPowMatrix (g.map Λ.φ) (residueCount Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  have hL : residueCount Λ.q r (Λ.q * m) = m := residue_count_mul r.2 m
  have hLinearFormProdDegreeLt : (linearForm g 0 ^ (r : ℕ) * linearForm g 1 ^ (Λ.q - 1 - r)).natDegree < Λ.q := by
    refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ (natDegree_linear_le_one ..))
      (natDegree_pow_le_of_le _ (natDegree_linear_le_one ..))).trans_lt ?_
    have := r.2
    omega
  have hf : ∀ j : Fin (residueCount Λ.q r (Λ.q * m)),
      linearForm g 0 ^ (Λ.q * (j : ℕ) + r) * linearForm g 1 ^ (Λ.q * m - 1 - (Λ.q * j + r)) =
        (linearForm g 0 ^ (r : ℕ) * linearForm g 1 ^ (Λ.q - 1 - r)) * expand K Λ.q
          (linearForm (g.map Λ.φ) 0 ^ (j : ℕ) * linearForm (g.map Λ.φ) 1 ^ (residueCount Λ.q r (Λ.q * m) - 1 - j)) := by
    intro j
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (j.2.trans_eq hL)
    have hm := congrArg (Λ.q * ·) hk
    have := r.2
    simp only [Nat.mul_add, Nat.mul_one] at hm
    have e₁ : Λ.q * m - 1 - (Λ.q * j + r) = (Λ.q - 1 - r) + Λ.q * k := by omega
    have e₂ : residueCount Λ.q r (Λ.q * m) - 1 - j = k := by omega
    simp only [_root_.map_mul, _root_.map_pow, ← linearForm_pow_eq_expand]
    rw [e₁, e₂, pow_add, pow_add, ← pow_mul, ← pow_mul]
    ring
  rw [trunc_mul_coordChange, trunc_mul_coordChange]
  exact coeff_matrix_mul_expand_submatrix hLinearFormProdDegreeLt hf n r'

theorem jets_pull_chart {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).jets g n = StructuralData.pull Λ.q (𝔟.jets (g.map Λ.φ)) n := by
  have hMappedDetNeZero : (g.map Λ.φ).det ≠ 0 := (RingEquiv.map_det Λ.φ g).symm.trans_ne ((_root_.map_ne_zero _).2 hg)
  have hinv : (g.map Λ.φ)⁻¹ = g⁻¹.map Λ.φ := Matrix.inv_eq_left_inv <| by
    simp [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg)]
  refine eq_of_le_of_dim_le2 ?_ (le_of_eq ?_)
  · rw [pull_eq_reindexed_stack]
    refine iSup_le fun e => ?_
    refine le_trans (monotone_truncated_images (chart2 (𝔟.pull Λ) hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)) ?_
    change (((𝔟.pull Λ).b (Λ.q * e)).comap2 (symPowMatrix g (Λ.q * e))).map (trunc K n (Λ.q * e)) ≤ _
    rw [comap_coordChange_eq_map_inv hg, SubmoduleModel.Sub.map_map2, show (𝔟.pull Λ).b (Λ.q * e) = _ from pull_eq_reindexed_stack 𝔟.b _]
    refine map_blockProduct_le (step_index_bijective Λ.q_pos _) fun r => ?_
    refine map_le_blockProduct (stepIndex n) fun r' => ?_
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, trunc_symPowMatrix_residue_block]
    refine (SubmoduleModel.Sub.map_smul_matrix_le _ _ _).trans (le_iSup_of_le (residueCount Λ.q r (Λ.q * e)) (le_of_eq ?_))
    rw [comap_coordChange_eq_map_inv hMappedDetNeZero, SubmoduleModel.Sub.map_map2, hinv]
  · rw [dimension_pull Λ.q_pos, val_jet _ hg, growthRate_pull]
    simp only [val_jet 𝔟 hMappedDetNeZero, ← Finset.sum_mul, ← Nat.cast_sum, sum_eq_total Λ.q_pos]

theorem chartMatrix_up_one_row_zero (s : OnePoint K) : chartMatrix (Λ.up 1 s) = (chartMatrix s).map Λ.φ := by
  induction s using OnePoint.rec <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [chartMatrix, FrobeniusData.up]

end Truncation
end LocalModels
end AuxiliaryTheory
