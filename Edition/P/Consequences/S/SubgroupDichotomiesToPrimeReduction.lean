/- Reading edition
Combines two subgroup dichotomies with auxiliary hypotheses and a uniform torsion degree
bound to establish a conditional reduction for large primes.
-/

module
public import P.Consequences.N.NonCMExcludesExceptionalJInvariants
public import P.Consequences.S.StableLineTorsionPrimeBound
public import P.Consequences.E.EqualJInvariantTorsionComparison
public import P.Consequences.N.NonCMDescentAlongEqualJ
public import P.Consequences.W.WeierstrassModelOverJField
public import P.Consequences.G.GLTwoSubgroupTrichotomy
public import P.Consequences.S.SLTwoContainmentUpToSign
public import P.Consequences.C.CartanImageFromMatrixCommutation

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults StatementData NumberField Module Matrix
open scoped MatrixGroups Classical

theorem prime_reduction_of_subgroup_cases : reductionToCartanImplication := by
  intro hTB hCoverSupport hPowLe8 hAuxiliary2 B hB F _ _ W p hΔ hcSpec2 hp hFifth hTwoPow hBMax hPowLe
  have : Fact p.Prime := ⟨hp⟩
  have hjZero := j_inv_ne_zero_of_no_cm hΔ hcSpec2
  have hj₁ := j_inv_ne_1728_of_no_cm hΔ hcSpec2
  have hDeltaNe5 := j_field_model_disc_ne_zero hjZero hj₁
  obtain ⟨hEq9, hCombMem, -⟩ := hTB (jField W) (jFieldModel W) p hDeltaNe5 (by omega)
  obtain ⟨hWEq4, heAux5, ρ, hrel, hSign⟩ :=
    exists_signed_torsion_comparison hCoverSupport hDeltaNe5 hΔ (algebra_map_j_inv_j_field_model hjZero hj₁) hjZero hj₁ hCombMem
  have hLeAux3 : finrank (jField W) F ≤ finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ (jField W) F]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  refine ⟨jField W, inferInstance, inferInstance, jFieldModel W, j_field_finrank_le W, hDeltaNe5,
    no_complex_multiplication_of_j_eq hDeltaNe5 hΔ (algebra_map_j_inv_j_field_model hjZero hj₁) hcSpec2, adjoin_j_inv_j_field_model_eq_top hjZero hj₁, ?_⟩
  have hG : ((galoisRepresentation hCombMem).comp ρ).range ≤ (galoisRepresentation hCombMem).range := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, rfl⟩
  rcases gl_two_subgroup_trichotomy hPowLe8 hAuxiliary2 hFifth (galoisRepresentation hCombMem).range with hSL | ⟨J, hJTraceZero, hIndexJ, hLeAux4⟩ | ⟨H, v, hWitness, hHG, hVecAux⟩
  · refine absurd (galoisImageContainsSL_of_range heAux5 (contains_sl_two_of_contains_up_to_sign hPowLe8 hFifth fun g => ?_)) hPowLe
    have hSLRangeLe : (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range ≤
        (galoisRepresentation hCombMem).range := by
      rintro _ ⟨g, rfl⟩
      exact hSL g
    have hlt : ((galoisRepresentation hCombMem).comp ρ).range.relIndex
        (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range < p :=
      lt_of_le_of_lt (Subgroup.relIndex_le_of_le_right hSLRangeLe Subgroup.index_ne_zero_of_finite) (by omega)
    obtain ⟨σ, hσ⟩ := contains_sl_two_of_rel_index_lt hPowLe8 hFifth _ hlt g
    rw [MonoidHom.comp_apply] at hσ
    rcases hSign σ with h | h
    · exact Or.inl ⟨σ, h ▸ hσ⟩
    · exact Or.inr ⟨σ, by rw [← hσ, h, neg_neg]⟩
  · exact cartan_image_of_commute_or_anticommute hCombMem hJTraceZero hIndexJ hLeAux4
  · exfalso
    have hHMem2 : ∀ g ∈ H ⊔ Subgroup.zpowers (-1), ∃ c : ZMod p,
        (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v := by
      intro g hg
      rcases mem_sup_zpowers_neg_one_iff.mp hg with hg | hg
      · exact hVecAux g hg
      · obtain ⟨c, hc⟩ := hVecAux _ hg
        refine ⟨-c, ?_⟩
        rw [Units.val_neg, Matrix.neg_mulVec] at hc
        rw [neg_smul, ← hc, neg_neg]
    have hS : H.comap ((galoisRepresentation hCombMem).comp ρ) ≤ (H ⊔ Subgroup.zpowers (-1)).comap (galoisRepresentation heAux5) := by
      intro σ hσ
      rw [Subgroup.mem_comap, MonoidHom.comp_apply] at hσ
      rw [Subgroup.mem_comap, mem_sup_zpowers_neg_one_iff]
      rcases hSign σ with h | h
      · exact Or.inl (h ▸ hσ)
      · rw [h] at hσ
        exact Or.inr hσ
    have hidx : ((H ⊔ Subgroup.zpowers (-1)).comap (galoisRepresentation heAux5)).index ≤ 60 := by
      refine le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ?_) (Subgroup.index_dvd_of_le hS)) ?_
      · rw [Subgroup.index_comap]
        exact Subgroup.index_ne_zero_of_finite
      · rw [Subgroup.index_comap]
        exact le_trans (Subgroup.relIndex_le_of_le_right hG Subgroup.index_ne_zero_of_finite) hHG
    have hm : finrank ℚ F * ((H ⊔ Subgroup.zpowers (-1)).comap (galoisRepresentation heAux5)).index ≤
        60 * finrank ℚ F ^ 2 := by
      have h1 : 1 ≤ finrank ℚ F := Module.finrank_pos
      calc _ ≤ finrank ℚ F * 60 := Nat.mul_le_mul_left _ hidx
        _ ≤ 60 * finrank ℚ F ^ 2 := by nlinarith
    have := prime_le_bound_of_stable_line hB hΔ hcSpec2 heAux5 _ hWitness hHMem2 hm
    omega

end ArithmeticResults.DegreeTheory
