/- Reading edition
Shows that the preimage of zero under n-coordinate truncation lies in the zero filtration
step at n. Also shows that shifting lower-order jets by Xⁿ⁻ⁱ lands in higher jets plus
that step.
-/

module
public import P.Zeta.S.ShiftedJetSpaceDefinition
public import P.Auxiliary.T.TruncatedFamiliesOfSaturatedGradings
public import P.Auxiliary.S.SaturatedFamilyJetPairingLimits
public import P.Auxiliary.F.FiltrationConeAndOppositePairs

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.JetComparison.Preliminaries.JetShift

open AuxiliaryTheory AuxiliaryTheory.LocalModels Matrix Polynomial

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem comap_trunc_bot_le_zeroStep (n q : ℕ) :
    (⊥ : M.Sub (Fin n)).comap2 (trunc K n q) ≤ (shiftedJetFiltration (0 : M.F) q).step (n : ℝ) := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  rw [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot] at hx
  rw [shiftedJetFiltration_step, mem_sigmaTensor_iff]
  intro j
  rw [Filtration2.zero_step]
  by_cases hj : (n : ℝ) - ((j : ℕ) : ℝ) ≤ 0
  · rw [if_pos hj, SubmoduleModel.Sub.val_top]
    exact Submodule.mem_top
  · rw [if_neg hj, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot]
    have hjn : (j : ℕ) < n := by
      push_neg at hj
      exact_mod_cast (by linarith : ((j : ℕ) : ℝ) < n)
    have h := congrFun hx ⟨j, hjn⟩
    rw [arithmeticAction_apply] at h
    simp only [trunc, Fin.val_mk, Fin.val_inj, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Pi.zero_apply] at h
    funext u
    simp [h]

theorem map_jets_le_jets_sup_zeroStep (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {i n q : ℕ}
    (hBounds2 : i ≤ n) (hnq : n ≤ q) :
    (𝔟.jets g i).map (multMatrix ((X : K[X]) ^ (n - i)) i q) ≤ 𝔟.jets g q ⊔ (shiftedJetFiltration (0 : M.F) q).step (n : ℝ) := by
  rw [Truncation.jet_eq_truncatedFamily_split 𝔟 hg, Truncation.jet_eq_truncatedFamily_split 𝔟 hg]
  have h1 : (Truncation.truncatedFamily (Truncation.chart2 𝔟 hg) i).map (multMatrix ((X : K[X]) ^ (n - i)) i n) ≤
      Truncation.truncatedFamily (Truncation.chart2 𝔟 hg) n := by
    have h := Truncation.map_mul_X_pow_le_truncatedFamily (Truncation.chart2 𝔟 hg) (1 : K[X]) (i := n - i) (q := i) (n := n)
      (by omega)
    rwa [one_mul] at h
  have h2 : trunc K n q * multMatrix ((X : K[X]) ^ (n - i)) i q = multMatrix ((X : K[X]) ^ (n - i)) i n :=
    Truncation.trunc_mul_mulMatrix (by rw [natDegree_X_pow]; omega) n
  have h3 : ((Truncation.truncatedFamily (Truncation.chart2 𝔟 hg) i).map (multMatrix ((X : K[X]) ^ (n - i)) i q)).map
      (trunc K n q) ≤ (Truncation.truncatedFamily (Truncation.chart2 𝔟 hg) q).map (trunc K n q) := by
    rw [SubmoduleModel.Sub.map_map2, h2, Truncation.map_trunc_truncatedFamily _ hnq]
    exact h1
  rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.comap_map_eq2] at h3
  exact h3.trans (sup_le_sup_left (comap_trunc_bot_le_zeroStep n q) _)

end ZetaTheory.Probabilistic.JetComparison.Preliminaries.JetShift
