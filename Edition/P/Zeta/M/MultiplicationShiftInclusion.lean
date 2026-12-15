/- Reading edition
Shows that the image of any subspace under multiplication by Xᵏ into q coordinates lies
inside the step at level k of the zero shifted jet filtration.
-/

module
public import P.Zeta.S.ShiftedJetSpaceDefinition
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
public import P.Auxiliary.F.FiltrationConeAndOppositePairs
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.S.SaturatedFamilyJetPairingLimits

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.JetComparison.Preliminaries.MultShift

open AuxiliaryTheory AuxiliaryTheory.LocalModels Matrix Polynomial

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem map_multMatrix_le_zeroStep {e : ℕ} (A : M.Sub (Fin e)) (k q : ℕ) :
    A.map (multMatrix ((X : K[X]) ^ k) e q) ≤ (shiftedJetFiltration (0 : M.F) q).step (k : ℝ) := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, -, rfl⟩ := SubmoduleModel.Sub.mem_map2.mp hy
  rw [shiftedJetFiltration_step, mem_sigmaTensor_iff]
  intro j
  rw [Filtration2.zero_step]
  split_ifs with hj
  · exact Submodule.mem_top
  · have hjk : (j : ℕ) < k := by
      push_neg at hj
      exact_mod_cast (by linarith : (((j : ℕ) : ℝ)) < k)
    have h0 : act2 M.W (multMatrix ((X : K[X]) ^ k) e q) x j = 0 := by
      rw [arithmeticAction_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [multMatrix, ← pow_add, Polynomial.coeff_X_pow]
      rw [if_neg (by omega), zero_smul]
    exact (Submodule.mem_bot K).mpr (funext fun _ => h0)

end ZetaTheory.Probabilistic.JetComparison.Preliminaries.MultShift
