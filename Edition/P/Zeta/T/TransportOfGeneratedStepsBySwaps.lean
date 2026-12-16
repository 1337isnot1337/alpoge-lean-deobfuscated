/- Reading edition
Shows that an involutive coordinate swap transports filtration steps generated on one
finite coordinate set to steps generated on the other.
-/

module

public import P.Zeta.P.PathApproximationStability
public import P.Auxiliary.L.LabelPreservingSwapPermutations
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
public import P.PrimeCoordinates.A.AgreementSetoidsAndGeneratedSupport

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.RationalReplication.DisjointSupport2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.ConfigRenaming MetricCone

variable {w : ZeroEstimates.Setup2}

theorem generated_steps_smul_of_swap {g : RenamingGroup} {I I' : Finset CoordSlot} (hg : isInvolutiveSwap g I I') {u : w.A.M.F}
    (h : ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted w.A.F I) Unit (u.step a)) :
    ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted w.A.F I') Unit ((g • u).step a) := by
  obtain ⟨τ, hg1, hinv, hTauSpec, -⟩ := hg
  have hsymm : ∀ k m, (τ k).symm m = τ k m := fun k m => by
    have h := congrArg Prod.snd (hinv (k, m))
    simp only [permuteIndex] at h
    rw [Equiv.symm_apply_eq]
    exact h.symm
  let σ : Equiv.Perm CoordSlot := ⟨permuteIndex τ, permuteIndex τ, hinv, hinv⟩
  have hσ : ∀ n, SizedIndex.size (σ n) = SizedIndex.size n := fun _ => rfl
  have hGFstEq : g.1 = permuteCoords σ hσ := by
    rw [hg1]
    refine Equiv.ext fun ω => funext fun n => Fin.ext ?_
    change ((ω (n.1, (τ n.1).symm n.2) : Fin _) : ℕ) = ((ω (σ.symm n)).cast (size_symm_eq hσ n) : ℕ)
    rw [Fin.coe_cast, hsymm]
    rfl
  have hI : I.image σ = I' := hTauSpec
  have h₁ : (agreeOn I).move g.1 = agreeOn I' := by rw [hGFstEq, move_agree_on_permute_coords hσ I, hI]
  have h₂ : (agreeOff I).move g.1 = agreeOff I' := by rw [hGFstEq, move_agree_off_permute_coords hσ I, hI]
  intro a
  rw [smul_step]
  exact SubmoduleModel.Hom.generated_app (φ := w.A.act.hom g) (fun U hU => SubmoduleModel.Generated.gen (move_mem_supported_steps h₁ h₂ hU)) (h a)

end ZetaTheory.RationalReplication.DisjointSupport2
