/- Reading edition
Under CouplingLaws, swaps coordinates outside V's support onto fresh slots for an
I-independent modular approximation. Under HeightPrimeLaws, conjugates stabilizer-fixed
points by g⁻¹ for NearIndepOfApprox and proves monotonicity in NearFixedMono.
-/

import P.ExplicitBounds.S.SymmetrizationLawStatements
import P.PrimeCoordinates.R.RenamingSupportsAndConjugation
import P.ExplicitBounds.H.HeightAndPrimeLawsBundle
import P.ExplicitBounds.C.CouplingLawsBundle

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.Symmetrization
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

theorem exists_indep_mod_approx (hV : CouplingLaws) : ExistsIndepModApprox := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hRenameModApprox, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p hVDep hSeparation hEZero
  obtain ⟨⟨J, hE0Dep⟩, -⟩ := hEZero.1
  obtain ⟨g, K, hK, hex⟩ := PrimeCoordinates.exists_involutive_swap_disjoint (J \ I') (I ∪ I')
  obtain ⟨-, hKI, hKDisjointOther⟩ : Disjoint K (J \ I') ∧ Disjoint K I ∧ Disjoint K I' := by
    simpa [Finset.disjoint_union_right] using hK
  have hfix : renameFamily g V = V := funext fun α =>
    PrimeCoordinates.Renaming.rename_eq_of_disjoint (PrimeCoordinates.isInvolutiveSwap.renaming hex).1
      (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, hKDisjointOther⟩) (hVDep α)
  have hRenamedEvent := hRenameModApprox q V E₀ p hEZero (fun α => ⟨I', hVDep α⟩) g
  rw [hfix] at hRenamedEvent
  refine ⟨fun α => rename2 g (E₀ α), hRenamedEvent, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) ((J ∩ I' ∪ J \ I' : Finset CoordSlot) : Set CoordSlot) := by
    rwa [Finset.union_comm, Finset.sdiff_union_inter]
  have hInterDisjointUnion : Disjoint (J ∩ I') (J \ I' ∪ K) :=
    Finset.disjoint_union_right.2
      ⟨(Finset.disjoint_sdiff_inter J I').symm, (hKDisjointOther.mono_right Finset.inter_subset_right).symm⟩
  refine PrimeCoordinates.indep_of_disjoint_supports (PrimeCoordinates.isInvolutiveSwap.depends_on_rename hex hInterDisjointUnion hJ')
    (PrimeCoordinates.RenamingInvariance.restrict_dependsOn I) ?_
  exact Finset.disjoint_union_left.2
    ⟨hSeparation.symm.mono_left Finset.inter_subset_right, hKI⟩

theorem near_indep_of_approx (hW : HeightPrimeLaws) : NearIndepOfApprox := by
  obtain ⟨-, -, -, -, -, -, -, hClosure14, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine hClosure14 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => rename2 g⁻¹ (E α) ω, g⁻¹ • w, hind, fun h hh => ?_, ?_⟩
  · have hT : rename2 (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc rename2 (g * h * g⁻¹) (fun ω α => E α ω)
          = rename2 g (rename2 h (rename2 g⁻¹ (fun ω α => E α ω))) := rfl
        _ = rename2 (g * g⁻¹) (fun ω α => E α ω) := congrArg (rename2 g) hh
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α]
  · have hr : A.reduceFiltration P (g⁻¹ • y) = g⁻¹ • A.reduceFiltration P y := ArithmeticModel.reduce_action P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem near_fixed_mono (hW : HeightPrimeLaws) : NearFixedMono := by
  obtain ⟨-, -, -, -, -, -, -, hClosure14, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine hClosure14 S m m' _ _ hS hm fun P _ hq E hE => ?_
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

end ArithBounds.Symmetrization
