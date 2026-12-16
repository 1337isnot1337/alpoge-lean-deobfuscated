/- Reading edition
Establishes finite-renaming equivariance for reduction, least-upper-bound maps, canonical
points, site pairings, and reduced partitions on an imported height-transfer site,
together with a centered Gram upper bound and independence monotonicity. The names
reduce2, nu2, closure3 and pairing2 are archive names. The statements give their roles.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
import P.ZeroEstimates.S.ScaledFiltrationPlacePairingBounds
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L}
  (S : ImportedHeightTransferSite h c p)

theorem reduction_smul_renaming (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) : S.reduce2 (g • y) = g • S.reduce2 y := by
  apply Filtration2.ext; funext a
  show (S.res.restrictValue (h.W.modularAction g y)).step a = (S.renamingAction.toFiltration3 g (S.res.restrictValue y)).step a
  simp only [ReductionData6.restrictValue, Filtration2.step_map, EquivariantModel.actOn_step, FiniteRankModel.GroupAction2.toFiltration_step]
  exact S.map_renaming_eq_action g _

theorem lub_map_smul_of_finite_range (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    S.stageFactor.lubMap (h.W.modularAction g y) = S.localAction.actOnChains g (S.stageFactor.lubMap y) := by
  have hStepFinite : (Set.range (h.W.modularAction g y).step).Finite := by
    have e : Set.range (h.W.modularAction g y).step = (fun U => (h.W.act.hom g).app Unit U) '' Set.range y.step := by
      ext U; simp [h.W.actOn_step]
    rw [e]; exact hy.image _
  have hu := S.stageFactor.lubMapSpec y hy
  have hw := S.stageFactor.lubMapSpec _ hStepFinite
  have hTensorMem : ∀ (U : h.W.M.Sub Unit) (β : ℝ), S.matrixBlock.T.scale2 β (S.matrixBlock.placeImage U) ∈ S.matrixBlock.T.C Unit :=
    fun U β => S.matrixBlock.T.tensorPow_mem β _ (S.matrixBlock.pure2 U).1.1
  have key : ∀ β : ℝ, S.matrixBlock.T.scale2 (-β) (S.matrixBlock.placeImage ((h.W.modularAction g y).step β)) =
      S.localAction.app g (S.matrixBlock.T.scale2 (-β) (S.matrixBlock.placeImage (y.step β))) := by
    intro β
    rw [h.W.actOn_step, ← S.action_frobenius_lift_comm g]
    exact (S.localAction.scale2 g (-β) _ (S.matrixBlock.pure2 _).1.1).symm
  set u := (S.stageFactor.lubMap y).pt.1 with huDef
  set w := (S.stageFactor.lubMap (h.W.modularAction g y)).pt.1 with hwInv
  have huMem : u ∈ S.matrixBlock.T.C Unit := S.matrixBlock.T.closure3 Unit (S.stageFactor.lubMap y).pt.2
  have hwMem : w ∈ S.matrixBlock.T.C Unit := S.matrixBlock.T.closure3 Unit (S.stageFactor.lubMap (h.W.modularAction g y)).pt.2
  have hWLeAct : w ≤ S.localAction.app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show S.matrixBlock.T.scale2 (-β) (S.matrixBlock.placeImage ((h.W.modularAction g y).step β)) ≤ _
    rw [key, S.localAction.app_le_app_iff g (hTensorMem _ _) huMem]
    exact hu.1 ⟨β, rfl⟩
  have hInvActMem : S.localAction.app g⁻¹ w ∈ S.matrixBlock.T.C Unit := S.localAction.mem g⁻¹ _ hwMem
  have hActLeW : S.localAction.app g u ≤ w := by
    have e := S.localAction.app_inv_app g hwMem
    have : u ≤ S.localAction.app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show S.matrixBlock.T.scale2 (-β) (S.matrixBlock.placeImage (y.step β)) ≤ _
      rw [← S.localAction.app_le_app_iff g (hTensorMem _ _) hInvActMem, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact (S.localAction.app_le_app_iff g huMem hInvActMem).2 this
  exact ImportedChain.ext (Subtype.ext (le_antisymm hWLeAct hActLeW))

theorem nu_smul_and_b_smul (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) (n : S.X) :
    S.stageFactor.nu2 (h.W.modularAction g y) = S.localAction.actOnChains g (S.stageFactor.nu2 y) ∧
      S.stageFactor.b (h.W.modularAction g y) (S.localAction.actOnChains g n) = S.stageFactor.b y n := by
  refine S.stageFactor.center_equivariant (S.localAction.actOnChains g) (S.localAction.isometry_actOnChains g) (h.W.modularAction g)
    (h.W.isometry_actOn g).continuous (fun ξ y => h.W.actOn_smul g ξ y) (fun y => ?_)
    (fun y hy => lub_map_smul_of_finite_range S g y hy) y n
  show h.W.modularAction g (y.translate2 (-y.mean2)) = (h.W.modularAction g y).translate2 (-(h.W.modularAction g y).mean2)
  rw [h.W.actOn_shift, h.W.degree_actOn]

theorem nu_action (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) : S.nu2 (g • y) = g • S.nu2 y :=
  (nu_smul_and_b_smul S g y ImportedChain.o).1

theorem pairing_action_invariant (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) (n : S.X) : S.b (g • y) (g • n) = S.b y n :=
  (nu_smul_and_b_smul S g y n).2

theorem b_nu_smul_le_gram_centered (y z : h.W.M.F) (s : ℝ≥0) :
    S.b y (S.nu2 (s • z)) ≤ s * pairing2 (S.reduce2 y).center2 (S.reduce2 z).center2 + 2 * norm2 y.center2 :=
  ZeroEstimates.Field.IntegralModelData.b_smul_le_gram_add_norm S.res y z s

theorem reducedPartition_equivariant {Γ : Type} (g : finiteRenamingGroup CoordSlot) {Z : SampleDomain → Γ} (hDataZ : Loc Z) : S.stepFiber (rename2 g Z) = g • S.stepFiber Z := by
  show S.reduce2 (partitionValue h.W (rename2 g Z)) = g • S.reduce2 (partitionValue h.W Z)
  rw [← smul_partitionElement g hDataZ, reduction_smul_renaming]

theorem _root_.ZetaTheory.Indep.mono {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : 𝒢' ⊆ 𝒢) (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ A.2
  refine ⟨fun y u hm => hS.size y u (h𝒢 hm), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hm z hz hap m hm0 hmBound
    linarith [hS.sup y u (h𝒢 hm) z hz hap m hm0 hmBound]
  · intro y u hm z hz hap o ho hR
    linarith [hS.trace_zero_on_real_span y u (h𝒢 hm) z hz hap o ho hR]
  · intro y u hm z w hz hw hap
    exact (hS.abs_sub_le_of_box_perturbation y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    exact (hS.drop y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    linarith [hS.sub y u (h𝒢 hm) z w hz hw hap]
  · intro y u hm z w hz hw hap o ho hR
    linarith [hS.strip y u (h𝒢 hm) z w hz hw hap o ho hR]

end ZetaTheory.ImportedHeightTransferSite
