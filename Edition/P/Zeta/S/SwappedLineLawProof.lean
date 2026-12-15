/- Reading edition
Shows swap generators exchange basis vectors zero and i, transport hyperplanes and
compatible filtrations accordingly, then proves the swapped version of the orbit line law.
-/

module

public import P.Zeta.S.SwapRenamingOrbitInterfaces
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.PrimeCoordinates.E.EvenOddShearCompatibilityPart2
public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndices
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace SwappedOrbitLineLaw

variable {p : ℕ} {m : ℕ} {s : LinearGroup p m} {i : ℕ}

theorem survives_basis_swap (hs : IsBasisSwap s i) (l : ℕ) : PrimeCoordinates.survives s l = PrimeCoordinates.survives 1 (Equiv.swap 0 i l) := by
  simp only [PrimeCoordinates.survives, hs l]
  rfl

theorem basis_swap_apply_zero (hs : IsBasisSwap s i) : s.1 (basisVector 0) = basisVector i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem hyp_basis_swap_zero (hs : IsBasisSwap s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (survives_basis_swap hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [survives_basis_swap hs, Equiv.swap_apply_self]

theorem compatible_at_basis_swap_action [Fact p.Prime] (hs : IsBasisSwap s i) {N : Condition p m} (h : compatibleAt 1 0 N) : compatibleAt 1 i (modularAction s N) := by
  have hSpec := h.modularAction s
  rw [mul_one] at hSpec
  unfold compatibleAt at hSpec ⊢
  rw [hyp_basis_swap_zero hs, survives_basis_swap hs, Equiv.swap_apply_left] at hSpec
  exact hSpec

variable [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

theorem map_filt_smul_eq_map_filt_comp2 (g : LinearGroup p m) {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (x : Ω.F) :
    mapFilt h (X.a g • x) = mapFilt ((X.act.hom_preserves_rank g).comp h) x :=
  Filtration2.ext (funext fun _ => rfl)

theorem over_basis_swap_smul (hs : IsBasisSwap s i) {y : Ω.F} (hy : X.Over {N | compatibleAt 1 0 N} y) :
    X.Over {N | compatibleAt 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [map_filt_smul_eq_map_filt_comp2]
  refine hy M _ _ n fun N hN => ?_
  rw [← map_filt_smul_eq_map_filt_comp2, X.action_smul_zeta s (compatibleAt.is_tame hN)]
  exact hn _ (compatible_at_basis_swap_action hs hN)

end SwappedOrbitLineLaw

open SwappedOrbitLineLaw in
theorem swapped_line_law : SwappedOrbitLineLaw := by
  intro p _ m Ω κ X Λ s i v j hs hNz hNormLe hv hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j hNz hNormLe hv hj hs
  refine ⟨fix ▸ over_basis_swap_smul hs (Λ.overLine v j hNz hv hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.val_sup_add_val_inf2 v j hNz hv hj)
  simp only [ValPreservingAut.smul_box] at law
  rwa [fix, X.action_smul_zeta s (.inl (linePoint_fg (basisVector 0) (m + 1 - j))),
    X.action_smul_zeta s (.inl (Submodule.fg_span_singleton (basisVector 0 : LevelVector p m))), act_linePoint, act_span, Set.image_singleton,
    basis_swap_apply_zero hs] at law

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
