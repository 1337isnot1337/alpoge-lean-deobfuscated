/- Reading edition
Shows that a coordinate swap of 0 and i fixes any level vector vanishing at both
coordinates, hence fixes its line submodules, so the group action leaves the corresponding
zeta points unchanged.
-/

module

public import P.Zeta.O.OrbitLineLemmaStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace SwapFixesDisjointIntegralLine

variable {p m : ℕ}

theorem basis_swap_fixes_of_coords_eq_zero {g : LinearGroup p m} {i : ℕ} {a : LevelVector p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : IsBasisSwap g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have hLNeZero : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • basisVector (p := p) (j := m) l := by simp [basisVector]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne hLNeZero hli]

theorem act_linePoint {g : LinearGroup p m} {i : ℕ} {a : LevelVector p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : IsBasisSwap g i) (j : ℕ) :
    modularAction g (linearCombo a j) = linearCombo a j := by
  rw [modularAction, linearCombo, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul, basis_swap_fixes_of_coords_eq_zero h0 hi hg]

end SwapFixesDisjointIntegralLine

theorem swap_fixes_disjoint_integral_line : SwapFixesDisjointIntegralLine := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.action_smul_zeta g (Or.inl (linePoint_fg a j)), SwapFixesDisjointIntegralLine.act_linePoint h0 hi hg]

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
