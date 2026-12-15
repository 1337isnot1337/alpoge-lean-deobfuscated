/- Reading edition
Shows that a swap generator fixes other basis vectors, their hyperplanes and coordinate
gradings, and deduces that it fixes limits of torus-translated points it already fixes.
-/

module

public import P.Zeta.O.OrbitLineLemmaStatements
public import P.CoordinateModels.S.SupportedCoordinateSubmodules
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndices

@[expose] public section

open Filter
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace SwapFixedTorusLimit

variable {p m : ℕ}

theorem basis_swap_fixes_basis_vector {s : LinearGroup p m} {i a : ℕ} (hs : IsBasisSwap s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (basisVector a) = basisVector a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem modular_action_swap_fixes_hyp {s : LinearGroup p m} {i a : ℕ} (hs : IsBasisSwap s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    modularAction s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [act_hyp, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (basisVector _) = basisVector l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ}

theorem limit_smul_swap_fixes_coord_grading (X : TorusOrbits m Ω κ) {s : LinearGroup p m} {i a : ℕ} (hs : IsBasisSwap s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    X.actGrading s (X.coordGrading a) = X.coordGrading a := by
  refine GradingRep.ext ?_ ?_
  · change X.act.toFiltration3 s (X.coordGrading a).up = (X.coordGrading a).up
    rw [X.coordGrading_up, X.hEquivariant s _ (.inl (Submodule.fg_span_singleton _)), toFamily2, act_span, Set.image_singleton,
      basis_swap_fixes_basis_vector hs ha0 hai]
  · change X.act.toFiltration3 s (X.coordGrading a).down2 = (X.coordGrading a).down2
    rw [X.coordGrading_down, X.hEquivariant s _ (.inr (SupportedCoordinates.hyp_of_cofinite a)), modular_action_swap_fixes_hyp hs ha0 hai]

end SwapFixedTorusLimit

open SwapFixedTorusLimit in
theorem swap_fixed_torus_limit : SwapFixedTorusLimit := by
  intro base p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit2 D t)) • y =
      unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit2 D t)) • y := fun D => by
    rw [smul_smul, X.action_mul_torus, limit_smul_swap_fixes_coord_grading X hs ha0 hai, mul_smul, hy]
  have hT' : IsControlledLimit p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit2 D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((base p Ω _).2.1 _ _ hT hT').symm

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
