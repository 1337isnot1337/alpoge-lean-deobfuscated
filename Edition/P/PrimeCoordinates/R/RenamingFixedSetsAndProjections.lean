/- Reading edition
Defines sets fixed by renamings outside prescribed coordinates and proves that suitable
conjugation stability makes their projections unchanged when disjoint coordinates are
excluded.
-/

module

public import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2

import P.PrimeCoordinates.D.DisjointSupportBarycenterConvergencePart2

@[expose] public section

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.RenamingInvariance

open CompleteCATZeroSpace

variable {X : Type} [MulAction RenamingGroup X]

def fixedOutside (X : Type) [MulAction RenamingGroup X] (Q : RenamingGroup → Finset CoordSlot → Prop) (J : Finset CoordSlot) : Set X :=
  {y | ∀ (g : RenamingGroup) (I' : Finset CoordSlot), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem fixedOutside_mono (Q : RenamingGroup → Finset CoordSlot → Prop) : Monotone (fixedOutside X Q) :=
  fun _ _ hle _ hy g I' hq hg hoff => hy g I' hq hg (Finset.disjoint_of_subset_right hle hoff)

def ConjugationStableOff (Q : RenamingGroup → Finset CoordSlot → Prop) (A : Finset CoordSlot) : Prop :=
  ∀ (σ g : RenamingGroup) (S I' I'' : Finset CoordSlot), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem smul_fixed_of_conj_fixed {σ g : RenamingGroup} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [smul_smul, show g * σ = σ * (σ⁻¹ * g * σ) by group, mul_smul, h]

theorem swap_smul_mem_fixedOutside {Q : RenamingGroup → Finset CoordSlot → Prop} {A J J' : Finset CoordSlot} (hQ : ConjugationStableOff Q A)
    {σ : RenamingGroup} (hσ : isInvolutiveSwap σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ fixedOutside X Q J) :
    σ • y ∈ fixedOutside X Q J' := by
  intro g I' hq hg hoff
  obtain ⟨I'', hIntervalSpec, hIndexJ, hAI⟩ := exists_conj_support_of_swap hσ hg
  exact smul_fixed_of_conj_fixed (hy _ I''
    (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hB => hAI B (hA.mono_left hB)) hq) hIntervalSpec (hIndexJ hoff))

variable [MetricSpace X] [CompleteCATZeroSpace X] [IsIsometricSMul RenamingGroup X]

theorem fixedOutside_closed_convex_nonempty {o : X} (ho : ∀ g : RenamingGroup, g • o = o) (Q : RenamingGroup → Finset CoordSlot → Prop)
    (J : Finset CoordSlot) : ClosedConvexSet (fixedOutside X Q J) := by
  have hFixedOutsideEqInter : fixedOutside X Q J = ⋂ (g) (I') (_ : Q g I' ∧ Renaming g.1 I' ∧ Disjoint I' J),
      {y : X | g • y = y} := by
    ext; simp [fixedOutside]
  rw [hFixedOutsideEqInter]
  exact ⟨isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (isometry_smul X g).continuous continuous_id,
    isGeodesicConvex.iInter2 fun g => isGeodesicConvex.iInter2 fun _ => isGeodesicConvex.iInter2 fun _ =>
      convex_equalizer_isometries (isometry_smul X g) isometry_id, ⟨o, by simp [ho]⟩⟩

theorem proj_fixedOutside_eq_empty {o : X} (ho : ∀ g : RenamingGroup, g • o = o) {Q : RenamingGroup → Finset CoordSlot → Prop}
    {A : Finset CoordSlot} (hQ : ConjugationStableOff Q A) {u : X}
    (hu : ∀ (g : RenamingGroup) (I' : Finset CoordSlot), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset CoordSlot} (hIndexJ : Disjoint J A) : proj (fixedOutside X Q J) u = proj (fixedOutside X Q ∅) u := by
  have cc := fixedOutside_closed_convex_nonempty ho Q
  set D : Set X := ⋃ K : Finset CoordSlot, fixedOutside X Q (K \ A)
  have hD := (closedConvex_and_tendsto_proj_iUnion (fun K => cc (K \ A))
    (fun _ _ h => fixedOutside_mono Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have hsub : ∀ K, Disjoint K A → fixedOutside X Q K ⊆ D := fun K hK y hy =>
    Set.mem_iUnion.2 ⟨K, by rwa [Finset.sdiff_eq_self_of_disjoint hK]⟩
  have hProjFixedOutside : proj (closure D) u ∈ fixedOutside X Q ∅ := by
    intro g I' hq hg _
    refine proj_closure_mem_of_dist_le hD (isClosed_eq (isometry_smul X g).continuous continuous_id) u ?_
    rintro y ⟨_, ⟨K, rfl⟩, hy⟩
    obtain ⟨σ, K', hK', hσ⟩ := exists_involutive_swap_disjoint (K \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at hK'
    have hA : Disjoint A (K \ A ∪ K') :=
      Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, hK'.2.1.symm⟩
    have hmem := swap_smul_mem_fixedOutside hQ hσ hA hy
    refine ⟨σ • y, hsub K' hK'.2.1 hmem, hmem g I' hq hg hK'.2.2.symm, ?_⟩
    conv_lhs => rw [← hu σ _ hσ.renaming.1 hA, dist_smul]
  have key : ∀ K, Disjoint K A → proj (fixedOutside X Q K) u = proj (closure D) u := fun K hK =>
    proj_eq_of_subset_of_proj_mem (cc K) hD ((hsub K hK).trans subset_closure)
      (fixedOutside_mono Q (Finset.empty_subset K) hProjFixedOutside)
  rw [key J hIndexJ, key ∅ (Finset.disjoint_empty_left A)]

end AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
