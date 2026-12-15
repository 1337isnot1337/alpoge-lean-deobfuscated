import RationalAbc.LocalEstimate.FrameProperties

/-!
# Opposite coordinate pairs and atomless filtrations

Rational abc, P.M12741. Admissible complementary submodules A and B
give opposite filtrations. Suppose A is finitely generated, B contains
a tail and an admissible N splits over A and B. The two index identities
in P.M00706:318–331 give a zero sum of inner products with the filtration
of N, hence cancellation on every step.

Every admissible submodule is diagonal in some frame by P.M59303.
The normality hypothesis on that frame's cone then gives a centered
Gaussian distribution. If this assigned filtration is nonzero, its
variance is positive, hence it has no atoms. No interpolation is used.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open Filter
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open MetricCone BlockSubmodule
variable {p m : ℕ} [Fact p.Prime] {M : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : BlockSubmodule p m → M.UnitFiltration} {A A' N N' : BlockSubmodule p m}

namespace BlockLaws
variable (h : BlockLaws m κ ζ)
include h

theorem opposite (hA : Admissible A) (hA' : Admissible A') (c : IsCompl A A') : LatticeFiltration.IsOpposite (ζ A) (ζ A') := by
  rw [LatticeFiltration.IsOpposite, h.modular A A' hA hA', c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, box_zero]

theorem cancels_on_steps (hA : A.FG) (hA' : ContainsTail A') (c : IsCompl A A') (hN : Admissible N) (e : N = N ⊓ A ⊔ N ⊓ A') :
    LatticeFiltration.CancelsOnSteps (ζ A) (ζ A') (ζ N) := by
  refine ((h.opposite (.inl hA) (.inr hA') c).cancelsOnSteps_iff _).2 ?_
  obtain ⟨e₁, e₂⟩ := logIndex_split c e
  rcases hN with hN | hN
  · rw [h.finite N A hN hA, h.mixed N A' hN hA', e₁, add_neg_cancel]
  · rw [coneInner_comm, h.mixed A N hA hN, h.tails N A' hN hA', e₂, neg_add_cancel]

theorem cancels_of_le (hA : A.FG) (hA' : ContainsTail A') (c : IsCompl A A') (hN : Admissible N) (e : N ≤ A ∨ N ≤ A') :
    LatticeFiltration.CancelsOnSteps (ζ A) (ζ A') (ζ N) := by
  refine h.cancels_on_steps hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e => le_sup_of_le_right (le_inf le_rfl e)

theorem cancels_of_ge (hA : A.FG) (hA' : ContainsTail A') (c : IsCompl A A') (hN : Admissible N) (e : A ≤ N ∨ A' ≤ N) :
    LatticeFiltration.CancelsOnSteps (ζ A) (ζ A') (ζ N) := by
  refine h.cancels_on_steps hA hA' c hN ?_
  rcases e with e | e
  · rw [inf_eq_right.2 e, inf_comm, ← sup_inf_assoc_of_le _ e, c.sup_eq_top, top_inf_eq]
  · rw [inf_eq_right.2 e, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ e, c.symm.sup_eq_top, top_inf_eq]

-- Keep the archive’s binder order. BlockLaws.sum_of_disjoint puts h before N and N′.
theorem box_disjoint (hN : Admissible N) (hN' : Admissible N') (e : Disjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  exact h.sum_of_disjoint hN hN' e

theorem sum_of_codisjoint (hN : Admissible N) (hN' : Admissible N') (e : Codisjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.modular N N' hN hN', e.eq_top, h.top, box_comm, box_zero]

theorem sq_norm (hN : N.FG) : coneNorm (ζ N) ^ 2 = κ * logIndex N ⊥ := by
  rw [← coneInner_self, h.finite N N hN hN, inf_idem]

theorem orthogonalPairs (g : BlockFrame p m) : LatticeFiltration.OrthogonalPairs (fun l => ζ (.span _ {frameVector g l})) fun l => ζ (frameHyperplane g l) where
  opposite l := h.opposite (.inl (Submodule.fg_span_singleton _)) (.inr (frameHyperplane_containsTail g l)) (isCompl_line_hyperplane g l)
  cancels_on_steps l l' := by
    have k := fun {N} => h.cancels_of_le (N := N) (Submodule.fg_span_singleton _) (frameHyperplane_containsTail g l) (isCompl_line_hyperplane g l)
    have k' := fun {N} => h.cancels_of_ge (N := N) (Submodule.fg_span_singleton _) (frameHyperplane_containsTail g l) (isCompl_line_hyperplane g l)
    rcases eq_or_ne l l' with rfl | ne
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inl le_rfl), k (.inr (frameHyperplane_containsTail g l)) (.inr le_rfl)⟩
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inr (Submodule.span_mono (by
          rintro _ rfl; exact ⟨l', ne.symm, rfl⟩))),
        k' (.inr (frameHyperplane_containsTail g l')) (.inl (Submodule.span_mono (by rintro _ rfl; exact ⟨l, ne, rfl⟩)))⟩
end BlockLaws

namespace FrameLaws
variable {ops : FrameOperations M} (h : FrameLaws m κ ζ ops)
include h

theorem normal_of_admissible (hN : Admissible N) : CenteredGaussian (ζ N) :=
  let ⟨g, hg⟩ := hN.exists_diagonal_frame
  h.normal g _ (.gen ⟨N, hg, rfl⟩)

theorem no_atoms (hN : Admissible N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).distribution {a} = 0 := (h.normal_of_admissible hN).no_atoms h0 a
end FrameLaws

end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
end
