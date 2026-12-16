/- Reading edition
For IsModularEmbedding m κ ζ, proves opposite tame complements, cancellation,
disjoint/codisjoint additivity, and κ·logRelIndex norm squared on FG blocks. For
IsGaussianEmbedding and tame N, gives IsCenteredGaussian and zero singleton law mass if ζ N ≠ 0.
-/

module
public import P.CoordinateModels.D.DiagonalBlockCoverInduction
public import P.CoordinateModels.G.GaussianLawsFromMatchedCombinations

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : Condition p m → M.F} {A A' N N' : Condition p m}

namespace IsModularEmbedding
variable (h : IsModularEmbedding m κ ζ)
include h

theorem isOpposite_of_isCompl (hA : isTame A) (hA' : isTame A') (c : IsCompl A A') : Filtration2.IsOpposite (ζ A) (ζ A') := by
  rw [Filtration2.IsOpposite, h.mod A A' hA hA', c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, box_zero]

theorem cancelsOnSteps_of_split (hA : A.FG) (hA' : isCofinite A') (c : IsCompl A A') (hN : isTame N) (e : N = N ⊓ A ⊔ N ⊓ A') :
    Filtration2.CancelsOnSteps (ζ A) (ζ A') (ζ N) := by
  refine ((h.isOpposite_of_isCompl (.inl hA) (.inr hA') c).compatible_iff_inner_add_eq_zero _).2 ?_
  obtain ⟨e₁, e₂⟩ := logIndex_isCompl c e
  rcases hN with hN | hN
  · rw [h.gram_fg_fg N A hN hA, h.gram_fg_cofinite N A' hN hA', e₁, add_neg_cancel]
  · rw [inner_comm, h.gram_fg_cofinite A N hA hN, h.gram_cofinite_cofinite N A' hN hA', e₂, neg_add_cancel]

theorem cancels_of_le_either (hA : A.FG) (hA' : isCofinite A') (c : IsCompl A A') (hN : isTame N) (e : N ≤ A ∨ N ≤ A') :
    Filtration2.CancelsOnSteps (ζ A) (ζ A') (ζ N) := by
  refine h.cancelsOnSteps_of_split hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e => le_sup_of_le_right (le_inf le_rfl e)

theorem cancels_of_ge_either (hA : A.FG) (hA' : isCofinite A') (c : IsCompl A A') (hN : isTame N) (e : A ≤ N ∨ A' ≤ N) :
    Filtration2.CancelsOnSteps (ζ A) (ζ A') (ζ N) := by
  refine h.cancelsOnSteps_of_split hA hA' c hN ?_
  rcases e with e | e
  · rw [inf_eq_right.2 e, inf_comm, ← sup_inf_assoc_of_le _ e, c.sup_eq_top, top_inf_eq]
  · rw [inf_eq_right.2 e, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ e, c.symm.sup_eq_top, top_inf_eq]

theorem zeta_sup_of_disjoint (hN : isTame N) (hN' : isTame N') (e : Disjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, box_zero]

theorem zeta_inf_of_codisjoint (hN : isTame N) (hN' : isTame N') (e : Codisjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, box_comm, box_zero]

theorem normSq_zeta (hN : N.FG) : norm2 (ζ N) ^ 2 = κ * logRelIndex N ⊥ := by
  rw [← inner_self, h.gram_fg_fg N N hN hN, inf_idem]

theorem compatible_line_pairs (g : LinearGroup p m) : Filtration2.CompatibleOppositePairs (fun l => ζ (.span _ {PrimeCoordinates.basisImage g l})) fun l => ζ (hyp g l) where
  isOpposite l := h.isOpposite_of_isCompl (.inl (Submodule.fg_span_singleton _)) (.inr (cofinite_hyp g l)) (isCompl_span_hyp g l)
  cancelsOnSteps l l' := by
    have k := fun {N} => h.cancels_of_le_either (N := N) (Submodule.fg_span_singleton _) (cofinite_hyp g l) (isCompl_span_hyp g l)
    have k' := fun {N} => h.cancels_of_ge_either (N := N) (Submodule.fg_span_singleton _) (cofinite_hyp g l) (isCompl_span_hyp g l)
    rcases eq_or_ne l l' with rfl | ne
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inl le_rfl), k (.inr (cofinite_hyp g l)) (.inr le_rfl)⟩
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inr (Submodule.span_mono (by
          rintro _ rfl; exact ⟨l', ne.symm, rfl⟩))),
        k' (.inr (cofinite_hyp g l')) (.inl (Submodule.span_mono (by rintro _ rfl; exact ⟨l, ne, rfl⟩)))⟩
end IsModularEmbedding

namespace IsGaussianEmbedding
variable (h : IsGaussianEmbedding m κ ζ)
include h

theorem isCenteredGaussian_zeta (hN : isTame N) : IsCenteredGaussian (ζ N) :=
  let ⟨g, hg⟩ := hN.exists_split
  h.normal g _ (.gen ⟨N, hg, rfl⟩)

theorem marginalMeasure_singleton_eq_zero (hN : isTame N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).marginalMeasure {a} = 0 := (h.isCenteredGaussian_zeta hN).marginalMeasure_singleton_eq_zero h0 a
end IsGaussianEmbedding

end AuxiliaryTheory.CoordinateModels
