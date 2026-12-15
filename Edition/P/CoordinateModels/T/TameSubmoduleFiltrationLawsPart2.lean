/- Reading edition
Derives opposition and cancellation properties for filtrations of complementary
submodules, computes squared norms for finitely generated submodules, and establishes
Gaussian laws for tame submodules.
-/

module
public import P.CoordinateModels.S.SplitSubmoduleNormalFormPart2
public import P.CoordinateModels.G.GaussianLawsOfFiltrationSumsPart2

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : Condition p m → M.F}
  {A A' N N' : Condition p m}

namespace IsModularEmbedding
variable (h : IsModularEmbedding m κ ζ)
include h

theorem of_equiv2 (hA : isTame A) (hA' : isTame A') (c : IsCompl A A') : Filtration2.IsOpposite (ζ A) (ζ A') :=
  (h.mod A A' hA hA').trans (by rw [c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, box_zero])

theorem eval_pairing_cancels (hA : A.FG) (hA' : isCofinite A') (c : IsCompl A A') (hN : isTame N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : Filtration2.CancelsOnSteps (ζ A) (ζ A') (ζ N) := by
  refine ((h.of_equiv2 (.inl hA) (.inr hA') c).compatible_iff_inner_add_eq_zero _).2 ?_
  obtain ⟨hLogIndexLeft, hLogIndexRight⟩ := logIndex_isCompl c e
  rcases hN with fg | cof
  · rw [h.gram_fg_fg N A fg hA, h.gram_fg_cofinite N A' fg hA', hLogIndexLeft, add_neg_cancel]
  · rw [inner_comm, h.gram_fg_cofinite A N hA cof, h.gram_cofinite_cofinite N A' cof hA', hLogIndexRight, neg_add_cancel]

theorem cancels_of_le_either (hA : A.FG) (hA' : isCofinite A') (c : IsCompl A A') (hN : isTame N)
    (e : N ≤ A ∨ N ≤ A') : Filtration2.CancelsOnSteps (ζ A) (ζ A') (ζ N) := by
  refine h.eval_pairing_cancels hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e =>
    le_sup_of_le_right (le_inf le_rfl e)

theorem cancels_of_ge_either (hA : A.FG) (hA' : isCofinite A') (c : IsCompl A A') (hN : isTame N)
    (e : A ≤ N ∨ A' ≤ N) : Filtration2.CancelsOnSteps (ζ A) (ζ A') (ζ N) := by
  refine h.eval_pairing_cancels hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases e with e | e
  · nth_rw 1 [← top_inf_eq N, ← c.sup_eq_top, sup_inf_assoc_of_le A' e, inf_comm A']
    exact sup_le_sup_right (le_inf e le_rfl) _
  · nth_rw 1 [← top_inf_eq N, ← c.symm.sup_eq_top, sup_inf_assoc_of_le A e, inf_comm A, sup_comm]
    exact sup_le_sup_left (le_inf e le_rfl) _

theorem zeta_sup_of_disjoint (hN : isTame N) (hN' : isTame N') (e : Disjoint N N') :
    ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, box_zero]

theorem zeta_inf_of_codisjoint (hN : isTame N) (hN' : isTame N') (e : Codisjoint N N') :
    ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, zero_box]

theorem normSq_zeta (hN : N.FG) : norm2 (ζ N) ^ 2 = κ * logRelIndex N ⊥ := by
  rw [← inner_self, h.gram_fg_fg N N hN hN, inf_idem]

theorem span_hyp_filtration_relation (g : LinearGroup p m) :
    Filtration2.CompatibleOppositePairs (fun l => ζ (.span _ {PrimeCoordinates.survives g l})) fun l => ζ (hyp g l) := by
  have fg (l) := Submodule.fg_span_singleton (R := ZMod (p ^ (m + 1))) (PrimeCoordinates.survives g l)
  have le {i j} (ne : j ≠ i) : (Submodule.span _ {PrimeCoordinates.survives g j} : Condition p m) ≤ hyp g i :=
    Submodule.span_mono (Set.singleton_subset_iff.2 ⟨_, ne, rfl⟩)
  refine ⟨fun l => h.of_equiv2 (.inl (fg l)) (.inr (cofinite_hyp g l)) (isCompl_span_hyp g l), fun i j => ⟨
    h.cancels_of_le_either (fg i) (cofinite_hyp g i) (isCompl_span_hyp g i) (.inl (fg j))
      ((eq_or_ne j i).imp (fun e : j = i => e ▸ le_rfl) le),
    h.cancels_of_ge_either (fg i) (cofinite_hyp g i) (isCompl_span_hyp g i) (.inr (cofinite_hyp g j))
      ((ne_or_eq i j).imp le fun e : i = j => e ▸ le_rfl)⟩⟩

end IsModularEmbedding

namespace IsGaussianEmbedding
variable (h : IsGaussianEmbedding m κ ζ)
include h

theorem matched_zeta (hN : isTame N) : MatchedGenerated (ζ N) := by
  obtain ⟨g, split⟩ := hN.exists_splitting_of_ker_le_range
  exact h.normal g _ (.gen ⟨N, split, rfl⟩)

theorem pairSub (hN : isTame N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).extendedGroupLaw {a} = 0 :=
  (h.matched_zeta hN).pairSub h0 a

end IsGaussianEmbedding

end AuxiliaryTheory.CoordinateModels
