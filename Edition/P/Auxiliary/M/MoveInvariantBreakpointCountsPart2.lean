/- Reading edition
Shows that applying a coordinate move to a partition path preserves minimal breakpoint
sets, logarithmic class word counts and, up to equivalence, the canonical configuration
built from the path.
-/

module

public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimitsPart2
import P.Auxiliary.M.MinimalBreakpointsAndDyadicScalePart2
import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Interp

variable {I : Finset BinaryIndex} {j : ℕ} {g : Equiv.Perm (Config BinaryIndex)}

theorem selected_levels_move (x : PartitionPath BinaryIndex) : minimalBreakpoints (x.move g) = minimalBreakpoints x := by
  have hi : Function.Injective (ConfigPartition.move g) := (PartitionPathRenaming.moveOrderIso g).injective
  have h : IsBreakpointSet (x.move g) = IsBreakpointSet x := funext fun E => by
    simp only [IsBreakpointSet, PartitionPath.move, hi.eq_iff]
  unfold minimalBreakpoints; rw [h]

private theorem card_image_eq_of_same_fibers {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have key : ∀ {f f' : A → B}, (∀ a a', f a = f a' ↔ f' a = f' a') →
      #(univ.image f) ≤ #(univ.image f') := fun {f f'} h => by
    refine card_le_card_of_surjOn (Function.extend f' f id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact ⟨f' a, by simp, Function.FactorsThrough.extend_apply (fun a a' e => (h a a').2 e) id a⟩
  exact (key h).antisymm (key fun a a' => (h a a').symm)

variable {e : CMFieldProperties2 I j ≃ CMFieldProperties2 I j}
  (he : ∀ (Y : ConfigPartition BinaryIndex) ω ω', (e ω).component2 (Y.move g) = (e ω').component2 (Y.move g) ↔ ω.component2 Y = ω'.component2 Y)
include he

theorem log_image_card_move (Y : ConfigPartition BinaryIndex) : logClassWordCount (Y.move g) I j = logClassWordCount Y I j := by
  have h : univ.image (CMFieldProperties2.component2 (Y.move g) ∘ e) = univ.image (CMFieldProperties2.component2 (Y.move g)) := by
    rw [← image_image, image_univ_equiv]
  rw [logClassWordCount, logClassWordCount, ← h]
  exact congrArg (fun n : ℕ => Real.log n) (card_image_eq_of_same_fibers (he Y))

theorem comap_move_eqv (x : PartitionPath BinaryIndex) : ((canonicalConfig I j (x.move g)).comap2 e).Eqv (canonicalConfig I j x) := by
  have hw : scaledPathLogCount (x.move g) I j = scaledPathLogCount x I j := by simp only [scaledPathLogCount, PartitionPath.move, log_image_card_move he]
  have hb := selected_levels_move (g := g) x
  have d₁ := (Transfer2.breakpointConfig_isDeterministic I j (x.move g) (minimalBreakpoints (x.move g))).comap2 e
  have d₂ := Transfer2.breakpointConfig_isDeterministic I j x (minimalBreakpoints x)
  refine ⟨Transfer2.refines_of_deterministic d₁ d₂ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.ge),
    Transfer2.refines_of_deterministic d₂ d₁ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.le)⟩
  all_goals rcases l with _ | u
  exacts [.inl rfl, .inr ⟨some ⟨u, hb ▸ u.2⟩, rfl⟩, congrArg e (h none rfl),
    (he (x u) β β').2 (h (some ⟨u, hb ▸ u.2⟩) rfl), .inl rfl, .inr ⟨some ⟨u, hb.symm ▸ u.2⟩, rfl⟩,
    e.injective (h none rfl), (he (x u) β β').1 (h (some ⟨u, hb.symm ▸ u.2⟩) rfl)]

end AuxiliaryTheory.PlanarValuation.Interp
