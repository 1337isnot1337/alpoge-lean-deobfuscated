/- Reading edition
Moving a partition path by any permutation g preserves minimalBreakpoints. Given
an equivalence e matching Y-fibers with (Y.move g)-fibers, logClassWordCount and
scaledPathLogCount stay unchanged and comap2 e makes canonicalConfig equivalent.
-/

module

public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimits
import P.Auxiliary.B.BreakpointSetsAndCanonicalConfigs
import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeMatrixComparison

variable {I : Finset BinaryIndex} {j : ℕ} {g : Equiv.Perm (Config BinaryIndex)}

theorem selected_levels_move (x : PartitionPath BinaryIndex) : minimalBreakpoints (x.move g) = minimalBreakpoints x := by
  have h : IsBreakpointSet (x.move g) = IsBreakpointSet x := funext fun E => propext (and_congr_right fun _ =>
    forall₅_congr fun _ _ _ _ _ => (PartitionPathRenaming.moveOrderIso g).injective.eq_iff)
  rw [minimalBreakpoints, minimalBreakpoints, h]

private theorem card_image_eq_of_same_fibers {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have le {f f' : A → B} (h : ∀ a a', f a = f a' → f' a = f' a') : #(univ.image f') ≤ #(univ.image f) := by
    refine card_le_card_of_surjOn (Function.extend f f' id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact ⟨f a, mem_image_of_mem f (mem_univ a), Function.FactorsThrough.extend_apply (fun _ _ => h _ _) id a⟩
  exact le_antisymm (le fun a a' => (h a a').2) (le fun a a' => (h a a').1)

variable {e : BalancedWord I j ≃ BalancedWord I j}
  (he : ∀ (Y : ConfigPartition BinaryIndex) ω ω', (e ω).classWord (Y.move g) = (e ω').classWord (Y.move g) ↔ ω.classWord Y = ω'.classWord Y)
include he

theorem log_image_card_move (Y : ConfigPartition BinaryIndex) : logClassWordCount (Y.move g) I j = logClassWordCount Y I j := by
  rw [logClassWordCount, logClassWordCount, ← card_image_eq_of_same_fibers (he Y), ← image_univ_equiv e, image_image, image_univ_equiv]
  rfl

theorem path_integral_move (x : PartitionPath BinaryIndex) : scaledPathLogCount (x.move g) I j = scaledPathLogCount x I j := by
  simp only [scaledPathLogCount, PartitionPath.move, log_image_card_move he]

theorem comap_move_eqv (x : PartitionPath BinaryIndex) : ((canonicalConfig I j (x.move g)).comap2 e).Eqv (canonicalConfig I j x) := by
  have hw : ((breakpointConfig I j (x.move g) (minimalBreakpoints x)).comap2 e).w0 = (breakpointConfig I j x (minimalBreakpoints x)).w0 :=
    congrArg Neg.neg (path_integral_move he x)
  rw [canonicalConfig, canonicalConfig, selected_levels_move]
  refine ⟨Transfer2.refines_of_deterministic ((Transfer2.partition_sample_deterministic ..).comap2 e) (Transfer2.partition_sample_deterministic ..) (fun l => .inr ⟨l, rfl⟩) ?_ hw.le,
    Transfer2.refines_of_deterministic (Transfer2.partition_sample_deterministic ..) ((Transfer2.partition_sample_deterministic ..).comap2 e) (fun l => .inr ⟨l, rfl⟩) ?_ hw.ge⟩
  · rintro (_ | u) ω ω' h
    exacts [congrArg e (h none rfl), (he _ ω ω').2 (h (some u) rfl)]
  · rintro (_ | u) ω ω' h
    exacts [e.injective (h none rfl), (he _ ω ω').1 (h (some u) rfl)]

end AuxiliaryTheory.PlanarValuation.SchemeMatrixComparison
