import RationalAbc.LocalEstimate.FrameSplitting
import RationalAbc.LocalEstimate.FrameCovers

/-!
# Diagonalizing admissible submodules

Project 11, P.M59303. Start from all d coordinates at level m+1 and
walk down a finite chain of covers to any given submodule of that
initial block. Each cover changes the frame inside the block and
lowers one level. If the submodule contains a tail, split it off first.
The change supported below d keeps that tail fixed.

The last theorem reverses the viewpoint. To establish a property of
a finitely generated submodule above N₀ it suffices to start at N₀ and
prove that raising a single level preserves the property.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
namespace LinearSystems.Coordinates.GaussianGrid.BlockSubmodule
variable {p m : ℕ} [Fact p.Prime] {N N₀ : BlockSubmodule p m}

private theorem finite_cover_chain (hN : N.FG) (le : N₀ ≤ N) : Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have fin : (N : Set (BlockVector p m)).Finite := fg_iff_finite.1 hN
  refine FrameCovers.chain_of_finite_interval (.of_finite_image (f := SetLike.coe) ?_ SetLike.coe_injective.injOn) le
  refine fin.finite_subsets.subset ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hM.2

omit [Fact p.Prime] in
private theorem standard_initial_prefix (d : ℕ) : initialBlock p m d = framePrefix (1 : BlockFrame p m) fun _ : Fin d => m + 1 := by
  have gen : ∀ l : Fin d, FrameCovers.generator (1 : BlockFrame p m) (fun _ => m + 1) l = basisVector l := fun l => by
    rw [FrameCovers.generator, Nat.sub_self, pow_zero, one_smul]
    rfl
  refine le_antisymm ?_ (FrameCovers.prefix_le_iff.2 fun l => gen l ▸ Finsupp.single_mem_supported _ 1 l.2)
  rw [initialBlock, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Set.mem_of_eq_of_mem (gen ⟨l, hl⟩).symm (FrameCovers.generator_mem 1 _ ⟨l, hl⟩)

theorem diagonalize_initial {d : ℕ} (h : N ≤ initialBlock p m d) : ∃ (g : BlockFrame p m) (j : Fin d → ℕ),
    finiteBasisChanges.SupportedBelow g d ∧ finiteBasisChanges.SupportedBelow g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = framePrefix g j := by
  have chain := finite_cover_chain (fg_initialBlock d) h
  clear h
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, _, FiniteFrames.supportedBelow_one d, FiniteFrames.supportedBelow_inv (FiniteFrames.supportedBelow_one d), fun _ => le_rfl, standard_initial_prefix d⟩
  | head cover _ ih =>
    obtain ⟨g, j, hg, -, hj, rfl⟩ := ih
    obtain ⟨g', l, hg', -, -, eq⟩ := FrameCovers.diagonalize_cover hj cover
    refine ⟨g * g', _, FiniteFrames.supportedBelow_mul hg hg', FiniteFrames.supportedBelow_inv (FiniteFrames.supportedBelow_mul hg hg'), fun k => ?_, eq⟩
    exact (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k)

theorem Admissible.exists_diagonal_frame (h : Admissible N) : ∃ g, DiagonalIn g N := by
  rcases h with fg | cof
  · obtain ⟨d, hd⟩ := fg_iff_le_initialBlock.1 fg
    obtain ⟨g, j, -, -, hj, eq⟩ := diagonalize_initial hd
    exact ⟨g, d, j, hj, .inl eq⟩
  · obtain ⟨d, hd⟩ := Filter.eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, eq⟩ := diagonalize_initial (N := N ⊓ initialBlock p m d) inf_le_right
    have tailEq : frameTail g d = frameTail 1 d := congrArg (Submodule.span _) (Set.image_congr fun l hl => hg.1 l hl)
    exact ⟨g, d, j, hj, .inr (by rw [tailEq, ← eq]; exact split_off_tail hd)⟩

/-- The induction hypothesis includes containment of N₀ at each step. -/
theorem induction_on_levels (hN : N.FG) (le : N₀ ≤ N) {P : BlockSubmodule p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : BlockFrame p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) → j l ≤ m → N₀ ≤ framePrefix g j →
      P (framePrefix g j) → P (framePrefix g (Function.update j l (j l + 1)))) : P N := by
  have chain := finite_cover_chain hN le
  clear le
  induction chain with
  | refl => exact h₀
  | tail chain cover ih =>
    have below := ih (fg_of_le hN cover.le)
    have le := Relation.reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ => CovBy.le) _ _ chain
    obtain ⟨d, hd⟩ := fg_iff_le_initialBlock.1 hN
    obtain ⟨g, j, -, -, hj, rfl⟩ := diagonalize_initial hd
    obtain ⟨g', l, -, pos, prefixEq, rfl⟩ := FrameCovers.diagonalize_cover hj cover
    have hl := hj l
    have up := step _ d _ l
      (fun k => (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k))
      (by rw [Function.update_self]; omega) le below
    rwa [Function.update_idem, Function.update_self, Nat.sub_add_cancel pos, Function.update_eq_self, ← prefixEq] at up

end LinearSystems.Coordinates.GaussianGrid.BlockSubmodule
end RationalAbcReading.LocalGeometry
end
