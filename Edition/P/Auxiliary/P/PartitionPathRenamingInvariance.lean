/- Reading edition
Proves agreeOn and agreeOff order laws, support monotonicity of AdaptedTo and Renaming,
and zeroPath.AdaptedTo ∅. Via moveOrderIso, shows x.move g preserves AdaptedTo for
I-renamings g, g.symm and IsFinitelyAdapted when g and g.symm are local renamings.
-/

module

public import P.Auxiliary.G.GaussianFiltrationModelAxioms

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace PartitionPathRenaming
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem agree_on_iff {ω ω' : Config N} : agreeOn I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem agree_off_iff {ω ω' : Config N} : agreeOff I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem agree_on_antitone (h : I ⊆ I') : agreeOn I' ≤ agreeOn I :=
  fun _ _ e => agree_on_iff.2 fun n hn => agree_on_iff.1 e n (h hn)

omit [DecidableEq N] in
theorem agree_off_mono (h : I ⊆ I') : agreeOff I ≤ agreeOff I' :=
  fun _ _ e => agree_off_iff.2 fun n hn => agree_off_iff.1 e n fun hn' => hn (h hn')

theorem agree_off_le_agree_on_sdiff : agreeOff I ≤ agreeOn (I' \ I) :=
  fun _ _ e => agree_on_iff.2 fun n hn => agree_off_iff.1 e n (Finset.mem_sdiff.1 hn).2

theorem agree_on_sdiff_inf_off_le_off : agreeOn (I' \ I) ⊓ agreeOff I' ≤ agreeOff I := by
  intro ω ω' e
  refine agree_off_iff.2 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact agree_on_iff.1 e.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
  · exact agree_off_iff.1 e.2 n hn'

theorem adapted_mono {x : PartitionPath N} (hx : x.AdaptedTo I) (h : I ⊆ I') : x.AdaptedTo I' where
  mono := hx.mono
  finite := hx.finite
  left := hx.left
  low := hx.low
  high := hx.high
  pos t ht := (agree_on_antitone h).trans (hx.pos t ht)
  neg t ht := by
    have hoff : x t ≤ agreeOff I := (hx.neg t ht).le.trans inf_le_right
    refine le_antisymm (le_inf le_sup_left (hoff.trans (agree_off_mono h))) ?_
    have h₁ : x.joinAt I' t ≤ x.joinAt I t := sup_le_sup_left (agree_on_antitone h) _
    have h₂ : x.joinAt I' t ≤ agreeOn (I' \ I) :=
      sup_le (hoff.trans agree_off_le_agree_on_sdiff) (agree_on_antitone Finset.sdiff_subset)
    refine le_trans ?_ (hx.neg t ht).ge
    exact le_inf (inf_le_left.trans h₁) ((inf_le_inf_right _ h₂).trans agree_on_sdiff_inf_off_le_off)

omit [DecidableEq N] in
theorem renaming_mono {g : Equiv.Perm (Config N)} (hg : Renaming g I) (h : I ⊆ I') : Renaming g I' := by
  refine ⟨fun ω => agree_off_mono h (hg.1 ω), fun ω ω' e => agree_on_iff.2 fun n hn => ?_⟩
  by_cases hn' : n ∈ I
  · exact agree_on_iff.1 (hg.2 ω ω' (agree_on_antitone h e)) n hn'
  · rw [agree_off_iff.1 (hg.1 ω) n hn', agree_off_iff.1 (hg.1 ω') n hn', agree_on_iff.1 e n hn]

omit [DecidableEq N] in
theorem move_iff {g : Equiv.Perm (Config N)} {Y : ConfigPartition N} {a b : Config N} :
    ConfigPartition.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem move_symm_move (g : Equiv.Perm (Config N)) (Y : ConfigPartition N) : ConfigPartition.move g.symm (ConfigPartition.move g Y) = Y := by
  ext a b
  rw [move_iff, move_iff, Equiv.symm_symm, g.symm_apply_apply, g.symm_apply_apply]

omit [DecidableEq N] in
theorem monotone_move (g : Equiv.Perm (Config N)) : Monotone (ConfigPartition.move g) := fun _ _ h _ _ e => h e

def moveOrderIso (g : Equiv.Perm (Config N)) : ConfigPartition N ≃o ConfigPartition N :=
  Equiv.toOrderIso ⟨ConfigPartition.move g, ConfigPartition.move g.symm, move_symm_move g, move_symm_move g.symm⟩
    (monotone_move g) (monotone_move g.symm)

omit [DecidableEq N] in
theorem move_order_iso_agree_on {g : Equiv.Perm (Config N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    moveOrderIso g (agreeOn I) = agreeOn I := by
  ext a b
  exact ⟨fun e => by simpa using hg.2 _ _ e, fun e => hg'.2 a b e⟩

omit [DecidableEq N] in
theorem move_order_iso_agree_off {g : Equiv.Perm (Config N)} (hg' : Renaming g.symm I) : moveOrderIso g (agreeOff I) = agreeOff I := by
  ext a b
  exact ⟨fun e => (agreeOff I).trans ((agreeOff I).symm (hg'.1 a)) ((agreeOff I).trans e (hg'.1 b)),
    fun e => (agreeOff I).trans (hg'.1 a) ((agreeOff I).trans e ((agreeOff I).symm (hg'.1 b)))⟩

omit [DecidableEq N] in
theorem adapted_move {x : PartitionPath N} (hx : x.AdaptedTo I) {g : Equiv.Perm (Config N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).AdaptedTo I where
  mono := (moveOrderIso g).monotone.comp hx.mono
  finite := by
    have := hx.finite.image (moveOrderIso g)
    rwa [← Set.range_comp] at this
  left t := by
    obtain ⟨ε, hε, h⟩ := hx.left t
    exact ⟨ε, hε, fun s hs => congrArg (ConfigPartition.move g) (h s hs)⟩
  low := hx.low.imp fun _ h => (congrArg (moveOrderIso g) h).trans (moveOrderIso g).map_bot
  high := hx.high.imp fun _ h => (congrArg (moveOrderIso g) h).trans (moveOrderIso g).map_top
  pos t ht := (move_order_iso_agree_on hg hg').ge.trans ((moveOrderIso g).monotone (hx.pos t ht))
  neg t ht := by
    have := congrArg (moveOrderIso g) (hx.neg t ht)
    rwa [PartitionPath.joinAt, map_inf, map_sup, move_order_iso_agree_on hg hg', move_order_iso_agree_off hg'] at this

theorem is_adapted_move {x : PartitionPath N} (hx : x.IsFinitelyAdapted) {g : Equiv.Perm (Config N)} (hg : IsLocalRenaming g)
    (hg' : IsLocalRenaming g.symm) : (x.move g).IsFinitelyAdapted := by
  obtain ⟨I, hx⟩ := hx
  obtain ⟨J, hg⟩ := hg
  obtain ⟨J', hg'⟩ := hg'
  refine ⟨I ∪ J ∪ J', adapted_move (adapted_mono hx ?_) (renaming_mono hg ?_) (renaming_mono hg' ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem agree_on_empty : agreeOn (∅ : Finset N) = ⊤ := top_le_iff.1 fun _ _ _ => agree_on_iff.2 (by simp)

omit [DecidableEq N] in
theorem agree_off_empty : agreeOff (∅ : Finset N) = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n => agree_off_iff.1 e n (by simp)

omit [DecidableEq N] in
theorem zero_path_apply (t : ℝ) : (PartitionPath.zeroPath : PartitionPath N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [PartitionPath.zeroPath, PartitionPath.F]

omit [DecidableEq N] in
theorem supported_zero : (PartitionPath.zeroPath : PartitionPath N).AdaptedTo ∅ where
  mono s t h := by
    rw [zero_path_apply, zero_path_apply]
    split_ifs with hs ht ht
    exacts [le_rfl, bot_le, absurd (h.trans ht) hs, le_rfl]
  finite := (Set.toFinite {⊥, ⊤}).subset (by rintro _ ⟨t, rfl⟩; rw [zero_path_apply]; split_ifs <;> simp)
  left t := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [zero_path_apply, zero_path_apply, ite_eq_left ht, ite_eq_left (hs.2.trans ht)]⟩
    · exact ⟨t, ht, fun s hs => by
        rw [zero_path_apply, zero_path_apply, ite_eq_right ht.not_ge, ite_eq_right (by simpa using hs.1)]⟩
  low := ⟨0, by simp [zero_path_apply]⟩
  high := ⟨1, by simp [zero_path_apply]⟩
  pos t ht := by rw [ConfigPartition.DependsOnlyOn, zero_path_apply, ite_eq_right ht.not_ge]; exact le_top
  neg t ht := by rw [agree_off_empty, zero_path_apply, ite_eq_left ht, inf_bot_eq]

end PartitionPathRenaming
end AuxiliaryTheory
