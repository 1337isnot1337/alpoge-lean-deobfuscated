/- Reading edition
Develops setoids of configurations agreeing on or off a finite index set, their
monotonicity in the set, transport along permutations as order isomorphisms, and
preservation of adapted partition paths under renamings.
-/

module

public import P.Auxiliary.G.GaussianFiltrationModelAxiomsPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace PartitionPathRenaming
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem agree_on_iff {ω ω' : Config N} : agreeOn I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem agree_off_iff {ω ω' : Config N} : agreeOff I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem agree_on_antitone (h : I ⊆ I') : agreeOn I' ≤ agreeOn I :=
  fun _ _ hw => agree_on_iff.2 fun n hn => agree_on_iff.1 hw n (h hn)

omit [DecidableEq N] in
theorem agree_off_mono (h : I ⊆ I') : agreeOff I ≤ agreeOff I' :=
  fun _ _ hw => agree_off_iff.2 fun n hn => agree_off_iff.1 hw n fun hI => hn (h hI)

theorem agree_off_le_agree_on_sdiff : agreeOff I ≤ agreeOn (I' \ I) :=
  fun _ _ hw => agree_on_iff.2 fun n hn => agree_off_iff.1 hw n (Finset.mem_sdiff.1 hn).2

theorem agree_on_sdiff_inf_off_le_off : agreeOn (I' \ I) ⊓ agreeOff I' ≤ agreeOff I := fun _ _ hw =>
  agree_off_iff.2 fun n hn => if hn' : n ∈ I' then agree_on_iff.1 hw.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
    else agree_off_iff.1 hw.2 n hn'

theorem mono8 {x : PartitionPath N} (hx : x.AdaptedTo I) (h : I ⊆ I') : x.AdaptedTo I' :=
  { hx with
    pos t ht := (agree_on_antitone h).trans (hx.pos t ht)
    neg t ht := by
      have e := hx.neg t ht
      have hoff : x t ≤ agreeOff I := e.trans_le inf_le_right
      refine le_antisymm (le_inf le_sup_left (hoff.trans (agree_off_mono h)))
        ((le_inf ?_ ?_).trans_eq e.symm)
      · exact inf_le_left.trans (sup_le_sup_left (agree_on_antitone h) _)
      · exact (inf_le_inf_right _ (sup_le (hoff.trans agree_off_le_agree_on_sdiff)
          (agree_on_antitone Finset.sdiff_subset))).trans agree_on_sdiff_inf_off_le_off }

omit [DecidableEq N] in
theorem renaming_mono {g : Equiv.Perm (Config N)} (hg : Renaming g I) (h : I ⊆ I') :
    Renaming g I' :=
  ⟨fun ω => agree_off_mono h (hg.1 ω), fun ω ω' hw => agree_on_iff.2 fun n hn =>
    (em (n ∈ I)).elim (fun hI => agree_on_iff.1 (hg.2 ω ω' (agree_on_antitone h hw)) n hI) fun hI =>
    (agree_off_iff.1 (hg.1 ω) n hI).trans ((agree_on_iff.1 hw n hn).trans (agree_off_iff.1 (hg.1 ω') n hI).symm)⟩

omit [DecidableEq N] in
theorem move_iff {g : Equiv.Perm (Config N)} {Y : ConfigPartition N} {a b : Config N} :
    ConfigPartition.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem move_symm_move (g : Equiv.Perm (Config N)) (Y : ConfigPartition N) :
    ConfigPartition.move g.symm (ConfigPartition.move g Y) = Y :=
  Setoid.ext fun _ _ => by simp [move_iff]

omit [DecidableEq N] in
theorem monotone_move (g : Equiv.Perm (Config N)) : Monotone (ConfigPartition.move g) :=
  fun _ _ h _ _ hab => h hab

def moveOrderIso (g : Equiv.Perm (Config N)) : ConfigPartition N ≃o ConfigPartition N :=
  Equiv.toOrderIso ⟨ConfigPartition.move g, ConfigPartition.move g.symm, move_symm_move g, move_symm_move g.symm⟩
    (monotone_move g) (monotone_move g.symm)

omit [DecidableEq N] in
theorem move_order_iso_agree_on {g : Equiv.Perm (Config N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    moveOrderIso g (agreeOn I) = agreeOn I :=
  Setoid.ext fun a b => ⟨fun h => by simpa using hg.2 (g.symm a) (g.symm b) h, hg'.2 a b⟩

omit [DecidableEq N] in
theorem move_order_iso_agree_off {g : Equiv.Perm (Config N)} (hg' : Renaming g.symm I) :
    moveOrderIso g (agreeOff I) = agreeOff I :=
  Setoid.ext fun a b => ⟨fun h => Eq.trans (hg'.1 a).symm (Eq.trans h (hg'.1 b)),
    fun h => Eq.trans (hg'.1 a) (Eq.trans h (hg'.1 b).symm)⟩

omit [DecidableEq N] in
theorem adapted_move {x : PartitionPath N} (hx : x.AdaptedTo I) {g : Equiv.Perm (Config N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).AdaptedTo I where
  mono := (monotone_move g).comp hx.mono
  finite := (hx.finite.image _).subset (Set.range_comp (ConfigPartition.move g) x).le
  left t := (hx.left t).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => congrArg (ConfigPartition.move g) (h s hs)⟩
  low := hx.low.imp fun _ ht => (congrArg (moveOrderIso g) ht).trans (moveOrderIso g).map_bot
  high := hx.high.imp fun _ ht => (congrArg (moveOrderIso g) ht).trans (moveOrderIso g).map_top
  pos t ht := (move_order_iso_agree_on hg hg').symm.le.trans ((moveOrderIso g).monotone (hx.pos t ht))
  neg t ht := by
    have e := congrArg (moveOrderIso g) (hx.neg t ht)
    simp only [PartitionPath.joinAt, OrderIso.map_inf, OrderIso.map_sup, move_order_iso_agree_on hg hg',
      move_order_iso_agree_off hg'] at e
    exact e

theorem is_adapted_move {x : PartitionPath N} (hx : x.IsFinitelyAdapted) {g : Equiv.Perm (Config N)} (hg : IsLocalRenaming g)
    (hg' : IsLocalRenaming g.symm) : (x.move g).IsFinitelyAdapted := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨J, hJ⟩ := hg
  obtain ⟨K, hK⟩ := hg'
  refine ⟨I ∪ J ∪ K, adapted_move (mono8 hI ?_) (renaming_mono hJ ?_) (renaming_mono hK ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem agree_on_empty : agreeOn (∅ : Finset N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => agree_on_iff.2 fun n hn => by simp at hn

omit [DecidableEq N] in
theorem agree_off_empty : agreeOff (∅ : Finset N) = ⊥ :=
  eq_bot_iff.2 fun _ _ h => funext fun n => agree_off_iff.1 h n (by simp)

omit [DecidableEq N] in
theorem top_path_apply (t : ℝ) : (PartitionPath.zeroPath : PartitionPath N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [PartitionPath.zeroPath, PartitionPath.F]

omit [DecidableEq N] in
theorem topPath_adapted : (PartitionPath.zeroPath : PartitionPath N).AdaptedTo ∅ where
  mono s t hst := by
    rw [top_path_apply, top_path_apply]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; linarith)
  finite := (Set.toFinite ({⊥, ⊤} : Set (ConfigPartition N))).subset
    (Set.range_subset_iff.2 fun t => by rw [top_path_apply]; split_ifs <;> simp)
  left t := by
    by_cases ht : t ≤ 0
    · exact ⟨1, one_pos, fun s hs => by simp [top_path_apply, hs.2.trans ht, ht]⟩
    · exact ⟨t, not_le.1 ht, fun s hs => by simp [top_path_apply, ht, show ¬s ≤ 0 by linarith [hs.1]]⟩
  low := ⟨0, by simp [top_path_apply]⟩
  high := ⟨1, by simp [top_path_apply]⟩
  pos t ht := by simp [ConfigPartition.DependsOnlyOn, top_path_apply, not_le.2 ht]
  neg t ht := by simp [PartitionPath.joinAt, top_path_apply, ht, agree_off_empty]

end PartitionPathRenaming
end AuxiliaryTheory
