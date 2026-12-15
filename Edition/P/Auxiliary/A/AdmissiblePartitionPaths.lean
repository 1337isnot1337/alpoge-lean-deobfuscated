/- Reading edition
Establishes closure properties of admissible partition paths under inverse renamings,
larger index sets, positive scaling, shifting, additions and moves. Also proves the
quantile inner product of a path with itself is nonnegative.
-/

module

public import P.Auxiliary.P.PartitionPathFiltrationModels
public import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation.IntersectionBounds2
variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex}

theorem renaming_symm {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) : Renaming g.symm I := by
  classical
  have hoff (ω : Config BinaryIndex) n (hn : n ∉ I) : g.symm ω n = ω n := by
    simpa using (PartitionPathRenaming.agree_off_iff.1 (hg.1 (g.symm ω)) n hn).symm
  refine ⟨fun ω => PartitionPathRenaming.agree_off_iff.2 fun n hn => hoff ω n hn,
    fun ω ω' h => PartitionPathRenaming.agree_on_iff.2 fun n hn => ?_⟩
  let η : Config BinaryIndex := fun m => if m ∈ I then g.symm ω' m else g.symm ω m
  have hη : g η = ω := funext fun m => by
    by_cases hm : m ∈ I
    · have h1 := PartitionPathRenaming.agree_on_iff.1 (hg.2 η (g.symm ω')
        (PartitionPathRenaming.agree_on_iff.2 fun k hk => by simp [η, hk])) m hm
      rw [h1, Equiv.apply_symm_apply, PartitionPathRenaming.agree_on_iff.1 h m hm]
    · rw [PartitionPathRenaming.agree_off_iff.1 (hg.1 η) m hm]
      simp [η, hm, hoff ω m hm]
  rw [← show η = g.symm ω by simp [← hη]]
  simp [η, hn]

theorem admissible_of_step_conditions (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → CoordIndex.On2 (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : IsAdmissible I x := by
  have hon : x.Adapted2 I := by
    refine ⟨mono, finite, fun t => ?_, ⟨0, neg 0 le_rfl⟩, high, pos, fun t ht => ?_⟩
    · rcases lt_or_ge 0 t with ht | ht
      · exact left t ht
      · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · classical
      refine (neg t ht).trans (le_antisymm bot_le fun a b hab => ?_)
      rw [PartitionPath.joinAt, neg t ht, bot_sup_eq, Setoid.inf_iff_and, PartitionPathRenaming.agree_on_iff, PartitionPathRenaming.agree_off_iff] at hab
      rw [Setoid.bot_def]
      exact funext fun n => if hn : n ∈ I then hab.1 n hn else hab.2 n hn
  exact ⟨⟨⟨I, hon⟩, neg⟩, hon⟩

theorem admissible_mono (h : IsAdmissible I x) (hI : I ⊆ I') : IsAdmissible I' x := ⟨h.1, PartitionPathRenaming.mono8 h.2 hI⟩

theorem adapted_chain_top_path (I : Finset BinaryIndex) : IsAdmissible I PartitionPath.topPath :=
  ⟨⟨⟨∅, PartitionPathRenaming.topPath_adapted⟩, fun t ht => by simp [PartitionPathRenaming.top_path_apply, ht]⟩,
    PartitionPathRenaming.mono8 PartitionPathRenaming.topPath_adapted (Finset.empty_subset I)⟩

theorem admissible_scale_of_pos (h : IsAdmissible I x) {y : ℝ} (hy : 0 < y) : IsAdmissible I (x.scale_transfer_props y) := by
  refine admissible_of_step_conditions (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (Set.range_comp_subset_range (· / y) x)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy))
    (fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le))
  · obtain ⟨ε, hε, hc⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => hc _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [sub_lt_comm, ← sub_div, div_lt_iff₀ hy]
    linarith [hs.1]
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by simp [PartitionPath.scale_transfer_props, hy.ne', ht]⟩

theorem scaled_path_zero (x : PartitionPath BinaryIndex) : shift3 x 0 = PartitionPath.topPath := by simp [shift3]

theorem admissible_shift (h : IsAdmissible I x) (y : ℝ) : IsAdmissible I (shift3 x y) := by
  unfold shift3; split_ifs with hy
  exacts [adapted_chain_top_path I, admissible_scale_of_pos h (not_le.1 hy)]

theorem importedChain_shift (h : x.ImportedChain) (y : ℝ) : (shift3 x y).ImportedChain :=
  let ⟨_, hI⟩ := h.1; (admissible_shift ⟨h, hI⟩ y).1

private theorem admissible_add_same_support (h : IsAdmissible I x) (h' : IsAdmissible I x') : IsAdmissible I (x.add x') := by
  have e : x.add x' = fun t => x t ⊓ x' t := funext fun t => by
    unfold PartitionPath.add; split_ifs with ht
    exacts [by simp [h.1.2 t ht, h'.1.2 t ht], rfl]
  rw [e]
  refine admissible_of_step_conditions (fun s t hst => inf_le_inf (h.2.mono hst) (h'.2.mono hst))
    ((h.2.finite.image2 (· ⊓ ·) h'.2.finite).subset ?_) (fun t _ => ?_) ?_
    (fun t ht => le_inf (h.2.pos t ht) (h'.2.pos t ht))
    (fun t ht => by simp [h.1.2 t ht, h'.1.2 t ht])
  · rintro _ ⟨t, rfl⟩; exact Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩
  · obtain ⟨a, ha, hc⟩ := h.2.left t
    obtain ⟨b, hb, hc'⟩ := h'.2.left t
    refine ⟨min a b, lt_min ha hb, fun s hs => ?_⟩
    simp only [hc s ⟨by linarith [hs.1, min_le_left a b], hs.2⟩,
      hc' s ⟨by linarith [hs.1, min_le_right a b], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    exact ⟨max a b, eq_top_iff.2 (le_inf (ha.symm.trans_le (h.2.mono (le_max_left a b)))
      (hb.symm.trans_le (h'.2.mono (le_max_right a b))))⟩

theorem admissible_add_union (h : IsAdmissible I x) (h' : IsAdmissible I' x') : IsAdmissible (I ∪ I') (x.add x') :=
  admissible_add_same_support (admissible_mono h Finset.subset_union_left) (admissible_mono h' Finset.subset_union_right)

theorem admissible_move (h : IsAdmissible I x) {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) :
    IsAdmissible I (x.move g) := by
  have hon := PartitionPathRenaming.adapted_move h.2 hg (renaming_symm hg)
  refine ⟨⟨⟨I, hon⟩, fun t ht => ?_⟩, hon⟩
  show PartitionPathRenaming.moveOrderIso g (x t) = ⊥
  rw [h.1.2 t ht, map_bot]

theorem add_topPath_and_topPath_add (x : PartitionPath BinaryIndex) : x.add PartitionPath.topPath = x ∧ PartitionPath.topPath.add x = x := by
  constructor <;> funext t <;> unfold PartitionPath.add <;> split_ifs <;> simp [PartitionPathRenaming.top_path_apply, *]

theorem move_top_path (g : Equiv.Perm (Config BinaryIndex)) : (PartitionPath.topPath : PartitionPath BinaryIndex).move g = PartitionPath.topPath := by
  funext t
  show PartitionPathRenaming.moveOrderIso g _ = _
  rw [PartitionPathRenaming.top_path_apply]
  split_ifs <;> simp

theorem shift_move (x : PartitionPath BinaryIndex) (g : Equiv.Perm (Config BinaryIndex)) (y : ℝ) :
    shift3 (x.move g) y = (shift3 x y).move g := by
  unfold shift3; split_ifs
  exacts [(move_top_path g).symm, rfl]

theorem shift_add2 (x x' : PartitionPath BinaryIndex) (y : ℝ) : shift3 (x.add x') y = (shift3 x y).add (shift3 x' y) := by
  unfold shift3; split_ifs with hy
  · exact (add_topPath_and_topPath_add _).1.symm
  · funext t
    simp [PartitionPath.add, PartitionPath.scale_transfer_props, div_le_iff₀ (not_le.1 hy)]

theorem compatible_self (h : x.Adapted2 I) : PartitionPath.Comparable3 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun hst => sup_le_sup_right (h.mono hst) _)
    (fun hLe => sup_le_sup_right (h.mono hLe) _)⟩

theorem quantile_inner_self_nonneg (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : 0 ≤ PartitionPath.quantileInner I x x := by
  refine intervalIntegral.integral_nonneg (Finset.expect_nonneg fun a _ => ?_)
    fun _ _ => mul_self_nonneg _
  exact neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

end AuxiliaryTheory.PlanarValuation.IntersectionBounds2
