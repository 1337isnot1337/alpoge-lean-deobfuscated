/- Reading edition
Uses entropy superlevel sets and quantile additivity to decompose the image of an adapted
chain into its scaled first layer and shifted remainder.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportC
public import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace AuxiliaryTheory.DyadicApproximation
open MetricCone PartitionPath
set_option warn.classDefReducibility false

variable {N : Type} [SizedIndex N] [DecidableEq N] {I : Finset N} {x y w : PartitionPath N}

omit [DecidableEq N] in
theorem join_at_of_pos (h : x.Adapted2 I) {t : ℝ} (ht : 0 < t) : x.joinAt I t = x t := sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem join_at_of_nonpos (hx : x.ImportedChain) {t : ℝ} (ht : t ≤ 0) : x.joinAt I t = agreeOn I := by
  rw [PartitionPath.joinAt, hx.2 t ht, bot_sup_eq]

theorem agreeOn_inf_agreeOff_eq_bot (I : Finset N) : agreeOn I ⊓ agreeOff I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n =>
    if hn : n ∈ I then PartitionPathRenaming.agree_on_iff.1 e.1 n hn else PartitionPathRenaming.agree_off_iff.1 e.2 n hn

def cut2 (φ : ℝ → CoordIndex N) : PartitionPath N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem cut_out_in_weight_of_pos (φ : ℝ → CoordIndex N) {t : ℝ} (ht : 0 < t) : cut2 φ t = φ t := ite_eq_right ht.not_ge

theorem cut_out_chain_and_adapted {φ : ℝ → CoordIndex N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).On2 I) : (cut2 φ).ImportedChain ∧ (cut2 φ).Adapted2 I := by
  have neg : ∀ t ≤ 0, cut2 φ t = ⊥ := fun t ht => ite_eq_left ht
  suffices h : (cut2 φ).Adapted2 I from ⟨⟨⟨I, h⟩, neg⟩, h⟩
  refine ⟨fun s t hst => ?_, (fin.insert ⊥).subset ?_, fun t => ?_, ⟨0, neg 0 le_rfl⟩, ?_,
    fun t ht => by rw [cut_out_in_weight_of_pos φ ht]; exact pos t ht, fun t ht => ?_⟩
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]; exact bot_le
    · rw [cut_out_in_weight_of_pos φ hs, cut_out_in_weight_of_pos φ (hs.trans_le hst)]; exact mono hst
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (neg t ht)
    · exact Or.inr ⟨t, (cut_out_in_weight_of_pos φ ht).symm⟩
  · rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · obtain ⟨ε, hε, h⟩ := left t
      refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
      have h₁ := min_le_left ε t
      have h₂ := min_le_right ε t
      rw [cut_out_in_weight_of_pos φ ht, cut_out_in_weight_of_pos φ (by linarith [hs.1]), h s ⟨by linarith [hs.1], hs.2⟩]
  · obtain ⟨t, ht⟩ := high
    refine ⟨max t 1, ?_⟩
    rw [cut_out_in_weight_of_pos φ (lt_max_of_lt_right one_pos)]
    exact top_le_iff.1 (ht.ge.trans (mono (le_max_left _ _)))
  · rw [PartitionPath.joinAt, neg t ht, bot_sup_eq, agreeOn_inf_agreeOff_eq_bot]

def four_point_height_bound (I : Finset N) (x : PartitionPath N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ partitionEntropy I (x t)}

theorem entropy_superlevel_le_top_time (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ four_point_height_bound I x r) : t ≤ T := by
  by_contra hlt
  have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h (not_le.1 hlt).le))
  have h₂ := ht.2
  rw [this, entropy_top] at h₂
  exact absurd hr h₂.not_gt

theorem entropy_superlevel_bdd_above (h : x.Adapted2 I) {r : ℝ} (hr : 0 < r) : BddAbove (four_point_height_bound I x r) :=
  let ⟨T, hT⟩ := h.high
  ⟨T, fun _ ht => entropy_superlevel_le_top_time h.mono hT hr ht⟩

theorem entropy_superlevel_sup_nonneg (r : ℝ) : 0 ≤ sSup (four_point_height_bound I x r) := Real.sSup_nonneg fun _ ht => ht.1.le

theorem clamped_floor_eq_of_no_mismatch (hx : x.ImportedChain) (h : x.Adapted2 I) {r : ℝ} (hr : 0 < r) : x.importedProjectiveLevelBound I r = sSup (four_point_height_bound I x r) := by
  rw [PartitionPath.importedProjectiveLevelBound]
  rcases le_or_gt r (partitionEntropy I (agreeOn I)) with hle | hgt
  · have hLevelSet : {t | r ≤ partitionEntropy I (x.joinAt I t)} = Set.Iic 0 ∪ four_point_height_bound I x r := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [join_at_of_nonpos hx ht, hle, ht]
      · simp [join_at_of_pos h ht, four_point_height_bound, ht]
    rw [hLevelSet]
    rcases (four_point_height_bound I x r).eq_empty_or_nonempty with he | hNonzero
    · simp [he]
    · rw [csSup_union bddAbove_Iic Set.nonempty_Iic (entropy_superlevel_bdd_above h hr) hNonzero, csSup_Iic]
      exact max_eq_right (entropy_superlevel_sup_nonneg r)
  · congr 1
    ext t
    have h₁ : partitionEntropy I (x.joinAt I t) < r := (entropy_antitone I le_sup_right).trans_lt hgt
    refine iff_of_false h₁.not_ge fun ht => ?_
    rw [join_at_of_pos h ht.1] at h₁
    exact h₁.not_ge ht.2

theorem quantile_scale (x : PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.scale_transfer_props ξ).importedProjectiveLevelBound I r = ξ * x.importedProjectiveLevelBound I r := by
  rw [PartitionPath.importedProjectiveLevelBound, PartitionPath.importedProjectiveLevelBound, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem map_add_of_quantile_add (m : PointModel N) (hw : w.ImportedChain) (hx : x.ImportedChain) (hy : y.ImportedChain) (hIncl : Comparable3 I w x)
    (copyTailWeight : Comparable3 I w y) (hxSpec2 : Comparable3 I x y)
    (h : ∀ r, 0 < r → w.importedProjectiveLevelBound I r = x.importedProjectiveLevelBound I r + y.importedProjectiveLevelBound I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, one, two⟩ := GaussianStepIntersections.normalized_model_identities m.mass admissible_chain_closure m.normal
  have key : ∀ {x y : PartitionPath N}, x.ImportedChain → y.ImportedChain → Comparable3 I w x → Comparable3 I x y →
      (∀ r, 0 < r → w.importedProjectiveLevelBound I r = x.importedProjectiveLevelBound I r + y.importedProjectiveLevelBound I r) →
      dist (m.F w) ((2 : ℝ≥0) • m.F x) = dist (m.F x) (m.F y) := by
    intro x y hx hy hIncl hxSpec2 h
    have two_pos : (0 : ℝ) < (2 : ℝ≥0) := by norm_num
    have two_mul_dist_le_of_geodesics := (hIncl.scale_transfer_props one_pos two_pos).1
    rw [PartitionPath.scale_one] at two_mul_dist_le_of_geodesics
    rw [← (one x hx).2.2.2 2 two_ne_zero, (two I _ _ hw (admissible_chain_closure.scale hx two_pos) two_mul_dist_le_of_geodesics).2.1,
      (two I _ _ hx hy hxSpec2).2.1, quantileDist, quantileDist]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (entropy_nonneg2 _ _)] at hr
    rw [quantile_scale x two_pos, h r hr.1]
    push_cast
    ring
  refine MetricCone.eq_box_of_dist_double (key hx hy hIncl hxSpec2 h) ?_
  rw [key hy hx copyTailWeight hxSpec2.symm fun r hr => by rw [h r hr, add_comm], dist_comm]

omit [DecidableEq N] in
theorem comparable_of_common_monotone_range (hw : Monotone w) (hx : x.ImportedChain) (hy : y.ImportedChain) (hxAdapted : x.Adapted2 I) (hyAdapted : y.Adapted2 I)
    (firstLayerVolume : ∀ t, 0 < t → ∃ s, x t = w s) (hy3 : ∀ t, 0 < t → ∃ s, y t = w s) : Comparable3 I x y := by
  refine ⟨hxAdapted, hyAdapted, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [join_at_of_nonpos hx hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [join_at_of_nonpos hy ht]; exact Or.inr le_sup_right
  obtain ⟨s', hs'⟩ := firstLayerVolume s hs
  obtain ⟨t', ht'⟩ := hy3 t ht
  rw [join_at_of_pos hxAdapted hs, join_at_of_pos hyAdapted ht, hs', ht']
  exact (le_total s' t').imp (fun h => hw h) fun h => hw h

def combined_hypotheses (a : ℝ) (x : PartitionPath N) : PartitionPath N := cut2 fun t => x (t + a)

theorem tail_chain_and_adapted (h : x.Adapted2 I) {a : ℝ} (ha : 0 ≤ a) : (combined_hypotheses a x).ImportedChain ∧ (combined_hypotheses a x).Adapted2 I := by
  refine cut_out_chain_and_adapted (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_) ?_
    fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t - a, by simpa using ht⟩

omit [DecidableEq N] in
theorem scaled_unit_step_apply_of_pos (Y : CoordIndex N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (PartitionPath.F Y).scale_transfer_props a t = if t ≤ a then Y else ⊤ := by
  simp only [PartitionPath.scale_transfer_props, PartitionPath.F, (div_pos ht ha).not_ge, ite_false, div_le_one ha]

theorem entropy_superlevel_sup_first_tail (h : x.Adapted2 I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (four_point_height_bound I x r) = sSup (four_point_height_bound I ((PartitionPath.F (x a)).scale_transfer_props a) r) + sSup (four_point_height_bound I (combined_hypotheses a x) r) := by
  have hMemShift : ∀ t, t ∈ four_point_height_bound I (combined_hypotheses a x) r ↔ 0 < t ∧ r ≤ partitionEntropy I (x (t + a)) := fun t =>
    and_congr_right fun ht => by rw [combined_hypotheses, cut_out_in_weight_of_pos _ ht]
  have hLevelMem : ∀ t, t ∈ four_point_height_bound I ((PartitionPath.F (x a)).scale_transfer_props a) r ↔ (0 < t ∧ t ≤ a) ∧ r ≤ partitionEntropy I (x a) := by
    intro t
    rw [and_assoc]
    refine and_congr_right fun ht => ?_
    rw [scaled_unit_step_apply_of_pos _ ha ht]
    split_ifs with hPowAux4
    · simp [hPowAux4]
    · simp [hPowAux4, entropy_top, hr]
  rcases le_or_gt r (partitionEntropy I (x a)) with hle | hgt
  · have head : four_point_height_bound I ((PartitionPath.F (x a)).scale_transfer_props a) r = Set.Ioc 0 a := by
      ext t; simp [hLevelMem, hle]
    have ha' : a ∈ four_point_height_bound I x r := ⟨ha, hle⟩
    rw [head, csSup_Ioc ha]
    refine le_antisymm (csSup_le ⟨a, ha'⟩ fun t ht => ?_) ?_
    · rcases le_or_gt t a with hPowAux4 | hPowAux4
      · linarith [entropy_superlevel_sup_nonneg (I := I) (x := combined_hypotheses a x) r]
      · have : t - a ∈ four_point_height_bound I (combined_hypotheses a x) r := (hMemShift _).2 ⟨by linarith, by simpa using ht.2⟩
        linarith [le_csSup (entropy_superlevel_bdd_above (tail_chain_and_adapted h ha.le).2 hr) this]
    · have bdd := entropy_superlevel_bdd_above h hr
      refine add_le_of_le_sub_left (Real.sSup_le (fun t ht => ?_) (sub_nonneg.2 (le_csSup bdd ha')))
      rw [hMemShift] at ht
      exact le_sub_iff_add_le.2 (le_csSup bdd ⟨by linarith [ht.1], ht.2⟩)
  · have small : ∀ t, 0 < t → partitionEntropy I (x t) < r := fun t ht => by
      rcases le_or_gt t a with hPowAux4 | hPowAux4
      · rwa [first t ht hPowAux4]
      · exact (entropy_antitone I (h.mono hPowAux4.le)).trans_lt hgt
    have e₁ : four_point_height_bound I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => (small t ht.1).not_ge ht.2
    have e₂ : four_point_height_bound I ((PartitionPath.F (x a)).scale_transfer_props a) r = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hgt.not_ge ((hLevelMem t).1 ht).2
    have e₃ : four_point_height_bound I (combined_hypotheses a x) r = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (small (t + a) (by linarith [ht.1])).not_ge ((hMemShift t).1 ht).2
    simp [e₁, e₂, e₃]

theorem map_eq_scaled_first_add_tail (m : PointModel N) (hx : x.ImportedChain) (h : x.Adapted2 I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (PartitionPath.F (x a))) ⊞₂ m.F (combined_hypotheses a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY := h.pos a ha'
  have head : ((PartitionPath.F (x a)).scale_transfer_props a).ImportedChain := admissible_chain_closure.scale (admissible_F hY) ha'
  have hScaledSupport := (supported_F hY).scale_transfer_props ha'
  obtain ⟨tail, hTail2⟩ := tail_chain_and_adapted h ha'.le
  have v₀ : ∀ t, 0 < t → ∃ s, x t = x s := fun t _ => ⟨t, rfl⟩
  have v₁ : ∀ t, 0 < t → ∃ s, (PartitionPath.F (x a)).scale_transfer_props a t = x s := fun t ht => by
    rw [scaled_unit_step_apply_of_pos _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, h.high.imp fun _ e => e.symm]
  have v₂ : ∀ t, 0 < t → ∃ s, combined_hypotheses a x t = x s := fun t ht => ⟨t + a, cut_out_in_weight_of_pos _ ht⟩
  rw [← ((GaussianStepIntersections.normalized_model_identities m.mass admissible_chain_closure m.normal).2.1 _ (admissible_F hY)).2.2.2 a ha.ne']
  refine map_add_of_quantile_add m hx head tail (comparable_of_common_monotone_range h.mono hx head h hScaledSupport v₀ v₁)
    (comparable_of_common_monotone_range h.mono hx tail h hTail2 v₀ v₂)
    (comparable_of_common_monotone_range h.mono head tail hScaledSupport hTail2 v₁ v₂) fun r hr => ?_
  rw [clamped_floor_eq_of_no_mismatch hx h hr, clamped_floor_eq_of_no_mismatch head hScaledSupport hr, clamped_floor_eq_of_no_mismatch tail hTail2 hr, entropy_superlevel_sup_first_tail h ha' first hr]

end AuxiliaryTheory.DyadicApproximation
