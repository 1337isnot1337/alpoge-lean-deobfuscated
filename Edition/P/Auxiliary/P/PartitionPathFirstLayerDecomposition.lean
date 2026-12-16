/- Reading edition
For a PointModel m and adapted chain x constant on (0, a] (a > 0), uses entropy
superlevels and quantile additivity to split m.F x as a • m.F (F (x a)) ⊞₂ tail.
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
theorem join_at_of_pos (h : x.AdaptedTo I) {t : ℝ} (ht : 0 < t) : x.joinAt I t = x t := sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem join_at_of_nonpos (hx : x.IsPosAdapted) {t : ℝ} (ht : t ≤ 0) : x.joinAt I t = agreeOn I := by
  rw [PartitionPath.joinAt, hx.2 t ht, bot_sup_eq]

theorem agreeOn_inf_agreeOff (I : Finset N) : agreeOn I ⊓ agreeOff I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n =>
    if hn : n ∈ I then PartitionPathRenaming.agree_on_iff.1 e.1 n hn else PartitionPathRenaming.agree_off_iff.1 e.2 n hn

def cut2 (φ : ℝ → ConfigPartition N) : PartitionPath N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem cut2_of_pos (φ : ℝ → ConfigPartition N) {t : ℝ} (ht : 0 < t) : cut2 φ t = φ t := ite_eq_right ht.not_ge

theorem cut_out_chain_and_adapted {φ : ℝ → ConfigPartition N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).DependsOnlyOn I) : (cut2 φ).IsPosAdapted ∧ (cut2 φ).AdaptedTo I := by
  have neg : ∀ t ≤ 0, cut2 φ t = ⊥ := fun t ht => ite_eq_left ht
  suffices h : (cut2 φ).AdaptedTo I from ⟨⟨⟨I, h⟩, neg⟩, h⟩
  refine ⟨fun s t hst => ?_, (fin.insert ⊥).subset ?_, fun t => ?_, ⟨0, neg 0 le_rfl⟩, ?_,
    fun t ht => by rw [cut2_of_pos φ ht]; exact pos t ht, fun t ht => ?_⟩
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]; exact bot_le
    · rw [cut2_of_pos φ hs, cut2_of_pos φ (hs.trans_le hst)]; exact mono hst
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (neg t ht)
    · exact Or.inr ⟨t, (cut2_of_pos φ ht).symm⟩
  · rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · obtain ⟨ε, hε, h⟩ := left t
      refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
      have h₁ := min_le_left ε t
      have h₂ := min_le_right ε t
      rw [cut2_of_pos φ ht, cut2_of_pos φ (by linarith [hs.1]), h s ⟨by linarith [hs.1], hs.2⟩]
  · obtain ⟨t, ht⟩ := high
    refine ⟨max t 1, ?_⟩
    rw [cut2_of_pos φ (lt_max_of_lt_right one_pos)]
    exact top_le_iff.1 (ht.ge.trans (mono (le_max_left _ _)))
  · rw [PartitionPath.joinAt, neg t ht, bot_sup_eq, agreeOn_inf_agreeOff]

def entropySuperlevel (I : Finset N) (x : PartitionPath N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ partitionEntropy I (x t)}

theorem entropy_superlevel_le_top_time (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ entropySuperlevel I x r) : t ≤ T := by
  by_contra hlt
  have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h (not_le.1 hlt).le))
  have h₂ := ht.2
  rw [this, entropy_top] at h₂
  exact absurd hr h₂.not_gt

theorem entropy_superlevel_bdd_above (h : x.AdaptedTo I) {r : ℝ} (hr : 0 < r) : BddAbove (entropySuperlevel I x r) :=
  let ⟨T, hT⟩ := h.high
  ⟨T, fun _ ht => entropy_superlevel_le_top_time h.mono hT hr ht⟩

theorem entropy_superlevel_sup_nonneg (r : ℝ) : 0 ≤ sSup (entropySuperlevel I x r) := Real.sSup_nonneg fun _ ht => ht.1.le

theorem eq_sSup_of_adapted (hx : x.IsPosAdapted) (h : x.AdaptedTo I) {r : ℝ} (hr : 0 < r) : x.entropyQuantile I r = sSup (entropySuperlevel I x r) := by
  rw [PartitionPath.entropyQuantile]
  rcases le_or_gt r (partitionEntropy I (agreeOn I)) with hle | hgt
  · have hLevelSetEqUnion : {t | r ≤ partitionEntropy I (x.joinAt I t)} = Set.Iic 0 ∪ entropySuperlevel I x r := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [join_at_of_nonpos hx ht, hle, ht]
      · simp [join_at_of_pos h ht, entropySuperlevel, ht]
    rw [hLevelSetEqUnion]
    rcases (entropySuperlevel I x r).eq_empty_or_nonempty with he | hNonempty
    · simp [he]
    · rw [csSup_union bddAbove_Iic Set.nonempty_Iic (entropy_superlevel_bdd_above h hr) hNonempty, csSup_Iic]
      exact max_eq_right (entropy_superlevel_sup_nonneg r)
  · congr 1
    ext t
    have h₁ : partitionEntropy I (x.joinAt I t) < r := (entropy_antitone I le_sup_right).trans_lt hgt
    refine iff_of_false h₁.not_ge fun ht => ?_
    rw [join_at_of_pos h ht.1] at h₁
    exact h₁.not_ge ht.2

theorem quantile_scale (x : PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.rescaleTime ξ).entropyQuantile I r = ξ * x.entropyQuantile I r := by
  rw [PartitionPath.entropyQuantile, PartitionPath.entropyQuantile, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem map_add_of_quantile_add (m : PointModel N) (hw : w.IsPosAdapted) (hx : x.IsPosAdapted) (hy : y.IsPosAdapted) (hComparableWX : ComparableOn I w x)
    (hComparableWY : ComparableOn I w y) (hComparableXY : ComparableOn I x y)
    (h : ∀ r, 0 < r → w.entropyQuantile I r = x.entropyQuantile I r + y.entropyQuantile I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, one, two⟩ := GaussianStepIntersections.normalized_model_identities m.mass admissible_chain_closure m.normal
  have key : ∀ {x y : PartitionPath N}, x.IsPosAdapted → y.IsPosAdapted → ComparableOn I w x → ComparableOn I x y →
      (∀ r, 0 < r → w.entropyQuantile I r = x.entropyQuantile I r + y.entropyQuantile I r) →
      dist (m.F w) ((2 : ℝ≥0) • m.F x) = dist (m.F x) (m.F y) := by
    intro x y hx hy hComparableWX hComparableXY h
    have two_pos : (0 : ℝ) < (2 : ℝ≥0) := by norm_num
    have hPathSpec := (hComparableWX.rescaleTime one_pos two_pos).1
    rw [PartitionPath.scale_one] at hPathSpec
    rw [← (one x hx).2.2.2 2 two_ne_zero, (two I _ _ hw (admissible_chain_closure.scale hx two_pos) hPathSpec).2.1,
      (two I _ _ hx hy hComparableXY).2.1, quantileDist, quantileDist]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (entropy_nonneg2 _ _)] at hr
    rw [quantile_scale x two_pos, h r hr.1]
    push_cast
    ring
  refine MetricCone.eq_box_of_dist_double (key hx hy hComparableWX hComparableXY h) ?_
  rw [key hy hx hComparableWY hComparableXY.symm fun r hr => by rw [h r hr, add_comm], dist_comm]

omit [DecidableEq N] in
theorem comparable_of_common_monotone_range (hw : Monotone w) (hx : x.IsPosAdapted) (hy : y.IsPosAdapted) (hxAdapted : x.AdaptedTo I) (hyAdapted : y.AdaptedTo I)
    (hxInRange : ∀ t, 0 < t → ∃ s, x t = w s) (hyInRange : ∀ t, 0 < t → ∃ s, y t = w s) : ComparableOn I x y := by
  refine ⟨hxAdapted, hyAdapted, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [join_at_of_nonpos hx hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [join_at_of_nonpos hy ht]; exact Or.inr le_sup_right
  obtain ⟨s', hs'⟩ := hxInRange s hs
  obtain ⟨t', ht'⟩ := hyInRange t ht
  rw [join_at_of_pos hxAdapted hs, join_at_of_pos hyAdapted ht, hs', ht']
  exact (le_total s' t').imp (fun h => hw h) fun h => hw h

def shiftTail (a : ℝ) (x : PartitionPath N) : PartitionPath N := cut2 fun t => x (t + a)

theorem tail_chain_and_adapted (h : x.AdaptedTo I) {a : ℝ} (ha : 0 ≤ a) : (shiftTail a x).IsPosAdapted ∧ (shiftTail a x).AdaptedTo I := by
  refine cut_out_chain_and_adapted (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_) ?_
    fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t - a, by simpa using ht⟩

omit [DecidableEq N] in
theorem scaled_unit_step_apply_of_pos (Y : ConfigPartition N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (PartitionPath.F Y).rescaleTime a t = if t ≤ a then Y else ⊤ := by
  simp only [PartitionPath.rescaleTime, PartitionPath.F, (div_pos ht ha).not_ge, ite_false, div_le_one ha]

theorem entropy_superlevel_sup_first_tail (h : x.AdaptedTo I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (entropySuperlevel I x r) = sSup (entropySuperlevel I ((PartitionPath.F (x a)).rescaleTime a) r) + sSup (entropySuperlevel I (shiftTail a x) r) := by
  have hShiftedLevelMem : ∀ t, t ∈ entropySuperlevel I (shiftTail a x) r ↔ 0 < t ∧ r ≤ partitionEntropy I (x (t + a)) := fun t =>
    and_congr_right fun ht => by rw [shiftTail, cut2_of_pos _ ht]
  have hLevelMem : ∀ t, t ∈ entropySuperlevel I ((PartitionPath.F (x a)).rescaleTime a) r ↔ (0 < t ∧ t ≤ a) ∧ r ≤ partitionEntropy I (x a) := by
    intro t
    rw [and_assoc]
    refine and_congr_right fun ht => ?_
    rw [scaled_unit_step_apply_of_pos _ ha ht]
    split_ifs with hta
    · simp [hta]
    · simp [hta, entropy_top, hr]
  rcases le_or_gt r (partitionEntropy I (x a)) with hle | hgt
  · have head : entropySuperlevel I ((PartitionPath.F (x a)).rescaleTime a) r = Set.Ioc 0 a := by
      ext t; simp [hLevelMem, hle]
    have ha' : a ∈ entropySuperlevel I x r := ⟨ha, hle⟩
    rw [head, csSup_Ioc ha]
    refine le_antisymm (csSup_le ⟨a, ha'⟩ fun t ht => ?_) ?_
    · rcases le_or_gt t a with hta | hta
      · linarith [entropy_superlevel_sup_nonneg (I := I) (x := shiftTail a x) r]
      · have : t - a ∈ entropySuperlevel I (shiftTail a x) r := (hShiftedLevelMem _).2 ⟨by linarith, by simpa using ht.2⟩
        linarith [le_csSup (entropy_superlevel_bdd_above (tail_chain_and_adapted h ha.le).2 hr) this]
    · have bdd := entropy_superlevel_bdd_above h hr
      refine add_le_of_le_sub_left (Real.sSup_le (fun t ht => ?_) (sub_nonneg.2 (le_csSup bdd ha')))
      rw [hShiftedLevelMem] at ht
      exact le_sub_iff_add_le.2 (le_csSup bdd ⟨by linarith [ht.1], ht.2⟩)
  · have small : ∀ t, 0 < t → partitionEntropy I (x t) < r := fun t ht => by
      rcases le_or_gt t a with hta | hta
      · rwa [first t ht hta]
      · exact (entropy_antitone I (h.mono hta.le)).trans_lt hgt
    have e₁ : entropySuperlevel I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => (small t ht.1).not_ge ht.2
    have e₂ : entropySuperlevel I ((PartitionPath.F (x a)).rescaleTime a) r = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hgt.not_ge ((hLevelMem t).1 ht).2
    have e₃ : entropySuperlevel I (shiftTail a x) r = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (small (t + a) (by linarith [ht.1])).not_ge ((hShiftedLevelMem t).1 ht).2
    simp [e₁, e₂, e₃]

theorem map_eq_scaled_first_add_tail (m : PointModel N) (hx : x.IsPosAdapted) (h : x.AdaptedTo I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (PartitionPath.F (x a))) ⊞₂ m.F (shiftTail a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY := h.pos a ha'
  have head : ((PartitionPath.F (x a)).rescaleTime a).IsPosAdapted := admissible_chain_closure.scale (admissible_F hY) ha'
  have hScaledSupport := (supported_F hY).rescaleTime ha'
  obtain ⟨tail, hTail2⟩ := tail_chain_and_adapted h ha'.le
  have v₀ : ∀ t, 0 < t → ∃ s, x t = x s := fun t _ => ⟨t, rfl⟩
  have v₁ : ∀ t, 0 < t → ∃ s, (PartitionPath.F (x a)).rescaleTime a t = x s := fun t ht => by
    rw [scaled_unit_step_apply_of_pos _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, h.high.imp fun _ e => e.symm]
  have v₂ : ∀ t, 0 < t → ∃ s, shiftTail a x t = x s := fun t ht => ⟨t + a, cut2_of_pos _ ht⟩
  rw [← ((GaussianStepIntersections.normalized_model_identities m.mass admissible_chain_closure m.normal).2.1 _ (admissible_F hY)).2.2.2 a ha.ne']
  refine map_add_of_quantile_add m hx head tail (comparable_of_common_monotone_range h.mono hx head h hScaledSupport v₀ v₁)
    (comparable_of_common_monotone_range h.mono hx tail h hTail2 v₀ v₂)
    (comparable_of_common_monotone_range h.mono head tail hScaledSupport hTail2 v₁ v₂) fun r hr => ?_
  rw [eq_sSup_of_adapted hx h hr, eq_sSup_of_adapted head hScaledSupport hr, eq_sSup_of_adapted tail hTail2 hr, entropy_superlevel_sup_first_tail h ha' first hr]

end AuxiliaryTheory.DyadicApproximation
