/- Reading edition
Cuts partition-valued paths at zero, characterizes adapted paths, expresses projective
levels as suprema of superlevel sets, and splits a path with a constant initial segment
into a scaled constant piece plus a shifted remainder.
-/

module
public import P.Analytic.S.SingleModuleReexportC
public import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace AuxiliaryTheory.BinaryEncoding
open MetricCone PartitionPath
set_option warn.classDefReducibility false

variable {N : Type} [SizedIndex N] [DecidableEq N] {I : Finset N} {x y w : PartitionPath N}

omit [DecidableEq N] in
theorem join_at_of_pos (h : x.Adapted2 I) {t : ℝ} (ht : 0 < t) : x.joinAt I t = x t := by
  rw [PartitionPath.joinAt]; exact sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem join_at_of_nonpos (hx : x.ImportedChain) {t : ℝ} (ht : t ≤ 0) : x.joinAt I t = agreeOn I := by
  rw [PartitionPath.joinAt, hx.2 t ht, bot_sup_eq]

theorem agreeOn_inf_agreeOff (I : Finset N) : agreeOn I ⊓ agreeOff I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [PartitionPathRenaming.agree_on_iff.1 e.1 n hn, PartitionPathRenaming.agree_off_iff.1 e.2 n hn]

def cut2 (φ : ℝ → CoordIndex N) : PartitionPath N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem cut_out_in_weight_of_pos (φ : ℝ → CoordIndex N) {t : ℝ} (ht : 0 < t) : cut2 φ t = φ t := by simp [cut2, ht.not_ge]

theorem cut_out_chain_and_adapted {φ : ℝ → CoordIndex N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).On2 I) : (cut2 φ).ImportedChain ∧ (cut2 φ).Adapted2 I := by
  have neg : ∀ t, t ≤ 0 → cut2 φ t = ⊥ := fun t ht => by simp [cut2, ht]
  obtain ⟨T, hT⟩ := high
  have on : (cut2 φ).Adapted2 I :=
    { mono := fun s t hst => by
        unfold cut2
        split_ifs <;> first | exact bot_le | exact mono hst | linarith
      finite := (fin.insert ⊥).subset <| Set.range_subset_iff.2 fun t => by
        unfold cut2
        split_ifs
        exacts [.inl rfl, .inr ⟨t, rfl⟩]
      left := fun t => by
        obtain ⟨ε, hε, e⟩ := left t
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨ε, hε, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
        rw [cut_out_in_weight_of_pos φ (by linarith [hs.1, min_le_right ε t]), cut_out_in_weight_of_pos φ ht]
        exact e s ⟨by linarith [hs.1, min_le_left ε t], hs.2⟩
      low := ⟨0, neg 0 le_rfl⟩
      high := ⟨max T 1, by
        rw [cut_out_in_weight_of_pos φ (lt_max_of_lt_right one_pos), top_le_iff.1 (hT.symm.trans_le (mono (le_max_left T 1)))]⟩
      pos := fun t ht => by rw [cut_out_in_weight_of_pos φ ht]; exact pos t ht
      neg := fun t ht => by rw [PartitionPath.joinAt, neg t ht, bot_sup_eq, agreeOn_inf_agreeOff] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

def four_point_height_bound (I : Finset N) (x : PartitionPath N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ partitionEntropy I (x t)}

private theorem mem_superlevel_iff {r t : ℝ} : t ∈ four_point_height_bound I x r ↔ 0 < t ∧ r ≤ partitionEntropy I (x t) := Iff.rfl

theorem entropy_superlevel_le_top_time (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ four_point_height_bound I x r) : t ≤ T := by
  refine le_of_not_gt fun hlt => ?_
  have := (mem_superlevel_iff.1 ht).2
  rw [top_le_iff.1 (hT.symm.trans_le (h hlt.le)), entropy_top] at this
  linarith

theorem entropy_superlevel_bdd_above (h : x.Adapted2 I) {r : ℝ} (hr : 0 < r) : BddAbove (four_point_height_bound I x r) :=
  let ⟨_, hT⟩ := h.high
  ⟨_, fun _ ht => entropy_superlevel_le_top_time h.mono hT hr ht⟩

theorem entropy_superlevel_sup_nonneg (r : ℝ) : 0 ≤ sSup (four_point_height_bound I x r) :=
  Real.sSup_nonneg fun _ ht => (mem_superlevel_iff.1 ht).1.le

theorem eq_sSup_of_adapted (hx : x.ImportedChain) (h : x.Adapted2 I) {r : ℝ} (hr : 0 < r) : x.importedProjectiveLevelBound I r = sSup (four_point_height_bound I x r) := by
  have mem : ∀ t, 0 < t → (r ≤ partitionEntropy I (x.joinAt I t) ↔ t ∈ four_point_height_bound I x r) := fun t ht => by
    simp [mem_superlevel_iff, join_at_of_pos h ht, ht]
  have ub : ∀ t, r ≤ partitionEntropy I (x.joinAt I t) → t ≤ sSup (four_point_height_bound I x r) := fun t ht =>
    (le_or_gt t 0).elim (·.trans (entropy_superlevel_sup_nonneg r)) fun h0 => le_csSup (entropy_superlevel_bdd_above h hr) ((mem t h0).1 ht)
  have zero : 0 ≤ sSup {t | r ≤ partitionEntropy I (x.joinAt I t)} := by
    by_cases e : r ≤ partitionEntropy I (x.joinAt I 0)
    · exact le_csSup ⟨_, ub⟩ e
    refine Real.sSup_nonneg fun t ht => (le_or_gt 0 t).resolve_right fun h0 => e ?_
    rwa [join_at_of_nonpos hx le_rfl, ← join_at_of_nonpos (I := I) hx h0.le]
  exact le_antisymm (Real.sSup_le ub (entropy_superlevel_sup_nonneg r))
    (Real.sSup_le (fun t ht => le_csSup ⟨_, ub⟩ ((mem t (mem_superlevel_iff.1 ht).1).2 ht)) zero)

theorem quantile_scale (x : PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.scale_transfer_props ξ).importedProjectiveLevelBound I r = ξ * x.importedProjectiveLevelBound I r := by
  show sSup {t | r ≤ partitionEntropy I (x.joinAt I (t / ξ))} = ξ * sSup {t | r ≤ partitionEntropy I (x.joinAt I t)}
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    div_eq_inv_mul]

theorem map_add_of_quantile_add (m : PointModel N) (hw : w.ImportedChain) (hx : x.ImportedChain) (hy : y.ImportedChain) (hCompWX : Comparable3 I w x)
    (copyTailWeight : Comparable3 I w y) (hCompXY : Comparable3 I x y)
    (h : ∀ r, 0 < r → w.importedProjectiveLevelBound I r = x.importedProjectiveLevelBound I r + y.importedProjectiveLevelBound I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, facts, pair⟩ := GaussianStepIntersections.normalized_model_identities m.mass chainClosure_importedChain m.normal
  have hImportedChain : ∀ z : PartitionPath N, z.ImportedChain → Comparable3 I w z →
      (∀ r, 0 < r → (w.importedProjectiveLevelBound I r - 2 * z.importedProjectiveLevelBound I r) ^ 2 = (x.importedProjectiveLevelBound I r - y.importedProjectiveLevelBound I r) ^ 2) →
      dist (m.F w) ((2 : ℝ≥0) • m.F z) = dist (m.F x) (m.F y) := by
    intro z hz wz hl
    rw [← (facts z hz).2.2.2 2 two_ne_zero, (pair I x y hx hy hCompXY).2.1, (pair I w (z.scale_transfer_props ((2 : ℝ≥0) : ℝ)) hw
      (chainClosure_importedChain.scale hz (by norm_num)) ⟨wz.1, wz.2.1.scale_transfer_props (by norm_num), fun s t => wz.2.2 s _⟩).2.1]
    unfold PartitionPath.quantileDist
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (entropy_nonneg2 I _)] at hr
    show (w.importedProjectiveLevelBound I r - (z.scale_transfer_props ((2 : ℝ≥0) : ℝ)).importedProjectiveLevelBound I r) ^ 2 = (x.importedProjectiveLevelBound I r - y.importedProjectiveLevelBound I r) ^ 2
    rw [quantile_scale z (by norm_num) r]
    exact_mod_cast hl r hr.1
  exact eq_box_of_dist_double (hImportedChain x hx hCompWX fun r hr => by rw [h r hr]; ring)
    (hImportedChain y hy copyTailWeight fun r hr => by rw [h r hr]; ring)

omit [DecidableEq N] in
theorem comparable_of_common_monotone_range (hw : Monotone w) (hx : x.ImportedChain) (hy : y.ImportedChain) (hxAdapted : x.Adapted2 I) (hyAdapted : y.Adapted2 I)
    (hXRange2 : ∀ t, 0 < t → ∃ s, x t = w s) (hYRange : ∀ t, 0 < t → ∃ s, y t = w s) : Comparable3 I x y := by
  refine ⟨hxAdapted, hyAdapted, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · left; rw [join_at_of_nonpos hx hs]; exact le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · right; rw [join_at_of_nonpos hy ht]; exact le_sup_right
  obtain ⟨a, hJoinS⟩ := hXRange2 s hs
  obtain ⟨b, hJoinT⟩ := hYRange t ht
  rw [join_at_of_pos hxAdapted hs, join_at_of_pos hyAdapted ht, hJoinS, hJoinT]
  exact (le_total a b).imp (hw ·) (hw ·)

def combined_hypotheses (a : ℝ) (x : PartitionPath N) : PartitionPath N := cut2 fun t => x (t + a)

theorem tail_chain_and_adapted (h : x.Adapted2 I) {a : ℝ} (ha : 0 ≤ a) : (combined_hypotheses a x).ImportedChain ∧ (combined_hypotheses a x).Adapted2 I := by
  obtain ⟨T, hT⟩ := h.high
  refine cut_out_chain_and_adapted (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_)
    ⟨T - a, by rw [sub_add_cancel]; exact hT⟩ fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨t + a, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e (s + a) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

omit [DecidableEq N] in
theorem scaled_unit_step_apply_of_pos (Y : CoordIndex N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (PartitionPath.F Y).scale_transfer_props a t = if t ≤ a then Y else ⊤ := by
  show (if t / a ≤ 0 then ⊥ else if t / a ≤ 1 then Y else ⊤) = _
  simp [(div_pos ht ha).not_ge, div_le_one ha]

theorem entropy_superlevel_sup_first_tail (h : x.Adapted2 I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (four_point_height_bound I x r) = sSup (four_point_height_bound I ((PartitionPath.F (x a)).scale_transfer_props a) r) + sSup (four_point_height_bound I (combined_hypotheses a x) r) := by
  have hShiftedLevelMem : ∀ t, t ∈ four_point_height_bound I (combined_hypotheses a x) r ↔ 0 < t ∧ r ≤ partitionEntropy I (x (t + a)) := fun t =>
    mem_superlevel_iff.trans (and_congr_right fun ht => by simp [combined_hypotheses, cut_out_in_weight_of_pos _ ht])
  have branchAverage : ∀ t, t ∈ four_point_height_bound I ((PartitionPath.F (x a)).scale_transfer_props a) r ↔ t ∈ Set.Ioc 0 a ∧ r ≤ partitionEntropy I (x a) :=
    fun t => by
    rw [mem_superlevel_iff]
    by_cases ht : 0 < t
    · rw [scaled_unit_step_apply_of_pos _ ha ht]
      split_ifs with hPowAux4 <;> simp [ht, hPowAux4, entropy_top, hr.not_ge]
    · simp [ht]
  have low : ∀ t, 0 < t → partitionEntropy I (x t) ≤ partitionEntropy I (x a) := fun t ht => by
    rcases le_total t a with hPowAux4 | hPowAux4
    · rw [first t ht hPowAux4]
    · exact entropy_antitone I (h.mono hPowAux4)
  by_cases hY : r ≤ partitionEntropy I (x a)
  swap
  · have none (S : Set ℝ) (hS : ∀ t ∈ S, r ≤ partitionEntropy I (x a)) : sSup S = 0 := by
      rw [Set.eq_empty_of_forall_notMem fun t ht => hY (hS t ht), Real.sSup_empty]
    rw [none (four_point_height_bound I x r) fun t ht => (mem_superlevel_iff.1 ht).2.trans (low t (mem_superlevel_iff.1 ht).1),
      none _ fun t ht => ((branchAverage t).1 ht).2,
      none _ fun t ht => ((hShiftedLevelMem t).1 ht).2.trans (low _ (by linarith [((hShiftedLevelMem t).1 ht).1])), add_zero]
  rw [show four_point_height_bound I ((PartitionPath.F (x a)).scale_transfer_props a) r = Set.Ioc 0 a from
    Set.ext fun t => (branchAverage t).trans (and_iff_left hY), csSup_Ioc ha]
  have family_mem : ∀ t, 0 < t → t ≤ a → t ∈ four_point_height_bound I x r := fun t ht hPowAux4 => ⟨ht, by rwa [first t ht hPowAux4]⟩
  have shift : ∀ t, a < t → t ∈ four_point_height_bound I x r → t - a ∈ four_point_height_bound I (combined_hypotheses a x) r := fun t hPowAux4 ht =>
    (hShiftedLevelMem _).2 ⟨by linarith, by simpa using (mem_superlevel_iff.1 ht).2⟩
  have hBddAbove := entropy_superlevel_bdd_above h hr
  have hLeSup := le_csSup hBddAbove (family_mem a ha le_rfl)
  have nn := entropy_superlevel_sup_nonneg (I := I) (x := combined_hypotheses a x) r
  refine le_antisymm (Real.sSup_le (fun t ht => ?_) (by linarith)) ?_
  · rcases le_or_gt t a with hPowAux4 | hPowAux4
    · linarith
    · linarith [le_csSup (entropy_superlevel_bdd_above (tail_chain_and_adapted h ha.le).2 hr) (shift t hPowAux4 ht)]
  have : sSup (four_point_height_bound I (combined_hypotheses a x) r) ≤ sSup (four_point_height_bound I x r) - a := Real.sSup_le (fun c hc => by
    obtain ⟨hc, e⟩ := (hShiftedLevelMem c).1 hc
    linarith [le_csSup hBddAbove (show c + a ∈ four_point_height_bound I x r from ⟨by linarith, e⟩)]) (by linarith)
  linarith

theorem map_eq_scaled_first_add_tail (m : PointModel N) (hx : x.ImportedChain) (h : x.Adapted2 I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (PartitionPath.F (x a))) ⊞₂ m.F (combined_hypotheses a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY : CoordIndex.On2 (x a) I := h.pos a ha'
  have step : ((PartitionPath.F (x a)).scale_transfer_props a).ImportedChain := chainClosure_importedChain.scale (admissible_F hY) ha'
  have hTransferSupported : ((PartitionPath.F (x a)).scale_transfer_props a).Adapted2 I := (supported_F hY).scale_transfer_props ha'
  obtain ⟨hTailChain, hTailAdapted⟩ := tail_chain_and_adapted h ha'.le
  obtain ⟨-, facts, -⟩ := GaussianStepIntersections.normalized_model_identities m.mass chainClosure_importedChain m.normal
  obtain ⟨T, hT⟩ := h.high
  have hTransferRange : ∀ t, 0 < t → ∃ s, (PartitionPath.F (x a)).scale_transfer_props a t = x s := fun t ht => by
    rw [scaled_unit_step_apply_of_pos _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, ⟨T, hT.symm⟩]
  have hShiftRange : ∀ t, 0 < t → ∃ s, combined_hypotheses a x t = x s := fun t ht => ⟨t + a, cut_out_in_weight_of_pos _ ht⟩
  rw [← (facts _ (admissible_F hY)).2.2.2 a ha.ne']
  refine map_add_of_quantile_add m hx step hTailChain
    (comparable_of_common_monotone_range h.mono hx step h hTransferSupported (fun t _ => ⟨t, rfl⟩) hTransferRange)
    (comparable_of_common_monotone_range h.mono hx hTailChain h hTailAdapted (fun t _ => ⟨t, rfl⟩) hShiftRange)
    (comparable_of_common_monotone_range h.mono step hTailChain hTransferSupported hTailAdapted hTransferRange hShiftRange) fun r hr => ?_
  rw [eq_sSup_of_adapted hx h hr, eq_sSup_of_adapted step hTransferSupported hr, eq_sSup_of_adapted hTailChain hTailAdapted hr]
  exact entropy_superlevel_sup_first_tail h ha' first hr

end AuxiliaryTheory.BinaryEncoding
