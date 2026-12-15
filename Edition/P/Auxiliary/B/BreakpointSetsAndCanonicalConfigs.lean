/- Reading edition
Develops minimal breakpoint sets of partition paths, their behaviour under scaling and the
top path, scaled log counts, and radius and triviality facts for canonical configurations.
-/

module

public import P.Auxiliary.U.UltrafilterBreakpointConfigurations
public import P.Auxiliary.B.BalancedWordSplittingAndCounting
public import P.Auxiliary.P.PartitionPathGaussianFiltrations
public import P.Auxiliary.D.DeterministicConfigPushforward

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2

variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} {j : ℕ} {E E' : Finset ℝ}

private theorem breakpoint_set_erase (h : IsBreakpointSet x E) (h' : IsBreakpointSet x E') {e : ℝ} (he : e ∉ E') :
    IsBreakpointSet x (E.erase e) := by
  refine ⟨fun u hu => h.1 u (mem_of_mem_erase hu), fun s t hs hst H => ?_⟩
  have hE : ∀ u ∈ E, u ≠ e → u < s ∨ t ≤ u := fun u hu hNe => H u (mem_erase.2 ⟨hNe, hu⟩)
  by_cases hBounds2 : e < s ∨ t ≤ e
  · exact h.2 s t hs hst fun u hu => if hu' : u = e then hu' ▸ hBounds2 else hE u hu hu'
  obtain ⟨hSLe, het⟩ : s ≤ e ∧ e < t := by simpa [not_or] using hBounds2
  obtain ⟨e', heBound2, hMin⟩ := exists_min_image ((insert t E').filter (e < ·)) id ⟨t, by simp [het]⟩
  have hee' : e < e' := (mem_filter.1 heBound2).2
  have hELeT : e' ≤ t := hMin t (by simp [het])
  have h₁ : x s = x e := h.2 s e hs hSLe fun u hu =>
    if hu' : u = e then .inr hu'.ge else (hE u hu hu').imp_right (het.le.trans ·)
  have h₂ : x e = x e' := h'.2 e e' (hs.trans_le hSLe) hee'.le fun u hu =>
    (lt_or_gt_of_ne fun H : u = e => he (H ▸ hu)).imp_right fun H => hMin u (by simp [hu, H])
  have h₃ : x e' = x t := h.2 e' t (hs.trans_le (hSLe.trans hee'.le)) hELeT fun u hu =>
    if hu' : u = e then .inl (hu' ▸ hee') else (hE u hu hu').imp_left (·.trans_le (hSLe.trans hee'.le))
  exact h₁.trans (h₂.trans h₃)

open Classical in
private theorem breakpoint_set_filter_minimal (E : Finset ℝ) (h : IsBreakpointSet x E) :
    IsBreakpointSet x (E.filter fun e => ∀ E', IsBreakpointSet x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases imported_bound_spec : ∀ e ∈ E, ∀ E', IsBreakpointSet x E' → e ∈ E'
    · rwa [filter_true_of_mem imported_bound_spec]
    push Not at imported_bound_spec
    obtain ⟨e, heE, E', hNotMem, he⟩ := imported_bound_spec
    have := ih (E.erase e) (erase_ssubset heE) (breakpoint_set_erase h hNotMem he)
    rwa [filter_erase, erase_eq_of_notMem] at this
    exact fun H => he ((mem_filter.1 H).2 E' hNotMem)

theorem minimal_breakpoints_valid (h : IsBreakpointSet x E) : IsBreakpointSet x (minimalBreakpoints x) := by
  have h' : ∃ E, IsBreakpointSet x E := ⟨E, h⟩
  rw [minimalBreakpoints, dite_eq_left h']
  exact breakpoint_set_filter_minimal _ h'.choose_spec

theorem breakpoints_valid_of_adapted (hx : x.IsAdapted2) : IsBreakpointSet x (minimalBreakpoints x) := minimal_breakpoints_valid (exists_breakpoint_set hx).choose_spec

theorem breakpoints_subset (h : IsBreakpointSet x E) : minimalBreakpoints x ⊆ E := by
  classical
  intro e he
  rw [minimalBreakpoints, dite_eq_left ⟨E, h⟩] at he
  exact (mem_filter.1 he).2 E h

theorem pos_of_mem_minimal_breakpoints {e : ℝ} (he : e ∈ minimalBreakpoints x) : 0 < e := by
  by_cases h : ∃ E, IsBreakpointSet x E
  · exact (minimal_breakpoints_valid h.choose_spec).1 e he
  · simp [minimalBreakpoints, dite_eq_right h] at he

theorem top_path_apply_pos {t : ℝ} (ht : 0 < t) : (PartitionPath.topPath : PartitionPath BinaryIndex) t = ⊤ := by
  simp [PartitionPath.topPath, PartitionPath.F, ht.not_ge]

theorem minimal_breakpoints_top_path_empty : minimalBreakpoints PartitionPath.topPath = ∅ :=
  subset_empty.1 (breakpoints_subset ⟨by simp, fun _ _ hs hst _ => by rw [top_path_apply_pos hs, top_path_apply_pos (hs.trans_le hst)]⟩)

theorem scaled_log_count_top_path : scaledPathLogCount PartitionPath.topPath I j = 0 := by
  rw [scaledPathLogCount, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => by
    simp only [top_path_apply_pos ht, log_class_word_count_top]]
  simp

private theorem breakpoint_set_scale_image (h : IsBreakpointSet x E) {y : ℝ} (hy : 0 < y) :
    IsBreakpointSet (x.scale_transfer_props y) (E.image (y * ·)) := by
  refine ⟨fun u hu => ?_, fun s t hs hst H => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hu
    exact mul_pos hy (h.1 e he)
  · refine h.2 _ _ (div_pos hs hy) (by gcongr) fun e he => ?_
    rw [lt_div_iff₀' hy, div_le_iff₀' hy]
    exact H _ (mem_image_of_mem _ he)

theorem mul_mem_minimal_breakpoints_scale_iff (hx : x.IsAdapted2) {y : ℝ} (hy : 0 < y) {e : ℝ} : y * e ∈ minimalBreakpoints (x.scale_transfer_props y) ↔ e ∈ minimalBreakpoints x := by
  have h₁ := breakpoint_set_scale_image (breakpoints_valid_of_adapted hx) hy
  have h₂ := breakpoint_set_scale_image (minimal_breakpoints_valid h₁) (inv_pos.2 hy)
  have hx' : (x.scale_transfer_props y).scale_transfer_props y⁻¹ = x := funext fun t => by
    rw [PartitionPath.scale_transfer_props, PartitionPath.scale_transfer_props, div_inv_eq_mul, mul_div_cancel_right₀ _ hy.ne']
  rw [hx'] at h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', heBound2, h'⟩ := mem_image.1 (breakpoints_subset h₁ h)
    exact mul_left_cancel₀ hy.ne' h' ▸ heBound2
  · obtain ⟨e', heBound2, rfl⟩ := mem_image.1 (breakpoints_subset h₂ h)
    rwa [mul_inv_cancel_left₀ hy.ne']

theorem scaled_log_count_scale {y : ℝ} (hy : 0 < y) : scaledPathLogCount (x.scale_transfer_props y) I j = y * scaledPathLogCount x I j := by
  have h := integral_comp_mul_right_Ioi (fun t => logClassWordCount (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  simp only [scaledPathLogCount, PartitionPath.scale_transfer_props, div_eq_mul_inv _ y, h]
  ring

theorem exists_lp_isometry_of_opposite_pairs (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ), StrictMono e ∧ e 0 = 0 ∧
    univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), ?_, rfl, ?_⟩
  · exact Fin.strictMono_cons.2 ⟨fun α => hE _ (E.orderEmbOfFin_mem rfl α), (E.orderEmbOfFin rfl).strictMono⟩
  · simp only [Fin.cons_succ]
    exact E.image_orderEmbOfFin_univ rfl

theorem variance_pos (j : ℕ) : 0 < dyadicScale j := by unfold dyadicScale; positivity

theorem dyadic_scale_sq2 (j : ℕ) : dyadicScale j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_variance_mul_succ_zero : Tendsto (fun j : ℕ => dyadicScale j * (j + 1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_mul 4).sqrt
  rw [mul_zero, Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [Function.comp]; positivity) (by have := variance_pos j; positivity),
    ← sq, mul_pow, dyadic_scale_sq2]
  simp only [Function.comp]
  push_cast
  field_simp
  ring

theorem tendsto_variance_zero : Tendsto dyadicScale atTop (𝓝 0) :=
  squeeze_zero (fun j => (variance_pos j).le)
    (fun j => le_mul_of_one_le_right (variance_pos j).le (le_add_of_nonneg_left j.cast_nonneg)) tendsto_variance_mul_succ_zero

theorem add_path_apply_pos {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t := ite_eq_right ht.not_ge

theorem scaled_path_log_count_add_error_le (hd : Disjoint I I') (hx : IsAdmissible I x) (hx' : IsAdmissible I' x') : ∃ C : ℝ, ∀ j, #(I ∪ I') ≤ j →
    |scaledPathLogCount (x.add x') (I ∪ I') j - (scaledPathLogCount x I j + scaledPathLogCount x' I' j)| ≤ C * (dyadicScale j * (j + 1)) := by
  obtain ⟨C, hC⟩ := log_image_inf_bounds I I' hd
  have hp := (hx.add hx').1.1
  have hE : ∀ e ∈ minimalBreakpoints x ∪ minimalBreakpoints x' ∪ minimalBreakpoints (x.add x'), 0 < e := fun e he => by
    simp only [mem_union] at he
    rcases he with (he | he) | he <;> exact pos_of_mem_minimal_breakpoints he
  obtain ⟨n, e, he, h0, hMono⟩ := exists_lp_isometry_of_opposite_pairs hE
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [scaled_path_log_count_eq_sum hp e he h0 (hMono ▸ (breakpoints_valid_of_adapted hp).mono subset_union_right hE),
    scaled_path_log_count_eq_sum hx.1.1 e he h0 (hMono ▸ (breakpoints_valid_of_adapted hx.1.1).mono (subset_union_left.trans subset_union_left) hE),
    scaled_path_log_count_eq_sum hx'.1.1 e he h0
      (hMono ▸ (breakpoints_valid_of_adapted hx'.1.1).mono (subset_union_right.trans subset_union_left) hE),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul, abs_of_pos (half_pos (variance_pos j))]
  calc _ ≤ dyadicScale j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (C * (j + 1)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_))
          (half_pos (variance_pos j)).le
        have hα : 0 < e α.succ := h0 ▸ he α.succ_pos
        have hDiffNonneg : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he α.castSucc_lt_succ).le
        obtain ⟨h₁, h₂⟩ := hC j hj _ _ (hx.2.pos _ hα) (hx'.2.pos _ hα)
        rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg hDiffNonneg, add_path_apply_pos hα, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h₁)]
        exact mul_le_mul_of_nonneg_left (by linarith) hDiffNonneg
    _ = _ := by rw [← sum_mul]; ring

theorem partition_sample_deterministic (I : Finset BinaryIndex) (j : ℕ) (x : PartitionPath BinaryIndex) (E : Finset ℝ) :
    IsDeterministic (breakpointConfig I j x E) fun ω => Option.rec ω fun e => ω.component2 (x e) where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ h := by
    classical
    refine ite_eq_right fun H => h (funext ?_)
    rintro (_ | e)
    exacts [H.1, H.2 e]
  wt _ _ := rfl

theorem norm_vec_two_eq_abs (a : ℝ) : ‖(!₂[a, 0] : EuclideanPlane)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem breakpoint_config_radius_le_of_abs {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) : (breakpointConfig I j x E).radius2 ≤ R * dyadicScale j := by
  refine Real.iSup_le ?_ (mul_nonneg hR (variance_pos j).le)
  rintro (_ | e)
  · exact norm_zero.trans_le (mul_nonneg hR (variance_pos j).le)
  · refine (norm_vec_two_eq_abs _).trans_le ?_
    rw [abs_mul, abs_of_pos (variance_pos j)]
    exact mul_le_mul_of_nonneg_right (h e e.2) (variance_pos j).le

theorem tendsto_radius_bound_zero (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) :
    Tendsto (fun j => (canonicalConfig I j x).radius2) atTop (𝓝 0) := by
  have h := tendsto_variance_zero.const_mul (∑ e ∈ minimalBreakpoints x, |e|)
  rw [mul_zero] at h
  exact squeeze_zero (fun j => Compatibility.radius_nonneg _) (fun j => breakpoint_config_radius_le_of_abs (sum_nonneg fun _ _ => abs_nonneg _)
    fun e he => single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he) h

private theorem trivial_of_deterministic_injective {e : Compatibility (CMFieldProperties2 I j)} {ψ} (he : IsDeterministic e ψ) (hd : ∀ l, e.d l = 0) (hw : e.w0 = 0)
    (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.IsBasis2 :=
  ⟨refines_of_deterministic he (IsDeterministic.basis2 _) (fun l => .inl (hd l)) (fun l _ _ h => by rw [h () (hd l).symm]) hw.le,
    refines_of_deterministic (IsDeterministic.basis2 _) he (fun _ => .inl rfl) (fun _ _ _ h => h₀ _ _ (h l₀ (hd l₀))) hw.ge⟩

theorem top_path_approximation_trivial : (canonicalConfig I j PartitionPath.topPath).IsBasis2 := by
  refine trivial_of_deterministic_injective (partition_sample_deterministic _ _ _ _) ?_ (neg_eq_zero.2 scaled_log_count_top_path) none fun _ _ h => h
  rintro (_ | ⟨e, he⟩)
  · rfl
  · simp [minimal_breakpoints_top_path_empty] at he

theorem approx_dual_eqv : (canonicalConfig I j x).reflect2.Eqv (canonicalConfig I j x) := by
  have hd : ∀ l, (canonicalConfig I j x).reflect2.d l = (canonicalConfig I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [Compatibility.reflect2, canonicalConfig, breakpointConfig, reflectY]
  exact ⟨refines_of_deterministic (partition_sample_deterministic _ _ _ _).reflect2 (partition_sample_deterministic _ _ _ _) (fun l => .inr ⟨l, (hd l).symm⟩)
      (fun l _ _ h => h l (hd l).symm) le_rfl,
    refines_of_deterministic (partition_sample_deterministic _ _ _ _) (partition_sample_deterministic _ _ _ _).reflect2 (fun l => .inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem approx_scaled_path_eqv (hx : x.IsAdapted2) {y : ℝ} (hy : 0 ≤ y) : (canonicalConfig I j (shift3 x y)).Eqv ((canonicalConfig I j x).scale_transfer_props y) := by
  rcases hy.eq_or_lt with rfl | hy
  · have h : ((canonicalConfig I j x).scale_transfer_props 0).IsBasis2 :=
      trivial_of_deterministic_injective ((partition_sample_deterministic _ _ _ _).scale_transfer_props 0) (fun l => zero_smul ℝ _) (zero_mul _) none fun _ _ h => h
    rw [shift3, ite_eq_left le_rfl]
    exact ⟨top_path_approximation_trivial.1.trans h.2, h.1.trans top_path_approximation_trivial.2⟩
  rw [shift3, ite_eq_right hy.not_ge]
  have hw : (canonicalConfig I j (x.scale_transfer_props y)).w0 = ((canonicalConfig I j x).scale_transfer_props y).w0 :=
    (congrArg Neg.neg (scaled_log_count_scale hy)).trans (mul_neg _ _).symm
  have hd : ∀ (e : minimalBreakpoints x) (e' : minimalBreakpoints (x.scale_transfer_props y)), y * e = e' →
      ((canonicalConfig I j x).scale_transfer_props y).d (some e) = (canonicalConfig I j (x.scale_transfer_props y)).d (some e') := fun e e' h => by
    ext i
    fin_cases i <;> simp [Compatibility.scale_transfer_props, canonicalConfig, breakpointConfig, ← h, mul_assoc]
  have hx' : ∀ (e e' : ℝ), y * e = e' → x.scale_transfer_props y e' = x e := fun e e' h => by
    rw [← h, PartitionPath.scale_transfer_props, mul_div_cancel_left₀ _ hy.ne']
  have h₀ : ((canonicalConfig I j x).scale_transfer_props y).d none = 0 := smul_zero y
  have down : ∀ e' : minimalBreakpoints (x.scale_transfer_props y), ∃ e : minimalBreakpoints x, y * e = e' := fun e' =>
    have h : y * (e' / y) = e' := mul_div_cancel₀ _ hy.ne'
    ⟨⟨e' / y, (mul_mem_minimal_breakpoints_scale_iff hx hy).1 (h.symm ▸ e'.2)⟩, h⟩
  refine ⟨refines_of_deterministic (partition_sample_deterministic _ _ _ _) ((partition_sample_deterministic _ _ _ _).scale_transfer_props y) ?_ ?_ hw.le,
    refines_of_deterministic ((partition_sample_deterministic _ _ _ _).scale_transfer_props y) (partition_sample_deterministic _ _ _ _) ?_ ?_ hw.ge⟩
  · rintro (_ | e')
    · exact .inl rfl
    · exact .inr ⟨some _, hd _ _ (down e').choose_spec⟩
  · rintro (_ | e') ω ω' h
    · exact h none h₀
    · obtain ⟨e, he⟩ := down e'
      change ω.component2 (x.scale_transfer_props y e') = ω'.component2 (x.scale_transfer_props y e')
      rw [hx' _ _ he]
      exact h (some e) (hd _ _ he)
  · rintro (_ | e)
    · exact .inl h₀
    · exact .inr ⟨some ⟨_, (mul_mem_minimal_breakpoints_scale_iff hx hy).2 e.2⟩, (hd _ _ rfl).symm⟩
  · rintro (_ | e) ω ω' h
    · exact h none h₀.symm
    · change ω.component2 (x e) = ω'.component2 (x e)
      rw [← hx' e _ rfl]
      exact h (some ⟨_, (mul_mem_minimal_breakpoints_scale_iff hx hy).2 e.2⟩) (hd _ _ rfl).symm

end AuxiliaryTheory.PlanarValuation.Transfer2
