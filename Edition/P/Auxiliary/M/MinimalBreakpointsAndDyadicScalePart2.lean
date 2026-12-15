/- Reading edition
Establishes properties of minimal breakpoint sets, the top path, scaling of log counts,
decay of the dyadic scale, and basic structure of canonical configurations including
determinism and approximate additivity.
-/

module

public import P.Auxiliary.B.BreakpointConfigsAndProductUltrafiltersPart2
public import P.Auxiliary.B.BalancedLabelingWordCountsPart2
public import P.Auxiliary.A.AdmissiblePathFiltrationsPart2
public import P.Auxiliary.D.DeterministicConfigPushforwardPart3

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2

variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} {j : ℕ} {E E' : Finset ℝ}

private theorem breakpoint_set_erase (h : IsBreakpointSet x E) (h' : IsBreakpointSet x E') {e : ℝ} (he : e ∉ E') :
    IsBreakpointSet x (E.erase e) := by
  refine ⟨fun f hf => h.1 f (mem_of_mem_erase hf), fun s t hs hst hE => ?_⟩
  by_cases hout : e < s ∨ t ≤ e
  · refine h.2 s t hs hst fun f hf => ?_
    by_cases hfe : f = e
    · exact hfe ▸ hout
    · exact hE f (mem_erase.2 ⟨hfe, hf⟩)
  push Not at hout
  obtain ⟨e', heMem, hMin⟩ := ((insert t E').filter (e < ·)).exists_min_image id
    ⟨t, mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩⟩
  obtain ⟨hMemE, hee'⟩ := mem_filter.1 heMem
  have hLeT : e' ≤ t := hMin t (mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩)
  have h1 : x s = x e := h.2 s e hs hout.1 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inr hfe.ge
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_right fun htf => hout.2.le.trans htf
  have h2 : x e = x e' := h'.2 e e' (hs.trans_le hout.1) hee'.le fun f hf => by
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hf he) with hfe | hfe
    · exact Or.inl hfe
    · exact Or.inr (hMin f (mem_filter.2 ⟨mem_insert_of_mem hf, hfe⟩))
  have h3 : x e' = x t := h.2 e' t (hs.trans_le (hout.1.trans hee'.le)) hLeT fun f hf => by
    by_cases hfe : f = e
    · exact Or.inl (hfe ▸ hee')
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_left fun hLt => hLt.trans_le (hout.1.trans hee'.le)
  rw [h1, h2, h3]

open Classical in
private theorem breakpoint_set_filter_minimal (E : Finset ℝ) (h : IsBreakpointSet x E) :
    IsBreakpointSet x (E.filter fun e => ∀ E', IsBreakpointSet x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases imported_bound_spec : ∀ e ∈ E, ∀ E', IsBreakpointSet x E' → e ∈ E'
    · rwa [filter_true_of_mem imported_bound_spec]
    push Not at imported_bound_spec
    obtain ⟨e, heE, E', hESub, he⟩ := imported_bound_spec
    have := ih _ (erase_ssubset heE) (breakpoint_set_erase h hESub he)
    have hNotMem : e ∉ E.filter fun e => ∀ E', IsBreakpointSet x E' → e ∈ E' :=
      fun hm => he ((mem_filter.1 hm).2 E' hESub)
    rwa [filter_erase, erase_eq_of_notMem hNotMem] at this

theorem minimal_breakpoints_valid (h : IsBreakpointSet x E) : IsBreakpointSet x (minimalBreakpoints x) := by
  have hex : ∃ E, IsBreakpointSet x E := ⟨E, h⟩
  rw [minimalBreakpoints, dite_eq_left_of_eq_true (eq_true hex)]
  exact breakpoint_set_filter_minimal _ hex.choose_spec

theorem breakpoints_valid_of_adapted (hx : x.IsAdapted2) : IsBreakpointSet x (minimalBreakpoints x) :=
  minimal_breakpoints_valid (exists_breakpoint_set hx).choose_spec

open Classical in
theorem breakpoints_subset (h : IsBreakpointSet x E) : minimalBreakpoints x ⊆ E := by
  intro e he
  rw [minimalBreakpoints, dite_eq_left_of_eq_true (eq_true ⟨E, h⟩)] at he
  exact (mem_filter.1 he).2 E h

open Classical in
theorem pos_of_mem_minimal_breakpoints {e : ℝ} (he : e ∈ minimalBreakpoints x) : 0 < e := by
  rw [minimalBreakpoints] at he
  split_ifs at he with h
  · exact h.choose_spec.1 e (mem_filter.1 he).1
  · simp at he

theorem top_path_apply_pos {t : ℝ} (ht : 0 < t) : (PartitionPath.topPath : PartitionPath BinaryIndex) t = ⊤ := by
  simp [PartitionPath.topPath, PartitionPath.F, not_le.2 ht]

theorem minimal_breakpoints_top_path_empty : minimalBreakpoints PartitionPath.topPath = ∅ :=
  subset_empty.1 <| breakpoints_subset ⟨by simp, fun s t hs hst _ => by
    rw [top_path_apply_pos hs, top_path_apply_pos (hs.trans_le hst)]⟩

theorem scaled_log_count_top_path : scaledPathLogCount PartitionPath.topPath I j = 0 := by
  rw [scaledPathLogCount, setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
    rw [top_path_apply_pos ht, log_class_word_count_top]]
  simp

private theorem breakpoint_set_scale_image (h : IsBreakpointSet x E) {y : ℝ} (hy : 0 < y) :
    IsBreakpointSet (x.scale_transfer_props y) (E.image (y * ·)) := by
  refine ⟨by simpa using fun e he => mul_pos hy (h.1 e he), fun s t hs hst hE => ?_⟩
  refine h.2 (s / y) (t / y) (div_pos hs hy) (div_le_div_of_nonneg_right hst hy.le) fun e he => ?_
  rcases hE (y * e) (mem_image_of_mem _ he) with h' | h'
  · exact Or.inl ((lt_div_iff₀' hy).2 h')
  · exact Or.inr ((div_le_iff₀' hy).2 h')

theorem mul_mem_minimal_breakpoints_scale_iff (hx : x.IsAdapted2) {y : ℝ} (hy : 0 < y) {e : ℝ} :
    y * e ∈ minimalBreakpoints (x.scale_transfer_props y) ↔ e ∈ minimalBreakpoints x := by
  have hb := breakpoint_set_scale_image (breakpoints_valid_of_adapted hx) hy
  have hScaleInv : (x.scale_transfer_props y).scale_transfer_props y⁻¹ = x := by
    funext t
    simp only [PartitionPath.scale_transfer_props, div_inv_eq_mul, mul_div_assoc, div_self hy.ne', mul_one]
  constructor
  · intro he
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (breakpoints_subset hb he)
    rwa [mul_left_cancel₀ hy.ne' hfe] at hf
  · intro he
    have hb' := breakpoint_set_scale_image (minimal_breakpoints_valid hb) (inv_pos.2 hy)
    rw [hScaleInv] at hb'
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (breakpoints_subset hb' he)
    rwa [← hfe, mul_inv_cancel_left₀ hy.ne']

theorem scaled_log_count_scale {y : ℝ} (hy : 0 < y) : scaledPathLogCount (x.scale_transfer_props y) I j = y * scaledPathLogCount x I j := by
  have := integral_comp_mul_right_Ioi (fun t => logClassWordCount (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at this
  simp only [scaledPathLogCount, PartitionPath.scale_transfer_props, div_eq_mul_inv, this]
  ring

theorem exists_lp_isometry_of_opposite_pairs (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ),
    StrictMono e ∧ e 0 = 0 ∧ univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨_, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2
    ⟨fun α => hE _ (orderEmbOfFin_mem _ _ _), (E.orderEmbOfFin rfl).strictMono⟩, rfl, ?_⟩
  simp [image_orderEmbOfFin_univ]

theorem variance_pos (j : ℕ) : 0 < dyadicScale j := Real.sqrt_pos.2 (by positivity)

theorem dyadic_scale_sq2 (j : ℕ) : dyadicScale j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_variance_mul_succ_zero : Tendsto (fun j : ℕ => dyadicScale j * (j + 1)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp
    (tendsto_add_atTop_nat 1)).const_mul 4
  rw [mul_zero] at h
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by have := variance_pos j; positivity), mul_pow, dyadic_scale_sq2]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem tendsto_variance_zero : Tendsto dyadicScale atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_variance_mul_succ_zero
    (fun j => (variance_pos j).le) fun j => le_mul_of_one_le_right (variance_pos j).le (by simp)

theorem add_path_apply_pos {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t :=
  by simp [PartitionPath.add, not_le.2 ht]

theorem scaled_path_log_count_add_error_le (hd : Disjoint I I') (hx : IsAdmissible I x) (hx' : IsAdmissible I' x') : ∃ C : ℝ, ∀ j,
    #(I ∪ I') ≤ j → |scaledPathLogCount (x.add x') (I ∪ I') j - (scaledPathLogCount x I j + scaledPathLogCount x' I' j)| ≤
      C * (dyadicScale j * (j + 1)) := by
  obtain ⟨C, hC⟩ := log_image_inf_bounds I I' hd
  have hp : (x.add x').IsAdapted2 := ⟨_, (hx.add hx').2⟩
  have hpos : ∀ e ∈ minimalBreakpoints x ∪ minimalBreakpoints x' ∪ minimalBreakpoints (x.add x'), 0 < e := by
    simp only [mem_union]
    rintro e ((h | h) | h) <;> exact pos_of_mem_minimal_breakpoints h
  obtain ⟨n, e, hmono, h0, hLast⟩ := exists_lp_isometry_of_opposite_pairs hpos
  have hb : ∀ z : PartitionPath BinaryIndex, z.IsAdapted2 → minimalBreakpoints z ⊆ minimalBreakpoints x ∪ minimalBreakpoints x' ∪ minimalBreakpoints (x.add x') →
      IsBreakpointSet z (univ.image fun α : Fin n => e α.succ) := fun z hz hs =>
    hLast ▸ (breakpoints_valid_of_adapted hz).mono hs hpos
  have hxp : x.IsAdapted2 := ⟨I, hx.2⟩
  have hAdapted : x'.IsAdapted2 := ⟨I', hx'.2⟩
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [scaled_path_log_count_eq_sum hp e hmono h0 (hb _ hp (by intro; simp +contextual)),
    scaled_path_log_count_eq_sum hxp e hmono h0 (hb _ hxp (by intro; simp +contextual)),
    scaled_path_log_count_eq_sum hAdapted e hmono h0 (hb _ hAdapted (by intro; simp +contextual)),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul,
    abs_of_pos (by have := variance_pos j; positivity)]
  have hGapNonneg : ∀ α : Fin n, 0 ≤ e α.succ - e α.castSucc := fun α =>
    sub_nonneg.2 (hmono.monotone (Fin.castSucc_le_succ α))
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ =>
    (?_ : _ ≤ (e α.succ - e α.castSucc) * (C * (j + 1)))))
      (by have := variance_pos j; positivity)).trans_eq (by rw [← sum_mul]; ring)
  have he0 : 0 < e α.succ := h0 ▸ hmono (Fin.succ_pos α)
  rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg (hGapNonneg α), add_path_apply_pos he0]
  obtain ⟨h1, h2⟩ := hC j hj _ _ (hx.2.pos _ he0) (hx'.2.pos _ he0)
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (hGapNonneg α)

theorem breakpointConfig_isDeterministic (I : Finset BinaryIndex) (j : ℕ) (x : PartitionPath BinaryIndex) (E : Finset ℝ) :
    IsDeterministic (breakpointConfig I j x E) fun ω => Option.rec ω fun e => ω.component2 (x e) := by
  refine ⟨fun ω => by simp [breakpointConfig], fun ω z hz => ?_, fun _ _ => rfl⟩
  simp only [breakpointConfig, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  refine fun h1 h2 => hz (funext fun o => ?_)
  cases o with
  | none => exact h1
  | some e => exact h2 e

theorem norm_vec_two_eq_abs (a : ℝ) : ‖(!₂[a, 0] : EuclideanPlane)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem breakpoint_config_radius_le_of_abs {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) :
    (breakpointConfig I j x E).radius2 ≤ R * dyadicScale j := by
  have hw := variance_pos j
  refine Real.iSup_le (fun l => ?_) (by positivity)
  rcases l with _ | ⟨e, he⟩
  · simp [breakpointConfig, mul_nonneg hR hw.le]
  · simp only [breakpointConfig, Option.elim_some, norm_vec_two_eq_abs, abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right (h e he) hw.le

theorem tendsto_radius_bound_zero (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) :
    Tendsto (fun j => (canonicalConfig I j x).radius2) atTop (𝓝 0) := by
  have hR : 0 ≤ ∑ e ∈ minimalBreakpoints x, |e| := sum_nonneg fun _ _ => abs_nonneg _
  have h := tendsto_variance_zero.const_mul (∑ e ∈ minimalBreakpoints x, |e|)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => Real.iSup_nonneg fun _ => norm_nonneg _) fun j => breakpoint_config_radius_le_of_abs hR fun e he => ?_
  exact single_le_sum (f := fun e => |e|) (fun _ _ => abs_nonneg _) he

private theorem is_deterministic_scale {A : Type} {e : Compatibility A} {ψ} (he : IsDeterministic e ψ) (t : ℝ) : IsDeterministic (e.scale_transfer_props t) ψ :=
  ⟨he.one, he.zero, fun l z => by simp [Compatibility.scale_transfer_props, he.wt l z]⟩

private theorem trivial_of_deterministic_injective {e : Compatibility (CMFieldProperties2 I j)} {ψ} (he : IsDeterministic e ψ) (hd : ∀ l, e.d l = 0)
    (hw : e.w0 = 0) (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.IsBasis2 :=
  ⟨refines_of_deterministic he (IsDeterministic.basis2 _) (fun l => Or.inl (hd l))
      (fun l β β' h => by rw [h () (hd l).symm]) hw.le,
    refines_of_deterministic (IsDeterministic.basis2 _) he (fun _ => Or.inl rfl)
      (fun _ β β' h => h₀ β β' (h l₀ (hd l₀))) hw.ge⟩

theorem top_path_approximation_trivial : (canonicalConfig I j PartitionPath.topPath).IsBasis2 := by
  refine trivial_of_deterministic_injective (breakpointConfig_isDeterministic I j _ _) (fun l => ?_) (by simp [canonicalConfig, breakpointConfig, scaled_log_count_top_path]) none
    fun _ _ h => h
  rcases l with _ | ⟨e, he⟩
  · rfl
  · simp [minimal_breakpoints_top_path_empty] at he

theorem approx_dual_eqv : (canonicalConfig I j x).reflect2.Eqv (canonicalConfig I j x) := by
  have hd : ∀ l, reflectY ((canonicalConfig I j x).d l) = (canonicalConfig I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [canonicalConfig, breakpointConfig, reflectY]
  have he := breakpointConfig_isDeterministic I j x (minimalBreakpoints x)
  have hf : IsDeterministic (canonicalConfig I j x).reflect2 fun ω => Option.rec ω fun e => ω.component2 (x e) :=
    ⟨he.one, he.zero, he.wt⟩
  exact ⟨refines_of_deterministic hf he (fun l => Or.inr ⟨l, (hd l).symm⟩) (fun l _ _ h => h l (hd l).symm) le_rfl,
    refines_of_deterministic he hf (fun l => Or.inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem approx_scaled_path_eqv (hx : x.IsAdapted2) {y : ℝ} (hy : 0 ≤ y) :
    (canonicalConfig I j (shift3 x y)).Eqv ((canonicalConfig I j x).scale_transfer_props y) := by
  have hs := is_deterministic_scale (breakpointConfig_isDeterministic I j x (minimalBreakpoints x)) y
  rcases hy.eq_or_lt with rfl | hy
  · have h0 : ((canonicalConfig I j x).scale_transfer_props 0).IsBasis2 :=
      trivial_of_deterministic_injective hs (fun _ => zero_smul _ _) (zero_mul _) none fun _ _ h => h
    rw [show shift3 x 0 = PartitionPath.topPath by simp [shift3]]
    exact ⟨Relation.ReflTransGen.trans top_path_approximation_trivial.1 h0.2,
      Relation.ReflTransGen.trans h0.1 top_path_approximation_trivial.2⟩
  rw [show shift3 x y = x.scale_transfer_props y by simp [shift3, not_le.2 hy]]
  have hA := breakpointConfig_isDeterministic I j (x.scale_transfer_props y) (minimalBreakpoints (x.scale_transfer_props y))
  have hm : ∀ f ∈ minimalBreakpoints (x.scale_transfer_props y), f / y ∈ minimalBreakpoints x := fun f hf =>
    (mul_mem_minimal_breakpoints_scale_iff hx hy).1 (by rwa [mul_div_cancel₀ _ hy.ne'])
  have hw : (canonicalConfig I j (x.scale_transfer_props y)).w0 = ((canonicalConfig I j x).scale_transfer_props y).w0 := by
    simp [canonicalConfig, breakpointConfig, Compatibility.scale_transfer_props, scaled_log_count_scale hy]
  refine ⟨refines_of_deterministic hA hs ?_ ?_ hw.le, refines_of_deterministic hs hA ?_ ?_ hw.ge⟩
  · rintro (_ | ⟨f, hf⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨some ⟨f / y, hm f hf⟩, ?_⟩
      ext i; fin_cases i <;> simp [canonicalConfig, breakpointConfig, Compatibility.scale_transfer_props]; field_simp
  · rintro (_ | ⟨f, hf⟩) β β' h
    · exact h none (by simp [canonicalConfig, breakpointConfig, Compatibility.scale_transfer_props])
    · have := h (some ⟨f / y, hm f hf⟩) (by
        ext i; fin_cases i <;> simp [canonicalConfig, breakpointConfig, Compatibility.scale_transfer_props]; field_simp)
      exact this
  · rintro (_ | ⟨e, he⟩)
    · exact Or.inl (by simp [canonicalConfig, breakpointConfig, Compatibility.scale_transfer_props])
    · refine Or.inr ⟨some ⟨y * e, (mul_mem_minimal_breakpoints_scale_iff hx hy).2 he⟩, ?_⟩
      ext i; fin_cases i <;> simp [canonicalConfig, breakpointConfig, Compatibility.scale_transfer_props]; ring
  · rintro (_ | ⟨e, he⟩) β β' h
    · exact h none (by simp [canonicalConfig, breakpointConfig, Compatibility.scale_transfer_props])
    · have := h (some ⟨y * e, (mul_mem_minimal_breakpoints_scale_iff hx hy).2 he⟩) (by
        ext i; fin_cases i <;> simp [canonicalConfig, breakpointConfig, Compatibility.scale_transfer_props]; ring)
      simp only [PartitionPath.scale_transfer_props, mul_div_cancel_left₀ _ hy.ne'] at this
      exact this

end AuxiliaryTheory.PlanarValuation.Transfer2
