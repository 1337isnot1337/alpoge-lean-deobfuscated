/- Reading edition
Under IsGaussianRank and UnitIntervalModel, identifies ρ.M.rel of step-approximable
submodules with ∫⁻ exp(φ x) for monotone continuous φ via stepSpan modularity and
rational steps. Derives ∫⁻ exp(x) = exp(‖e‖^2 / 2) and the max (x + β) β' formula.
-/

module

public import P.Auxiliary.C.CoordinateTailFiltration

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.CoordinateFiltrations

def exponentialStep (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def toBoundedStep (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => exponentialStep (φ b) b x

section toBoundedStep
variable {φ : ℝ → ℝ}

theorem measurable_exp_step (c b : ℝ) : Measurable (exponentialStep c b) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem lintegral_exp_step (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, exponentialStep c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [← lintegral_indicator_const measurableSet_Ici]
  rfl

theorem bounded_step_insert (b : ℝ) (B : Finset ℝ) (x : ℝ) : toBoundedStep φ (insert b B) x = exponentialStep (φ b) b x ⊔ toBoundedStep φ B x :=
  Finset.sup_insert

theorem measurable_bounded_step (B : Finset ℝ) : Measurable (toBoundedStep φ B) := by
  induction B using Finset.induction_on with
  | empty => exact measurable_const
  | insert b B _ ih => exact funext (bounded_step_insert b B) ▸ (measurable_exp_step _ _).sup ih

theorem bounded_step_le_exp (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) : toBoundedStep φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold exponentialStep
    split_ifs with hb
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb))
    · exact zero_le

theorem exp_step_inf_bounded_step (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) (x : ℝ) : exponentialStep (φ b) b x ⊓ toBoundedStep φ B x = exponentialStep (φ b') b x := by
  by_cases hx : b ≤ x
  · have top : toBoundedStep φ B x = ENNReal.ofReal (Real.exp (φ b')) := by
      refine le_antisymm (Finset.sup_le fun c hc => ?_) (Finset.le_sup_of_le hb' (ite_eq_left (hb.trans hx)).ge)
      rw [exponentialStep, ite_eq_left (((last c hc).trans hb).trans hx)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ (last c hc)))
    rw [top, exponentialStep, exponentialStep, ite_eq_left hx, ite_eq_left hx,
      inf_eq_right.2 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)))]
  · simp [exponentialStep, hx]

theorem lintegral_exp_le_iSup_rational_steps (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤ ⨆ t : Finset ℚ, ∫⁻ x, toBoundedStep φ (t.image (↑)) x ∂μ := by
  have mono : Monotone fun t : Finset ℚ => toBoundedStep φ (t.image (↑)) :=
    fun _ _ hst _ => Finset.sup_mono (Finset.image_subset_image hst)
  rw [← lintegral_iSup_directed_of_measurable (fun _ => measurable_bounded_step _) mono.directed_le]
  refine lintegral_mono fun x => ?_
  obtain ⟨u, -, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have cont : Continuous fun y => ENNReal.ofReal (Real.exp (φ y)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto' ((cont.tendsto x).comp lim) fun n => le_iSup_of_le {u n} ?_
  simp [toBoundedStep, exponentialStep, (lt n).le]

end toBoundedStep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : TaggedMatrixRank E E}

def stepSpan (ρ : RankRealization r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.rayCut e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem step_span_insert (ρ : RankRealization r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    stepSpan ρ e φ (insert b B) = ρ.rayCut e b ⟨0, φ b⟩ ⊔ stepSpan ρ e φ B := by
  rw [stepSpan, Finset.sup_insert, sup_assoc, stepSpan]

theorem base_le_step_span (ρ : RankRealization r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.K ⟨0, 0⟩ ≤ stepSpan ρ e φ B := le_sup_right

theorem coordinate_le_step_span (ρ : RankRealization r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.rayCut e b ⟨0, φ b⟩ ≤ stepSpan ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.rayCut e b ⟨0, φ b⟩) hb)

variable (h : IsGaussianRank r) {ρ : RankRealization r} (W : UnitIntervalModel ρ) {φ : ℝ → ℝ}
include h

theorem rel_coordinate_eq_lintegral_step (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.rayCut e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, exponentialStep c b x ∂(coordinateTailFiltration h W e).marginalMeasure := by
  rw [lintegral_exp_step, h.rel_cut_base_scale, ← ofReal_coordinate_tail h, ← measure_real_Ici_eq_tail h W, ofReal_measureReal]

theorem coordinate_inf_step_span (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) : ρ.rayCut e b ⟨0, φ b⟩ ⊓ stepSpan ρ e φ B = ρ.rayCut e b ⟨0, φ b'⟩ := by
  refine le_antisymm (le_trans (inf_le_inf_left _ ?_) (h.cut_inf_start_le_cut ρ e b _ ⟨0, φ b'⟩))
    (le_inf (coordinate_mono_height_antitone_slope ρ e (hφ hb) le_rfl) ((coordinate_mono_height_antitone_slope ρ e le_rfl hb).trans (coordinate_le_step_span ρ e φ hb')))
  refine sup_le (Finset.sup_le fun c hc => (coordinate_mono_height_antitone_slope ρ e (hφ (last c hc)) le_rfl).trans ?_) le_sup_right
  exact coordinate_le_const_sup_base ρ e c _

theorem rel_step_span_eq_lintegral (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (stepSpan ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, toBoundedStep φ B x ∂(coordinateTailFiltration h W e).marginalMeasure := by
  induction B using Finset.induction_on_max with
  | empty => simp [stepSpan, toBoundedStep, ρ.M.rel_self]
  | insert b B hB ih =>
    rcases B.eq_empty_or_nonempty with rfl | ne
    · simp [stepSpan, toBoundedStep, ρ.M.rel_sup_left, rel_coordinate_eq_lintegral_step h W]
    have hb' := B.max'_mem ne
    have hModularity := rel_sup_add_rel_inf (base_le_coordinate ρ e b ⟨0, φ b⟩) (base_le_step_span ρ e φ B)
    rw [← step_span_insert, coordinate_inf_step_span h hφ e hb' B.le_max' (hB _ hb').le, ih, rel_coordinate_eq_lintegral_step h W e b (φ b),
      ← lintegral_add_left (measurable_exp_step _ _)] at hModularity
    refine (ENNReal.add_left_inj (rel_coordinate_submodule_ne_top h ρ e b (φ (B.max' ne)))).1 (hModularity.trans ?_)
    rw [rel_coordinate_eq_lintegral_step h W, ← lintegral_add_left (measurable_bounded_step _)]
    refine lintegral_congr fun x => ?_
    rw [bounded_step_insert, ← exp_step_inf_bounded_step hφ hb' B.le_max' (hB _ hb').le, max_add_min]

theorem rel_eq_lintegral_of_step_approx (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit} (hK : ρ.K ⟨0, 0⟩ ≤ T)
    (below : ∀ b, ρ.rayCut e b ⟨0, φ b⟩ ≤ T) (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (stepSpan ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(coordinateTailFiltration h W e).marginalMeasure := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) ?_
  · obtain ⟨B, hB⟩ := span ε (by exact_mod_cast hε)
    refine (ρ.M.rel_triangle T (stepSpan ρ e φ B) _).trans ?_
    rw [add_comm, rel_step_span_eq_lintegral h W hφ]
    exact add_le_add (lintegral_mono (bounded_step_le_exp hφ B)) hB
  · refine (lintegral_exp_le_iSup_rational_steps hφ' _).trans (iSup_le fun t => ?_)
    rw [← rel_step_span_eq_lintegral h W hφ]
    exact ρ.M.rel_mono_left (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem lintegral_exp_filtration (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(coordinateTailFiltration h W e).marginalMeasure = ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  have := rel_eq_lintegral_of_step_approx h W (φ := fun b => 0 + b) (fun _ _ hb => by simpa using hb) (by fun_prop) e
    le_sup_right (fun b => coordinate_le_vector_sup_base ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.exists_finite_cut_sup_approx ρ e 0 hε
      refine ⟨B, le_trans ?_ hB⟩
      simpa only [stepSpan, sup_assoc, sup_idem] using
        ρ.M.rel_sup_le (ρ.U ⟨e, 0⟩) (stepSpan ρ e (fun b => 0 + b) B) (ρ.K ⟨0, 0⟩)
  simpa only [rel_vector_sup_base h, zero_add] using this.symm

theorem exists_coordinate_approx_const (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.rayCut e b ⟨0, c⟩) ≤ ε := by
  have lim : Tendsto (fun b => ENNReal.ofReal (Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b))) atBot (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_mul (Real.exp c))
  obtain ⟨b, hb⟩ := (lim.eventually (ge_mem_nhds hε)).exists
  refine ⟨b, le_trans ?_ hb⟩
  have add := ρ.M.rel_add (base_le_coordinate ρ e b ⟨0, c⟩) (coordinate_le_const_sup_base ρ e b c)
  rw [rel_vector_sup_base h, h.rel_cut_base_scale, ← ofReal_coordinate_tail h, ← ENNReal.ofReal_mul (Real.exp_pos c).le] at add
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top add.symm,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (coordinate_tail_nonneg ρ e b))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (one_sub_tail_le_exp h ρ e b) (Real.exp_pos c).le
  simpa [mul_sub] using this

theorem rel_sup_eq_lintegral_exp_max (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(coordinateTailFiltration h W ξ).marginalMeasure := by
  rw [← ρ.M.rel_sup_left]
  refine rel_eq_lintegral_of_step_approx h W (φ := fun x => max (x + β) β')
    (fun _ _ hb => max_le_max_right _ (by simpa using hb)) (by fun_prop) ξ le_sup_right (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (coordinate_le_const_sup_base ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (coordinate_le_vector_sup_base ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.exists_finite_cut_sup_approx ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b, hb⟩ := exists_coordinate_approx_const h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b B, ?_⟩
  set φ : ℝ → ℝ := fun x => max (x + β) β'
  have h₁ : ρ.M.rel (ρ.U ⟨ξ, β⟩) (stepSpan ρ ξ φ (insert b B)) ≤ ε / 2 := by
    refine (ρ.M.rel_anti_right _ (sup_le (Finset.sup_le fun c hc => ?_) (base_le_step_span ρ ξ φ _))).trans hB
    exact (coordinate_mono_height_antitone_slope ρ ξ ((add_comm β c).trans_le (le_max_left _ _)) le_rfl).trans
      (coordinate_le_step_span ρ ξ φ (Finset.mem_insert_of_mem hc))
  have h₂ : ρ.M.rel (ρ.U ⟨0, β'⟩ ⊔ ρ.K ⟨0, 0⟩) (stepSpan ρ ξ φ (insert b B)) ≤ ε / 2 :=
    (ρ.M.rel_anti_right _ ((coordinate_mono_height_antitone_slope ρ ξ (le_max_right _ _) le_rfl).trans
      (coordinate_le_step_span ρ ξ φ (Finset.mem_insert_self b B)))).trans hb
  rw [sup_assoc, ← ENNReal.add_halves ε]
  exact (rel_sup_le_add2 _ _ _).trans (add_le_add h₁ h₂)

end AuxiliaryTheory.PlanarValuation.CoordinateFiltrations
