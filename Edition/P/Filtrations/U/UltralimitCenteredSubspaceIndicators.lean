/- Reading edition
Shows that S.limitFiltration is an injective Gram-preserving map with zero first
moment. It takes S.indicatorPoint T for admissible T to a centered indicator.
Uses this to bound degree and distance and establish a join-meet identity.
-/

module

public import P.Auxiliary.L.LatticeUltralimitAndAdjustedDegrees
public import P.Auxiliary.F.FiltrationInnerProductLayerCake
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.C.ConeNormalizationGrowthEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L] {T K : L} {x : Filtration2 L} {c : ℝ}

theorem gram_diff_le_of_inf_step_le (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    pairing2 (indicator2 T) x - pairing2 (indicator2 K) x ≤ c * (val T - val K) := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : restrictInterval K T x ≤ const c := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [step_const_of_le ha]; exact le_top
    · rw [step_const_of_lt ha]
      change x.step a ⊓ T ⊔ K ≤ K
      exact sup_le ((le_inf inf_le_right (inf_le_left.trans (x.anti ha.le))).trans hc) le_rfl
  have mean := firstMoment_mono2 le
  rwa [degree_restrict, firstMoment_const] at mean

theorem le_gram_diff_of_le_step (h : K ≤ T) (hc : T ≤ x.step c) : c * (val T - val K) ≤ pairing2 (indicator2 T) x - pairing2 (indicator2 K) x := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : const c ≤ restrictInterval K T x := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [step_const_of_le ha]
      change T ≤ x.step a ⊓ T ⊔ K
      exact le_sup_of_le_left (le_inf (hc.trans (x.anti ha)) le_rfl)
    · rw [step_const_of_lt ha]; exact bot_le
  have mean := firstMoment_mono2 le
  rwa [degree_restrict, firstMoment_const] at mean

private theorem indicator_inf_step_le_sup_inf (T K : L) {a b : ℝ} (h : b ≤ a) :
    (indicator2 T).step a ⊓ (indicator2 K).step b ≤ (indicator2 (T ⊔ K)).step a ⊓ (indicator2 (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((indicator2 T).anti h)).trans ?_)
  · simp only [step_indicator]
    split_ifs <;> simp
  · simp only [step_indicator]
    split_ifs <;> simp

theorem indicator_add_eq_sup_add_inf (T K : L) : indicator2 T ⊞₂ indicator2 K = indicator2 (T ⊔ K) ⊞₂ indicator2 (T ⊓ K) := by
  refine eq_of_le_of_degree_ge (fun c => ?_) ?_
  · rw [box_step_eq_iInf_iSup_inf, box_step_eq_iInf_iSup_inf]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (indicator_inf_step_le_sup_inf T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact indicator_inf_step_le_sup_inf K T h
  · simp only [firstMoment_box, firstMoment_indicator, ValuedLattice.val_sup_add_val_inf2, le_refl]

theorem inf_steps_le_add_step (x y : Filtration2 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  inf_step_le_box_step_add x y a b

end AuxiliaryTheory.Filtration2

namespace AuxiliaryTheory.GrowthScaleModels
open MetricCone ValuedLattice

namespace AdmissibleModelData
variable {R : GrowthScale} {S : AdmissibleModelData R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubmoduleSequence}

theorem limitLattice_mass_eq_one : AuxiliaryTheory.mass2 S.LimitLattice = 1 :=
  tendsto_nhds_unique S.latticeUltralimit.tendsto_mass (by simpa only [FiltrationApproximation.mass_eq_one] using tendsto_const_nhds)

private theorem dist_rescaleFiltration (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.rescaleFiltration y i) (S.rescaleFiltration y' i) = dist (y i) (y' i) / S.lam i := by
  rw [rescaleFiltration, rescaleFiltration, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem gram_rescaleFiltration (y y' : ℕ → S.A.M.F) (i : ℕ) :
    MetricCone.pairing2 (S.rescaleFiltration y i) (S.rescaleFiltration y' i) = MetricCone.pairing2 (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [rescaleFiltration, rescaleFiltration, inner_smul_left2, inner_smul_right2, NNReal.coe_inv, NNReal.coe_natCast]
  ring

private theorem firstMoment_rescaleFiltration (y : ℕ → S.A.M.F) (i : ℕ) : (S.rescaleFiltration y i).firstMoment = (y i).firstMoment / S.lam i := by
  rw [rescaleFiltration, Filtration2.firstMoment_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem step_rescaleFiltration (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.rescaleFiltration y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [rescaleFiltration, Filtration2.smul_step_of_ne_zero ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]

private theorem uniform_approx_of_integer_steps {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    Filtration2.uniformlyApproximableAlong R.U (S.rescaleFiltration y) := by
  refine .of_eventually_truncate_eq (a + 1) ?_
  filter_upwards [h, S.eventually_one_le_lam] with i hi h₁
  refine ((hi.bounded2.smul _).mono ?_).truncate_eq_self
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

private theorem IsAdmissibleRep.approximation_converges (h : S.IsAdmissibleRep y x.1) : Filtration2.uniformlyApproximableAlong R.U (S.rescaleFiltration y) := by
  refine .of_uniform_approx fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, hIntStep⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.rescaleFiltration y', uniform_approx_of_integer_steps hIntStep, ?_⟩
  simp only [dist_rescaleFiltration]
  exact (h.tendsto_dist_ultraproduct rep).eventually_le_const close

theorem IsAdmissibleRep.uniform_approx_and_limit_eq_copy (h : S.IsAdmissibleRep y x.1) : Filtration2.uniformlyApproximableAlong R.U (S.rescaleFiltration y) ∧ S.latticeUltralimit.ultralimitFiltration (S.rescaleFiltration y) = S.limitFiltration x := by
  refine ⟨h.approximation_converges, dist_eq_zero.1 ?_⟩
  have lim := S.latticeUltralimit.tendsto_dist_ultraproduct h.approximation_converges (IsAdmissibleRep.approximation_converges (S.rep_spec2 x))
  simp only [dist_rescaleFiltration] at lim
  exact (tendsto_nhds_unique lim (h.tendsto_dist_ultraproduct (S.rep_spec2 x))).trans (dist_self _)

theorem copyIndex_preservesGram : PreservesGram S.limitFiltration := by
  refine ⟨fun x z => ?_⟩
  have lim := S.latticeUltralimit.tendsto_scaled_inner (IsAdmissibleRep.approximation_converges (S.rep_spec2 x)) (IsAdmissibleRep.approximation_converges (S.rep_spec2 z))
  simp only [gram_rescaleFiltration] at lim
  exact tendsto_nhds_unique lim (IsAdmissibleRep.tendsto_scaled_inner (S.rep_spec2 x) (S.rep_spec2 z))

theorem copyIndex_firstMoment_zero (x : S.X) : (S.limitFiltration x).firstMoment = 0 := by
  have lim := S.latticeUltralimit.tendsto_firstMoment_ultraproduct (IsAdmissibleRep.approximation_converges (S.rep_spec2 x))
  simp only [firstMoment_rescaleFiltration] at lim
  exact tendsto_nhds_unique lim (S.rep_spec2 x).1.mean.tendsto_div_nhds_zero

theorem limitEmbedding_injective : Function.Injective S.limitFiltration := fun x z h =>
  dist_eq_zero.1 (by rw [← copyIndex_preservesGram.dist_eq3, h, dist_self])

private theorem limitClass_mono (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.limitClass T ≤ S.limitClass T' :=
  S.latticeUltralimit.class_le_iff_tendsto_rel_zero.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (rel_eq_zero_of_le hi).symm))

theorem IsAdmissibleRep.limitClass_le_step_of_le_limit (h : S.IsAdmissibleRep y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.limitClass (fun i => (y i).step (b i)) ≤ (S.limitFiltration x).step β := by
  rw [← h.uniform_approx_and_limit_eq_copy.2, S.latticeUltralimit.ultraproduct_step h.approximation_converges]
  refine le_iInf₂ fun c hc => limitClass_mono ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.eventually_one_le_lam] with i hi h₁
  rw [step_rescaleFiltration y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)

theorem IsAdmissibleRep.step_le_limitClass_of_limit_lt (h : S.IsAdmissibleRep y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.limitFiltration x).step β ≤ S.limitClass fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.uniform_approx_and_limit_eq_copy.2, S.latticeUltralimit.ultraproduct_step h.approximation_converges]
  refine (iInf₂_le c hc').trans (limitClass_mono ?_)
  filter_upwards [hb.eventually_le_const hc, S.eventually_one_le_lam] with i hi h₁
  rw [step_rescaleFiltration y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)

private theorem eventually_le_scale_mul_J (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.tendsto_lam_atTop.atTop_mul_atTop₀ GrowthScale.tendsto_scale_atTop).eventually_ge_atTop c

private theorem AdmissibleSubspaceSequence.eventual_deg_sup_add_inf_lower_bound (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', eventually_le_scale_mul_J (S := S) 4] with i hi hi' four
  have main := S.d.degree_defect_bound (h.word i) (h'.word i)
  have hPrimeSumNonneg : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith

theorem AdmissibleSubspaceSequence.sup2 (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') : S.AdmissibleSubspaceSequence (T ⊔ T') :=
  ⟨fun i => ArithmeticModel.generated_sup (h.word i) (h'.word i), (h.eventual_deg_sup_add_inf_lower_bound h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (ArithmeticModel.generated_inf (h.word i) (h'.word i))))⟩

theorem AdmissibleSubspaceSequence.inf2 (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') : S.AdmissibleSubspaceSequence (T ⊓ T') :=
  ⟨fun i => ArithmeticModel.generated_inf (h.word i) (h'.word i), (h.eventual_deg_sup_add_inf_lower_bound h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (ArithmeticModel.generated_sup (h.word i) (h'.word i))))⟩

private theorem AdmissibleSubspaceSequence.eventual_abs_deg_bound (h : S.AdmissibleSubspaceSequence T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith

theorem AdmissibleSubspaceSequence.tendsto_normalized_degree (h : S.AdmissibleSubspaceSequence T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.degree4 T)) := by
  obtain ⟨C, hC⟩ := h.eventual_abs_deg_bound
  refine tendsto_ultrafilterLimit_of_bounded R.U (C := C) ?_
  filter_upwards [hC, eventually_le_scale_mul_J (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]

private theorem isIntegerStep_indicator_one (U : S.A.M.Sub Unit) : LocalModels.IsIntegerStep (Filtration2.indicator2 U) 1 := by
  refine ⟨fun a => ?_, Filtration2.step_indicator_of_nonpos U (by simp), Filtration2.step_indicator_of_one_lt U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [Filtration2.step_indicator, low, high]

private theorem floor_scaled_dim_mem_Icc (T : S.SubmoduleSequence) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * FiniteRankModel.relativeDimension (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ FiniteRankModel.relativeDimension (T i) := CompleteValuedLattice.val_nonneg (T i)
  have h₁ : FiniteRankModel.relativeDimension (T i) ≤ 1 := (CompleteValuedLattice.val_le_total (T i)).trans_eq (FiltrationApproximation.mass_eq_one S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩

theorem shiftedIndicator_isIntegerStep (T : S.SubmoduleSequence) (i : ℕ) : LocalModels.IsIntegerStep (S.shiftedIndicator T i) (S.lam i) := by
  have hScaled := (isIntegerStep_indicator_one (T i)).smul (S.lam i)
  have shift := floor_scaled_dim_mem_Icc T i
  refine ⟨?_, ?_, hScaled.bounded2.high _ ?_⟩
  · simpa only [shiftedIndicator, Int.cast_neg] using (hScaled.translate2 (-⌊(S.lam i : ℝ) * FiniteRankModel.relativeDimension (T i)⌋)).1
  · rw [shiftedIndicator, Filtration2.step_translate, Filtration2.smul_eq_scaleFiltration, Filtration2.step_scale]
    split_ifs
    · exact Filtration2.step_const_of_le (by linarith [shift.2])
    · exact Filtration2.step_indicator_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]

private theorem shiftedIndicator_firstMoment (T : S.SubmoduleSequence) (i : ℕ) : (S.shiftedIndicator T i).firstMoment = Int.fract (S.lam i * FiniteRankModel.relativeDimension (T i)) := by
  rw [shiftedIndicator, Filtration2.firstMoment_translate, Filtration2.firstMoment_smul, Filtration2.firstMoment_indicator, FiltrationApproximation.mass_eq_one, Int.fract, FiniteRankModel.val_eq_dim,
    NNReal.coe_natCast]
  ring

private theorem shiftedIndicator_D (T : S.SubmoduleSequence) (i : ℕ) : S.d.D (S.shiftedIndicator T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [shiftedIndicator, S.d.D_smul_translate, S.d.D_boolIndicator, NNReal.coe_natCast, mul_neg]

private theorem AdmissibleSubspaceSequence.shiftedIndicator_admissible (h : S.AdmissibleSubspaceSequence T) : S.IsAdmissibleSeq (S.shiftedIndicator T) := by
  refine ⟨fun i => ((ArithmeticModel.isFiniteBasic.indicator2 (h.word i)).smul _).translate2 _, ⟨S.lam, shiftedIndicator_isIntegerStep T, FiltrationApproximation.lambda_isBigO_J_tenth S⟩,
    FiltrationApproximation.isLittleO_lambda_of_div_tendsto S (FiltrationApproximation.tendsto_div_lambda_of_bounded S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [shiftedIndicator_firstMoment, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.eventual_abs_deg_bound
    refine .of_bound C ?_
    filter_upwards [hC, FiltrationApproximation.eventually_pos_lam_sq_mul_J S] with i hi pos
    rw [shiftedIndicator_D, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)

theorem AdmissibleSubspaceSequence.shiftedIndicator_represents (h : S.AdmissibleSubspaceSequence T) : S.IsAdmissibleRep (S.shiftedIndicator T) (S.indicatorPoint T).1 := by
  obtain ⟨w, hw⟩ := h.shiftedIndicator_admissible.exists_represented_point ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (shiftedIndicator_isIntegerStep T i).bounded2.norm_le_of_boundedBy (Nat.cast_nonneg _) (FiltrationApproximation.mass_eq_one S.A).le⟩
  have bdd : w ∈ S.boundedStepSet 1 := ⟨_, hw, .of_forall fun i => by simpa using shiftedIndicator_isIntegerStep T i⟩
  have ex : ∃ x : S.X, S.IsAdmissibleRep (S.shiftedIndicator T) x.1 := ⟨⟨w, boundedStepSet.mem_admissibleLimitSet bdd⟩, hw⟩
  rw [indicatorPoint, dite_eq_left ex]
  exact ex.choose_spec

theorem AdmissibleSubspaceSequence.shiftedIndicator_height (h : S.AdmissibleSubspaceSequence T) : S.ht (S.shiftedIndicator T) = -S.degree4 T := by
  refine ultrafilterLimit_eq_of_tendsto (h.tendsto_normalized_degree.neg.congr' ?_)
  filter_upwards [S.eventually_one_le_lam] with i h₁
  rw [shiftedIndicator_D, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]

theorem AdmissibleSubspaceSequence.D_le_neg_degree (h : S.AdmissibleSubspaceSequence T) : S.D (S.indicatorPoint T) ≤ -S.degree4 T := (S.D_le_ht h.shiftedIndicator_represents).trans_eq h.shiftedIndicator_height

private theorem rescale_shiftedIndicator (T : S.SubmoduleSequence) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.rescaleFiltration (S.shiftedIndicator T) i =
    (Filtration2.indicator2 (T i)).translate2 (-(((⌊(S.lam i : ℝ) * FiniteRankModel.relativeDimension (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine Filtration2.ext (funext fun a => ?_)
  rw [step_rescaleFiltration _ hi, shiftedIndicator, Filtration2.step_translate, Filtration2.step_translate, Filtration2.smul_step_of_ne_zero ne, NNReal.coe_natCast]
  congr 1
  field_simp

private theorem tendsto_floor_dim_div_scale (T : S.SubmoduleSequence) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * FiniteRankModel.relativeDimension (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.limitClass T))) := by
  have small := FiltrationApproximation.tendsto_div_lambda_of_bounded S (f := fun i => Int.fract (S.lam i * FiniteRankModel.relativeDimension (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.latticeUltralimit.tendsto_val_cls T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.eventually_one_le_lam] with i h₁
  rw [Int.fract, FiniteRankModel.val_eq_dim]
  field_simp
  ring

theorem AdmissibleSubspaceSequence.copy_eq_centered_indicator (h : S.AdmissibleSubspaceSequence T) : S.limitFiltration (S.indicatorPoint T) = (Filtration2.indicator2 (S.limitClass T)).centerByFirstMoment := by
  rw [← h.shiftedIndicator_represents.uniform_approx_and_limit_eq_copy.2, S.latticeUltralimit.ultraproduct_congr (S.eventually_one_le_lam.mono fun _ => rescale_shiftedIndicator T),
    (S.latticeUltralimit.ultraproduct_translate (S.latticeUltralimit.ultraproduct_boolIndicator T).1 (tendsto_floor_dim_div_scale T).neg).2, (S.latticeUltralimit.ultraproduct_boolIndicator T).2, Filtration2.centerByFirstMoment,
    Filtration2.firstMoment_indicator]

theorem AdmissibleSubspaceSequence.gram_eq_indicator_gram_copy (h : S.AdmissibleSubspaceSequence T) (x : S.X) : GramCone.pairing2 (S.indicatorPoint T) x = MetricCone.pairing2 (Filtration2.indicator2 (S.limitClass T)) (S.limitFiltration x) := by
  rw [← copyIndex_preservesGram.pairing2, h.copy_eq_centered_indicator, Filtration2.centerByFirstMoment, Filtration2.inner_translate_left, copyIndex_firstMoment_zero, mul_zero, add_zero]

theorem AdmissibleSubspaceSequence.dist_sq_le_lattice_dist (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') : dist (S.indicatorPoint T) (S.indicatorPoint T') ^ 2 ≤ dist2 (S.limitClass T) (S.limitClass T') := by
  rw [← copyIndex_preservesGram.dist_eq3, h.copy_eq_centered_indicator, h'.copy_eq_centered_indicator, ← Filtration2.dist_indicator_sq]
  exact pow_le_pow_left₀ dist_nonneg (Filtration2.dist_centerByFirstMoment_le limitLattice_mass_eq_one _ _) 2

private theorem centered_add_centered {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) : u.centerByFirstMoment ⊞₂ v.centerByFirstMoment = (u ⊞₂ v).centerByFirstMoment := by
  rw [Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate2_translate2, Filtration2.firstMoment_box, neg_add_rev]

theorem AdmissibleSubspaceSequence.subspace_add_eq_sup_add_inf (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') :
    (S.indicatorPoint T ⊞ S.indicatorPoint T' : S.X) = S.indicatorPoint (T ⊔ T') ⊞ S.indicatorPoint (T ⊓ T') := by
  refine limitEmbedding_injective ?_
  rw [copyIndex_preservesGram.box, copyIndex_preservesGram.box, h.copy_eq_centered_indicator, h'.copy_eq_centered_indicator, (h.sup2 h').copy_eq_centered_indicator, (h.inf2 h').copy_eq_centered_indicator, centered_add_centered, centered_add_centered,
    S.class_sup, S.class_inf, Filtration2.indicator_add_eq_sup_add_inf]

end AdmissibleModelData
end AuxiliaryTheory.GrowthScaleModels
