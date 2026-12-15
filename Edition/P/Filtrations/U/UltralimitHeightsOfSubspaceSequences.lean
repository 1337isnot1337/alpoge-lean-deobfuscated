/- Reading edition
Shows admissible subspace sequences are closed under join and meet, rescales shifted
indicators into a lattice ultralimit, and computes heights, Gram pairings and distance
bounds of the resulting limits.
-/

module

public import P.Auxiliary.S.SubspaceUltralimitDegreeData
public import P.Auxiliary.G.GramPairingLayerCakeFormula
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3
import P.Auxiliary.L.LambdaScaleAsymptotics

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L] {T K : L} {x : Filtration2 L} {c : ℝ}

theorem gram_diff_le_of_inf_step_le (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    pairing2 (indicator2 T) x - pairing2 (indicator2 K) x ≤ c * (val T - val K) := by
  haveI := Fact.mk h
  rw [← degree_restrict K T x, ← show mass2 (Set.Icc K T) = val T - val K from CompleteValuedLattice.val_Icc ⊤,
      ← firstMoment_const]
  refine firstMoment_mono2 (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [step_const_of_le ha]
    exact le_top
  · rw [step_const_of_lt ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = K from sup_eq_right.2
      ((inf_comm _ _).trans_le ((inf_le_inf_left T (x.anti ha.le)).trans hc)))).le
theorem le_gram_diff_of_le_step (h : K ≤ T) (hc : T ≤ x.step c) :
    c * (val T - val K) ≤ pairing2 (indicator2 T) x - pairing2 (indicator2 K) x := by
  haveI := Fact.mk h
  rw [← degree_restrict K T x, ← show mass2 (Set.Icc K T) = val T - val K from CompleteValuedLattice.val_Icc ⊤,
      ← firstMoment_const]
  refine firstMoment_mono2 (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [step_const_of_le ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = T by
      rw [inf_eq_right.2 (hc.trans (x.anti ha)), sup_eq_left.2 h])).ge
  · rw [step_const_of_lt ha]
    exact bot_le
private theorem indicator_inf_step_le_sup_inf (T K : L) {a b : ℝ} (h : b ≤ a) :
    (indicator2 T).step a ⊓ (indicator2 K).step b ≤ (indicator2 (T ⊔ K)).step a ⊓ (indicator2 (T ⊓ K)).step b := by
  simp only [step_indicator]
  split_ifs <;> first
    | (simp; done)
    | linarith
    | exact le_inf (inf_le_left.trans le_sup_left) le_rfl
theorem indicator_add_eq_sup_add_inf (T K : L) : indicator2 T ⊞₂ indicator2 K = indicator2 (T ⊔ K) ⊞₂ indicator2 (T ⊓ K) := by
  refine box_eq_of_step_and_firstMoment_le (fun a b => ?_) (by simp only [degree_box, degree_indicator, ValuedLattice.val_sup_add_val_inf2,
      le_refl])
  rcases le_total b a with hab | hab
  · exact (indicator_inf_step_le_sup_inf T K hab).trans (inf_step_le_box_step_add _ _ a b)
  · simpa only [inf_comm, sup_comm, add_comm] using
      (indicator_inf_step_le_sup_inf K T hab).trans (inf_step_le_box_step_add _ _ b a)
theorem inf_steps_le_add_step (x y : Filtration2 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  inf_step_le_box_step_add x y a b
end AuxiliaryTheory.Filtration2

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone ValuedLattice

namespace FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubmoduleSequence}

theorem limitLattice_mass_eq_one : AuxiliaryTheory.mass2 S.LimitLattice = 1 :=
  tendsto_nhds_unique S.latticeUltralimit.tendsto_mass (tendsto_const_nhds.congr fun _ => S.A.mass.symm)
private theorem gram_rescaleFiltration (y y' : ℕ → S.A.M.F) (i : ℕ) :
    MetricCone.pairing2 (S.rescaleFiltration y i) (S.rescaleFiltration y' i) = MetricCone.pairing2 (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [rescaleFiltration, rescaleFiltration, MetricCone.inner_smul_smul, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem step_rescaleFiltration (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.rescaleFiltration y i).step a = (y i).step (a * S.lam i) := by
  rw [rescaleFiltration, Filtration2.smul_step_of_ne_zero (inv_ne_zero (by exact_mod_cast (by linarith : (0 : ℝ) < S.lam i).ne')),
    NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
private theorem DegreeCompatible.approximation_converges (h : S.DegreeCompatible y x.1) : Filtration2.uniformlyApproximableAlong R.U (S.rescaleFiltration y) := by
  refine Filtration2.uniformlyApproximableAlong.of_uniform_approx fun ε hε => ?_
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, y', h', hb⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.rescaleFiltration y', Filtration2.uniformlyApproximableAlong.of_abs_le (a + 1) ?_, ?_⟩
  · filter_upwards [hb, FiltrationApproximation.eventually_one_le_lam S] with i hi hl
    refine Filtration2.SupportedIn.truncate_eq_self ((hi.bounded2.smul ((S.lam i : ℝ≥0)⁻¹)).mono ?_)
    have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
    rw [NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
      inv_mul_le_iff₀ (by linarith)]
    nlinarith
  · filter_upwards [(h.tendsto_dist_ultraproduct h').eventually_lt_const hd] with i hi
    rw [rescaleFiltration, rescaleFiltration, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
    linarith
theorem DegreeCompatible.uniform_approx_and_limit_eq_copy (h : S.DegreeCompatible y x.1) :
    Filtration2.uniformlyApproximableAlong R.U (S.rescaleFiltration y) ∧ S.latticeUltralimit.ultralimitFiltration (S.rescaleFiltration y) = S.copyIndex x := by
  refine ⟨DegreeCompatible.approximation_converges h, ?_⟩
  have hr := S.rep_spec2 x
  rw [copyIndex, ← dist_eq_zero]
  refine tendsto_nhds_unique (S.latticeUltralimit.tendsto_dist_ultraproduct (DegreeCompatible.approximation_converges h) (DegreeCompatible.approximation_converges hr)) ?_
  simpa only [rescaleFiltration, rescaleFiltration, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div,
      dist_self] using h.tendsto_dist_ultraproduct hr
theorem copyIndex_preservesGram : PreservesGram S.copyIndex :=
  ⟨fun x z => show _ = MetricCone.pairing2 x.1 z.1 from tendsto_nhds_unique
    (S.latticeUltralimit.tendsto_scaled_inner (DegreeCompatible.approximation_converges (S.rep_spec2 x)) (DegreeCompatible.approximation_converges (S.rep_spec2 z)))
    (by simpa only [gram_rescaleFiltration] using (S.rep_spec2 x).tendsto_scaled_inner (S.rep_spec2 z))⟩
theorem copyIndex_firstMoment_zero (x : S.X) : (S.copyIndex x).mean2 = 0 :=
  tendsto_nhds_unique (S.latticeUltralimit.tendsto_degree_ultraproduct (DegreeCompatible.approximation_converges (S.rep_spec2 x))) (by
    simpa only [rescaleFiltration, Filtration2.degree_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div] using
      (S.rep_spec2 x).1.mean.tendsto_div_nhds_zero)
theorem limitEmbedding_injective : Function.Injective S.copyIndex :=
  fun x z e => dist_eq_zero.1 (by rw [← (copyIndex_preservesGram (S := S)).dist_eq3 x z, e, dist_self])
private theorem weightLevelSet_mono (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.weightLevelSet T ≤ S.weightLevelSet T' := by
  have e : S.weightLevelSet T = S.weightLevelSet (T ⊓ T') := S.latticeUltralimit.class_eq_of_eventually_eq (h.mono fun i hi => (inf_eq_left.2
      hi).symm)
  rw [e, S.class_inf]
  exact inf_le_right
theorem DegreeCompatible.scaled_step_le_class_of_lt (h : S.DegreeCompatible y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.weightLevelSet (fun i => (y i).step (b i)) ≤ (S.copyIndex x).step β := by
  rw [← (DegreeCompatible.uniform_approx_and_limit_eq_copy h).2, S.latticeUltralimit.ultraproduct_step (DegreeCompatible.uniform_approx_and_limit_eq_copy h).1]
  refine le_iInf₂ fun c hc => weightLevelSet_mono ?_
  filter_upwards [hb.eventually (lt_mem_nhds (hc.trans_le le)),
    FiltrationApproximation.eventually_one_le_lam S] with i hi hl
  rw [step_rescaleFiltration y hl]
  exact (y i).anti ((lt_div_iff₀ (by linarith)).1 hi).le
theorem DegreeCompatible.copy_step_le_of_limit_lt (h : S.DegreeCompatible y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.copyIndex x).step β ≤ S.weightLevelSet fun i => (y i).step (b i) := by
  obtain ⟨c, h₁, h₂⟩ := exists_between lt
  rw [← (DegreeCompatible.uniform_approx_and_limit_eq_copy h).2, S.latticeUltralimit.ultraproduct_step (DegreeCompatible.uniform_approx_and_limit_eq_copy h).1]
  refine (iInf₂_le c h₂).trans (weightLevelSet_mono ?_)
  filter_upwards [hb.eventually (gt_mem_nhds h₁), FiltrationApproximation.eventually_one_le_lam S] with i hi hl
  rw [step_rescaleFiltration y hl]
  exact (y i).anti ((div_lt_iff₀ (by linarith)).1 hi).le
private theorem AdmissibleSubspaceSequence.eventual_deg_sup_add_inf_lower_bound (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 4, ?_⟩
  filter_upwards [hC, hC', FiltrationApproximation.eventually_one_le_lam S, FiltrationApproximation.eventually_one_le_J R] with i h₁ h₂
      h₃ h₄
  have sup := S.d.sup_left (h.word i) (h'.word i)
  have : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (by positivity) ENNReal.toReal_nonneg
  norm_num at sup
  nlinarith
theorem AdmissibleSubspaceSequence.sup2 (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') : S.AdmissibleSubspaceSequence (T ⊔ T') :=
  let ⟨C, hC⟩ := AdmissibleSubspaceSequence.eventual_deg_sup_add_inf_lower_bound h h'
  ⟨fun i => (h.word i).sup (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ ((h.word i).inf (h'.word i))))⟩
theorem AdmissibleSubspaceSequence.inf2 (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') : S.AdmissibleSubspaceSequence (T ⊓ T') :=
  let ⟨C, hC⟩ := AdmissibleSubspaceSequence.eventual_deg_sup_add_inf_lower_bound h h'
  ⟨fun i => (h.word i).inf (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ ((h.word i).sup (h'.word i))))⟩
private theorem AdmissibleSubspaceSequence.eventual_abs_deg_bound (h : S.AdmissibleSubspaceSequence T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  let ⟨C, hC⟩ := h.deg
  ⟨C, hC.mono fun i hi => abs_le.2 ⟨hi, by linarith [S.d.nonpos _ (h.word i)]⟩⟩
theorem AdmissibleSubspaceSequence.tendsto_normalized_degree (h : S.AdmissibleSubspaceSequence T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.degree4 T)) := by
  obtain ⟨C, hC⟩ := AdmissibleSubspaceSequence.eventual_abs_deg_bound h
  refine tendsto_ultrafilterLimit_of_bounded R.U (C := C) ?_
  filter_upwards [hC, FiltrationApproximation.eventually_one_le_lam S, FiltrationApproximation.eventually_one_le_J R] with i h₁ h₂ h₃
  rw [abs_div, abs_of_pos (show (0 : ℝ) < S.lam i * R.J i by nlinarith), div_le_iff₀ (by nlinarith)]
  exact h₁
private theorem isIntegerStep_indicator_one (U : S.A.M.Sub Unit) : LocalModels.IsIntegerStep (Filtration2.indicator2 U) 1 := by
  refine ⟨fun a => ?_, Filtration2.step_indicator_of_nonpos U (by simp), Filtration2.step_indicator_of_one_lt U (by simp)⟩
  have e : ∀ z : ℤ, ((⌈a⌉ : ℤ) : ℝ) ≤ z ↔ a ≤ z := fun z => by exact_mod_cast Int.ceil_le
  simp only [Filtration2.step_indicator, ← Int.cast_zero (R := ℝ), ← Int.cast_one (R := ℝ), e]
private theorem floor_scaled_dim_mem_Icc (T : S.SubmoduleSequence) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * FiniteRankModel.size2 (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) :=
  ⟨by exact_mod_cast Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg _)),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      rw [← FiniteRankModel.val_eq_dim, ← FiltrationApproximation.mass_eq_one S.A]
      exact CompleteValuedLattice.val_le_total _))⟩
theorem shiftedIndicator_isIntegerStep (T : S.SubmoduleSequence) (i : ℕ) : LocalModels.IsIntegerStep (S.shiftedIndicator T i) (S.lam i) := by
  rcases Nat.eq_zero_or_pos (S.lam i) with h0 | hpos
  · simpa [shiftedIndicator, h0, MetricCone.zero_smul'] using LocalModels.IsIntegerStep.topPath
  have hl : (0 : ℝ) < S.lam i := by exact_mod_cast hpos
  obtain ⟨s0, s1⟩ := floor_scaled_dim_mem_Icc T i
  have base := ((isIntegerStep_indicator_one (T i)).smul (S.lam i)).translate2 (-⌊(S.lam i : ℝ) * FiniteRankModel.size2 (T i)⌋)
  simp only [shiftedIndicator, LocalModels.IsIntegerStep, Filtration2.step_translate, Filtration2.smul_step_of_ne_zero (by exact_mod_cast hpos.ne' :
    (S.lam i : ℝ≥0) ≠ 0), NNReal.coe_natCast, Int.cast_neg, sub_neg_eq_add] at base ⊢
  refine ⟨base.1, Filtration2.step_indicator_of_nonpos _ ?_, Filtration2.step_indicator_of_one_lt _ ?_⟩
  · rw [div_le_iff₀ hl]
    linarith
  · rw [lt_div_iff₀ hl]
    linarith
private theorem shiftedIndicator_D (T : S.SubmoduleSequence) (i : ℕ) : S.d.D (S.shiftedIndicator T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [shiftedIndicator, S.d.D_smul_translate, S.d.D_boolIndicator, NNReal.coe_natCast]
  ring
private theorem AdmissibleSubspaceSequence.shiftedIndicator_admissible (h : S.AdmissibleSubspaceSequence T) : S.IsAdmissibleExtension (S.shiftedIndicator T) := by
  obtain ⟨C, hC⟩ := AdmissibleSubspaceSequence.eventual_abs_deg_bound h
  refine ⟨fun i => ((ArithmeticModel.isFiniteBasic.indicator2 (h.word i)).smul _).translate2 _,
    ⟨S.lam, fun i => shiftedIndicator_isIntegerStep T i, FiltrationApproximation.lambda_isBigO_J_tenth S⟩,
    FiltrationApproximation.isLittleO_lambda_of_div_tendsto S
      (FiltrationApproximation.tendsto_div_lambda_of_bounded S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [shiftedIndicator, Filtration2.degree_translate, Filtration2.degree_smul, Filtration2.degree_indicator, FiltrationApproximation.mass_eq_one,
      FiniteRankModel.val_eq_dim, NNReal.coe_natCast, mul_one, ← sub_eq_add_neg, ← Int.fract,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, FiltrationApproximation.eventually_one_le_J R] with i h₁ h₂
    have hLamNonneg : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
    rw [shiftedIndicator_D, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hLamNonneg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.J i)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hLamNonneg]
theorem AdmissibleSubspaceSequence.shiftedIndicator_represents (h : S.AdmissibleSubspaceSequence T) : S.DegreeCompatible (S.shiftedIndicator T) (S.valClosure T).1 := by
  obtain ⟨x, hx⟩ := (AdmissibleSubspaceSequence.shiftedIndicator_admissible h).exists_measurable_rep ⟨1, .of_forall fun i => by
    simpa using (shiftedIndicator_isIntegerStep T i).bounded2.norm_le_of_boundedBy (Nat.cast_nonneg _)
      (FiltrationApproximation.mass_eq_one S.A).le⟩
  have ex : ∃ x : S.X, S.DegreeCompatible (S.shiftedIndicator T) x.1 :=
    ⟨⟨x, boundedStepSet.pairModel_property (a := 1) ⟨_, hx, .of_forall fun i => by simpa using shiftedIndicator_isIntegerStep T i⟩⟩, hx⟩
  rw [valClosure, dif_pos ex]
  exact ex.choose_spec
theorem AdmissibleSubspaceSequence.shiftedIndicator_height (h : S.AdmissibleSubspaceSequence T) : S.ht (S.shiftedIndicator T) = -S.degree4 T := by
  refine ultrafilterLimit_eq_of_tendsto ((AdmissibleSubspaceSequence.tendsto_normalized_degree h).neg.congr' ?_)
  filter_upwards [FiltrationApproximation.eventually_one_le_lam S, FiltrationApproximation.eventually_one_le_J R] with i h₁ h₂
  rw [shiftedIndicator_D]
  field_simp
theorem AdmissibleSubspaceSequence.D_le_neg_degree (h : S.AdmissibleSubspaceSequence T) : S.D (S.valClosure T) ≤ -S.degree4 T :=
  (S.D_le_ht (AdmissibleSubspaceSequence.shiftedIndicator_represents h)).trans_eq (AdmissibleSubspaceSequence.shiftedIndicator_height h)
private theorem rescale_shiftedIndicator (T : S.SubmoduleSequence) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.rescaleFiltration (S.shiftedIndicator T) i =
    (Filtration2.indicator2 (T i)).translate2 (-(((⌊(S.lam i : ℝ) * FiniteRankModel.size2 (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have hl : (0 : ℝ) < S.lam i := by linarith
  have hLamNeZero : (S.lam i : ℝ≥0) ≠ 0 := by exact_mod_cast hl.ne'
  ext a
  rw [step_rescaleFiltration _ hi]
  simp only [shiftedIndicator, Filtration2.step_translate, Filtration2.smul_step_of_ne_zero hLamNeZero, NNReal.coe_natCast,
    sub_neg_eq_add]
  congr 1
  field_simp
theorem AdmissibleSubspaceSequence.copy_eq_centered_indicator (h : S.AdmissibleSubspaceSequence T) : S.copyIndex (S.valClosure T) = (Filtration2.indicator2 (S.weightLevelSet T)).center2 := by
  obtain ⟨γ, e⟩ : ∃ γ, S.copyIndex (S.valClosure T) = (Filtration2.indicator2 (S.weightLevelSet T)).translate2 γ := ⟨_, by
    rw [← (DegreeCompatible.uniform_approx_and_limit_eq_copy (AdmissibleSubspaceSequence.shiftedIndicator_represents h)).2,
      S.latticeUltralimit.ultraproduct_congr ((FiltrationApproximation.eventually_one_le_lam S).mono fun i hi => rescale_shiftedIndicator T hi),
      (S.latticeUltralimit.ultraproduct_translate (S.latticeUltralimit.ultraproduct_boolIndicator T).1 (tendsto_ultrafilterLimit_of_bounded R.U (C := 1) ?_)).2,
      (S.latticeUltralimit.ultraproduct_boolIndicator T).2]
    filter_upwards [FiltrationApproximation.eventually_one_le_lam S] with i hi
    rw [abs_neg, abs_div, abs_of_nonneg (floor_scaled_dim_mem_Icc T i).1, Nat.abs_cast, div_le_one (by linarith)]
    exact (floor_scaled_dim_mem_Icc T i).2⟩
  rw [← Filtration2.truncation_translate limitLattice_mass_eq_one _ γ, ← e, Filtration2.center2, copyIndex_firstMoment_zero, neg_zero, Filtration2.translate_zero]
theorem AdmissibleSubspaceSequence.gram_eq_indicator_gram_copy (h : S.AdmissibleSubspaceSequence T) (x : S.X) :
    GramCone.pairing2 (S.valClosure T) x = MetricCone.pairing2 (Filtration2.indicator2 (S.weightLevelSet T)) (S.copyIndex x) := by
  rw [← (copyIndex_preservesGram (S := S)).pairing2, AdmissibleSubspaceSequence.copy_eq_centered_indicator h, Filtration2.center2, Filtration2.inner_translate_left, copyIndex_firstMoment_zero, mul_zero,
    add_zero]
theorem AdmissibleSubspaceSequence.dist_sq_le_lattice_dist (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') :
    dist (S.valClosure T) (S.valClosure T') ^ 2 ≤ dist2 (S.weightLevelSet T) (S.weightLevelSet T') := by
  rw [← (copyIndex_preservesGram (S := S)).dist_eq3, AdmissibleSubspaceSequence.copy_eq_centered_indicator h, AdmissibleSubspaceSequence.copy_eq_centered_indicator h', ← Filtration2.dist_indicator_sq]
  exact pow_le_pow_left₀ dist_nonneg (Filtration2.dist_truncation_le (limitLattice_mass_eq_one (S := S)) _ _) 2
private theorem centered_add_centered {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) : u.center2 ⊞₂ v.center2 = (u ⊞₂ v).center2 := by
  have e : ∀ (a b : Filtration2 L) (c : ℝ), a ⊞₂ b.translate2 c = (a ⊞₂ b).translate2 c := fun a b c => by
    rw [MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm]
  rw [Filtration2.center2, Filtration2.center2, Filtration2.center2, Filtration2.box_translate_left, e, Filtration2.translate2_translate2, Filtration2.degree_box]
  congr 1
  ring
theorem AdmissibleSubspaceSequence.subspace_add_eq_sup_add_inf (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') :
    (S.valClosure T ⊞ S.valClosure T' : S.X) = S.valClosure (T ⊔ T') ⊞ S.valClosure (T ⊓ T') := by
  refine limitEmbedding_injective ?_
  rw [(copyIndex_preservesGram (S := S)).box, (copyIndex_preservesGram (S := S)).box, AdmissibleSubspaceSequence.copy_eq_centered_indicator h, AdmissibleSubspaceSequence.copy_eq_centered_indicator h',
    AdmissibleSubspaceSequence.copy_eq_centered_indicator (h.sup2 h'), AdmissibleSubspaceSequence.copy_eq_centered_indicator (h.inf2 h'), centered_add_centered, centered_add_centered, S.class_sup, S.class_inf,
    Filtration2.indicator_add_eq_sup_add_inf]
end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
