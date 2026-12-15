/- Reading edition
Shows that reduction modulo primes nearly commutes with joins and meets up to the local
defect. Representing reductions are closed under ⊔ and ⊓, and valuations converge.
Ultralimit step functions are continuous under Gaussian laws.
-/

module

public import P.Auxiliary.W.WeightedShiftedRelationEstimates
public import P.Auxiliary.C.ControlledApproximationOfReductions
import P.Auxiliary.L.LocalHeightsUnderMatrixOperations
import P.Auxiliary.G.GaussianPairMeasureContinuity
import P.Auxiliary.L.LambdaScaleAsymptotics
import P.Auxiliary.C.ClosedBoundedSublattices

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone ValuedLattice

namespace FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubmoduleSequence}
variable {V V' : S.ResidueSubspaceFamily} {w : S.PrimeFiltrationFamily}

private theorem val_red (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := by
  simpa only [FiniteRankModel.val_eq_dim] using S.A.dim_red P U

private theorem val_red_sup_sub_le (P : Nat.Primes) {U U' : S.A.M.Sub Unit}
    (h : S.A.Generated U) (h' : S.A.Generated U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.localJoinDefect P U U' := by
  have key := AuxiliaryTheory.ArithmeticModel.rel_red_sup_le_rel_lift_sup (A := S.A) P {true, false} fun b => cond b U U'
  simp only [Finset.sup_insert, Finset.sup_singleton, Bool.cond_true, Bool.cond_false] at key
  rw [FiniteRankModel.rel_eq_ofReal, ValuedLattice.rel_eq_val_sup_sub,
    sup_eq_left.mpr ((S.A.red P).mono.le_map_sup U U')] at key
  refine (ENNReal.ofReal_le_iff_le_toReal ?_).mp key
  rw [← AuxiliaryTheory.ArithmeticModel.localTau_add_eq_rel_lift_sup]
  exact AuxiliaryTheory.ArithmeticModel.extendedLocalDefect_ne_top P (S.d.summable _ _ (SubmoduleModel.Generated.blockSum h h'))

theorem dist_red_sup_inf_le (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.Generated U) (h' : S.A.Generated U') :
    dist2 (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.localJoinDefect P U U' ∧
    dist2 (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.localJoinDefect P U U' := by
  constructor
  · rw [valDist_comm, valDist_of_le ((S.A.red P).mono.le_map_sup U U')]
    exact val_red_sup_sub_le P h h'
  · rw [valDist_of_le ((S.A.red P).mono.map_inf_le U U')]
    linarith [ValuedLattice.val_sup_add_val_inf2 (S.A.red P U) (S.A.red P U'), ValuedLattice.val_sup_add_val_inf2 U U',
      val_red P (U ⊓ U'), val_red P (U ⊔ U'), val_red P U, val_red P U',
      val_red_sup_sub_le P h h']

private theorem AdmissibleSubspaceSequence.sum_defect_mul_log_le (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.localJoinDefect P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendsto_normalized_join_defect h').eventually_lt_const (lt_add_one _), R.hU S.eventualGrowthBound,
    FiltrationApproximation.eventually_one_le_J R, FiltrationApproximation.eventually_one_le_lam S,
    R.tendsto_scale_atTop.eventually_ge_atTop (S.joinDefect T T' + 1)] with i hi hl hIndexJ h1 hι s
  rw [div_lt_iff₀ (by positivity)] at hi
  have hLowerLeBase := hl.trans (Real.rpow_le_self_of_one_le hIndexJ (by norm_num))
  have := mul_le_mul hι (mul_le_mul_of_nonneg_right hLowerLeBase (by linarith : (0 : ℝ) ≤ R.J i))
    (by positivity) (by linarith)
  simp only [mul_comm (S.A.localJoinDefect _ _ _)]
  linarith [sum_log_mul_defect_le_tsum (h.word i) (h'.word i) s,
    pow_le_pow_right₀ hIndexJ (show 3 ≤ 4 by norm_num)]

private theorem AdmissibleSubspaceSequence.tendsto_defect_zero (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.localJoinDefect p.2 (T p.1) (T' p.1)) R.indexedPrimeFilter (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ => ENNReal.toReal_nonneg)
    (R.eventually_primes_le_inv_sq _ (.of_forall fun _ _ => ENNReal.toReal_nonneg) (h.sum_defect_mul_log_le h'))
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop two_ne_zero).comp (R.tendsto_scale_atTop.comp R.tendsto_fst_primesFilter))

private theorem dist_sup_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    dist2 (a ⊔ a') (b ⊔ b') ≤ dist2 a b + dist2 a' b' := by
  refine (valDist_triangle _ (b ⊔ a') _).trans (add_le_add (valDist_sup_le a b a') ?_)
  rw [sup_comm b a', sup_comm b b']
  exact valDist_sup_le a' b' b

private theorem dist_inf_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    dist2 (a ⊓ a') (b ⊓ b') ≤ dist2 a b + dist2 a' b' := by
  refine (valDist_triangle _ (b ⊓ a') _).trans (add_le_add (valDist_inf_le a b a') ?_)
  rw [inf_comm b a', inf_comm b b']
  exact valDist_inf_le a' b' b

theorem RepresentsReduction.sup2 (h : S.RepresentsReduction T V) (h' : S.RepresentsReduction T' V') : S.RepresentsReduction (T ⊔ T') (V ⊔ V') := by
  exact ⟨h.tm.sup2 h'.tm, squeeze_zero (fun _ => valDist_nonneg _ _) (fun p => (valDist_triangle _ _ _).trans
    (add_le_add (dist_red_sup_inf_le p.2 (h.tm.word _) (h'.tm.word _)).1 (dist_sup_le_add _ _ _ _)))
    (by simpa using (h.tm.tendsto_defect_zero h'.tm).add (h.controlled_approx_of_same_point.add h'.controlled_approx_of_same_point))⟩

theorem RepresentsReduction.inf2 (h : S.RepresentsReduction T V) (h' : S.RepresentsReduction T' V') : S.RepresentsReduction (T ⊓ T') (V ⊓ V') := by
  exact ⟨h.tm.inf2 h'.tm, squeeze_zero (fun _ => valDist_nonneg _ _) (fun p => (valDist_triangle _ _ _).trans
    (add_le_add (dist_red_sup_inf_le p.2 (h.tm.word _) (h'.tm.word _)).2 (dist_inf_le_add _ _ _ _)))
    (by simpa using (h.tm.tendsto_defect_zero h'.tm).add (h.controlled_approx_of_same_point.add h'.controlled_approx_of_same_point))⟩

private theorem tendsto_val_red (T : S.SubmoduleSequence) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.indexedPrimeFilter (𝓝 (val (S.weightLevelSet T))) := by
  exact ((S.latticeUltralimit.tendsto_val_of_dist_tendsto_zero T).comp R.tendsto_fst_primesFilter).congr fun p => (val_red p.2 (T p.1)).symm

private theorem RepresentsReduction.tendsto_val2 (h : S.RepresentsReduction T V) :
    Tendsto (fun p => val (V p)) R.indexedPrimeFilter (𝓝 (val (S.weightLevelSet T))) := by
  exact (tendsto_val_red T).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_val_sub_le_valDist _ _) h.controlled_approx_of_same_point)

theorem RepresentsReduction.tendsto_rel (h : S.RepresentsReduction T V) (h' : S.RepresentsReduction T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.indexedPrimeFilter (𝓝 (rel (S.weightLevelSet T) (S.weightLevelSet T'))) := by
  have := h.tendsto_val2.sub (h.inf2 h').tendsto_val2
  rw [S.class_inf] at this
  exact this

private theorem eventually_lam_pos : ∀ᶠ p in R.indexedPrimeFilter, (0 : ℝ) < S.lam p.1 := by
  exact R.tendsto_fst_primesFilter.eventually ((FiltrationApproximation.eventually_one_le_lam S).mono fun _ => zero_lt_one.trans_le)

private theorem tendsto_mul_lam_div_lam (c : ℝ) :
    Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) := by
  refine tendsto_const_nhds.congr' ((FiltrationApproximation.eventually_one_le_lam S).mono fun i h => ?_)
  exact (mul_div_cancel_right₀ c (zero_lt_one.trans_le h).ne').symm

private theorem ControlledApprox.tendsto_rel_zero {w' : S.PrimeFiltrationFamily} (e : S.ControlledApprox w w') {a b : ℕ × Nat.Primes → ℝ}
    {α β : ℝ} (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.indexedPrimeFilter (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.indexedPrimeFilter (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.indexedPrimeFilter (𝓝 0) := by
  have hq := (e.tendsto_div_nhds_zero.pow 2).div_const (((α - β) / 2) ^ 2)
  rw [zero_pow two_ne_zero, zero_div] at hq
  refine squeeze_zero' (.of_forall fun _ => rel_nonneg _ _) ?_ hq
  filter_upwards [(ha.sub hb).eventually (lt_mem_nhds (by linarith : (α - β) / 2 < α - β)),
    eventually_lam_pos] with p hp hl
  rw [← sub_div, lt_div_iff₀ hl] at hp
  have hr : 0 < (S.lam p.1 : ℝ) * ((α - β) / 2) := mul_pos hl (by linarith)
  calc _ ≤ rel ((w p).step (a p)) ((w' p).step (a p - S.lam p.1 * ((α - β) / 2))) :=
        rel_anti_right _ ((w' p).anti (by linarith))
    _ ≤ _ := by
      rw [div_pow, div_div, ← mul_pow, le_div_iff₀ (pow_pos hr 2)]
      linarith [Filtration2.sq_mul_rel_le_dist_sq (w p) (w' p) (a p) hr]

private theorem eventually_rel_red_add_lt {ε : ℝ} (h : rel (S.weightLevelSet T) (S.weightLevelSet T') < ε)
    {e : ℕ × Nat.Primes → ℝ} (he : Tendsto e R.indexedPrimeFilter (𝓝 0)) :
    ∀ᶠ p in R.indexedPrimeFilter, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have hT := ((tendsto_val_red T).sub (tendsto_val_red (T ⊓ T'))).add he
  filter_upwards [hT.eventually (gt_mem_nhds (by simpa [rel] using h))] with p hp
  have : val (S.A.red p.2 ((T ⊓ T') p.1)) ≤ _ :=
    ValuedLattice.strict.monotone ((S.A.red p.2).monotone.map_inf_le (T p.1) (T' p.1))
  unfold rel; linarith

section PrimeWeights
variable (h : S.IntegralChangeOfBasis x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.indexedPrimeFilter (𝓝 β))
include h hb

private theorem IntegralChangeOfBasis.tendsto_rel_red_step_zero (lt : β < γ) (hT : S.weightLevelSet T ≤ (S.copyIndex x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.indexedPrimeFilter (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (tendsto_mul_lam_div_lam (S := S) ((β + γ) / 2)).comp R.tendsto_fst_primesFilter
  have hle := hT.trans (DegreeCompatible.copy_step_le_of_limit_lt (S := S) hy (tendsto_mul_lam_div_lam ((β + γ) / 2)) (by linarith))
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (rel_nonneg _ _),
    fun ε hε => ?_⟩
  refine (eventually_rel_red_add_lt ((rel_eq_zero_of_le hle).trans_lt hε)
    (ControlledApprox.tendsto_rel_zero (a := fun p => (β + γ) / 2 * S.lam p.1) hn hc hb
      (by linarith))).mono
    fun p hp => (rel_triangle _ _ _).trans_lt hp

private theorem IntegralChangeOfBasis.tendsto_rel_step_red_zero (lt : γ < β) (hT : (S.copyIndex x).step γ ≤ S.weightLevelSet T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.indexedPrimeFilter (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (tendsto_mul_lam_div_lam (S := S) ((β + γ) / 2)).comp R.tendsto_fst_primesFilter
  have hle := (DegreeCompatible.scaled_step_le_class_of_lt (S := S) hy (tendsto_mul_lam_div_lam ((β + γ) / 2)) (by linarith)).trans hT
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (rel_nonneg _ _),
    fun ε hε => ?_⟩
  refine (eventually_rel_red_add_lt ((rel_eq_zero_of_le hle).trans_lt hε)
    (ControlledApprox.tendsto_rel_zero (b := fun p => (β + γ) / 2 * S.lam p.1) (ControlledApprox.symm hn) hb hc
      (by linarith))).mono fun p hp => ?_
  exact (rel_triangle _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem IntegralChangeOfBasis.val_step_le_of_tendsto2 (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.indexedPrimeFilter (𝓝 G)) :
    val ((S.copyIndex x).step γ) ≤ G := by
  have e := h.tendsto_rel_red_step_zero hb lt (S.class_representative ((S.copyIndex x).step γ)).le
  have := le_of_tendsto_of_tendsto ((tendsto_val_red (S.outputMatrix ((S.copyIndex x).step γ))).sub e)
    hG (.of_forall fun p => by simp only [rel, sub_sub_cancel]; exact val_mono inf_le_right)
  rwa [sub_zero, S.class_representative] at this

private theorem IntegralChangeOfBasis.le_val_step_of_tendsto (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.indexedPrimeFilter (𝓝 G)) :
    G ≤ val ((S.copyIndex x).step γ) := by
  have e := h.tendsto_rel_step_red_zero hb lt (S.class_representative ((S.copyIndex x).step γ)).ge
  have := le_of_tendsto_of_tendsto hG ((tendsto_val_red (S.outputMatrix ((S.copyIndex x).step γ))).add e)
    (.of_forall fun p => by
      dsimp only [rel]; rw [add_sub_left_comm]
      exact le_add_of_nonneg_right (sub_nonneg.2 (val_mono inf_le_right)))
  rwa [add_zero, S.class_representative] at this

end PrimeWeights

theorem IntegralChangeOfBasis.approx_step_of_continuousAt (h : S.IntegralChangeOfBasis x w) {β : ℝ}
    (hc : ContinuousAt (fun c => val ((S.copyIndex x).step c)) β) (hT : S.AdmissibleSubspaceSequence T)
    (e : S.weightLevelSet T = (S.copyIndex x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.indexedPrimeFilter (𝓝 β)) :
    S.RepresentsReduction T fun p => (w p).step (b p) := by
  refine ⟨hT, tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le
    (valDist_nonneg _ _), fun ε hε => ?_⟩⟩
  have hEventuallyBall := hc.eventually_mem (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨γ, lt, hγ⟩ := hEventuallyBall.exists_gt
  obtain ⟨γ', hGammaMem, hγ'⟩ := hEventuallyBall.exists_lt
  simp only [Metric.mem_ball, Real.dist_eq] at hγ hγ'
  filter_upwards [eventually_rel_red_add_lt (T' := S.outputMatrix ((S.copyIndex x).step γ)) (ε := ε / 2) (by
      rw [e, S.class_representative, rel_eq_val_sup_sub, sup_eq_left.2 ((S.copyIndex x).anti lt.le)]
      linarith [(abs_lt.1 hγ).1]) (h.tendsto_rel_red_step_zero hb lt (S.class_representative _).le),
    eventually_rel_red_add_lt (T := S.outputMatrix ((S.copyIndex x).step γ')) (T' := T) (ε := ε / 2) (by
      rw [e, S.class_representative, rel_eq_val_sup_sub, sup_eq_left.2 ((S.copyIndex x).anti hGammaMem.le)]
      linarith [(abs_lt.1 hγ').2]) (h.tendsto_rel_step_red_zero hb hGammaMem (S.class_representative _).ge)] with p p1 p2
  rw [valDist_eq_rel_add_rel, ← add_halves ε]
  exact add_lt_add ((rel_triangle _ _ _).trans_lt p1)
    ((rel_triangle _ _ _).trans_lt ((add_comm _ _).trans_lt p2))

private theorem val_step_mul_of_gaussian {L : Type*} [CompleteValuedLattice L] {y : Filtration2 L} {d t : ℝ} (pos : 0 < t)
    (law : y.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = scaledGaussianTail (d / t) c := by
  have hg : ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal =
      (ProbabilityTheory.gaussianReal 0 1).map (d * ·) := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [sq_nonneg]
  rw [← Filtration2.distribution_Ici, law, hg, map_measureReal_apply (measurable_const_mul d) measurableSet_Ici,
    scaledGaussianTail]
  congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div,
    le_div_iff₀ pos]

theorem IntegralChangeOfBasis.continuous_val_step_of_gaussian (h : S.IntegralChangeOfBasis x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.indexedPrimeFilter,
      (w p).extendedGroupLaw = ProbabilityTheory.gaussianReal 0 (MetricCone.norm2 (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.copyIndex x).step c) := by
  have hN : Continuous fun c => scaledGaussianTail (norm2 x) c := continuous_iff_continuousAt.2 fun c =>
    (GramFactorization.continuous_at_scaled_gaussian_tail (dist_ne_zero.2 hx) c).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hG (c : ℝ) : Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.indexedPrimeFilter
      (𝓝 (scaledGaussianTail (norm2 x) c)) :=
    ((GramFactorization.continuous_at_scaled_gaussian_tail (dist_ne_zero.2 hx) c).tendsto.comp
      (h.tendsto_scaled_norm.prodMk_nhds tendsto_const_nhds)).congr'
      (by filter_upwards [hw, eventually_lam_pos] with p hp hl using (val_step_mul_of_gaussian hl hp c).symm)
  convert hN using 1
  funext γ
  exact le_antisymm
    (ge_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.val_step_le_of_tendsto2 ((tendsto_mul_lam_div_lam c).comp R.tendsto_fst_primesFilter) hc (hG c)))
    (le_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.le_val_step_of_tendsto ((tendsto_mul_lam_div_lam c).comp R.tendsto_fst_primesFilter) hc (hG c)))

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
