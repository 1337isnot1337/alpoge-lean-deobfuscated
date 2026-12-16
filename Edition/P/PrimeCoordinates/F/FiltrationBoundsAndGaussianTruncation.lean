/- Reading edition
Establishes filtration bounds under cone operations and projections, derives truncation
error estimates from Gaussian moments and verifies those moments for adapted partition
paths.
-/

module

public import P.PrimeCoordinates.S.ScaleFilterAndGoodPrimeBounds
public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationDiscretizationEstimates
import P.Auxiliary.S.StandardGaussianMomentFormulas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

section Exact
variable {L : Type*} [CompleteValuedLattice L]

private theorem isBoundedBy_iff_step_bounds {z : Filtration2 L} {R : ℝ} : IsBoundedBy z R ↔ z.SupportedIn R :=
  ⟨fun h => ⟨fun _ ha => top_unique (h.1.symm.le.trans (z.anti ha)), h.2⟩,
    fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem IsBoundedBy.mono {z : Filtration2 L} {R R' : ℝ} (h : IsBoundedBy z R) (hR : R ≤ R') : IsBoundedBy z R' :=
  isBoundedBy_iff_step_bounds.2 ((isBoundedBy_iff_step_bounds.1 h).mono hR)
theorem IsBoundedBy.radius_nonneg2 {z : Filtration2 L} {R : ℝ} (h : IsBoundedBy z R) (hL : mass2 L = 1) : 0 ≤ R := by
  by_contra hR
  have e := h.2 (-R) (by linarith)
  rw [h.1] at e
  exact one_ne_zero (hL.symm.trans (show mass2 L = 0 by rw [mass2, e, CompleteValuedLattice.val_bot]))
theorem IsBoundedBy.norm_le_of_boundedBy {z : Filtration2 L} {R : ℝ} (h : IsBoundedBy z R) (hL : mass2 L = 1) :
    norm2 z ≤ R ∧ |z.mean2| ≤ R := by
  have hn := (isBoundedBy_iff_step_bounds.1 h).norm_le_of_boundedBy (h.radius_nonneg2 hL) hL.le
  exact ⟨hn, (Filtration2.abs_firstMoment_le_norm_of_mass_one hL z).trans hn⟩
theorem IsBoundedBy.smul {z : Filtration2 L} {R : ℝ} (h : IsBoundedBy z R) (c : ℝ≥0) : IsBoundedBy (c • z) (c * R) :=
  isBoundedBy_iff_step_bounds.2 ((isBoundedBy_iff_step_bounds.1 h).smul c)
theorem IsBoundedBy.translate2 {z : Filtration2 L} {R : ℝ} (h : IsBoundedBy z R) (c : ℝ) :
    IsBoundedBy (z.translate2 c) (R + |c|) := by
  refine ⟨?_, fun a ha => ?_⟩ <;> rw [Filtration2.step_translate]
  exacts [top_unique (h.1.symm.le.trans (z.anti (by linarith [neg_abs_le c]))),
    h.2 _ (by linarith [le_abs_self c])]
theorem IsBoundedBy.box {y z : Filtration2 L} {R R' : ℝ} (h : IsBoundedBy y R) (h' : IsBoundedBy z R') :
    IsBoundedBy (y ⊞₂ z) (R + R') := by
  refine ⟨top_unique ?_, fun a ha => bot_unique ?_⟩
  · simpa [h.1, h'.1, neg_add_rev, add_comm] using Filtration2.inf_step_le_box_step_add y z (-R) (-R')
  refine (Filtration2.sum_step_le (z := Filtration2.const (R + R')) (fun b c => ?_) a).trans
    (Filtration2.step_const_of_lt ha).le
  rcases lt_or_ge R b with hb | hb
  · simp [h.2 b hb]
  rcases lt_or_ge R' c with hc | hc
  · simp [h'.2 c hc]
  simp [Filtration2.step_const_of_le (by linarith : b + c ≤ R + R')]
theorem isBoundedBy_truncate (a : ℝ≥0) (z : Filtration2 L) : IsBoundedBy (z.truncate2 a) a :=
  isBoundedBy_iff_step_bounds.2 (Filtration2.truncate_supportedIn z a)
theorem IsBoundedBy.truncate_eq_self {z : Filtration2 L} {a : ℝ≥0} (h : IsBoundedBy z a) : z.truncate2 a = z :=
  (isBoundedBy_iff_step_bounds.1 h).truncate_eq_self
theorem dist_truncation_le (hL : mass2 L = 1) (y : Filtration2 L) {x : Filtration2 L} (hx : x.mean2 = 0) :
    dist y.center2 x ≤ dist y x ∧ |y.mean2| ≤ dist y x := by
  have hc : x.center2 = x := by rw [Filtration2.center2, hx, neg_zero, Filtration2.translate_zero]
  have d := Filtration2.dist_truncation_le hL y x
  have e := Filtration2.dist_sq_eq_truncation_add_degree hL y x
  rw [hc] at d e; rw [hx, sub_zero] at e
  exact ⟨d, abs_le_of_sq_le_sq (by linarith [sq_nonneg (dist y.center2 x)]) dist_nonneg⟩
private theorem sq_excess_le_even_power {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (by linarith), zero_pow two_ne_zero, pow_mul t]; positivity
  have h1 : 1 ≤ t ^ 2 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  calc _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) := by
        rw [max_eq_left (by linarith), mul_div_cancel₀ _ (by positivity)]
        nlinarith [abs_nonneg t, sq_abs t]
    _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) ^ k := by gcongr; exact le_self_pow₀ h1 (by omega)
    _ = _ := by rw [div_pow, ← pow_mul, ← pow_mul]; ring
theorem HasGaussianMoments.dist_truncate_eq {L : Type} [CompleteValuedLattice L] {x : Filtration2 L} (h : HasGaussianMoments x) {σ : ℝ} (hσ : norm2 x ≤ σ)
    {a : ℝ≥0} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    dist x (x.truncate2 a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  obtain ⟨hint, hAtK⟩ := h k
  rw [Filtration2.dist_truncate_sq]
  calc _ ≤ ∫ t, (a : ℝ) ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.extendedGroupLaw :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hint.const_mul _)
          (.of_forall (sq_excess_le_even_power ha hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * (((2 * k) ^ k : ℕ) * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        refine hAtK.trans (mul_le_mul ?_ (pow_le_pow_left₀ (normOf_nonneg x) hσ _)
          (pow_nonneg (normOf_nonneg x) _) (by positivity))
        exact_mod_cast doubleFactorial_odd_le_pow k
    _ = _ := by push_cast; simp only [div_pow, mul_pow, ← pow_mul]; ring
private theorem ceil_moment_factor_le_exp_neg {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ)
    (h : 10 * √t * σ ≤ a) : (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hn : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at hs
  have hr : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg σ), mul_nonneg (by linarith : 0 ≤ t - 2)
      (sq_nonneg σ), mul_le_mul_of_nonneg_right Real.exp_neg_one_gt_d9.le (sq_nonneg a)]
  refine (pow_le_pow_left₀ (by positivity) hr _).trans ?_
  rw [← Real.exp_nat_mul, mul_neg_one, Real.exp_le_exp, neg_le_neg_iff]
  exact Nat.le_ceil t
theorem eventually_dist_truncate_le_rate (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ {L : Type} [CompleteValuedLattice L] (x : Filtration2 L) (a : ℝ≥0),
    HasGaussianMoments x → (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * norm2 x ≤ a → dist x (x.truncate2 a) ≤ s.invLambdaPow c := by
  filter_upwards [eventually_scale_pos, eventually_mul_lambda_pow_le_J 1 (4 * c)] with s hs hIndexJ
  obtain ⟨ht, hSSecond, hSThird⟩ := hs
  intro L _ x a hx hac hxa
  have hp : 0 < s.lam ^ c := pow_pos (by linarith) c
  have hti : 0 ≤ s.invLambdaPow c := by rw [Sc.invLambdaPow, inv_pow]; positivity
  rcases eq_or_ne a 0 with rfl | ha
  · rw [NNReal.coe_zero] at hxa
    obtain rfl : x = 0 := dist_eq_zero.1
      (by nlinarith [normOf_nonneg x, Real.sqrt_pos.2 (by linarith : 0 < s.t)] : norm2 x = 0)
    have hz : IsBoundedBy (0 : Filtration2 L) ((0 : ℝ≥0) : ℝ) := ⟨by simp [Filtration2.zero_step],
      fun b hb => by simp [Filtration2.zero_step, not_le.2 (by simpa using hb : (0 : ℝ) < b)]⟩
    rwa [hz.truncate_eq_self, dist_self]
  have ha' : 0 < a := pos_iff_ne_zero.2 ha
  have hd := (HasGaussianMoments.dist_truncate_eq hx le_rfl ha' (Nat.lt_ceil.2 (by simp; linarith))).trans
    (mul_le_mul_of_nonneg_left (ceil_moment_factor_le_exp_neg ht ha' (normOf_nonneg x) hxa) (sq_nonneg _))
  have hJPos : 0 < s.J := by linarith
  rw [Sc.t, Real.exp_neg, Real.exp_log hJPos] at hd
  refine (sq_le_sq₀ dist_nonneg hti).1 (hd.trans ?_)
  rw [show s.lam ^ (4 * c) = (s.lam ^ c) ^ 2 * (s.lam ^ c) ^ 2 by ring] at hIndexJ
  calc _ ≤ (s.lam ^ c) ^ 2 * ((s.lam ^ c) ^ 2 * (s.lam ^ c) ^ 2)⁻¹ :=
        mul_le_mul (pow_le_pow_left₀ a.2 hac 2) (inv_anti₀ (by positivity) (by linarith))
          (inv_nonneg.2 hJPos.le) (sq_nonneg _)
    _ = s.invLambdaPow c ^ 2 := by
        rw [Sc.invLambdaPow, inv_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'), one_mul,
          inv_pow]

end Exact

section Model
variable {K : Type} [Field K] {W : EquivariantModel K}

theorem gaussian_moments_of_adapted {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : HasGaussianMoments (W.F x) := by
  have hn := (W.degree_norm_embed h).2
  have hm : AEMeasurable (fun z : ℝ => x.norm * z) (ProbabilityTheory.gaussianReal 0 1) :=
    (measurable_const_mul _).aemeasurable
  have hGaussianMapEq : (W.F x).extendedGroupLaw = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z :=
    Filtration2.extendedGroupLaw_eq_of_tail _ fun b => by
      rw [map_measureReal_apply (measurable_const_mul _) measurableSet_Ici]
      exact (W.val_step_embed h b).symm
  intro k
  rw [hGaussianMapEq, hn]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure (continuous_pow _).aestronglyMeasurable hm]
    simpa [Function.comp_def, mul_pow] using
      (integrable_pow_gaussianReal (2 * k)).const_mul (x.norm ^ (2 * k))
  · rw [integral_map hm (continuous_pow _).aestronglyMeasurable]
    simp_rw [mul_pow]; rw [integral_const_mul, gaussian_even_moment_eq_doubleFactorial, mul_comm]
theorem negStep_top_adapted (I : Finset CoordSlot) : (PartitionPath.negStep ⊤ I).IsFinitelyAdapted := ⟨I, PartitionPath.supported_negative_step le_top⟩
theorem gaussian_moments_partitionElement {Γ : Type} {Z : SampleDomain → Γ} (h : Loc Z) : HasGaussianMoments (partitionValue W Z) := gaussian_moments_of_adapted (partitionPath_isAdapted h)
theorem indexElement_moments_and_norm_sq (I : Finset CoordSlot) : HasGaussianMoments (indexElement W I) ∧ norm2 (indexElement W I) ^ 2 = H (restrictTo I) := by
  refine ⟨gaussian_moments_of_adapted (negStep_top_adapted I), ?_⟩
  have hl : Loc (restrictTo I) := ⟨I, by intro ω ω' hω; exact funext fun n => hω n n.2⟩
  rw [← normFromZero_partitionElement_sq (W := W) hl, partitionValue, ker_restrict]
  exact congrArg (· ^ 2) (norm_inner_dist_of_box_eq_zero (W.embed_negPair I)).1
theorem smul_truncate (g : RenamingGroup) (a : ℝ≥0) (u : W.M.F) : g • u.truncate2 a = (g • u).truncate2 a :=
  FiniteRankModel.isoTransfer_truncate (W.act.hom g) (W.hActDim g Unit) a u
theorem IsBoundedBy.stabilizerProj {Γ : Type} (Z : SampleDomain → Γ) {u : W.M.F} {R : ℝ} (h : IsBoundedBy u R) :
    IsBoundedBy (stabilizerProj Z u) R := by
  have hc : CompleteCATZeroSpace.ClosedConvexSet {y : W.M.F | Invariant2 Z y} := (stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2
  lift R to ℝ≥0 using h.radius_nonneg2 W.mass
  have hp : Invariant2 Z (PrimeCoordinates.stabilizerProj Z u) := CompleteCATZeroSpace.proj_mem hc u
  have hmem : (PrimeCoordinates.stabilizerProj Z u).truncate2 R ∈ {y : W.M.F | Invariant2 Z y} := fun g hg => by
    rw [smul_truncate, hp g hg]
  have hd : dist u ((PrimeCoordinates.stabilizerProj Z u).truncate2 R) ≤ dist u (PrimeCoordinates.stabilizerProj Z u) := by
    have := (Filtration2.lipschitz_truncate R).dist_le_mul u (PrimeCoordinates.stabilizerProj Z u)
    rwa [h.truncate_eq_self, NNReal.coe_one, one_mul] at this
  have heq : (PrimeCoordinates.stabilizerProj Z u).truncate2 R = PrimeCoordinates.stabilizerProj Z u := CompleteCATZeroSpace.eq_proj_of_dist_le hc hmem hd
  rw [← heq]; exact isBoundedBy_truncate R _
theorem map_preserves_bounds_and_grid {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : L →o L')
    (hWitness : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) {u : Filtration2 L} {δ R : ℝ} :
    (IsBoundedBy u R → IsBoundedBy (Filtration2.map2 f hWitness ht u) R) ∧
      (IsDiscreteBounded u δ R → IsDiscreteBounded (Filtration2.map2 f hWitness ht u) δ R) := by
  have r : IsBoundedBy u R → IsBoundedBy (Filtration2.map2 f hWitness ht u) R := fun h =>
    ⟨by rw [Filtration2.step_map, h.1, ht], fun a ha => by
      rw [Filtration2.step_map, h.2 a ha]
      exact CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [hWitness, CompleteValuedLattice.val_bot])⟩
  exact ⟨r, fun h => ⟨fun a => congrArg f (h.1 a), r h.2⟩⟩
theorem action_preserves_bounds_and_grid (g : RenamingGroup) {u : W.M.F} {δ R : ℝ} :
    (IsBoundedBy u R → IsBoundedBy (g • u) R) ∧ (IsDiscreteBounded u δ R → IsDiscreteBounded (g • u) δ R) :=
  map_preserves_bounds_and_grid _ (W.hActDim g Unit) ((W.act.hom g).app Unit).map_top'

end Model

end AuxiliaryTheory.PrimeCoordinates
