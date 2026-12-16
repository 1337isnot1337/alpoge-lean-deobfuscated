/- Reading edition
Derives exponential truncation estimates from Gaussian moment bounds, verifies these
bounds for partition elements, and tracks filtration support and discretization under
structure-preserving maps.
-/

module

public import P.PrimeCoordinates.A.AsymptoticScalesAndExceptionalPrimes
public import P.PrimeCoordinates.L.LiftedFiltrationEnergyFunctionals
public import P.PrimeCoordinates.S.SignedDigitSplittingAndCancellation
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds
import P.Auxiliary.G.GaussianEvenMomentBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

section Exact
variable {L : Type*} [CompleteValuedLattice L]
private theorem isBoundedBy_iff_step_bounds {z : Filtration2 L} {R : ℝ} : IsBoundedBy z R ↔ z.SupportedIn R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem IsBoundedBy.mono {z : Filtration2 L} {R R' : ℝ} (h : IsBoundedBy z R) (hR : R ≤ R') : IsBoundedBy z R' :=
  isBoundedBy_iff_step_bounds.2 ((isBoundedBy_iff_step_bounds.1 h).mono hR)
theorem IsBoundedBy.radius_nonneg2 {z : Filtration2 L} {R : ℝ} (h : IsBoundedBy z R) (hL : mass2 L = 1) : 0 ≤ R := not_lt.1 fun hR => by
  have e := congrArg val (h.1.symm.trans (h.2 (-R) (by linarith)))
  rw [CompleteValuedLattice.val_bot, ← mass2, hL] at e
  exact one_ne_zero e
theorem IsBoundedBy.norm_le_of_boundedBy {z : Filtration2 L} {R : ℝ} (h : IsBoundedBy z R) (hL : mass2 L = 1) : norm2 z ≤ R ∧ |z.firstMoment| ≤ R :=
  have le := (isBoundedBy_iff_step_bounds.1 h).norm_le_of_boundedBy (h.radius_nonneg2 hL) hL.le
  ⟨le, (Filtration2.abs_firstMoment_le_norm_of_mass_one hL z).trans le⟩
theorem IsBoundedBy.smul {z : Filtration2 L} {R : ℝ} (h : IsBoundedBy z R) (c : ℝ≥0) : IsBoundedBy (c • z) (c * R) :=
  isBoundedBy_iff_step_bounds.2 ((isBoundedBy_iff_step_bounds.1 h).smul c)
theorem IsBoundedBy.translate2 {z : Filtration2 L} {R : ℝ} (h : IsBoundedBy z R) (c : ℝ) : IsBoundedBy (z.translate2 c) (R + |c|) :=
  ⟨(isBoundedBy_iff_step_bounds.1 h).low _ (by linarith [neg_abs_le c]), fun a ha => h.2 _ (by linarith [le_abs_self c])⟩
theorem IsBoundedBy.box {y z : Filtration2 L} {R R' : ℝ} (h : IsBoundedBy y R) (h' : IsBoundedBy z R') :
    IsBoundedBy (y ⊞₂ z) (R + R') := by
  refine ⟨top_le_iff.1 ?_, fun a ha => ?_⟩
  · have := Filtration2.inf_step_le_box_step_add y z (-R) (-R')
    rwa [h.1, h'.1, inf_idem, ← neg_add] at this
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [Filtration2.box_step_eq_iInf_iSup_inf]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with hb | hb
    · exact inf_le_of_left_le (h.2 b hb).le
    · exact inf_le_of_right_le (h'.2 _ (by linarith)).le
theorem isBoundedBy_truncate (a : ℝ≥0) (z : Filtration2 L) : IsBoundedBy (z.truncate2 a) a := isBoundedBy_iff_step_bounds.2 (z.truncate_supportedIn a)
theorem IsBoundedBy.truncate_eq_self {z : Filtration2 L} {a : ℝ≥0} (h : IsBoundedBy z a) : z.truncate2 a = z := (isBoundedBy_iff_step_bounds.1 h).truncate_eq_self
theorem dist_center_le (hL : mass2 L = 1) (y : Filtration2 L) {x : Filtration2 L} (hx : x.firstMoment = 0) :
    dist y.centerByFirstMoment x ≤ dist y x ∧ |y.firstMoment| ≤ dist y x := by
  have e : x.centerByFirstMoment = x := by rw [Filtration2.centerByFirstMoment, hx, neg_zero, Filtration2.translate_zero]
  exact ⟨by simpa only [e] using Filtration2.dist_centerByFirstMoment_le hL y x, by simpa only [hx, sub_zero] using Filtration2.abs_firstMoment_sub_le_dist hL y x⟩

private theorem sq_excess_le_even_power {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
theorem HasGaussianEvenMomentBounds.dist_truncate_sq_le {L : Type} [CompleteValuedLattice L] {x : Filtration2 L} (h : HasGaussianEvenMomentBounds x) {σ : ℝ} (hσ : norm2 x ≤ σ) {a : ℝ≥0} (ha : 0 < a)
    {k : ℕ} (hk : 1 ≤ k) : dist x (x.truncate2 a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  have ha' : (0 : ℝ) < a := ha
  have fact : (Nat.doubleFactorial (2 * k - 1) : ℝ) ≤ (2 * k) ^ k := by exact_mod_cast doubleFactorial_odd_le_pow k
  have := normOf_nonneg x
  calc dist x (x.truncate2 a) ^ 2 = ∫ t, max (|t| - a) 0 ^ 2 ∂x.marginalMeasure := Filtration2.dist_truncate_sq a x
    _ ≤ ∫ t, a ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.marginalMeasure :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((h k).1.const_mul _)
          (.of_forall (sq_excess_le_even_power ha' hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * ((2 * k) ^ k * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        exact (h k).2.trans (by gcongr)
    _ = _ := by rw [div_pow, mul_pow (2 * k : ℝ), ← pow_mul, ← pow_mul]; ring
private theorem ceil_moment_factor_le_exp_neg {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem eventually_dist_truncate_le_rate (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ {L : Type} [CompleteValuedLattice L] (x : Filtration2 L) (a : ℝ≥0), HasGaussianEvenMomentBounds x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * norm2 x ≤ a → dist x (x.truncate2 a) ≤ s.invLambdaPow c := by
  filter_upwards [eventually_scale_pos, eventually_mul_lambda_pow_le_J 1 (4 * c), eventually_invPowers_pos_antitone] with s ⟨ht, hl, hJLower⟩ hPowerComparison3 ⟨_, _, hInvLambdaPos, _⟩ L _ x a hx ha hσ
  have hLamPos : 0 < s.lam := by linarith
  have hJPos : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := normOf_eq_zero.1   (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (normOf_nonneg x))
    have range : IsBoundedBy x (0 : ℝ≥0) := zero ▸ ⟨Filtration2.step_const_of_le (by simp), fun _ => Filtration2.step_const_of_lt⟩
    rw [range.truncate_eq_self, dist_self]
    exact (hInvLambdaPos c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (hInvLambdaPos c).le two_ne_zero).1 ?_
  calc dist x (x.truncate2 a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * norm2 x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ :=
        hx.dist_truncate_sq_le le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact ceil_moment_factor_le_exp_neg ht pos (normOf_nonneg x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log hJPos]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hPowerComparison3
    _ = s.invLambdaPow c ^ 2 := by rw [Sc.invLambdaPow, inv_pow]; field
end Exact

section Model
variable {K : Type} [Field K] {W : EquivariantModel K}
theorem gaussian_moments_of_adapted {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : HasGaussianEvenMomentBounds (W.F x) := fun k => by
  have law : (W.F x).marginalMeasure = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
    refine Filtration2.filtrationLaw_eq_of_tail _ fun a => ?_
    rw [FiniteRankModel.val_eq_dim, W.val_step_embed h, scaledGaussianTail, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rfl
  rw [law, integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    (W.degree_norm_embed h).2]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gaussian_even_moment_eq_doubleFactorial]
  exact ⟨(integrable_pow_gaussianReal _).const_mul _, (mul_comm _ _).le⟩
theorem negStep_top_adapted (I : Finset CoordSlot) : (PartitionPath.negStep ⊤ I).IsFinitelyAdapted := ⟨I, PartitionPath.supported_negative_step le_top⟩
end Model
theorem gaussian_moments_partitionElement {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} {Z : SampleDomain → Γ} (h : Loc Z) : HasGaussianEvenMomentBounds (partitionValue W Z) :=
  gaussian_moments_of_adapted (partitionPath_isAdapted h)
theorem indexElement_moments_and_norm_sq {K : Type} [Field K] {W : EquivariantModel K} (I : Finset CoordSlot) :
    HasGaussianEvenMomentBounds (indexElement W I) ∧ norm2 (indexElement W I) ^ 2 = H (restrictTo I) :=
  ⟨gaussian_moments_of_adapted (negStep_top_adapted I), by rw [(norm_inner_dist_of_box_eq_zero (partition_index_opposite (W := W) I)).1, normFromZero_partitionElement_sq (coordinate_restriction_uniform I).1]⟩
theorem smul_truncate {K : Type} [Field K] {W : EquivariantModel K} (g : RenamingGroup) (a : ℝ≥0) (u : W.M.F) :
    g • u.truncate2 a = (g • u).truncate2 a := Filtration2.map_truncate _ (W.hActDim g Unit) (W.act.hom g).app_top a u
theorem IsBoundedBy.stabilizerProj {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} (Z : SampleDomain → Γ) {u : W.M.F} {R : ℝ}
    (h : IsBoundedBy u R) : IsBoundedBy (stabilizerProj Z u) R := by
  lift R to ℝ≥0 using h.radius_nonneg2 W.mass
  have cc := (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2
  have fix : Invariant2 Z ((PrimeCoordinates.stabilizerProj Z u).truncate2 R) := fun g hg =>
    (smul_truncate g R _).trans (congrArg _ (CompleteCATZeroSpace.proj_mem cc u g hg))
  have hDistLeMul := (Filtration2.lipschitz_truncate R).dist_le_mul u (PrimeCoordinates.stabilizerProj Z u)
  rw [h.truncate_eq_self, NNReal.coe_one, one_mul] at hDistLeMul
  rw [PrimeCoordinates.stabilizerProj, ← CompleteCATZeroSpace.eq_proj_of_dist_le cc fix hDistLeMul]
  exact isBoundedBy_truncate R _
theorem map_preserves_bounds_and_grid {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : L →o L') (hValEq : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    {u : Filtration2 L} {δ R : ℝ} : (IsBoundedBy u R → IsBoundedBy (Filtration2.map2 f hValEq ht u) R) ∧
      (IsDiscreteBounded u δ R → IsDiscreteBounded (Filtration2.map2 f hValEq ht u) δ R) :=
  have range : IsBoundedBy u R → IsBoundedBy (Filtration2.map2 f hValEq ht u) R := fun h =>
    ⟨(congrArg f h.1).trans ht, fun a ha => (congrArg f (h.2 a ha)).trans (Filtration2.map_bot_of_val_eq f hValEq)⟩
  ⟨range, fun h => ⟨fun a => congrArg f (h.1 a), range h.2⟩⟩
theorem action_preserves_bounds_and_grid {K : Type} [Field K] {W : EquivariantModel K} (g : RenamingGroup) {u : W.M.F} {δ R : ℝ} :
    (IsBoundedBy u R → IsBoundedBy (g • u) R) ∧ (IsDiscreteBounded u δ R → IsDiscreteBounded (g • u) δ R) :=
  map_preserves_bounds_and_grid _ (W.hActDim g Unit) (W.act.hom g).app_top

end AuxiliaryTheory.PrimeCoordinates
