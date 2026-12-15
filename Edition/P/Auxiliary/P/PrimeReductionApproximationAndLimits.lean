/- Reading edition
Controls reduction errors over primes to show that representatives respect cone operations
and that normalized distances, norms and Gram pairings converge to their original values.
-/

module

public import P.Auxiliary.H.HeightFunctionalAndTruncationProperties
public import P.Auxiliary.G.GluedFiltrationAndEntropyBounds
import P.Auxiliary.C.ConeNormalizationGrowthEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
abbrev PrimeFiltrationFamily := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def ControlledApprox (w w' : S.PrimeFiltrationFamily) : Prop := (fun p => dist (w p) (w' p)) =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.PrimeFiltrationFamily}

private theorem tendsto_scale_indexed_primes : Tendsto (fun p => (S.lam p.1 : ℝ)) R.indexedPrimeFilter atTop := (FiltrationApproximation.tendsto_lambda_atTop S).comp R.tendsto_fst_primesFilter
private theorem const_is_little_o_scale (c : ℝ) : (fun _ => c) =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp tendsto_scale_indexed_primes))
private theorem controlled_approx_of_dist_le {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.indexedPrimeFilter, dist (w p) (w' p) ≤ e p) : S.ControlledApprox w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
private theorem tendsto_div_of_little_o_error {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.indexedPrimeFilter (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.indexedPrimeFilter (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)

theorem ControlledApprox.symm (h : S.ControlledApprox w w') : S.ControlledApprox w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
theorem ControlledApprox.trans (h : S.ControlledApprox w w') (h' : S.ControlledApprox w' w'') : S.ControlledApprox w w'' :=
  controlled_approx_of_dist_le (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
theorem controlled_approx_of_eventually_eq (h : ∀ᶠ p in R.indexedPrimeFilter, w p = w' p) : S.ControlledApprox w w' :=
  controlled_approx_of_dist_le (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
theorem reduction_rep_of_representative {y} (h : S.DegreeCompatible y x.1) : S.IntegralChangeOfBasis x fun p => S.A.restrictValue p.2 (y p.1) :=
  ⟨y, h, controlled_approx_of_eventually_eq (.of_forall fun _ => rfl)⟩
private theorem IntegralChangeOfBasis.approx_reduction_of_representative {y} (h : S.IntegralChangeOfBasis x w) (hy : S.DegreeCompatible y x.1) : S.ControlledApprox (fun p => S.A.restrictValue p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := FiltrationApproximation.isLittleO_lambda_of_div_tendsto S (dist_self x.1 ▸ DegreeCompatible.tendsto_dist_ultraproduct hy hy')
  refine ControlledApprox.trans (controlled_approx_of_dist_le (close.comp_tendsto R.tendsto_fst_primesFilter) (.of_forall fun p => ?_)) e
  simpa using (ArithmeticModel.lipschitz_reduce p.2).dist_le_mul (y p.1) (y' p.1)
theorem IntegralChangeOfBasis.controlled_approx_of_same_point (h : S.IntegralChangeOfBasis x w) (h' : S.IntegralChangeOfBasis x w') : S.ControlledApprox w w' :=
  (h.approx_reduction_of_representative (S.rep_spec2 x)).symm.trans (h'.approx_reduction_of_representative (S.rep_spec2 x))
theorem IntegralChangeOfBasis.congr (h : S.IntegralChangeOfBasis x w) (e : S.ControlledApprox w w') : S.IntegralChangeOfBasis x w' :=
  h.imp fun _ hy => ⟨hy.1, ControlledApprox.trans hy.2 e⟩

private theorem sum_reduction_defect_log_le {y y' : S.A.M.F} {ρ : ℕ} (compatibility_of_successive_data : S.A.isFiniteBasic y) (hFiniteYPrime : S.A.isFiniteBasic y') (hy : LocalModels.IsIntegerStep y ρ)
    (hy' : LocalModels.IsIntegerStep y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.mapVector P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hGridY := grid_bounded_one_iff_integer_step.2 hy
  have hYPrimeMem := grid_bounded_one_iff_integer_step.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one compatibility_of_successive_data hFiniteYPrime hGridY hYPrimeMem
  have part := (S.d.summable_log_mul_map_vector one_pos compatibility_of_successive_data hFiniteYPrime hGridY hYPrimeMem).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticModel.map_vector_nonneg ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogMul := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [DegreeTheory.boxDegreeDefect, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.D_nonneg (compatibility_of_successive_data.box hFiniteYPrime)]
theorem eventually_reduction_box_error_le {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧ S.A.isFiniteBasic (y' i) ∧ LocalModels.IsIntegerStep (y i) (ρ i) ∧ LocalModels.IsIntegerStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.indexedPrimeFilter, S.A.mapVector p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.restrictValue p.2 (y p.1 ⊞₂ y' p.1)) (S.A.restrictValue p.2 (y p.1) ⊞₂ S.A.restrictValue p.2 (y' p.1)) ≤ 1 := by
  have top := R.hIndexJ.mono_left R.hU
  have small := R.eventually_primes_le_inv_sq (fun i P => S.A.mapVector P (y i) (y' i))
    (.of_forall fun i P => ArithmeticModel.map_vector_nonneg P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨compatibility_of_successive_data, hFiniteYPrime, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := sum_reduction_defect_log_le compatibility_of_successive_data hFiniteYPrime hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.tendsto_fst_primesFilter.eventually h, R.tendsto_fst_primesFilter.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨compatibility_of_successive_data, hFiniteYPrime, hy, hy', _, range, _⟩ hundred_le_lam
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.reduce_dist_sq_and_inner_le one_pos compatibility_of_successive_data hFiniteYPrime (grid_bounded_one_iff_integer_step.2 hy) (grid_bounded_one_iff_integer_step.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact ArithmeticModel.map_vector_nonneg _ _ _
    _ = 1 := by field_simp

private theorem eventually_le_scale_of_tenth_power {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.hIndexJ.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, FiltrationApproximation.eventually_one_le_J R] with i hi hundred_le_lam one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right hundred_le_lam pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
private theorem IsAdmissibleExtension.eventually_height_le_cube {y} (h : S.IsAdmissibleExtension y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, eventually_le_scale_of_tenth_power (FiltrationApproximation.lambda_isBigO_J_tenth S), eventually_le_scale_of_tenth_power ((FiltrationApproximation.lambda_isBigO_J_tenth S).const_mul_left C),
    FiltrationApproximation.eventually_one_le_J R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
private theorem IsAdmissibleExtension.exists_common_scale {y y'} (h : S.IsAdmissibleExtension y) (h' : S.IsAdmissibleExtension y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧ S.A.isFiniteBasic (y' i) ∧ LocalModels.IsIntegerStep (y i) (ρ i) ∧ LocalModels.IsIntegerStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, hRhoStep, hρ⟩ := h.range
  obtain ⟨ρ', hRhoPrimeStep, hRhoBound⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [eventually_le_scale_of_tenth_power ((hρ.add hRhoBound).add (FiltrationApproximation.const_isBigO_J_tenth R 1)), h.eventually_height_le_cube, h'.eventually_height_le_cube] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (hRhoStep i).mono (by omega), (hRhoPrimeStep i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩

theorem IntegralChangeOfBasis.box (h : S.IntegralChangeOfBasis x w) (h' : S.IntegralChangeOfBasis z w') : S.IntegralChangeOfBasis (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := IsAdmissibleExtension.exists_common_scale hy.1 hy'.1
  refine ⟨_, (DegreeCompatible.box hy hy').1, controlled_approx_of_dist_le ((const_is_little_o_scale 1).add (e.add e')) ?_⟩
  exact (eventually_reduction_box_error_le hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (dist_box_eq_of_compatible _ _ _ _))
theorem IntegralChangeOfBasis.smul (h : S.IntegralChangeOfBasis x w) (t : ℝ≥0) : S.IntegralChangeOfBasis (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := DegreeCompatible.smul hy t
  refine ⟨y', hy', controlled_approx_of_dist_le ((const_is_little_o_scale 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (ArithmeticModel.lipschitz_reduce p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, ArithmeticModel.reduce_smul] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (MetricCone.dist_smul_smul t _ _).le)
theorem IntegralChangeOfBasis.modularAction (h : S.IntegralChangeOfBasis x w) (g : ProjectiveVarieties2) : S.IntegralChangeOfBasis (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (DegreeCompatible.modularAction hy g).1, e.congr_left fun p => ?_⟩
  rw [EquivariantModel.smul_eq_actOn, ArithmeticModel.reduce_action]
  exact (((S.A.res p.2).isometry_actOn (g p.1)).dist_eq _ _).symm
theorem zero_reduction_rep : S.IntegralChangeOfBasis 0 fun _ => 0 :=
  (reduction_rep_of_representative (x := 0) zero_represents_zero).congr (controlled_approx_of_eventually_eq (.of_forall fun p =>
    normOf_eq_zero.1 ((ArithmeticModel.norm_reduce p.2 0).trans normOf_zero)))

private theorem DegreeCompatible.tendsto_scaled_reduction_gram {y y'} (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' z.1) : Tendsto (fun p =>
    MetricCone.pairing2 (S.A.restrictValue p.2 (y p.1)) (S.A.restrictValue p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.indexedPrimeFilter (𝓝 (pairing2 x z)) := by
  obtain ⟨ρ, hρ⟩ := IsAdmissibleExtension.exists_common_scale h.1 h'.1
  have low := (DegreeCompatible.tendsto_scaled_inner h h').comp R.tendsto_fst_primesFilter
  have top := (tendsto_pow_atTop two_ne_zero).comp (tendsto_scale_indexed_primes (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (ArithmeticModel.inner_le_inner_reduce p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [eventually_reduction_box_error_le hρ, R.tendsto_fst_primesFilter.eventually hρ, R.tendsto_fst_primesFilter.eventually (FiltrationApproximation.eventually_one_le_J R)]
    with p hp ⟨compatibility_of_successive_data, hFiniteYPrime, hy, hy', _, range, _⟩ one
  have gp := (S.d.reduce_dist_sq_and_inner_le one_pos compatibility_of_successive_data hFiniteYPrime (grid_bounded_one_iff_integer_step.2 hy) (grid_bounded_one_iff_integer_step.2 hy') p.2).2
  have small : ρ p.1 * S.A.mapVector p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (ArithmeticModel.map_vector_nonneg _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
private theorem DegreeCompatible.tendsto_scaled_reduction_norm {y} (h : S.DegreeCompatible y x.1) :
    Tendsto (fun p => MetricCone.norm2 (S.A.restrictValue p.2 (y p.1)) / S.lam p.1) R.indexedPrimeFilter (𝓝 (norm2 x)) :=
  ((DegreeCompatible.tendsto_scaled_norm h).1.comp R.tendsto_fst_primesFilter).congr fun p => by rw [ArithmeticModel.norm_reduce]; rfl
private theorem DegreeCompatible.tendsto_scaled_reduction_dist {y y'} (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' z.1) : Tendsto (fun p =>
    dist (S.A.restrictValue p.2 (y p.1)) (S.A.restrictValue p.2 (y' p.1)) / S.lam p.1) R.indexedPrimeFilter (𝓝 (dist x z)) := by
  have sq := (((h.tendsto_scaled_reduction_norm.pow 2).add (h'.tendsto_scaled_reduction_norm.pow 2)).sub
    ((h.tendsto_scaled_reduction_gram h').const_mul 2)).sqrt
  rw [GramCone.norm_sq_eq_weighted_step_sum, GramCone.norm_sq_eq_weighted_step_sum, ← GramCone.dist_sq_eq_integral_shiftOverlap, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), dist_sq_eq_norm_sq_sub_inner]
  congr 1
  ring

theorem IntegralChangeOfBasis.tendsto_dist_ultraproduct (h : S.IntegralChangeOfBasis x w) (h' : S.IntegralChangeOfBasis z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.indexedPrimeFilter (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendsto_div_of_little_o_error (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (DegreeCompatible.tendsto_scaled_reduction_dist hy hy')
theorem IntegralChangeOfBasis.tendsto_scaled_norm (h : S.IntegralChangeOfBasis x w) : Tendsto (fun p => MetricCone.norm2 (w p) / S.lam p.1) R.indexedPrimeFilter (𝓝 (norm2 x)) :=
  h.tendsto_dist_ultraproduct zero_reduction_rep
theorem IntegralChangeOfBasis.tendsto_scaled_inner (h : S.IntegralChangeOfBasis x w) (h' : S.IntegralChangeOfBasis z w') :
    Tendsto (fun p => MetricCone.pairing2 (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.indexedPrimeFilter (𝓝 (pairing2 x z)) := by
  rw [GramCone.inner_eq_integral_mul]
  refine ((((h.tendsto_scaled_norm.pow 2).add (h'.tendsto_scaled_norm.pow 2)).sub ((h.tendsto_dist_ultraproduct h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [MetricCone.pairing2]
  ring
theorem IntegralChangeOfBasis.unique2 (h : S.IntegralChangeOfBasis x w) (h' : S.IntegralChangeOfBasis z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.tendsto_dist_ultraproduct h') (by simp))
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
