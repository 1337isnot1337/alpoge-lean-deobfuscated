/- Reading edition
Combines integer-step approximations, interpolation and norm defect estimates to lift
split level steps with controlled degree and reduction error for most good primes.
-/

module

public import P.PrimeCoordinates.I.IntegralNodeEvaluationEstimates
public import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

theorem add_powers_le_power_sum_succ {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have h₁ : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₂ : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₃ : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem sum_fin_le_mul {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c := by
  simpa using Finset.sum_le_card_nsmul Finset.univ f c fun v _ => h v

theorem dist_reduce_centered_le (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.restrictValue P y.center2) a ≤ |y.mean2| + dist (A.restrictValue P y) a :=
  (dist_triangle _ _ _).trans (add_le_add_left ((lipschitz_reduce P _ _).trans_eq (dist_centered_eq_abs_first_moment (L := A.M.Sub Unit) A.mass y)) _)

theorem abs_norm_sub_le_dist_pushforward {P : Nat.Primes} {lam η : ℝ} (S : ImportedHeightTransferSite (p := P) (A.res P) n lam η) (y : A.M.F)
    (x : S.W.M.F) : |norm2 y - norm2 x| ≤ dist (A.restrictValue P y) (S.shiftIncrement x) := by
  rw [← (degree_reduce P y).2, ← (S.pushforward_firstMoment_and_norm x).2]
  exact abs_norm_sub_norm_le_dist _ _

theorem integer_step_fiber_estimate (hA : DegreeEstimates d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q) (hm : ∀ v, |(z v).mean2| ≤ 2) :
    let h := (nodeIntegralSupportData z R hf hz).eval2 (discriminantSecondFactor (Q, 1))
    |h.mean2| ≤ 2 * k ∧ IsRat d h.center2 (k * R + 2 * k) (d.D h) := by
  intro h
  have off := adapted_of_translation_charts (nodeIntegralSupportData z R hf hz) (fun _ => rfl) hQ
  have e : (nodeIntegralSupportData z R hf hz).supportFiltration.eval2 (discriminantSecondFactor (Q, 1)) = h := LocalModels.Data2.supportFiltration_eval_of_adapted _ off
  have mean : |h.mean2| ≤ 2 * k := by
    rw [← e, LocalModels.Data2.supportFiltration_degree_eq_sum _ off.1]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_fin_le_mul hm).trans_eq (mul_comm _ _))
  have degree2 : (nodeIntegralSupportData z R hf hz).degree2 = k * R := by simp [LocalModels.Data2.degree2, nodeIntegralSupportData, chartData]
  have range : IsBoundedBy h (k * R) := by
    have := (grid_bounded_one_iff_integer_step.2 ((nodeIntegralSupportData z R hf hz).supportFiltration_eval_boundedBy off.1)).2
    rwa [e, degree2, Nat.cast_mul] at this
  exact ⟨mean, (IsRat.center2 hA (ArithmeticModel.finite_basic_data_fiber _ hf _) range).mono (by linarith) le_rfl⟩

theorem eventually_level_tolerance_bounds (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in scaleFilter, √(dyadicScale s.etaOfScale) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.etaOfScale s.lam * (√(dyadicScale s.etaOfScale) / (16 * √n * √s.t)) ∧ s.etaOfScale ≤ 1 / √s.t := by
  filter_upwards [eventually_unitIntervalModel, eventually_sqrt_variance_bounds, eventually_mul_log_pow_le_lambda (768 * √n) (κ + 2), eventually_scale_pos] with s hw ⟨w₁, w₂⟩ hl ⟨ht, hLe3, _⟩
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √s.t := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < s.t := by linarith
  have hst : √s.t ≤ s.t := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * s.t ^ κ = 768 * √n * s.t ^ (κ + 2) / 2 * (s.t⁻¹ / 2 / (16 * √n * s.t)) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(dyadicScale s.etaOfScale) / (16 * √n * √s.t)) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.lower_scale_ge_fifteen_sixteenths
  · calc s.etaOfScale = s.t⁻¹ * s.t⁻¹ := sq _
      _ ≤ 1 * s.t⁻¹ := by gcongr
      _ ≤ 1 / √s.t := by rw [one_mul, one_div]; gcongr

structure FinitePlace2 (d : DegreeTheory A) {s : Sc} (𝒮 : StructuralData A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : SampleDomain → ℤ
  Y : SampleDomain → ℤ
  hLocX : Loc X
  hLocPair : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  hRatOne : IsRat d y₁ (s.t + 1) D₁
  hRatTwo : IsRat d y₂ (s.t + 1) D₂
  hTransport2 : GoodApprox 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.interpolated j α) X
  lift₂ : GoodApprox 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → RenamingGroup
  E₁ : ∀ p : PowerOfTwoConstraints C₀ s.J, SampleDomain → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PowerOfTwoConstraints C₀ s.J, SampleDomain → ZMod ((p.1 : ℕ) ^ n)
  exists_uniform_multiplier_of_lifts : ∀ p, Uniform2 (pair2 (E₁ p) (E₂ p))
  hat : ∀ p v, PrimePowerApproximation s (linearCombo (E₁ p) (E₂ p) (branchSpace k v)) (rename2 (g v) X) ∧ PrimePowerApproximation s (E₂ p) (rename2 (g v) Y)

abbrev FinitePlace2.x {s : Sc} {𝒮 : StructuralData A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : PowerOfTwoConstraints C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := component2 (𝒮 p).T j α (linearCombo (U.E₁ p) (U.E₂ p) (branchSpace k v)) (U.E₂ p)

variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem exists_log_nat_between : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.isFiniteBasic (z v)) ∧ (∀ v, LocalModels.IsIntegerStep (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).mean2| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.etaOfScale s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      ForMostGoodPrimes (ε₁ + ε₂ + s.invLambdaPow 1) fun p => ∀ v,
        dist (A.restrictValue p.1 (z v)) ((𝒮 p).shiftIncrement (U.x p v)) ≤ lo s.etaOfScale s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', hPointEq⟩ := exists_grid_approximation hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [hPointEq, eventually_unitIntervalModel, eventually_le_lambda 0] with s hPointEq hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα hDBound hNondeg3
  obtain ⟨z, R, fin, int, hR, mean, hD, controlled_approx_of_same_point⟩ := hPointEq _ _ _ _ U.hRatOne U.hRatTwo hDBound hNondeg3
  refine ⟨fun v => U.g v • z, R, fun v => fin.modularAction _, fun v => grid_bounded_one_iff_integer_step.1
    ((action_preserves_bounds_and_grid (U.g v)).2 (grid_bounded_one_iff_integer_step.2 int)), hR, fun v => by rwa [(smul_preserves_law_moment _ _).2], ?_, ?_⟩
  · exact sum_fin_le_mul fun v => (d.D_modularAction (U.g v) fin).trans_le hD
  · refine ((U.hTransport2.conj2 U.lift₂).conj2 controlled_approx_of_same_point).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [reduce_smul_action]
    refine shiftedStep_approx_rename (𝒮 p) hj hα U.hLocX U.hLocPair (fun E E' hE hEProp => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [component2, ImportedHeightTransferSite.pushforward_smul, ImportedHeightTransferSite.pushforward_add]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo s.etaOfScale s.lam := by linarith [hw.lower_scale_ge_fifteen_sixteenths]
    gcongr
    exacts [h₁ E hE, h₂ E' hEProp]

theorem exists_analytic_tangent_curve (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.etaOfScale s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (norm2 h * (∑ v, a v - norm2 h))) ∧
      ForMostGoodPrimes (ε₁ + ε₂ + 3 * s.invLambdaPow 1) fun p => (∀ v, k * |a v - norm2 (U.x p v)| ≤ k * (lo s.etaOfScale s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.restrictValue p.1 h) ((𝒮 p).shiftIncrement (hDataZ p.1 (branchSpace k) (U.x p) Q)) ≤ k * (lo s.etaOfScale s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨c₁, hPointEq⟩ := exists_log_nat_between (n := n) hA h₀
  obtain ⟨c₂, hHeight⟩ := eventually_generic_fiber_degree_le hA 2
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [hPointEq, hHeight, most_primes_node_evaluation_dist_le (n := n) hA h₀ C₁, eventually_unitIntervalModel, eventually_mul_lambda_pow_le_J 1 c₁, eventually_mul_lambda_pow_le_J 2 2, eventually_scale_pos, eventually_le_lambda 4]
    with s hPointEq hHeight hReductionBound hw hc₁ hNonempty ⟨_, _, hLamJ⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk hCeil hQ hlog hα hDBound hNondeg3
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJOne : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo s.etaOfScale s.lam := by linarith [hw.lower_scale_ge_fifteen_sixteenths]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ hJOne two_ne_zero
  have hJCube : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ hJOne (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, controlled_approx_of_same_point⟩ := hPointEq 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (hDBound.trans hJCube) (hNondeg3.trans hJCube)
  obtain ⟨hBoundMean, hwAux7⟩ := integer_step_fiber_estimate hA hf hz hQ mean
  have hHeight := hHeight (nodeIntegralSupportData z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (hCeil.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have hReductionBound := hReductionBound 𝒮 z R Q hf hz hQ hCeil hR hlog (hD.trans <|
    calc k * (lo s.etaOfScale s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo s.etaOfScale s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => norm2 (z v).center2, hwAux7.mono ?_ (hHeight.trans ?_),
    (controlled_approx_of_same_point.conj2 hReductionBound).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact hCeil.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo s.etaOfScale s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo s.etaOfScale s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (add_powers_le_power_sum_succ (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, norm2 (z v).center2 - _)) + _ ≤ _
    linarith
  · have := (abs_norm_sub_le_dist_pushforward (𝒮 p) _ _).trans ((dist_reduce_centered_le p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(dist_reduce_centered_le p.1 _ _).trans (add_le_add hBoundMean (h₂ (U.x p))), sum_fin_le_mul h₁]

theorem exists_rat_split_level_approx (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(dyadicScale s.etaOfScale) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.residueRatio * Real.log Q + s.lam ^ C') ∧
      ForMostGoodPrimes (ε₁ + ε₂ + 3 * s.invLambdaPow 1) fun p => dist (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement
        ((𝒮 p).T.interpolated j (α - 1 / k) (linearCombo (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.interpolated j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.invLambdaPow 1 + 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', hC⟩ := exists_analytic_tangent_curve (n := n) hA h₀ C₁
  refine ⟨C', ?_⟩
  filter_upwards [hC, eventually_level_tolerance_bounds hn κ, eventually_unitIntervalModel, eventually_mul_log_pow_le_lambda 2 κ, eventually_scale_pos, eventually_le_lambda 4, eventually_goodPrimeCount_pos h₀]
    with s hC ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, hLamJ⟩ hl hLogBound 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk hkBound7 hQ hlog hα hα' hε hDBound hNondeg3
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo s.etaOfScale s.lam := by linarith [hw.lower_scale_ge_fifteen_sixteenths]
  have one : 1 ≤ k * lo s.etaOfScale s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : PowerOfTwoConstraints C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (hkBound7.trans hκ).trans (hLamJ.trans (this.trans p.2.1))
  obtain ⟨h, a, hwAux7, good⟩ := hC 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (hkBound7.trans hκ) hQ hlog
    ⟨by linarith, hα'⟩ hDBound hNondeg3
  have hti : s.invLambdaPow 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * lowerScaleNN s.etaOfScale s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo s.etaOfScale s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, lowerScaleNN, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (hwAux7.smul hA ((k : ℝ≥0) * lowerScaleNN s.etaOfScale s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.invLambdaPow 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (badDensity_nonneg U.hTransport2 hLogBound) (badDensity_nonneg U.lift₂ hLogBound)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.exists_growth_data_of_samples small hLogBound
    have hβ : k * (lo s.etaOfScale s.lam * (ε₁ + ε₂) + 6) ≤ lo s.etaOfScale s.lam * √(dyadicScale s.etaOfScale) / (8 * √n * √s.t) :=
      calc _ = lo s.etaOfScale s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo s.etaOfScale s.lam * (√(dyadicScale s.etaOfScale) / (16 * √n * √s.t)) +
            lo s.etaOfScale s.lam * (√(dyadicScale s.etaOfScale) / (16 * √n * √s.t)) :=
            add_le_add (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := shiftedStep_norm_defect_le hw (by linarith) hj hk (hkp p) hα hα' (U.exists_uniform_multiplier_of_lifts p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((abs_norm_sub_le_dist_pushforward (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Sc.residueRatio]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [ArithmeticModel.reduce_smul]
    refine dist_rescaled_split_step_le (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.exists_uniform_multiplier_of_lifts p) Q (hp.2.trans ?_)
    have : 6 ≤ lo s.etaOfScale s.lam * (12 * s.invLambdaPow 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.lower_scale_ge_fifteen_sixteenths
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr

end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
