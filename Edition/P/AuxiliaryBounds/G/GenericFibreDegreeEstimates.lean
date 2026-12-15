/- Reading edition
Combines height bounds for unipotent shear matrices with degree estimates to bound the
degree of generic fibres of integral support data and their reductions at most good
primes.
-/

module
public import P.AuxiliaryBounds.S.ShearMatrixInterpolationBounds

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (DegreeEstimates IsRat eventually_J_pow_nine_le_primeCount exists_rat_approx_add_reduction reduction_genericFiber_close lipschitz_reduce)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ForMostGoodPrimes
export _root_.AuxiliaryTheory.PrimeCoordinates.ForMostGoodPrimes (forall_fin not_dvd_of_log_bound)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ForMostGoodPrimes
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
export _root_.AuxiliaryTheory.PrimeCoordinates.Sc (invLambdaPow)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Branch2
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

theorem evaluation_error_le_four_mul_pow_six {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l)
    (hR : (R : ℝ) ≤ l) : evaluationError C k R k ≤ 4 * C * l ^ 6 := by
  have N₁ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have N₂ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have L₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by linarith)
  have L₂ : Real.log (2 * k * R) ≤ 2 * l ^ 2 :=
    (Real.log_le_self (by positivity)).trans
      (by nlinarith [mul_le_mul hk hR (by positivity) (by linarith)])
  have T₁ : C * k ^ 3 * R ^ 2 * Real.log (2 * k) ≤ C * l ^ 3 * l ^ 2 * (2 * l) := by gcongr
  have T₂ : C * (k * R) ^ 2 * Real.log (2 * k * R) ≤ C * (l * l) ^ 2 * (2 * l ^ 2) := by gcongr
  unfold evaluationError
  linarith

theorem branch_integral_support_is_adapted {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : ℤ); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) : E.IsAdapted (intPairToRat (Q, 1)) := by
  have h := is_adapted_of_cast_add_ne_zero E.toData2 (fun v => (E.cast v).trans (congrArg _ (hg v))) (Q := Q)
    fun v => by exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)
  simpa [intPairToRat] using h

theorem branch_generic_fiber_degree_le (hA : DegreeEstimates d C) {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) {R Q : ℕ} (hQ : 1 ≤ Q)
    (hR : ∀ v, E.R v = R) (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.eval2 (intPairToRat (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm2 (E.eval2 (intPairToRat (Q, 1))).center2 *
        (∑ v, norm2 (E.z v).center2 - norm2 (E.eval2 (intPairToRat (Q, 1))).center2)) + (k + 1) * evaluationError C k R E.H := by
  have hHeightQOne : ht ((Q : ℤ), 1) = Real.log Q := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, max_eq_left hQ]
  have hmax : ∀ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v ((Q : ℤ), 1) : ℝ)|) 0 = 0 := fun v => by
    refine max_eq_right ?_
    rw [hHeightQOne, sub_nonpos]
    exact Real.log_le_log (Nat.cast_pos.2 hQ) (le_abs.2 (Or.inl (by simp [ArithmeticModel.IntegralSupportData.u, hg])))
  obtain ⟨h₁, h₂, -⟩ := hA.localEvaluation E R ((Q : ℤ), 1) (ArithmeticModel.LocalPointData.triv A) hR isCoprime_one_right
    (branch_integral_support_is_adapted E hg hQ) (by simp [ArithmeticModel.LocalPointData.triv])
  simp only [hmax, Finset.sum_const_zero, mul_zero, sub_zero, d.adjustedD_triv] at h₁
  rw [hHeightQOne] at h₁ h₂
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₂ v
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  simp at hs
  nlinarith [hs, h₁]

theorem eventually_branch_fiber_degree_le (hA : DegreeEstimates d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter,
    ∀ {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (R Q : ℕ), 1 ≤ Q → (∀ v, E.R v = R) →
    (∀ v, E.mappedLift v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.eval2 (intPairToRat (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm2 (E.eval2 (intPairToRat (Q, 1))).center2 *
        (∑ v, norm2 (E.z v).center2 - norm2 (E.eval2 (intPairToRat (Q, 1))).center2)) + s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [eventually_le_lambda (max 1 (8 * C))] with s hs k E R Q hQ hR hg hH hk hRange17
  have hC := hA.nonneg
  have hlc : 1 ≤ s.lam ^ c := one_le_pow₀ ((le_max_left _ _).trans hs)
  have e := branch_generic_fiber_degree_le hA E hQ hR hg
  rw [hH] at e
  have b := mul_le_mul_of_nonneg_left (evaluation_error_le_four_mul_pow_six hC hlc hk hRange17) (by positivity : (0 : ℝ) ≤ k + 1)
  have c₁ : ((k : ℝ) + 1) * (4 * C * (s.lam ^ c) ^ 6) ≤ 8 * C * (s.lam ^ c) ^ 7 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ 2 * s.lam ^ c)
      (by positivity : (0 : ℝ) ≤ 4 * (s.lam ^ c) ^ 6)
    nlinarith
  have c₂ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hs)
    (pow_nonneg (by linarith) 7 : 0 ≤ (s.lam ^ c) ^ 7)
  linarith [show s.lam ^ (7 * c + 1) = s.lam * (s.lam ^ c) ^ 7 by ring]

def branchIntegralSupportData {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.isFiniteBasic (z v))
    (hz : ∀ v, LocalModels.IsIntegerStep (z v) R) : ArithmeticModel.IntegralSupportData A k where
  toData2 := chartData (fun v w h => by simpa [branchSpace, Fin.ext_iff] using h) z R hz
  mappedLift v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include h₀

theorem eventually_most_primes_not_dvd_add (C₁ : ℝ) : ∀ᶠ s : Sc in scaleFilter, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam →
    Real.log Q ≤ C₁ * s.J →
    ForMostGoodPrimes (s.invLambdaPow 1) fun p : PowerOfTwoConstraints C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [eventually_J_pow_nine_le_primeCount h₀, eventually_scale_pos, eventually_le_J (2 * (|C₁| + 1))]
    with s hn ⟨ht, hLower31, hUpper36⟩ hIndexJ k Q hQ hk hLogBound28
  have hl : 0 < s.lam := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : 2 * (|C₁| * s.J + s.lam) * s.lam ^ 2 ≤ goodPrimeCount C₀ s.J := by
    have hJNonneg : 0 ≤ s.J := by linarith
    have h3 : (2 * (|C₁| + 1)) * s.J ^ 3 ≤ s.J * s.J ^ 8 :=
      mul_le_mul hIndexJ (pow_le_pow_right₀ (by linarith [abs_nonneg C₁]) (by norm_num))
        (by positivity) hJNonneg
    have a := mul_le_mul (by linarith : |C₁| * s.J + s.lam ≤ |C₁| * s.J + s.J)
      (pow_le_pow_left₀ hl.le hUpper36 2) (by positivity) (by nlinarith [abs_nonneg C₁])
    linarith
  refine (ForMostGoodPrimes.forall_fin fun v : Fin k => ForMostGoodPrimes.not_dvd_of_log_bound (ε := s.invLambdaPow 2) (by omega) ?_).mono ?_
    fun _ => id
  · have hvSuccLeLam : ((v : ℕ) : ℝ) + 1 ≤ s.lam := le_trans (by exact_mod_cast v.2) hk
    have h1 : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log (Q * ((v : ℕ) + 1)) := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ _)])
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by positivity)
    rw [Sc.invLambdaPow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith : 0 ≤ s.J)]
  · rw [Sc.invLambdaPow, Sc.invLambdaPow, pow_one]
    calc (k : ℝ) * s.lam⁻¹ ^ 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by gcongr
      _ = s.lam⁻¹ := by field_simp

include hA
theorem exists_integer_step_approx_scaled_sum : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ),
    IsRat d y₁ (s.t + 1) D₁ → IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
      ∃ (z : A.M.F) (R : ℕ), A.isFiniteBasic z ∧ LocalModels.IsIntegerStep z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.mean2| ≤ 2 ∧ d.D z ≤ lo s.etaOfScale s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      ForMostGoodPrimes (s.invLambdaPow 1) fun p : PowerOfTwoConstraints C₀ s.J => ∀ a b, dist (A.restrictValue p.1 z) (loNNReal s.etaOfScale s.lam • (a ⊞₂ b)) ≤
        lo s.etaOfScale s.lam * (dist (A.restrictValue p.1 y₁) a + dist (A.restrictValue p.1 y₂) b) + 3 := by
  obtain ⟨C', box⟩ := exists_rat_approx_add_reduction hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [box, eventually_unit_interval_model, eventually_mul_log_pow_le_lambda 8 1, eventually_le_log 2] with s box hw hl ht y₁ y₂ D₁ D₂ h₁ h₂ hDist19 hNondeg3
  rw [pow_one] at hl
  have hlo : 0 ≤ lo s.etaOfScale s.lam := by linarith [hw.halfLeLo]
  have hLoCast : ((loNNReal s.etaOfScale s.lam : ℝ≥0) : ℝ) = lo s.etaOfScale s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hwBox, -, hwSpec⟩ := box y₁ y₂ _ _ D₁ D₂ h₁ h₂ (by rw [pow_one]; linarith)
    (by rw [pow_one]; linarith) hDist19 hNondeg3
  have hs := hwBox.smul hA (loNNReal s.etaOfScale s.lam)
  rw [hLoCast] at hs
  set ρ := ⌈lo s.etaOfScale s.lam * (s.t + 1 + (s.t + 1) + 1)⌉₊ + 2 with hρ
  have hLoProductNonneg : 0 ≤ lo s.etaOfScale s.lam * (s.t + 1 + (s.t + 1) + 1) := by positivity
  obtain ⟨z, fin, hzSpec, hD, hzAux, mean⟩ := hs.discretize hA (R' := ρ) one_pos (by
    rw [hρ]; push_cast; linarith [Nat.le_ceil (lo s.etaOfScale s.lam * (s.t + 1 + (s.t + 1) + 1))])
  refine ⟨z, ρ, fin, grid_bounded_one_iff_integer_step.1 hzSpec, ?_, by linarith, hD,
    hwSpec.mono le_rfl fun p hp a b => ?_⟩
  · have hc := Nat.ceil_lt_add_one hLoProductNonneg
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    rw [hρ]
    push_cast
    nlinarith
  · have e₂ : dist (A.restrictValue p.1 (loNNReal s.etaOfScale s.lam • w)) (loNNReal s.etaOfScale s.lam • (a ⊞₂ b)) ≤
        lo s.etaOfScale s.lam * (s.invLambdaPow 1 + (dist (A.restrictValue p.1 y₁) a + dist (A.restrictValue p.1 y₂) b)) := by
      rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hLoCast]
      exact mul_le_mul_of_nonneg_left
        ((dist_triangle _ _ _).trans (add_le_add hp (dist_box_eq_of_compatible _ _ _ _))) hlo
    have e₃ : lo s.etaOfScale s.lam * s.invLambdaPow 1 ≤ 1 := by
      rw [Sc.invLambdaPow, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    linarith [lipschitz_reduce p.1 z (loNNReal s.etaOfScale s.lam • w),
      dist_triangle (A.restrictValue p.1 z) (A.restrictValue p.1 (loNNReal s.etaOfScale s.lam • w)) (loNNReal s.etaOfScale s.lam • (a ⊞₂ b))]

theorem eventually_dist_reduce_branch_fiber_le (C₁ : ℝ) : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) {k : ℕ} (z : Fin k → A.M.F)
    (R Q : ℕ) hf hz, 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J →
    ∑ v, d.D (z v) ≤ s.J ^ 4 →
    ForMostGoodPrimes (2 * s.invLambdaPow 1) fun p => ∀ x, dist (A.restrictValue p.1 ((branchIntegralSupportData z R hf hz).eval2 (intPairToRat (Q, 1))))
      ((𝒮 p).shiftIncrement (hDataZ p.1 (branchSpace k) x Q)) ≤ ∑ v, dist (A.restrictValue p.1 (z v)) ((𝒮 p).shiftIncrement (x v)) + 1 := by
  filter_upwards [reduction_genericFiber_close hA h₀ 5, eventually_most_primes_not_dvd_add h₀ C₁, eventually_scale_pos, eventually_invPowers_pos_antitone] with
    s fib nd ⟨ht, hLower31, hUpper36⟩ ⟨_, _, hFibre, hAllStatements⟩ 𝒮 k z R Q hf hz hQ hk hR hLogBound28 hD
  set E := branchIntegralSupportData z R hf hz
  have hl : 2 ≤ s.lam := by linarith
  have hTotalRadiusEqKR : (E.degree2 : ℝ) = k * R := by simp [E, LocalModels.Data2.degree2, branchIntegralSupportData, chartData]
  have hH : E.H = k := rfl
  have hkRLeLamMulSq : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := mul_le_mul hk hR (by positivity) (by positivity)
  have hLamProductLePowFive : s.lam * s.lam ^ 2 * (2 * s.lam) ≤ s.lam ^ 5 := by
    nlinarith [pow_pos (by linarith : 0 < s.lam) 4]
  have hLogHeightRadiusLeLamPow : Real.log (2 * E.H * E.degree2) ≤ s.lam ^ 5 := by
    rw [hTotalRadiusEqKR, hH]
    refine (Real.log_le_self (by positivity)).trans ?_
    nlinarith
  have t1 : s.invLambdaPow 1 ≤ 1 := by rw [Sc.invLambdaPow, pow_one]; exact inv_le_one_of_one_le₀ (by linarith)
  have hPowFiveAux := hAllStatements (by norm_num : 1 ≤ 5)
  refine ((fib E (by rw [hTotalRadiusEqKR]; nlinarith) hLogHeightRadiusLeLamPow hD).conj2 (nd k Q hQ hk hLogBound28)).mono (by linarith)
    fun p hp x => ?_
  obtain ⟨hp₁, hp₂⟩ := hp
  have hkp : k ≤ p.1.1 := by
    exact_mod_cast hk.trans (hUpper36.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  let E' : LocalModels.Data2 (A.res p.1).M k :=
    chartData (branch_space_injective _ p.1.1 hkp) (fun v => A.restrictValue p.1 (z v)) R
      fun v => ArithmeticModel.bounded_by_reduce _ (hz v)
  have off : E'.IsAdapted (((Q : ℤ) : _), ((1 : ℤ) : _)) :=
    is_adapted_of_cast_add_ne_zero E' (fun _ => rfl) fun v h => hp₂ v ((CharP.intCast_eq_zero_iff _ p.1.1 _).1 h)
  have d₁ := hp₁ E' ⟨fun _ => rfl, fun _ => rfl, rfl⟩ ((Q : ℤ), 1) off
  dsimp only at d₁
  have d₂ : dist (E'.eval2 ((Q : ℤ), (1 : ℤ))) ((𝒮 p).shiftIncrement (hDataZ p.1 (branchSpace k) x Q)) ≤
      ∑ v, dist (A.restrictValue p.1 (z v)) ((𝒮 p).shiftIncrement (x v)) :=
    dist_genericFiber_le (𝒮 p) hkp E' (fun _ => rfl) off x
  linarith [dist_triangle (A.restrictValue p.1 (E.eval2 (intPairToRat ((Q : ℤ), 1)))) (E'.eval2 ((Q : ℤ), (1 : ℤ)))
    ((𝒮 p).shiftIncrement (hDataZ p.1 (branchSpace k) x Q))]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Branch2
