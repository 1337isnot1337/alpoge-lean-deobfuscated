/- Reading edition
Builds three-point chart data from unipotent integer matrices at sample degrees 0, 2 and
3, and shows it is adapted at (6, 1). Bounds its radius, norm and degree, and transfers it
modulo primes at least seven.
-/

module

public import P.AuxiliaryBounds.E.EntropyContinuityAndBoxCutEstimates
import P.Auxiliary.C.ConvolutionDefectGridSums
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (DegreeEstimates IsBoundedBy IsRat ForMostGoodPrimes mass_sub_eq_one pairwise_chart_det_ne_zero)
export _root_.AuxiliaryTheory.PrimeCoordinates (chartMatrix_coe det_chart_matrix reduction_genericFiber_close reduce2 lipschitz_reduce degree_reduce)
export _root_.AuxiliaryTheory.PrimeCoordinates (reduce_range_and_grid)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.IsRat
export _root_.AuxiliaryTheory.PrimeCoordinates.IsRat (center2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.IsRat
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
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Lift
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone
section Data
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
def sampleChartData (hc : Function.Injective fun i => ((interpolationNodes i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, LocalModels.IsIntegerStep (z v) ρ) : LocalModels.Data2 M 3 where
  g v := LocalModels.chartMatrix (((interpolationNodes v : ℤ) : K) : OnePoint K)
  det _ := det_chart_matrix _
  pairwise_first_rows_independent := pairwise_chart_det_ne_zero hc
  z := z
  R _ := ρ
  int := h
variable {hc : Function.Injective fun i => ((interpolationNodes i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ}
  {h : ∀ v, LocalModels.IsIntegerStep (z v) ρ}
theorem sample_chart_data_total_radius : (sampleChartData hc z ρ h).degree2 = 3 * ρ := by
  simp [LocalModels.Data2.degree2, sampleChartData]
def sampleChartMatrix (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(interpolationNodes v : ℤ); 0, 1]
theorem sample_data_g_eq_int_matrix_cast (v : Fin 3) : (sampleChartData hc z ρ h).g v = intMatrixCast K (sampleChartMatrix v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sampleChartData, sampleChartMatrix, chartMatrix_coe, intMatrixCast]
theorem sample_chart_matrix_height_le_three (v : Fin 3) : matrixHeight (sampleChartMatrix v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [sampleChartMatrix, interpolationNodes]
theorem six_one_ne_zero : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]
theorem sample_chart_data_is_adapted (h6 : ∀ v, ((6 - interpolationNodes v : ℤ) : K) ≠ 0) :
    (sampleChartData hc z ρ h).IsAdapted (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨six_one_ne_zero, fun v => by simpa [LocalModels.Data2.ratio_scalar_descends, sampleChartData, chartMatrix_coe, sub_eq_add_neg] using h6 v⟩
theorem bounded_of_integerStep2 {y : M.F} (h : LocalModels.IsIntegerStep y ρ) : IsBoundedBy y ρ := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have lt : (ρ : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h.1 a, ← h.2.2]
  exact y.anti (by exact_mod_cast lt)
theorem norm_sample_generic_fiber_le_sum [Infinite K] (hM : M.mass2 = 1) {p : K × K} (hp : p ≠ 0) :
    norm2 ((sampleChartData hc z ρ h).supportFiltration.eval2 p) ≤ ∑ v, norm2 (z v) := by
  have hZeroGraded : LocalModels.IsIntegerStep (0 : M.F) 0 :=
    ⟨fun a => by simp [Filtration2.zero_step, Int.ceil_le], by simp [Filtration2.zero_step],
      by simp [Filtration2.zero_step]⟩
  let D₀ : LocalModels.Data2 M 3 := { sampleChartData hc z ρ h with
    z := fun _ => 0, R := fun _ => 0, int := fun _ => hZeroGraded }
  obtain ⟨e, top, bot⟩ : LocalModels.IsIntegerStep (D₀.supportFiltration.eval2 p) 0 := by
    simpa [LocalModels.Data2.degree2, D₀] using D₀.supportFiltration_eval_boundedBy hp
  simp only [Nat.cast_zero, neg_zero, zero_add] at top bot
  have zero : D₀.supportFiltration.eval2 p = 0 := Filtration2.ext <| funext fun a => by
    rw [Filtration2.zero_step]
    split_ifs with ha
    · exact top_le_iff.1 (top ▸ (D₀.supportFiltration.eval2 p).anti ha)
    · have : (0 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast not_le.1 ha)
      rw [e a]
      have one : (1 : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ ⌈a⌉ by omega)
      exact le_bot_iff.1 (bot ▸ (D₀.supportFiltration.eval2 p).anti one)
  have distBound2 := LocalModels.dist_supportFiltration_eval_le (sampleChartData hc z ρ h) D₀ rfl p hp
  rw [zero] at distBound2
  simpa [norm2, D₀, sampleChartData] using distBound2
end Data
theorem dist_centered_eq_abs_first_moment {L : Type*} [CompleteValuedLattice L] (hL : mass2 L = 1) (x : Filtration2 L) :
    dist x.center2 x = |x.mean2| := by
  have sq := Filtration2.dist_sq_eq_truncation_add_degree hL x.center2 x
  rw [Filtration2.truncation_idempotent hL, dist_self, Filtration2.degree_truncation hL] at sq
  rw [← Real.sqrt_sq dist_nonneg, sq]
  simp [Real.sqrt_sq_eq_abs]
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {C₀ : ℕ}
theorem reduce_centered (P) (y : A.M.F) : A.restrictValue P y.center2 = (A.restrictValue P y).center2 := by
  rw [Filtration2.center2, Filtration2.center2, (degree_reduce P y).1]; rfl
theorem sample_degrees_injective_rat : Function.Injective fun i => ((interpolationNodes i : ℤ) : ℚ) := by
  intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | norm_num [interpolationNodes] at e
theorem six_sub_sample_degree_ne_zero_rat (v : Fin 3) : ((6 - interpolationNodes v : ℤ) : ℚ) ≠ 0 := by
  fin_cases v <;> norm_num [interpolationNodes]
theorem six_sub_sample_degree_ne_zero_alg_closure (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) :
    ((6 - interpolationNodes v : ℤ) : algClosureZMod P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff (algClosureZMod P) P.1]
  have pos : (0 : ℤ) < 6 - interpolationNodes v := by fin_cases v <;> simp [interpolationNodes]
  exact fun d => by have := Int.le_of_dvd pos d; omega
def sampleIntegralSupportData (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, LocalModels.IsIntegerStep (z v) ρ) (fin : ∀ v, A.isFiniteBasic (z v)) :
    ArithmeticModel.IntegralSupportData A 3 :=
  ⟨sampleChartData sample_degrees_injective_rat z ρ h, sampleChartMatrix, sample_data_g_eq_int_matrix_cast, fun v => by simp [sampleChartMatrix], fin, 3, sample_chart_matrix_height_le_three⟩
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, LocalModels.IsIntegerStep (z v) ρ) (fin : ∀ v, A.isFiniteBasic (z v))
theorem sample_integral_support_total_radius : (sampleIntegralSupportData z ρ h fin).degree2 = 3 * ρ := sample_chart_data_total_radius (hc := sample_degrees_injective_rat)
theorem sample_integral_support_is_adapted : (sampleIntegralSupportData z ρ h fin).IsAdapted (intPairToRat (6, 1)) := sample_chart_data_is_adapted (hc := sample_degrees_injective_rat) six_sub_sample_degree_ne_zero_rat
theorem sample_generic_fiber_bounds_and_moment : IsBoundedBy ((sampleIntegralSupportData z ρ h fin).eval2 (intPairToRat (6, 1))) (3 * ρ : ℕ) ∧
    ((sampleIntegralSupportData z ρ h fin).eval2 (intPairToRat (6, 1))).mean2 = ∑ v, (z v).mean2 ∧
    norm2 ((sampleIntegralSupportData z ρ h fin).eval2 (intPairToRat (6, 1))) ≤ ∑ v, norm2 (z v) := by
  have off := sample_integral_support_is_adapted h fin
  rw [← (sampleIntegralSupportData z ρ h fin).supportFiltration_eval_of_adapted off]
  have range := bounded_of_integerStep2 ((sampleIntegralSupportData z ρ h fin).supportFiltration_eval_boundedBy off.1)
  rw [sample_integral_support_total_radius] at range
  exact ⟨range, (sampleIntegralSupportData z ρ h fin).supportFiltration_degree_eq_sum off.1, norm_sample_generic_fiber_le_sum (hc := sample_degrees_injective_rat) A.mass off.1⟩
end Exact
theorem sample_generic_fiber_degree_le (hA : DegreeEstimates d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, LocalModels.IsIntegerStep (z v) ρ)
    (fin : ∀ v, A.isFiniteBasic (z v)) {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((sampleIntegralSupportData z ρ h fin).eval2 (intPairToRat (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have law := hA.evaluationDegree (sampleIntegralSupportData z ρ h fin) (6, 1) isCoprime_one_right (sample_integral_support_is_adapted h fin)
  have H : ((sampleIntegralSupportData z ρ h fin).H : ℝ) = 3 := by simp [sampleIntegralSupportData]
  rw [H, sample_integral_support_total_radius, show ht (6, 1) = Real.log 6 by simp [ht]] at law
  push_cast at law hr
  have hLogSixLe := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
  have lx := Real.log_le_self (show (0 : ℝ) ≤ 2 * 3 * (3 * ρ) by positivity)
  have sq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * ρ) hr 2
  have hSqLeCube : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have t1 : (3 * ρ : ℝ) ^ 2 * Real.log 6 ≤ 6 * r ^ 3 := by
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)]
  have t2 : (3 * ρ : ℝ) ^ 2 * Real.log (2 * 3 * (3 * ρ)) ≤ 6 * r ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left lx (sq_nonneg (3 * ρ : ℝ))]
  have hScaledByA := mul_le_mul_of_nonneg_left t2 hA.nonneg
  have hSumDEq : ∑ v, d.D ((sampleIntegralSupportData z ρ h fin).z v) = ∑ v, d.D (z v) := rfl
  linarith
private theorem sample_degrees_injective_alg_closure (P : Nat.Primes) (hP : 7 ≤ P.1) :
    Function.Injective fun i => ((interpolationNodes i : ℤ) : algClosureZMod P) := fun i j e => by
  have d : ((interpolationNodes i - interpolationNodes j : ℤ) : algClosureZMod P) = 0 := by rw [Int.cast_sub, sub_eq_zero]; exact e
  rw [CharP.intCast_eq_zero_iff (algClosureZMod P) P.1] at d
  have b : ∀ i, interpolationNodes i ≤ 3 := by decide
  have := Int.eq_zero_of_abs_lt_dvd d (by have := b i; have := b j; rw [abs_lt]; omega)
  exact (by decide : Function.Injective interpolationNodes) (by omega)
theorem exists_sample_reduction_fibre_interp (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ}
    (h : ∀ v, LocalModels.IsIntegerStep (z v) ρ) (fin : ∀ v, A.isFiniteBasic (z v)) :
    ∃ E' : LocalModels.Data2 (A.res P).M 3, (sampleIntegralSupportData z ρ h fin).IsReduction P E' ∧
      E'.IsAdapted ((6 : ℤ), (1 : ℤ)) ∧ E'.eval2 ((6 : ℤ), (1 : ℤ)) =
        hDataZ (K := AlgebraicClosure (ZMod P)) P (fun v => (interpolationNodes v : ℤ))
          (fun v => A.restrictValue P (z v)) 6 := by
  have : Fact P.1.Prime := ⟨P.2⟩
  have hc := sample_degrees_injective_alg_closure P hP
  have int : ∀ v, LocalModels.IsIntegerStep (A.restrictValue P (z v)) ρ := fun v =>
    have r := (reduce_range_and_grid P (δ := 0)).1 (bounded_of_integerStep2 (h v))
    ⟨fun a => congrArg (A.red P) ((h v).1 a), r.1, r.2 _ (by linarith)⟩
  have off := sample_chart_data_is_adapted (hc := hc) (z := fun v => A.restrictValue P (z v)) (h := int) (six_sub_sample_degree_ne_zero_alg_closure P hP)
  refine ⟨sampleChartData hc _ ρ int, ⟨sample_data_g_eq_int_matrix_cast, fun v => rfl, rfl⟩, off, ?_⟩
  rw [← LocalModels.Data2.supportFiltration_eval_of_adapted _ off, Int.cast_one]
  exact (fibre_interp_int_eq_generic_fiber P hc (A.res P).mass (sampleChartData hc _ ρ int) (fun v => rfl) 6).symm
theorem eventually_seven_le_good_prime (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [eventually_le_J 7] with s hIndexJ p
  exact_mod_cast (hIndexJ.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1) : (7 : ℝ) ≤ p.1.1)
theorem exists_rat_fibre_interp_lift (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ norm2 w ≤ ∑ v, norm2 (y v) + 6 ∧
      ForMostGoodPrimes (s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.restrictValue p.1 w) (hDataZ (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (interpolationNodes v : ℤ)) yb 6) ≤
          ∑ v, dist (A.restrictValue p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * c + 1, ?_⟩
  filter_upwards [reduction_genericFiber_close hA h₀ (c + 1), eventually_seven_le_good_prime h₀, eventually_le_lambda ((6 + 6 * C) * 12 ^ 3 + 100),
    eventually_le_J 2, eventually_invPowers_pos_antitone] with s fib hRed2 hl hIndexJ ⟨_, _, _, anti⟩ y R D hy hR hD
  have C0 := hA.nonneg
  have L1 : 100 ≤ s.lam := by nlinarith
  have hOneLeLamPow : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have hRNonneg : 0 ≤ R := (hy 0).range.radius_nonneg2 (mass_sub_eq_one A)
  have hRAddTwoLeCeilAddTwo : R + 2 * 1 ≤ ((⌈R⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil R]
  have hCeilAddTwoLeRAddThree : ((⌈R⌉₊ + 2 : ℕ) : ℝ) ≤ R + 3 := by push_cast; linarith [Nat.ceil_lt_add_one hRNonneg]
  generalize ⌈R⌉₊ + 2 = ρ at hRAddTwoLeCeilAddTwo hCeilAddTwoLeRAddThree
  choose z hFixedPair hZSpec17 cst nz hzFirstMoment using fun v => (hy v).discretize hA one_pos hRAddTwoLeCeilAddTwo
  have int : ∀ v, LocalModels.IsIntegerStep (z v) ρ := fun v =>
    ⟨fun a => by simpa using (hZSpec17 v).1 a, (hZSpec17 v).2.1, (hZSpec17 v).2.2 _ (by linarith)⟩
  obtain ⟨hFiberBound, mean, hFiberAux⟩ := sample_generic_fiber_bounds_and_moment int hFixedPair
  set F := (sampleIntegralSupportData z ρ int hFixedPair).eval2 (intPairToRat (6, 1)) with hF
  have hAbsFirstMomentLeSix : |F.mean2| ≤ 6 := by
    rw [mean, Fin.sum_univ_three]
    linarith [abs_add_three (z 0).mean2 (z 1).mean2 (z 2).mean2, hzFirstMoment 0, hzFirstMoment 1, hzFirstMoment 2]
  have hNormZLeNormYAddTwo : ∀ v, norm2 (z v) ≤ norm2 (y v) + 2 := fun v => by
    unfold norm2; linarith [nz v, dist_triangle (z v) (y v) 0]
  have hRadiusEstimate := sample_generic_fiber_degree_le hA int hFixedPair (r := 12 * s.lam ^ c) (by linarith) (by push_cast; linarith)
  have hCubicLeLamPow : (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 ≤ s.lam ^ (3 * c + 1) :=
    calc (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 = (6 + 6 * C) * 12 ^ 3 * s.lam ^ (3 * c) := by ring
      _ ≤ s.lam * s.lam ^ (3 * c) := by gcongr; linarith
      _ = s.lam ^ (3 * c + 1) := by ring
  have up : 100 * s.lam ^ c ≤ s.lam ^ (c + 1) := by rw [pow_succ]; nlinarith
  have H : ((sampleIntegralSupportData z ρ int hFixedPair).H : ℝ) = 3 := by simp [sampleIntegralSupportData]
  have hThreePointFiber := fib (sampleIntegralSupportData z ρ int hFixedPair) (by rw [sample_integral_support_total_radius]; push_cast; linarith)
    (by rw [H, sample_integral_support_total_radius]; push_cast
        linarith [Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 * 3 * (3 * ρ))])
    (show ∑ v, d.D (z v) ≤ s.J ^ 4 by
      rw [Fin.sum_univ_three]; nlinarith [cst 0, cst 1, cst 2, pow_le_pow_left₀ (by norm_num) hIndexJ 3])
  refine ⟨F.center2, (IsRat.center2 hA (ArithmeticModel.finite_basic_data_fiber _ hFixedPair _) hFiberBound).mono (by rw [← hF]; push_cast; linarith)
    (by rw [Fin.sum_univ_three] at hRadiusEstimate; linarith [cst 0, cst 1, cst 2]), ?_,
    hThreePointFiber.mono (anti (Nat.le_succ c)) fun p hp yb => ?_⟩
  · rw [Fin.sum_univ_three] at hFiberAux ⊢
    linarith [hNormZLeNormYAddTwo 0, hNormZLeNormYAddTwo 1, hNormZLeNormYAddTwo 2, Filtration2.norm_truncation_le (mass_sub_eq_one A) F]
  have : Fact p.1.1.Prime := ⟨p.1.2⟩
  obtain ⟨E', red, off, eq⟩ := exists_sample_reduction_fibre_interp p.1 (hRed2 p) int hFixedPair
  have hReducedFiberDist : dist (A.restrictValue p.1 F) (E'.eval2 ((6 : ℤ), (1 : ℤ))) ≤ s.invLambdaPow (c + 1) := hp E' red (6, 1) off
  have distBound2 := dist_fibre_interp_int_le_sum p.1 (sample_degrees_injective_alg_closure p.1 (hRed2 p)) (fun v => A.restrictValue p.1 (z v)) yb 6
  have hResMassAux := dist_centered_eq_abs_first_moment (show mass2 ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
    (A.restrictValue p.1 F)
  rw [(degree_reduce p.1 F).1] at hResMassAux
  rw [eq] at hReducedFiberDist
  have hReducedDistAddTwo : ∀ v, dist (A.restrictValue p.1 (z v)) (yb v) ≤ dist (A.restrictValue p.1 (y v)) (yb v) + 2 := fun v => by
    linarith [dist_triangle (A.restrictValue p.1 (z v)) (A.restrictValue p.1 (y v)) (yb v), lipschitz_reduce p.1 (z v) (y v),
      nz v]
  have ti1 : s.invLambdaPow (c + 1) ≤ 1 := (anti (Nat.zero_le _)).trans (by simp [Sc.invLambdaPow])
  rw [reduce_centered, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at distBound2
  linarith [dist_triangle4 (A.restrictValue p.1 F).center2 (A.restrictValue p.1 F) (hDataZ (K := AlgebraicClosure (ZMod p.1))
    p.1 (fun v => (interpolationNodes v : ℤ)) (fun v => A.restrictValue p.1 (z v)) 6)
    (hDataZ (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (interpolationNodes v : ℤ)) yb 6), hReducedDistAddTwo 0, hReducedDistAddTwo 1, hReducedDistAddTwo 2]
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Lift
