/- Reading edition
Constructs integral support data at three sample points and combines generic fiber
estimates at six with reduction bounds to obtain rational approximations.
-/

module

public import P.PrimeCoordinates.B.BoxWitnessConstruction
import P.Auxiliary.G.GridConvolutionPrimeCorrection
import P.Auxiliary.F.FiltrationTruncationGeometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Lift
open MetricCone

section Data
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def threePointData (hc : Function.Injective fun i => ((sampleDegrees i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, LocalModels.IsIntegerStep (z v) ρ) : LocalModels.Data2 M 3 where
  g v := LocalModels.chartMatrix (((sampleDegrees v : ℤ) : K) : OnePoint K)
  det _ := chartMatrix_det_ne_zero2 _
  pairwise_first_rows_independent := chartMatrix_pairwise_cross hc
  z := z
  R _ := ρ
  int := h

variable {hc : Function.Injective fun i => ((sampleDegrees i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, LocalModels.IsIntegerStep (z v) ρ}
theorem threePointData_totalRadius : (threePointData hc z ρ h).degree2 = 3 * ρ := by simp [LocalModels.Data2.degree2, threePointData]
def standardThreeMatrices (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(sampleDegrees v : ℤ); 0, 1]
theorem threePointData_chart_eq_cast (v : Fin 3) : (threePointData hc z ρ h).g v = intMatrixCast K (standardThreeMatrices v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [threePointData, chartMatrix_coe, standardThreeMatrices]
theorem entryNorm_standardThreeMatrices_le (v : Fin 3) : matrixHeight (standardThreeMatrices v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [standardThreeMatrices, sampleDegrees]
theorem six_one_ne_zero : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := fun e => by
  simpa using congrArg Prod.snd e
theorem threePointData_adapted_at_six (h6 : ∀ v, ((6 - sampleDegrees v : ℤ) : K) ≠ 0) : (threePointData hc z ρ h).IsAdapted (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨six_one_ne_zero, fun v => by simpa [LocalModels.Data2.ratio_scalar_descends, threePointData, chartMatrix_coe, sub_eq_add_neg] using h6 v⟩
theorem bounded_of_integerStep2 {y : M.F} (h : LocalModels.IsIntegerStep y ρ) : IsBoundedBy y ρ := (grid_bounded_one_iff_integer_step.2 h).2

theorem norm_threePoint_genericFiber_le [Infinite K] (hM : M.mass2 = 1) {p : K × K} (hp : p ≠ 0) :
    norm2 ((threePointData hc z ρ h).supportFiltration.eval2 p) ≤ ∑ v, norm2 (z v) := by
  let D₀ := threePointData hc (fun _ => (0 : M.F)) 0 fun _ => LocalModels.IsIntegerStep.topPath
  have zero : norm2 (D₀.supportFiltration.eval2 p) ≤ 0 := by
    have := ((bounded_of_integerStep2 (D₀.supportFiltration_eval_boundedBy hp)).norm_le_of_boundedBy hM).1
    rwa [threePointData_totalRadius, mul_zero, Nat.cast_zero] at this
  have h4 := LocalModels.dist_supportFiltration_eval_le (threePointData hc z ρ h) D₀ rfl p hp
  rwa [normOf_eq_zero.1 (zero.antisymm (normOf_nonneg _))] at h4
end Data

theorem dist_centered_eq_abs_first_moment {L : Type*} [CompleteValuedLattice L] (hL : mass2 L = 1) (x : Filtration2 L) : dist x.center2 x = |x.mean2| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), Filtration2.dist_sq_eq_truncation_add_degree hL, Filtration2.truncation_idempotent hL, Filtration2.degree_truncation hL, sq_abs]
  simp

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {C₀ : ℕ}

theorem reduce_centered (P) (y : A.M.F) : A.restrictValue P y.center2 = (A.restrictValue P y).center2 := by
  rw [Filtration2.center2, Filtration2.center2, ArithmeticModel.reduce_translate, ArithmeticModel.degree_reduce]

theorem sampleDegrees_injective_rat : Function.Injective fun i => ((sampleDegrees i : ℤ) : ℚ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sampleDegrees]
theorem six_sub_sampleDegrees_ne_zero_rat (v : Fin 3) : ((6 - sampleDegrees v : ℤ) : ℚ) ≠ 0 := by fin_cases v <;> norm_num [sampleDegrees]
theorem six_sub_sampleDegrees_ne_zero_mod (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) : ((6 - sampleDegrees v : ℤ) : algClosureZMod P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff _ P.1]
  refine fun h => absurd (Int.le_of_dvd ?_ h) ?_ <;> fin_cases v <;> simp [sampleDegrees] <;> omega

def threePointIntegralData (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, LocalModels.IsIntegerStep (z v) ρ) (fin : ∀ v, A.isFiniteBasic (z v)) : ArithmeticModel.IntegralSupportData A 3 :=
  ⟨threePointData sampleDegrees_injective_rat z ρ h, standardThreeMatrices, threePointData_chart_eq_cast, fun v => by simp [standardThreeMatrices], fin, 3, entryNorm_standardThreeMatrices_le⟩

section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, LocalModels.IsIntegerStep (z v) ρ) (fin : ∀ v, A.isFiniteBasic (z v))
theorem threePointIntegralData_totalRadius : (threePointIntegralData z ρ h fin).degree2 = 3 * ρ := threePointData_totalRadius (hc := sampleDegrees_injective_rat)
theorem threePointIntegralData_adapted : (threePointIntegralData z ρ h fin).IsAdapted (discriminantSecondFactor (6, 1)) := threePointData_adapted_at_six (hc := sampleDegrees_injective_rat) six_sub_sampleDegrees_ne_zero_rat
theorem genericFiber_six_bounds : IsBoundedBy ((threePointIntegralData z ρ h fin).eval2 (discriminantSecondFactor (6, 1))) (3 * ρ : ℕ) ∧
    ((threePointIntegralData z ρ h fin).eval2 (discriminantSecondFactor (6, 1))).mean2 = ∑ v, (z v).mean2 ∧
    norm2 ((threePointIntegralData z ρ h fin).eval2 (discriminantSecondFactor (6, 1))) ≤ ∑ v, norm2 (z v) := by
  have off := threePointIntegralData_adapted h fin
  rw [← LocalModels.Data2.supportFiltration_eval_of_adapted _ off, ← threePointIntegralData_totalRadius h fin]
  exact ⟨bounded_of_integerStep2 (LocalModels.Data2.supportFiltration_eval_boundedBy _ off.1), LocalModels.Data2.supportFiltration_degree_eq_sum _ off.1,
    norm_threePoint_genericFiber_le (hc := sampleDegrees_injective_rat) A.mass off.1⟩
end Exact

theorem degree_genericFiber_six_le (hA : DegreeEstimates d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, LocalModels.IsIntegerStep (z v) ρ) (fin : ∀ v, A.isFiniteBasic (z v))
    {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((threePointIntegralData z ρ h fin).eval2 (discriminantSecondFactor (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have hFirstFamily := hA.evaluationDegree (threePointIntegralData z ρ h fin) (6, 1) isCoprime_one_right (threePointIntegralData_adapted h fin)
  have hC := hA.nonneg
  have htBound3 : ht (6, 1) ≤ 6 * r := by
    have : ht (6, 1) ≤ 6 := by simpa [ht] using Real.log_le_self (x := 6) (by norm_num)
    linarith
  have log : Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ 6 * r := by
    refine (Real.log_le_self (by positivity)).trans ?_
    push_cast at hr ⊢
    linarith
  rw [threePointIntegralData_totalRadius] at hFirstFamily
  refine hFirstFamily.trans ?_
  have a₁ : ((3 * ρ : ℕ) : ℝ) ^ 2 * ht (6, 1) ≤ r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left htBound3 (sq_nonneg _)).trans (by gcongr)
  have a₂ : C * ((3 * ρ : ℕ) : ℝ) ^ 2 * Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ C * r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left log (by positivity)).trans (by gcongr)
  change ∑ v, d.D (z v) + _ + C * _ * Real.log (2 * ((3 : ℕ) : ℝ) * _) ≤ _
  linarith

theorem exists_threePoint_reduction (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, LocalModels.IsIntegerStep (z v) ρ)
    (fin : ∀ v, A.isFiniteBasic (z v)) : ∃ E' : LocalModels.Data2 (A.res P).M 3, (threePointIntegralData z ρ h fin).IsReduction P E' ∧
      E'.IsAdapted ((6 : ℤ), (1 : ℤ)) ∧ E'.eval2 ((6 : ℤ), (1 : ℤ)) =
        hDataZ (K := AlgebraicClosure (ZMod P)) P (fun v => (sampleDegrees v : ℤ)) (fun v => A.restrictValue P (z v)) 6 := by
  let E' := threePointData (injective_cast_zero_two_three hP) (fun v => A.restrictValue P (z v)) ρ fun v => ArithmeticModel.bounded_by_reduce P (h v)
  have off : E'.IsAdapted ((6 : ℤ), (1 : ℤ)) := threePointData_adapted_at_six (six_sub_sampleDegrees_ne_zero_mod P hP)
  refine ⟨E', ⟨threePointData_chart_eq_cast, fun _ => rfl, rfl⟩, off, ?_⟩
  rw [← E'.supportFiltration_eval_of_adapted off, Int.cast_one]
  exact (eval_int_eq_generic_fiber P (injective_cast_zero_two_three hP) (A.res P).mass E' (fun _ => rfl) 6).symm

theorem eventually_goodPrime_ge_seven (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [eventually_le_J 7] with s hIndexJ p
  exact_mod_cast (hIndexJ.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1

theorem exists_rat_threePoint_approx (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ norm2 w ≤ ∑ v, norm2 (y v) + 6 ∧
      ForMostGoodPrimes (s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.restrictValue p.1 w) (hDataZ (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (sampleDegrees v : ℤ)) yb 6) ≤
          ∑ v, dist (A.restrictValue p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * (c + 1) + 1, ?_⟩
  filter_upwards [reduction_genericFiber_close hA h₀ (c + 2), eventually_goodPrime_ge_seven h₀, eventually_le_lambda 18, eventually_le_lambda (6 + 6 * C), eventually_le_J 3, eventually_invPowers_pos_antitone]
    with s fib hSevenLe hl hCastNe hIndexJ ⟨_, _, _, anti⟩ y R D hy hR hD
  have hRNonneg : 0 ≤ R := (normOf_nonneg _).trans ((hy 0).range.norm_le_of_boundedBy A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have hRhoLe : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one hRNonneg]
  choose z fin clippedFloor ht controlled_approx_of_same_point mean using fun v => (hy v).discretize hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, LocalModels.IsIntegerStep (z v) ρ := fun v => grid_bounded_one_iff_integer_step.1 (clippedFloor v)
  obtain ⟨range, hRangeBound2, hSixBounds⟩ := genericFiber_six_bounds int fin
  have degree2 := threePointIntegralData_totalRadius int fin
  have hRhoLeLam : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have hSumLe : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have hBound := degree_genericFiber_six_le hA int fin (one_le_pow₀ (by linarith)) hRhoLeLam
  set E := threePointIntegralData z ρ int fin
  have hAbsLe : |(E.eval2 (discriminantSecondFactor (6, 1))).mean2| ≤ 6 := by
    rw [hRangeBound2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.center2 hA (ArithmeticModel.finite_basic_data_fiber E.toData2 fin (discriminantSecondFactor (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (hBound.trans (add_le_add hSumLe ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (Filtration2.norm_truncation_le (L := A.M.Sub Unit) A.mass _).trans (hSixBounds.trans ?_)
    have : ∀ v, norm2 (z v) ≤ norm2 (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, controlled_approx_of_same_point v, show norm2 (z v) = dist (z v) 0 from rfl,
        show norm2 (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have hLamNonneg : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.degree2) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [degree2, show E.H = 3 from rfl]
      push_cast at hRhoLeLam ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := hSumLe.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) hIndexJ 3])
    refine (fib E (by rw [degree2]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, hReduced, e⟩ := exists_threePoint_reduction p.1 (hSevenLe p) int fin
    have h₁ : dist (A.restrictValue p.1 (E.eval2 (discriminantSecondFactor (6, 1))).center2) (A.restrictValue p.1 (E.eval2 (discriminantSecondFactor (6, 1)))) ≤ 6 :=
      (lipschitz_reduce _ _ _).trans ((dist_centered_eq_abs_first_moment (L := A.M.Sub Unit) A.mass _).trans_le hAbsLe)
    have h₂ := (hp E' red (6, 1) hReduced).trans (anti (Nat.zero_le _))
    have h₃ := dist_eval_int_le_sum p.1 (injective_cast_zero_two_three (hSevenLe p)) (fun v => A.restrictValue p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.restrictValue p.1 (z v)) (yb v) ≤ 2 + dist (A.restrictValue p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.restrictValue p.1 (y v)) _).trans (by linarith [lipschitz_reduce p.1 (z v) (y v), controlled_approx_of_same_point v])
    rw [e, Sc.invLambdaPow, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]

end AuxiliaryTheory.PrimeCoordinates.Lift
