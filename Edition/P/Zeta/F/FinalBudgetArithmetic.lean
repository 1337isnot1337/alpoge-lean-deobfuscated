/- Reading edition
Defines entropy and size correction terms and a total budget expression. For all large
enough c, under tower sandwich and frame hypotheses with square root and inverse bounds,
it proves two entropy bounds and two bounds on the budget expression. One bound is twice
the product of β and T. The other is D - W + Mβ(20εnz² + 9/z), where M is the product
of the index cardinality and N, β comes from the frame data, and n from the scale data.
The name totalErrorBound asserts a bound, but the definition is only an expression. The
names hcR and hx1 assert facts about R and a bound by one that their statements do not
contain. The first is a threshold bound on c. The second states 21 ≤ x.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.P.PathRadiusArithmetic
public import P.Zeta.F.FinalBudgetInequality

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ResidueAssembly.BudgetArithmetic

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

def entropyCorrection (T S Hx : ℝ) : ℝ :=
  S ^ 10 * (20 * Real.sqrt Hx * (1 + Real.log (Real.sqrt Hx / (1 / (4 * T * S ^ 10)))))

def sizeCorrection (S Hx : ℝ) : ℝ := S ^ 10 * (2000 * (Real.sqrt Hx + 1))

def totalErrorBound (constC T S M β n z t L D W ε errTerm3 deviation o R : ℝ) : ℝ :=
  D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
    t * L * (errTerm3 + deviation ^ 2 / (2 * S ^ 10)) + constC * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
    sizeCorrection S (3 * z * M) +
    2000 * (R + entropyCorrection T S (3 * z * M) + 4) * Real.log (32 * (R + entropyCorrection T S (3 * z * M) + 4) * T)

theorem final_budget_bound (constC : ℝ) (hCPos : 0 < constC) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ),
    TowerSandwichBounds c sc g S z → ∀ (σ : Type) [Fintype σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ),
    Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
    ∀ (R D o ε L W errTerm3 deviation : ℝ), 1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ →
      0 ≤ ε → ε ≤ 1 → 0 ≤ L → L ≤ 2 * z → 0 ≤ W →
      errTerm3 ≤ 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) →
      0 ≤ deviation → deviation ≤ Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      2 * (R + entropyCorrection sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) ≤ 4 * sc.T ^ 2 ∧
      2 * (R + entropyCorrection sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) + 1 ≤
        2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
      totalErrorBound constC sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (heightScale5 sc g) L D W ε errTerm3 deviation o R ≤
        2 * g.β * sc.T ∧
      totalErrorBound constC sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (heightScale5 sc g) L D W ε errTerm3 deviation o R ≤
        D - W + ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := by
  refine ⟨10 ^ 6 + ⌈constC⌉₊ + 40, fun c hc sc g S z hMid σ _ N a q Ω hF hcard R D o ε L W errTerm3 deviation hR1 hRT hD0 hDCondition
    hONonneg ho hε0 hEpsLeOne hLNonneg hL hW hErrLe hDevNonneg hDevLe => ?_⟩
  obtain ⟨⟨-, -⟩, hMidBound⟩ := hMid.width_params_exist
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hOneLeT
  have hTPowLeBeta2 : sc.T ^ c ≤ g.β := hMidBound.2.2.1
  have hBetaPos : 0 < g.β := by linarith
  obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hcard
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
  have hlo : 0 < sc.lo := lt_of_lt_of_le (pow_pos (mul_pos hBetaPos (by linarith)) c) hMidBound.2.2.2.1
  have hY : 0 < sc.Y := lt_of_lt_of_le hlo (le_trans (sc.bounded2 P hP).1 (sc.bounded2 P hP).2)
  have hqRealPos : (0 : ℝ) < q α :=
    lt_of_lt_of_le (mul_pos (pow_pos hY _) (pow_pos (mul_pos hBetaPos (by linarith)) c)) (hF.hYPowLeQ2 α)
  have hqNatPos : 0 < q α := by exact_mod_cast hqRealPos
  have hOneLeOmega : (1 : ℝ) ≤ Ω α := by exact_mod_cast Nat.pos_of_dvd_of_pos (hF.omegaDvdQ α) hqNatPos
  have hTPowLeQ : sc.T ^ c ≤ q α := le_trans (le_mul_of_one_le_right (by positivity) hOneLeOmega) (hF.qLower α)
  have hOneLeLogT : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9, sc.hundred_le_T]
  have hcLeZ : (c : ℝ) ≤ z := by
    calc (c : ℝ) ≤ c * Real.log sc.T := le_mul_of_one_le_right (by positivity) hOneLeLogT
      _ = Real.log (sc.T ^ c) := (Real.log_pow sc.T c).symm
      _ ≤ Real.log (q α) := Real.log_le_log (by positivity) hTPowLeQ
      _ ≤ z := hF.qCondition α
  have hcR : ((10 ^ 6 + ⌈constC⌉₊ + 40 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
  push_cast at hcR
  have hMillionLeZ : (10 : ℝ) ^ 6 ≤ z := by linarith [(Nat.cast_nonneg ⌈constC⌉₊ : (0 : ℝ) ≤ ⌈constC⌉₊)]
  have hzLeS : z ≤ S := hMid.valLeOne
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hST : S ^ 40 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ hS1 (by omega)) hMid.hSPowLeT3
  have hTFourthLeBeta : sc.T ^ 4 ≤ g.β := le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hTPowLeBeta2
  have hCS : constC ≤ S := by linarith [Nat.le_ceil constC]
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with hM
  have hOneLeCardSigma : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.alphaSizeBound
  have hM1 : 1 ≤ M := by rw [hM]; push_cast; exact one_le_mul_of_one_le_of_one_le hOneLeCardSigma hN1
  have hMLeSTenthRootT : M ≤ S * sc.T ^ (1 / 10 : ℝ) := by
    rw [hM]; push_cast
    exact mul_le_mul hF.card_le hF.hNLeTwoTheta (Nat.cast_nonneg _) (by linarith)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
  have hnz : (sc.n : ℝ) ≤ z := hMid.scaled_linear_term_le_fourth_pow
  have hScaleNonneg : 0 ≤ heightScale5 sc g := by unfold heightScale5; positivity
  have ht : heightScale5 sc g ≤ 2 * sc.n * g.β := by
    unfold heightScale5
    have := mul_le_mul_of_nonneg_left hMid.scaled_bound_le (by positivity : (0 : ℝ) ≤ sc.n * g.β)
    linarith
  obtain ⟨hMainEstimate, h1, h2⟩ := RadiusArithmetic.radius_term_arith_bounds hMillionLeZ hzLeS hST hM1 hMLeSTenthRootT hR1 hRT
  have h4 := SpecialisationStep2.total_error_le (C := constC) (D := D) (errTerm3 := errTerm3) hCPos hCS hMillionLeZ hzLeS hST hTFourthLeBeta hM1 hn1 hnz hScaleNonneg ht
    hLNonneg hL hW hε0 hEpsLeOne hONonneg ho hErrLe hDevNonneg hDevLe hR1 hMainEstimate h1
  have hExpressionBound : totalErrorBound constC sc.T S M g.β sc.n z (heightScale5 sc g) L D W ε errTerm3 deviation o R ≤
      D - W + M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := h4
  refine ⟨h1, h2, ?_, hExpressionBound⟩
  set x : ℝ := sc.T ^ (1 / 10 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxPowTenEqT : x ^ 10 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hSFourthLeX : S ^ 4 ≤ x := by
    refine (pow_le_pow_iff_left₀ (by positivity) hx0 (by norm_num : (10 : ℕ) ≠ 0)).1 ?_
    rw [hxPowTenEqT, ← pow_mul]; exact hST
  have hTenPowLeSFourth : (10 : ℝ) ^ 24 ≤ S ^ 4 := by
    calc (10 : ℝ) ^ 24 = ((10 : ℝ) ^ 6) ^ 4 := by norm_num
      _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hx1 : 21 ≤ x := by linarith
  have hErrorSumBound : 20 * ε * sc.n * z ^ 2 + 9 / z ≤ 21 * S ^ 3 := by
    have hNineDivZLeOne : 9 / z ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hEpsNZSqLeSCube : ε * sc.n * z ^ 2 ≤ S ^ 3 := by
      calc ε * sc.n * z ^ 2 ≤ 1 * z * z ^ 2 := by gcongr
        _ = z ^ 3 := by ring
        _ ≤ S ^ 3 := pow_le_pow_left₀ (by linarith) hzLeS 3
    linarith [one_le_pow₀ (n := 3) hS1]
  have hMb : M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ sc.T := by
    calc M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ (S * x) * (21 * S ^ 3) :=
          mul_le_mul hMLeSTenthRootT hErrorSumBound (by positivity) (by positivity)
      _ = 21 * S ^ 4 * x := by ring
      _ ≤ x * x * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul hx1 hSFourthLeX (by positivity) hx0) hx0
      _ ≤ x ^ 10 := by
          have : x * x * x = x ^ 3 := by ring
          rw [this]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = sc.T := hxPowTenEqT
  have hb := mul_le_mul_of_nonneg_left hMb hBetaPos.le
  have he : M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) = g.β * (M * (20 * ε * sc.n * z ^ 2 + 9 / z)) := by ring
  linarith

end ZetaTheory.ResidueAssembly.BudgetArithmetic
