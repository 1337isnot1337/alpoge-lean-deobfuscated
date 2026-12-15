/- Reading edition
Combines shift adaptation, reduction estimates and quadratic inequalities to bound
approximation errors and obtain a local pairing lower bound for good combined points.
-/

module
public import P.ZeroEstimates.S.SphereCapSetupData
public import P.ZeroEstimates.R.ReducedFiberDistanceEstimates
public import P.ZeroEstimates.R.ReducedGenericFiberApproximation
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.ScaleData4

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sq_sub_bound_of_lower {a s ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hs : a - ε ≤ s) :
    a ^ 2 - 3 * ε * a - ε ^ 2 / 4 ≤ s ^ 2 - ε * s := by
  by_cases h : a ≤ 3 * ε
  · nlinarith [sq_nonneg (s - ε / 2)]
  · push_neg at h
    have h1 : 0 ≤ s - ε / 2 - (a - 3 * ε / 2) := by linarith
    have h2 : 0 ≤ s - ε / 2 + (a - 3 * ε / 2) := by linarith
    nlinarith [mul_nonneg h1 h2]


theorem zpow_neg_eq_inv_pow (T : ℝ) (n : ℕ) : T ^ (-(n : ℤ)) = T⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem scaled_quadratic_lower_bound {t a F K A e O T β : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hT : 100 ≤ T) (hβ : 0 < β)
    (hA : β ≤ A) (hK : T ^ 60 ≤ K) (he : e = β / T ^ 9 + β / T ^ 100) (hO : O = β ^ 2 * T ^ 40)
    (hFa : A * a - e ≤ F / K) :
    t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) ≤ t * (F ^ 2 / K - O - e * F) / (K * A ^ 2) := by
  have hTPos : 0 < T := by linarith
  have hAPos : 0 < A := hβ.trans_le hA
  have hKPos : 0 < K := (pow_pos hTPos 60).trans_le hK
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 hTPos
  have hy1 : y ≤ 1 / 100 := by rw [hy, one_div]; exact inv_anti₀ (by norm_num) hT
  have hTPowEqInvYPow : ∀ n : ℕ, T ^ n = (y ^ n)⁻¹ := fun n => by rw [hy, inv_pow, inv_inv]
  set s := F / (K * A) with hsDef2
  set ε := e / A with hEpsDef4
  have hε0 : 0 ≤ ε := by rw [hEpsDef4, he]; positivity
  have hs : a - ε ≤ s := by
    have : (A * a - e) / A ≤ F / K / A := div_le_div_of_nonneg_right hFa hAPos.le
    rw [sub_div, mul_div_cancel_left₀ _ hAPos.ne', div_div] at this
    exact this
  have hNormalizedQuotientEq : (F ^ 2 / K - O - e * F) / (K * A ^ 2) = s ^ 2 - ε * s - O / (K * A ^ 2) := by
    rw [hsDef2, hEpsDef4]; field_simp; ring
  have hq := sq_sub_bound_of_lower ha hε0 hs
  have hBetaDivALeOne : β / A ≤ 1 := (div_le_one hAPos).2 hA
  have hε : ε ≤ 2 * y ^ 9 := by
    have hConstLeHundredPow : y ^ 100 ≤ y ^ 9 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
    have : ε = β / A * (y ^ 9 + y ^ 100) := by
      rw [hEpsDef4, he, hTPowEqInvYPow 9, hTPowEqInvYPow 100]; field_simp
    rw [this]
    calc β / A * (y ^ 9 + y ^ 100) ≤ 1 * (y ^ 9 + y ^ 9) := by gcongr
      _ = 2 * y ^ 9 := by ring
  have hODivKASqLeYPowTwenty : O / (K * A ^ 2) ≤ y ^ 20 := by
    rw [hO, div_le_iff₀ (by positivity)]
    have h1 : β ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hβ.le hA 2
    have h3 : T ^ 40 = y ^ 20 * T ^ 60 := by
      rw [hy]; field_simp
    calc β ^ 2 * T ^ 40 = y ^ 20 * (β ^ 2 * T ^ 60) := by rw [h3]; ring
      _ ≤ y ^ 20 * (A ^ 2 * K) := by gcongr
      _ = y ^ 20 * (K * A ^ 2) := by ring
  have hfin : 3 * ε * a + ε ^ 2 / 4 + O / (K * A ^ 2) ≤ (a + 1) * T ^ (-8 : ℤ) := by
    have hTNegEightEqYEighth : T ^ (-8 : ℤ) = y ^ 8 := by rw [hy]; exact_mod_cast zpow_neg_eq_inv_pow T 8
    rw [hTNegEightEqYEighth]
    have hYPowEightPos : 0 < y ^ 8 := pow_pos hy0 8
    have e1 : 3 * ε * a ≤ 6 * y ^ 9 * a := mul_le_mul_of_nonneg_right (by linarith) ha
    have e2 : 6 * y ^ 9 ≤ y ^ 8 := by
      calc 6 * y ^ 9 = y ^ 8 * (6 * y) := by ring
        _ ≤ y ^ 8 * 1 := mul_le_mul_of_nonneg_left (by linarith) hYPowEightPos.le
        _ = y ^ 8 := mul_one _
    have hEpsSqDivFourLeYPowEighteen : ε ^ 2 / 4 ≤ y ^ 18 := by
      have : ε ^ 2 ≤ (2 * y ^ 9) ^ 2 := pow_le_pow_left₀ hε0 hε 2
      have h4 : (2 * y ^ 9) ^ 2 = 4 * y ^ 18 := by ring
      linarith
    have hYPowEighteenLeHalfEight : y ^ 18 ≤ y ^ 8 / 2 := by
      have : y ^ 18 = y ^ 8 * y ^ 10 := by ring
      have hYPowTenLeHalf : y ^ 10 ≤ 1 / 2 := by
        calc y ^ 10 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left hYPowTenLeHalf hYPowEightPos.le
      linarith
    have hYPowTwentyLeHalfEight : y ^ 20 ≤ y ^ 8 / 2 := by
      have : y ^ 20 = y ^ 8 * y ^ 12 := by ring
      have h12 : y ^ 12 ≤ 1 / 2 := by
        calc y ^ 12 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left h12 hYPowEightPos.le
      linarith
    have hSixYNineALeYEightA : 6 * y ^ 9 * a ≤ y ^ 8 * a := mul_le_mul_of_nonneg_right e2 ha
    linarith
  rw [mul_div_assoc, hNormalizedQuotientEq]
  have : a ^ 2 - (a + 1) * T ^ (-8 : ℤ) ≤ s ^ 2 - ε * s - O / (K * A ^ 2) := by linarith
  calc t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) = t * (a ^ 2 - (a + 1) * T ^ (-8 : ℤ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this ht

namespace Data2

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (D : Data2 w sc g c σ₀ bound12 indexType2 N AlgNumbers C p)

theorem T_pow_sixty_le_k : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem two_le_k : 2 ≤ D.cur.k := by
  have hT := sc.hundred_le_T
  have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
    calc (2 : ℝ) ≤ 100 := by norm_num
      _ ≤ sc.T := hT
      _ = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
  exact_mod_cast h1.trans D.T_pow_sixty_le_k

theorem transvection_map_eq_chart (u : 𝓞 L) (v : C) (huv : p.1.ι (D.transfer16.τ • u) = p.1.ι (D.transfer16.τ • D.ul v)) :
    (upperShear2 (D.transfer16.τ • u)).map p.1.ι = chartMatrix (D.point2 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperShear2, chartMatrix, Data2.point2, huv]

theorem kernelVector_transvection (u : 𝓞 L) :
    kernelVector (toF (𝔽 := L) (upperShear2 (D.transfer16.τ • u))) = ((((D.transfer16.τ • u : 𝓞 L)) : L), 1) := by
  simp [kernelVector, toF, upperShear2]

theorem hTranslation (u : 𝓞 L) (hu : ∀ v', D.transfer16.τ • u ≠ (D.cur.cN v' : 𝓞 L)) :
    D.cur.D.IsAdapted (kernelVector (toF (𝔽 := L) (upperShear2 (D.transfer16.τ • u)))) := by
  rw [D.kernelVector_transvection u]
  refine ⟨by simp, fun v' => ?_⟩
  simp only [LocalModels.Data2.ratio_scalar_descends, D.cur.hg v', toF, upperShear2]
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, map_one, map_neg, mul_one, one_mul]
  intro h
  apply hu v'
  apply NumberField.RingOfIntegers.ext
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h)


theorem dist_reduced_generic_le (u : 𝓞 L) (hu : ∀ v', D.transfer16.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : SampleDomain → 𝓞 L) (hLoc20 : Loc V₀)
    (hpr : prob (fun o => V₀ o ≠ D.transfer16.V none o + u * D.transfer16.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc D.transfer16.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (D.transfer16.U γ)) x) :
    dist ((w.res p).restrictValue (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.supportFiltration.eval2 (kernelVector (toF (𝔽 := L) (upperShear2 (D.transfer16.τ • u))))))
      (D.transfer16.betaScale2.toNNReal • w.restrictValue p x) ≤ g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
  rw [D.kernelVector_transvection u]
  have hCurAtX := D.cur.projection_of_avoidance u hu hh V₀ hLoc20 hpr x hx
  have hMeanTauU := D.cur.mean ((((D.transfer16.τ • u : 𝓞 L)) : L), 1) (by simp)
  have hkPos : (0 : ℝ) < D.cur.k := by have := D.two_le_k; positivity
  have hSmulReduceEq : D.transfer16.betaScale2.toNNReal • w.restrictValue p x = (w.res p).restrictValue (D.transfer16.betaScale2.toNNReal • x) :=
    ((w.res p).reduce_smul _ _).symm
  rw [hSmulReduceEq]
  refine ((w.res p).reduceFiltration_dist_le _ _).trans ?_
  set f := D.cur.D.supportFiltration.eval2 ((((D.transfer16.τ • u : 𝓞 L)) : L), 1)
  have hc : dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.center2) ≤ g.β / sc.T ^ 100 := by
    rw [MetricCone.dist_smul_smul, dist_comm, ForwardStep.dist_centered_eq_abs_first_moment, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ hkPos]
    rw [mul_div_assoc] at hMeanTauU
    exact hMeanTauU
  calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.center2) +
        dist (((D.cur.k : ℝ≥0))⁻¹ • f.center2) (D.transfer16.betaScale2.toNNReal • x) := dist_triangle _ _ _
    _ ≤ g.β / sc.T ^ 100 + g.β / sc.T ^ 9 := add_le_add hc hCurAtX
    _ = _ := add_comm _ _

theorem dist_le_of_sq_bound (v : C) {d : ℝ} (hd : 0 ≤ d)
    (h : d ^ 2 ≤ 2 * (w.res p).filtrationDefect D.cur.D.supportFiltration (D.point2 v) (2 * (D.transfer16.R₀ + 3)) / D.cur.k) : d ≤ g.β / sc.T ^ 9 := by
  have hT := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hkPos : (0 : ℝ) < D.cur.k := by have := D.two_le_k; positivity
  have hOr := D.ord v (2 * (D.transfer16.R₀ + 3))
  have hβ := g.betaPos
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  refine h.trans ?_
  rw [div_pow, div_le_div_iff₀ hkPos (by positivity)]
  have hk := D.T_pow_sixty_le_k
  have hTwoTPowLe : 2 * sc.T ^ 58 ≤ sc.T ^ 60 := by
    have : sc.T ^ 60 = sc.T ^ 58 * sc.T ^ 2 := by ring
    rw [this]
    have : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    nlinarith [pow_pos hTPos 58]
  have hO : (w.res p).filtrationDefect D.cur.D.supportFiltration (D.point2 v) (2 * (D.transfer16.R₀ + 3)) ≤ g.β ^ 2 * sc.T ^ 40 := hOr
  calc 2 * (w.res p).filtrationDefect D.cur.D.supportFiltration (D.point2 v) (2 * (D.transfer16.R₀ + 3)) * (sc.T ^ 9) ^ 2
      ≤ 2 * (g.β ^ 2 * sc.T ^ 40) * (sc.T ^ 9) ^ 2 := by gcongr
    _ = g.β ^ 2 * (2 * sc.T ^ 58) := by ring
    _ ≤ g.β ^ 2 * sc.T ^ 60 := by gcongr
    _ ≤ g.β ^ 2 * D.cur.k := by gcongr

theorem dist_generic_fiber_reduce_le_approx_error (u : 𝓞 L) (hu : ∀ v', D.transfer16.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.transfer16.τ • u) = p.1.ι (D.transfer16.τ • D.ul v)) (V₀ : SampleDomain → 𝓞 L) (hLoc20 : Loc V₀)
    (hpr : prob (fun o => V₀ o ≠ D.transfer16.V none o + u * D.transfer16.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc D.transfer16.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (D.transfer16.U γ)) x) :
    dist (D.projectiveFiltration.eval2 (D.point2 v)) (w.restrictValue p x) ≤ D.hThirdOpposite := by
  have hT := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hβ := g.betaPos
  have hAPos4 : 0 < D.transfer16.betaScale2 := hβ.trans_le D.transfer16.betaLower
  have hg : (upperShear2 (D.transfer16.τ • u)).det = 1 := by simp [upperShear2, Matrix.det_fin_two]
  have hsq := (w.res p).dist_sq_reduced_chart_le_order_bound D.cur.D D.two_le_k (fun v' => (D.cur.hR v').le) hg
    (D.transvection_map_eq_chart u v huv) (D.hTranslation u hu) (le_refl (2 * (D.transfer16.R₀ + 3)))
  have hDistSqConsequence := D.dist_le_of_sq_bound v dist_nonneg hsq
  have hReductionEstimate := D.dist_reduced_generic_le u hu hh V₀ hLoc20 hpr x hx
  have hModelEqKernelVector : LocalModels.point2 (D.point2 v) = kernelVector (chartMatrix (D.point2 v)) := by simp [Data2.point2, LocalModels.point2, kernelVector, chartMatrix]
  set A₀ : ℝ≥0 := D.transfer16.betaScale2.toNNReal
  have hA₀ : (A₀ : ℝ) = D.transfer16.betaScale2 := Real.coe_toNNReal _ hAPos4.le
  have hANeZero : A₀ ≠ 0 := by
    intro h; have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h; simp only [hA₀, NNReal.coe_zero] at this; linarith
  set kernelFiltration := (w.res p).filtrationFiber D.cur.D.supportFiltration (kernelVector (chartMatrix (D.point2 v)))
  set Af := (w.res p).restrictValue (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.supportFiltration.eval2 (kernelVector (toF (𝔽 := L) (upperShear2 (D.transfer16.τ • u)))))
  have e1 : D.projectiveFiltration.eval2 (D.point2 v) = A₀⁻¹ • (((D.cur.k : ℝ≥0))⁻¹ • kernelFiltration) := by
    rw [Data2.projectiveFiltration, ReductionData6.scaledReduced_genericFiber, hModelEqKernelVector, smul_smul, mul_inv, mul_comm]
  have e2 : w.restrictValue p x = A₀⁻¹ • (A₀ • w.restrictValue p x) := by
    rw [smul_smul, inv_mul_cancel₀ hANeZero, one_smul]
  rw [e1, e2, MetricCone.dist_smul_smul, NNReal.coe_inv, hA₀]
  have hScaledDistBound : dist (((D.cur.k : ℝ≥0))⁻¹ • kernelFiltration) (A₀ • w.restrictValue p x) ≤
      g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) := by
    calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • kernelFiltration) Af + dist Af (A₀ • w.restrictValue p x) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_comm] at hDistSqConsequence; linarith
  have hBetaDivALeOne : g.β / D.transfer16.betaScale2 ≤ 1 := (div_le_one hAPos4).2 D.transfer16.betaLower
  have hConstLeHundredPow : 1 / sc.T ^ 100 ≤ 1 / sc.T ^ 9 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hInvTPowNonneg : (0 : ℝ) ≤ 1 / sc.T ^ 9 := by positivity
  calc D.transfer16.betaScale2⁻¹ * dist (((D.cur.k : ℝ≥0))⁻¹ • kernelFiltration) (A₀ • w.restrictValue p x)
      ≤ D.transfer16.betaScale2⁻¹ * (g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100)) :=
        mul_le_mul_of_nonneg_left hScaledDistBound (inv_nonneg.2 hAPos4.le)
    _ = g.β / D.transfer16.betaScale2 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 100) := by field_simp; ring
    _ ≤ 1 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 9) := by gcongr
    _ ≤ D.hThirdOpposite := by
      rw [Data2.hThirdOpposite, show (-9 : ℤ) = -((9 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
      linarith

theorem localPairing_lower_of_good (u : 𝓞 L) (hu : ∀ v', D.transfer16.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.transfer16.τ • u) = p.1.ι (D.transfer16.τ • D.ul v)) (V₀ : SampleDomain → 𝓞 L) (hLoc20 : Loc V₀)
    (hpr : prob (fun o => V₀ o ≠ D.transfer16.V none o + u * D.transfer16.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc D.transfer16.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (D.transfer16.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.transfer16.betaScale2) :
    t * norm2 (w.restrictValue p x) ^ 2 - t * (norm2 (w.restrictValue p x) + 1) * sc.T ^ (-8 : ℤ) ≤ ProjectiveFiltration.localPairing (D.point2 v) (t • w.restrictValue p x) D.projectiveFiltration := by
  have hT := sc.hundred_le_T
  have hβ := g.betaPos
  have hAPos4 : 0 < D.transfer16.betaScale2 := hβ.trans_le D.transfer16.betaLower
  have hg : (upperShear2 (D.transfer16.τ • u)).det = 1 := by simp [upperShear2, Matrix.det_fin_two]
  have hA₀ : ((D.transfer16.betaScale2.toNNReal : ℝ≥0) : ℝ) = D.transfer16.betaScale2 := Real.coe_toNNReal _ hAPos4.le
  have ht' : t ≤ D.transfer16.betaScale2.toNNReal := by
    rw [← NNReal.coe_le_coe, hA₀]; exact ht
  have hkPos : (0 : ℝ) < D.cur.k := by have := D.two_le_k; positivity
  have he := D.dist_reduced_generic_le u hu hh V₀ hLoc20 hpr x hx
  have hcon := (w.res p).le_localPairing_scaledReduction_smul D.cur.D D.two_le_k (fun v' => (D.cur.hR v').le) D.transfer16.betaScale2.toNNReal hg
    (D.transvection_map_eq_chart u v huv) (D.hTranslation u hu) (le_refl (2 * (D.transfer16.R₀ + 3)))
    (D.ord v (2 * (D.transfer16.R₀ + 3))) he ht'
  refine le_trans ?_ hcon
  set f := D.cur.D.supportFiltration.eval2 (kernelVector (toF (𝔽 := L) (upperShear2 (D.transfer16.τ • u))))
  have hKernelVectorNeZero : kernelVector (toF (𝔽 := L) (upperShear2 (D.transfer16.τ • u))) ≠ 0 := by
    rw [D.kernelVector_transvection u]; simp
  have hNormEqNormF : norm2 ((w.res p).projectiveReduction D.cur.D.supportFiltration) = norm2 f := (w.res p).normFromZero_projectiveReduction D.cur.D.supportFiltration hKernelVectorNeZero
  rw [hNormEqNormF, hA₀]
  have hFa : D.transfer16.betaScale2 * norm2 (w.restrictValue p x) - (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) ≤ norm2 f / D.cur.k := by
    have h1 := ForwardStep.norm_le_norm_add_dist (D.transfer16.betaScale2.toNNReal • w.restrictValue p x)
      ((w.res p).restrictValue (((D.cur.k : ℝ≥0))⁻¹ • f))
    rw [MetricCone.normOf_smul, hA₀, ((w.res p).degree_reduce _).2, MetricCone.normOf_smul, NNReal.coe_inv, NNReal.coe_natCast,
      dist_comm] at h1
    have h2 : (D.cur.k : ℝ)⁻¹ * norm2 f = norm2 f / D.cur.k := by rw [inv_mul_eq_div]
    linarith
  exact scaled_quadratic_lower_bound t.2 (MetricCone.normOf_nonneg _) hT hβ D.transfer16.betaLower D.T_pow_sixty_le_k rfl rfl hFa

end Data2

end ZeroEstimates.Field.Quantitative2.LowerBound.ScaleData4
