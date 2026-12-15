/- Reading edition
Bounds the Levi form of θ³·τ by 16·P³·θ(y)·‖v‖² from bounds on values and first two
derivatives, then assembles a weight construction from a smooth ramp input.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace weight_construction_assembly

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate
open Hyperbolic2 (ComplexVec normSq2 leviForm2)

theorem mul_le_cubic_add {M c ε u K : ℝ} (hM : 0 < M) (hc : 0 < c) (hε : 0 < ε) (hu0 : 0 ≤ u)
    (hK : M ^ 3 / (c * ε ^ 2) ≤ K) : M * u ≤ c * K * u ^ 3 + ε := by
  have hK' : M ^ 3 / ε ^ 2 ≤ c * K := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hK
    nlinarith
  have hu3 : 0 ≤ u ^ 3 := by positivity
  by_cases h : M * u ≤ ε
  · have : 0 ≤ c * K * u ^ 3 := le_trans (mul_nonneg (by positivity) hu3)
      (mul_le_mul_of_nonneg_right hK' hu3)
    linarith
  · replace h := not_le.mp h
    have h2 : ε ^ 2 ≤ (M * u) ^ 2 := by nlinarith
    have h3 : M * u ≤ M ^ 3 / ε ^ 2 * u ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : M * u * ε ^ 2 ≤ M * u * (M * u) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith [this]
    have h4 : M ^ 3 / ε ^ 2 * u ^ 3 ≤ c * K * u ^ 3 := mul_le_mul_of_nonneg_right hK' hu3
    linarith

theorem levi_cube_mul_le (point_bound_inputs : GaloisBasis) {n : ℕ} (θ τ : ComplexVec n → ℝ) (y v : ComplexVec n) (P : ℝ)
    (hθ : ContDiffAt ℝ 2 θ y) (hτ : ContDiffAt ℝ 2 τ y) (hThetaNonneg24 : 0 ≤ θ y) (hThetaLeOne3 : θ y ≤ 1)
    (hP : 1 ≤ P) (hTauNonneg : 0 ≤ τ y) (hTauMem3 : τ y ≤ P)
    (hOneSubTheta : ‖fderiv ℝ θ y‖ ≤ P) (hTwoThetaLeA : ‖fderiv ℝ (fderiv ℝ θ) y‖ ≤ P)
    (hScaleOneTau : ‖fderiv ℝ τ y‖ ≤ P) (hTauDiffBound : ‖fderiv ℝ (fderiv ℝ τ) y‖ ≤ P) :
    leviForm2 (fun z => θ z ^ 3 * τ z) y v ≤ 16 * P ^ 3 * θ y * normSq2 v := by
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 3) (θ y) :=
    (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => t ^ 3)).contDiffAt
  have hDerivCube : deriv (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := by
    funext t; simp
  have hSecondDerivCube : deriv (deriv (fun t : ℝ => t ^ 3)) (θ y) = 6 * θ y := by
    rw [hDerivCube]; simp; ring
  have hCubeContDiff : ContDiffAt ℝ 2 (fun z => θ z ^ 3) y := hθ.pow 3
  have hCubeBound := (point_bound_inputs.second.secondDerivRules n (fun z => θ z ^ 3) τ 0 y v hCubeContDiff hτ).2.2.2.2
  have hLeviCube : leviForm2 (fun z => θ z ^ 3) y v =
      3 * θ y ^ 2 * leviForm2 θ y v + 6 * θ y * ‖realWirtingerDeriv θ y v‖ ^ 2 := by
    have := point_bound_inputs.leviForm2.2.2.1 (ComplexVec n) (fun t : ℝ => t ^ 3) θ y v hθ hχ
    rw [hSecondDerivCube, hDerivCube] at this
    exact this
  have hr : realWirtingerDeriv (fun z => θ z ^ 3) y v = ((3 * θ y ^ 2 : ℝ) : ℂ) * realWirtingerDeriv θ y v := by
    have := point_bound_inputs.first.real n (fun t : ℝ => t ^ 3) θ y v (hθ.differentiableAt (by simp))
      (hχ.differentiableAt (by simp))
    rw [hDerivCube] at this
    exact this
  rw [hLeviCube, hr] at hCubeBound
  rw [hCubeBound]
  have hThetaSecond := (point_bound_inputs.second.secondDerivAdd n θ θ y v).1
  have hTauSecond := (point_bound_inputs.second.secondDerivAdd n τ τ y v).1
  have hThetaFirst := (point_bound_inputs.first.bound n θ y v v).1
  have hTauFirst := (point_bound_inputs.first.bound n τ y v v).1
  have hN := (point_bound_inputs.first.bound n θ y v v).2.2.1
  have hCrossRe : (((3 * θ y ^ 2 : ℝ) : ℂ) * realWirtingerDeriv θ y v * conj (realWirtingerDeriv τ y v)).re ≤
      3 * θ y ^ 2 * (‖realWirtingerDeriv θ y v‖ * ‖realWirtingerDeriv τ y v‖) := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    ring
  set a := θ y
  set T := τ y
  set s := ‖v‖
  set X := ‖realWirtingerDeriv θ y v‖
  set Y := ‖realWirtingerDeriv τ y v‖
  have hs : 0 ≤ s := norm_nonneg _
  have hXNonneg : 0 ≤ X := norm_nonneg _
  have hYNonneg : 0 ≤ Y := norm_nonneg _
  clear_value a T s X Y
  have hP0 : 0 ≤ P := by linarith
  have hXLe : X ≤ P * s := hThetaFirst.trans (mul_le_mul_of_nonneg_right hOneSubTheta hs)
  have hYLe : Y ≤ P * s := hTauFirst.trans (mul_le_mul_of_nonneg_right hScaleOneTau hs)
  have hThetaSecondBound : |leviForm2 θ y v| ≤ P * s ^ 2 := hThetaSecond.trans (mul_le_mul_of_nonneg_right hTwoThetaLeA (by positivity))
  have hTauSecondBound : |leviForm2 τ y v| ≤ P * s ^ 2 := hTauSecond.trans (mul_le_mul_of_nonneg_right hTauDiffBound (by positivity))
  have hCubeLe : a ^ 3 ≤ a := by nlinarith [mul_nonneg hThetaNonneg24 hThetaNonneg24]
  have hSqLe : a ^ 2 ≤ a := by nlinarith
  have hPs : 0 ≤ P * s ^ 2 := by positivity
  have t1 : a ^ 3 * leviForm2 τ y v ≤ a * (P * s ^ 2) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hTauSecondBound) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hCubeLe hPs)
  have hLeviT : leviForm2 θ y v * T ≤ P * s ^ 2 * P :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hThetaSecondBound) hTauNonneg).trans
      (mul_le_mul_of_nonneg_left hTauMem3 hPs)
  have t2 : 3 * a ^ 2 * leviForm2 θ y v * T ≤ a * (3 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hLeviT (by positivity : (0 : ℝ) ≤ 3 * a ^ 2)
    have h' : 3 * a ^ 2 * (P * s ^ 2 * P) ≤ 3 * a * (P * s ^ 2 * P) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 3 * a ^ 2 * leviForm2 θ y v * T = 3 * a ^ 2 * (leviForm2 θ y v * T) := by ring
      _ ≤ 3 * a ^ 2 * (P * s ^ 2 * P) := h
      _ ≤ 3 * a * (P * s ^ 2 * P) := h'
      _ = a * (3 * P ^ 2 * s ^ 2) := by ring
  have hX2 : X ^ 2 ≤ (P * s) ^ 2 := pow_le_pow_left₀ hXNonneg hXLe 2
  have hTermBound : 6 * a * X ^ 2 * T ≤ a * (6 * P ^ 3 * s ^ 2) := by
    have h := mul_le_mul hX2 hTauMem3 hTauNonneg (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 6 * a)
    calc 6 * a * X ^ 2 * T = 6 * a * (X ^ 2 * T) := by ring
      _ ≤ 6 * a * ((P * s) ^ 2 * P) := h'
      _ = a * (6 * P ^ 3 * s ^ 2) := by ring
  have hXY : X * Y ≤ (P * s) * (P * s) := mul_le_mul hXLe hYLe hYNonneg (by positivity)
  have hCrossBound : 2 * (3 * a ^ 2 * (X * Y)) ≤ a * (6 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hXY (by positivity : (0 : ℝ) ≤ 6 * a ^ 2)
    have h' : 6 * a ^ 2 * ((P * s) * (P * s)) ≤ 6 * a * ((P * s) * (P * s)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 2 * (3 * a ^ 2 * (X * Y)) = 6 * a ^ 2 * (X * Y) := by ring
      _ ≤ 6 * a ^ 2 * ((P * s) * (P * s)) := h
      _ ≤ 6 * a * ((P * s) * (P * s)) := h'
      _ = a * (6 * P ^ 2 * s ^ 2) := by ring
  have hsum : a ^ 3 * leviForm2 τ y v + (3 * a ^ 2 * leviForm2 θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * realWirtingerDeriv θ y v * conj (realWirtingerDeriv τ y v)).re ≤
      a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) := by
    have hTotalBound : a ^ 3 * leviForm2 τ y v + (3 * a ^ 2 * leviForm2 θ y v + 6 * a * X ^ 2) * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * realWirtingerDeriv θ y v * conj (realWirtingerDeriv τ y v)).re =
        a ^ 3 * leviForm2 τ y v + 3 * a ^ 2 * leviForm2 θ y v * T + 6 * a * X ^ 2 * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * realWirtingerDeriv θ y v * conj (realWirtingerDeriv τ y v)).re := by ring
    have hSumEq : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) = a * (P * s ^ 2) +
        a * (3 * P ^ 2 * s ^ 2) + a * (6 * P ^ 3 * s ^ 2) + a * (6 * P ^ 2 * s ^ 2) := by ring
    rw [hTotalBound, hSumEq]
    linarith [t1, t2, hTermBound, hCrossBound, hCrossRe]
  have hP2 : P ^ 2 ≤ P ^ 3 := by nlinarith
  have hP1 : P ≤ P ^ 3 := by nlinarith
  have hfin : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ 16 * P ^ 3 * a * normSq2 v := by
    have h1 : P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2 ≤ 16 * P ^ 3 := by linarith
    have h2 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : a * s ^ 2 * (16 * P ^ 3) ≤ a * normSq2 v * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hThetaNonneg24) (by positivity)
    calc a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) := h2
      _ ≤ a * normSq2 v * (16 * P ^ 3) := h3
      _ = 16 * P ^ 3 * a * normSq2 v := by ring
  have : a ^ 3 * leviForm2 τ y v + (3 * a ^ 2 * leviForm2 θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * realWirtingerDeriv θ y v * conj (realWirtingerDeriv τ y v)).re ≤ 16 * P ^ 3 * a * normSq2 v :=
    hsum.trans hfin
  exact this

theorem ramp_sum_estimate_step : DeriveControlledTwistCutoff := by
  intro point_bound_inputs rampSum n B Q τ hB hQ hQRelation hτ hpos
  obtain ⟨G, hKappa, hG, hInitial, hGAux, hGEstimate, hκs, hKappaBound, hPosBounds, hKappaEstimate2⟩ := rampSum n B Q hB hQ hQRelation
  have hBOpen : IsOpen B := hB.1
  obtain ⟨δ, hδ, hThickSub⟩ := hGAux.exists_cthickening_subset_open hBOpen hGEstimate
  obtain ⟨θ, hθs, hThetaRange2, hThetaEqOne, hThetaLeOne3⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_thickening (δ := δ / 2) (E := closure G)) isClosed_closure
    (Metric.self_subset_thickening (half_pos hδ) _)
  set W := Metric.thickening δ (closure G) with hCast2
  have hTsupport : tsupport θ ⊆ W := by
    rw [tsupport, hThetaEqOne]
    exact (Metric.closure_thickening_subset_cthickening _ _).trans
      (Metric.cthickening_subset_thickening' hδ (by linarith) _)
  have hClosureCompact : IsCompact (closure W) :=
    (hGAux.cthickening (r := δ)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening _ _)
  have hClosureSub : closure W ⊆ B := (Metric.closure_thickening_subset_cthickening _ _).trans hThickSub
  have hWSubsetB : W ⊆ B := subset_closure.trans hClosureSub
  have hGSubW : G ⊆ W := subset_closure.trans (Metric.self_subset_thickening hδ _)
  have hThetaRange : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y => hThetaRange2 ⟨y, rfl⟩
  have hThetaZero : ∀ y, y ∉ B → θ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hWSubsetB (hTsupport h)))
  set τ' : ComplexVec n → ℝ := fun z => θ z ^ 3 * τ z with hTauDef
  have hTauSupport : tsupport τ' ⊆ W := by
    refine (tsupport_mul_subset_left).trans (Set.Subset.trans ?_ hTsupport)
    refine closure_mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  have hTauSmooth : ContDiff ℝ ∞ τ' := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ B
    · exact (hθs.contDiffAt.pow 3).mul (hτ.contDiffAt (hBOpen.mem_nhds hy))
    · have hy' : y ∉ tsupport τ' := fun h => hy (hWSubsetB (hTauSupport h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy')
  have hTauNonneg8 : ∀ y, 0 ≤ τ' y := by
    intro y
    by_cases hy : y ∈ B
    · exact mul_nonneg (pow_nonneg (hThetaRange y).1 3) (hpos y hy).le
    · simp [τ', hThetaZero y hy]
  have hTauTest : IsNonnegativeTestFunction W τ' :=
    ⟨hTauSmooth, hClosureCompact.of_isClosed_subset (isClosed_tsupport _) (hTauSupport.trans subset_closure),
      hTauSupport, hTauNonneg8⟩
  have hTauEqOn : EqOn τ' τ G := by
    intro y hy
    have : θ y = 1 := (hThetaLeOne3 y).mp (subset_closure hy)
    simp [τ', this]
  have hOneLeTop : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hTwoLeTop : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  obtain ⟨C1, hC1Bound⟩ := hClosureCompact.exists_bound_of_continuousOn
    ((hτ.continuousOn_fderiv_of_isOpen hBOpen hOneLeTop).mono hClosureSub)
  obtain ⟨boundA, hBoundA⟩ := hClosureCompact.exists_bound_of_continuousOn
    (((hτ.fderiv_of_isOpen hBOpen hTwoLeTop).continuousOn_fderiv_of_isOpen hBOpen le_rfl).mono hClosureSub)
  obtain ⟨tauBound, hTauBound⟩ := hClosureCompact.exists_bound_of_continuousOn (hτ.continuousOn.mono hClosureSub)
  obtain ⟨boundB, hBoundB⟩ := hClosureCompact.exists_bound_of_continuousOn
    (hθs.continuous_fderiv (by simp)).continuousOn
  obtain ⟨boundC, hBoundC⟩ := hClosureCompact.exists_bound_of_continuousOn
    ((hθs.fderiv_right hTwoLeTop).continuous_fderiv (by simp)).continuousOn
  obtain ⟨invBound, hInvBound⟩ := hClosureCompact.exists_bound_of_continuousOn
    ((hτ.continuousOn.mono hClosureSub).inv₀ fun y hy => (hpos y (hClosureSub hy)).ne')
  set P : ℝ := |C1| + |boundA| + |tauBound| + |boundB| + |boundC| + 1 with hPEq
  have hPs := abs_nonneg C1; have := abs_nonneg boundA; have := abs_nonneg tauBound
  have := abs_nonneg boundB; have := abs_nonneg boundC
  have hP1 : 1 ≤ P := by linarith
  clear_value P
  set D : ℝ := |invBound| + 1 with hDDef
  have hD : 0 < D := by positivity
  clear_value D
  have hTauLower : ∀ y ∈ closure W, D⁻¹ ≤ τ y := by
    intro y hy
    have hInvBoundY := hInvBound y hy
    have hTauPos := hpos y (hClosureSub hy)
    rw [Pi.inv_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hTauPos)] at hInvBoundY
    exact (inv_le_comm₀ hTauPos hD).mp (hInvBoundY.trans (by linarith [le_abs_self invBound]))
  refine ⟨G, W, τ', hG, Metric.isOpen_thickening, hInitial, hGSubW, hClosureCompact, hClosureSub, hTauTest, hTauEqOn, ?_⟩
  intro ε hε
  set M : ℝ := 16 * P ^ 3 with hMDef
  have hM : 0 < M := by positivity
  clear_value M
  set K : ℝ := M ^ 3 / (D⁻¹ * ε ^ 2) + |Real.log ε| with hKDef
  have hK0 : 0 ≤ K := by positivity
  have hLogLe : |Real.log ε| ≤ K := by
    have : 0 ≤ M ^ 3 / (D⁻¹ * ε ^ 2) := by positivity
    linarith
  have hKM : M ^ 3 / (D⁻¹ * ε ^ 2) ≤ K := by
    have := abs_nonneg (Real.log ε)
    linarith
  clear_value K
  have hKappaSmooth : ∀ y ∈ B, ContDiffAt ℝ 2 hKappa y := fun y hy =>
    (hκs.contDiffAt (hBOpen.mem_nhds hy)).of_le (by simp)
  have hSecondScale2 : ∀ y ∈ B, ∀ v, leviForm2 (fun z => K * hKappa z) y v = K * leviForm2 hKappa y v := fun y hy v =>
    (point_bound_inputs.second.secondDerivRules n hKappa hKappa K y v (hKappaSmooth y hy) (hKappaSmooth y hy)).2.2.1
  refine ⟨fun z => K * hKappa z, contDiffOn_const.mul hκs, fun y hy => by simp [hKappaBound y hy],
    fun y hy => ⟨mul_nonneg hK0 (hPosBounds y hy).1, fun v => ?_⟩, fun y hy => ⟨?_, fun v => ?_⟩⟩
  · rw [hSecondScale2 y hy v]; exact mul_nonneg hK0 ((hPosBounds y hy).2 v)
  · have hyMem : y ∈ B \ G := ⟨hWSubsetB hy.1, hy.2⟩
    have h1 := (hKappaEstimate2 y hyMem).1
    have : -(K * hKappa y) ≤ Real.log ε := by
      have : K * 1 ≤ K * hKappa y := mul_le_mul_of_nonneg_left h1 hK0
      have : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
      linarith
    calc Real.exp (-(K * hKappa y)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr this
      _ = ε := Real.exp_log hε
  · have hyMem : y ∈ B := hWSubsetB hy.1
    have hyClosure : y ∈ closure W := subset_closure hy.1
    have hThetaContDiff : ContDiffAt ℝ 2 θ y := hθs.contDiffAt.of_le (by simp)
    have hTauTwiceDiff : ContDiffAt ℝ 2 τ y :=
      (hτ.contDiffAt (hBOpen.mem_nhds hyMem)).of_le (by simp)
    have hT := hTauBound y hyClosure
    rw [Real.norm_eq_abs] at hT
    have hbound := levi_cube_mul_le point_bound_inputs θ τ y v P hThetaContDiff hTauTwiceDiff (hThetaRange y).1 (hThetaRange y).2 hP1
      (hpos y hyMem).le (by linarith [le_abs_self (τ y), le_abs_self tauBound])
      (by linarith [hBoundB y hyClosure, le_abs_self boundB]) (by linarith [hBoundC y hyClosure, le_abs_self boundC])
      (by linarith [hC1Bound y hyClosure, le_abs_self C1]) (by linarith [hBoundA y hyClosure, le_abs_self boundA])
    have hN : 0 ≤ normSq2 v := le_trans (sq_nonneg _) (point_bound_inputs.first.bound n θ y v v).2.2.1
    have hEstimateY := mul_le_cubic_add (u := θ y) (K := K) hM (inv_pos.mpr hD) hε (hThetaRange y).1
      hKM
    have hlv := (hKappaEstimate2 y ⟨hyMem, hy.2⟩).2 v
    rw [hSecondScale2 y hyMem v]
    have e1 : D⁻¹ * K * θ y ^ 3 * normSq2 v ≤ τ' y * (K * leviForm2 hKappa y v) := by
      have h := mul_le_mul (hTauLower y hyClosure) hlv hN (hpos y hyMem).le
      have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hK0 (pow_nonneg (hThetaRange y).1 3))
      simp only [τ']
      nlinarith [h']
    have e2 := mul_le_mul_of_nonneg_right hEstimateY hN
    have : leviForm2 τ' y v ≤ M * θ y * normSq2 v := by
      simpa [hMDef] using hbound
    nlinarith [e1, e2, this]

end weight_construction_assembly

theorem weight_construction_assembly : DeriveControlledTwistCutoff := weight_construction_assembly.ramp_sum_estimate_step

end ArithmeticCore.MilnorWood2.TensorValuationExtension
