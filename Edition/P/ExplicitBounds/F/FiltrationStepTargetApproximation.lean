/- Reading edition
Under ScaleInequalities, DepthWeightBounds, admissibleWeights, representsWeights, 0 < N, and
|l/N - b| ≤ δ, N⁻¹ rescaling, shear factoring, and Gram bounds give approximatesResidues of
y.step l to residueStep within 1/Q^32 + 2δ/lambdaScale and budget c+2.
-/

import P.ExplicitBounds.B.BlockGramDistanceEstimates
import P.ExplicitBounds.B.BoundedFiltrationOperations
import P.ExplicitBounds.M.ModularShearNondegeneracyAndInvariance
import P.Arithmetic.P.PairShearAdditiveMap
import P.ExplicitBounds.L.LatticeReductionEstimateAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore
open ArithmeticCore.G (WittCoordinateIndex PairedCoordinateIndex)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem scaledShiftMod_eq_unit_mul_shear {ι : Type} {dep : ι → ℕ} {N q : ℕ}
    (hq : IsUnit (q : ZMod N)) (exponents2 : ι → ℕ) (z : ι → ℤ) (E : PairedCoordinateIndex dep → SampleDomain → ZMod N) :
    shearAndScaleResidues q exponents2 z E = fun α ω =>
      ((if α.2 then hq.unit ^ exponents2 (G.WittCoordinateIndex.slot α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
        G.shearAddHom2 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [shearAndScaleResidues, G.shearAddHom2, G.shearCoordinates]

private theorem dist_step_le_abs_val_sub {L : Type*} [CompleteValuedLattice L] (w : Filtration2 L) (x x' : ℝ) :
    ValuedLattice.dist2 (w.step x) (w.step x') ≤ |ValuedLattice.val (w.step x) - ValuedLattice.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (w.anti h)]
    exact le_abs_self _
  · rw [ValuedLattice.valDist_of_le (w.anti h), abs_sub_comm]
    exact le_abs_self _

private theorem inv_pow_sum_le_inv_pow_thirty_two (Q : ℝ) (hQ : 100 ≤ Q) :
    8 / Q ^ 34 + 4 / Q ^ 35 ≤ 1 / Q ^ 32 := by
  have h0 : 0 < Q := by linarith
  have hLinearLeCube : 8 * Q + 4 ≤ Q ^ 3 := by nlinarith [mul_le_mul hQ hQ (by norm_num) h0.le]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc (8 * Q ^ 35 + Q ^ 34 * 4) * Q ^ 32 = (8 * Q + 4) * Q ^ 66 := by ring
    _ ≤ Q ^ 3 * Q ^ 66 := by gcongr
    _ = 1 * (Q ^ 34 * Q ^ 35) := by ring

namespace PrimeFrame
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeFrame K dep τ)

private theorem quarter_kappa_le_wt_gram_sum (hs : DepthWeightBounds K dep τ) {κ : ℝ} (hκ : 0 ≤ κ)
    {s t : WittCoordinateIndex dep → ℝ≥0} (hw : admissibleWeights s t) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * blockMinGram (PairedCoordinateIndex dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * blockMinGram (PairedCoordinateIndex dep) n κ x y * G.wt dep s t y :=
    fun x y => by
      have : 0 ≤ blockMinGram (PairedCoordinateIndex dep) n κ x y := by unfold blockMinGram; split_ifs <;> positivity
      positivity
  obtain ⟨β, hβ⟩ := hw.2
  have hj := G.digitDepth_lt_of_dep_le (fun l => (hs.depBounds l).2) β
  obtain ⟨x₀, hx₀, hg⟩ : ∃ x₀ : PairedCoordinateIndex dep × Fin n, 1 / 2 ≤ G.wt (n := n) dep s t x₀ ∧
      κ ≤ blockMinGram (PairedCoordinateIndex dep) n κ x₀ x₀ := by
    have hg : ∀ b, κ ≤ blockMinGram (PairedCoordinateIndex dep) n κ ((β, b), ⟨_, hj⟩) ((β, b), ⟨_, hj⟩) := fun b => by
      simp [blockMinGram]; nlinarith
    rcases hβ with hβ | hβ
    exacts [⟨((β, false), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩,
      ⟨((β, true), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩]
  have hdiag := (Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ x₀)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, _) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
      (Finset.mem_univ x₀))
  have hx : (1 / 2 : ℝ) ≤ G.wt (n := n) dep s t x₀ := by exact_mod_cast hx₀
  nlinarith [mul_le_mul hx hx (by norm_num) (by linarith)]

theorem step_approx_target_model (h : K.ScaleInequalities) (hs : DepthWeightBounds K dep τ) (N c : ℕ) (z : ι → ℤ)
    (s t : WittCoordinateIndex dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b δ : ℝ) (hN : 0 < N) (hw : admissibleWeights s t)
    (hy : K.representsWeights (G.shearCoordinates dep z a.frame) ((N : ℝ≥0) • G.wt dep s t) y (N * K.levelLambdaDivPow 52) 90 c)
    (hl : |(l : ℝ) / N - b| ≤ δ) :
    a.approximatesResidues (y.step l) (a.residueStep z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.lambdaScale)
      (c + 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := coupling_laws_hold
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGaussTailLip, hGaussStepVal, -, hGaussStepDist⟩ := LatticeReductionBounds.lattice_reduction_estimates
  obtain ⟨hyStep, B, hB, hT⟩ := hy
  obtain ⟨hGeneratedStep, hStepDegBound⟩ := hyStep.step_generated_and_neg_deg_le h l
  have hLamPos := h.lambda_pos
  refine ⟨hGeneratedStep, ?_, insert a.q B, ?_, fun P hP hPExtra => ?_⟩
  · have hDZeroLower : (100 : ℝ) ≤ K.D₀ := by
      have := h.hundred_mul_q_pow_le_real (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (h.Q_pow_sixty_le_J.trans h.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [h.one_le_mu]
  rw [Finset.mem_insert, not_or] at hPExtra
  refine ⟨hPExtra.1, fun E hE => ?_⟩
  set E' : PairedCoordinateIndex dep → SampleDomain → ZMod ((P : ℕ) ^ n) :=
    fun α ω => G.shearAddHom2 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α
  have hFrameApprox : NondegenerateModApprox ((P : ℕ) ^ n) (G.shearCoordinates dep z a.frame) E' (90 * K.π) :=
    hH _ a.frame E _ (G.shearCoordinates dep z a.frame) (G.shearAddHom2 fun l => (z l : ZMod ((P : ℕ) ^ n))) hE
      (G.shear_add_hom_surjective _) fun ω => by
        funext ⟨β, b⟩
        cases b <;> simp [G.shearAddHom2, G.shearCoordinates]
  have hdy :
      dist (A.reduceFiltration P y) (K.level.primePowerCombination P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.levelLambdaDivPow 52 :=
    hT P hP hPExtra.2 E' (by exact_mod_cast hFrameApprox)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun e => hPExtra.1 (Subtype.ext e.symm)
  have hNondegFamily : Uniform2 fun ω α => shearAndScaleResidues (a.q : ℕ) a.exponent2 z E α ω :=
    nondegenerate_scaledShiftMod _ z E hq hE.1
  have hunit : K.level.primePowerCombination P (shearAndScaleResidues (a.q : ℕ) a.exponent2 z E) (G.wt dep s t) =
      K.level.primePowerCombination P E' (G.wt dep s t) := by
    rw [scaledShiftMod_eq_unit_mul_shear hq]
    exact K.level.unitScalingInvariant P hP E' _ _ hFrameApprox.1
  set w := K.level.admissibleFamily P (shearAndScaleResidues (a.q : ℕ) a.exponent2 z E) (G.wt dep s t)
  have hDistWTower : dist w (K.level.primePowerCombination P E' (G.wt dep s t)) ≤
      K.level.frameApproximationError * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.level.frameApproximationBound P hP _ _ hNondegFamily
  have hNRealNeZero : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNPos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with hyScaledDef
  have hzs : K.level.primePowerCombination P E' (G.wt dep s t) =
      (N : ℝ≥0)⁻¹ • K.level.primePowerCombination P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.level.primePowerCombinationLaws P hP).smul E' _ _ hFrameApprox.1, inv_smul_smul₀ hNPos.ne']
  have hDistReductionTower : dist (A.reduceFiltration P y') (K.level.primePowerCombination P E' (G.wt dep s t)) ≤ K.levelLambdaDivPow 52 := by
    rw [hzs, hyScaledDef, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.reduceFiltration P y) (K.level.primePowerCombination P E' ((N : ℝ≥0) • G.wt dep s
        t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.levelLambdaDivPow 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.levelLambdaDivPow 52 := by push_cast; field_simp
  set e := K.levelLambdaDivPow 52 + K.level.frameApproximationError * ∑ x, (G.wt (n := n) dep s t x : ℝ) with heDef
  have hDistReductionW : dist (A.reduceFiltration P y') w ≤ e := by
    linarith [dist_triangle (A.reduceFiltration P y') (K.level.primePowerCombination P E' (G.wt dep s t)) w, dist_comm w
      (K.level.primePowerCombination P E' (G.wt dep s t))]
  have hex := K.level.isExact P hP
  have hnorm : w.marginalMeasure = ProbabilityTheory.gaussianReal 0 (norm2 w ^ 2).toNNReal :=
    hex.normal _ _ hNondegFamily
  set v : ℝ≥0 := (norm2 w ^ 2).toNNReal with hvDef
  obtain ⟨hκ₁, hκ₂, -⟩ := h.kappaBounds
  have hLambdaSqLeV : K.lambdaScale ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have hNormWSq : norm2 w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) *
        blockMinGram (PairedCoordinateIndex dep) n K.level.κ' x y * G.wt dep s t y := by
      rw [← MetricCone.inner_self]
      exact hz.gram _ _ _ hNondegFamily
    rw [hvDef, Real.coe_toNNReal _ (sq_nonneg _), hNormWSq]
    linarith [quarter_kappa_le_wt_gram_sum hs (K.level.kappaNonneg.trans hκ₂) hw]
  have hVRealPos : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hLambdaSqLeV
  have hVPos : 0 < v := by exact_mod_cast hVRealPos
  have hsq : K.lambdaScale / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul hVRealPos.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have hHalfLambdaLeSqrt : K.lambdaScale / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rwa [mul_comm (2 * Real.pi), Real.sqrt_mul hVRealPos.le]
  have hScaledStep : y'.step ((l : ℝ) / N) = y.step l := by
    rw [hyScaledDef, Filtration2.smul_step_of_ne_zero (inv_ne_zero hNPos.ne')]
    congr 1
    push_cast
    field_simp
  have hr := h.scaled_lambda_pos 35
  have hR := hGaussStepDist A P y' w v e (K.levelLambdaDivPow 35) ((l : ℝ) / N) hVPos hr hnorm hDistReductionW
  rw [hScaledStep] at hR
  have hshift : ValuedLattice.dist2 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * δ / K.lambdaScale := by
    refine (dist_step_le_abs_val_sub w _ _).trans ?_
    rw [hGaussStepVal _ w v hVPos hnorm, hGaussStepVal _ w v hVPos hnorm]
    refine (hGaussTailLip _ _ _ (Real.sqrt_pos.2 hVRealPos)).trans ?_
    have hδ : 0 ≤ δ := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hLamPos]
    nlinarith [mul_le_mul_of_nonneg_left hsq hδ, mul_le_mul_of_nonneg_right hl hLamPos.le]
  have he : e ≤ 2 * K.levelLambdaDivPow 52 := by
    have hWtSumLe := (gramNorm_scaledWt_and_sum_wt_le h hs 1 s t hw.1).2
    have hHeightErrorComparison : 100 * K.levelLambdaDivPow 60 ≤ K.levelLambdaDivPow 52 := h.hundred_mul_scaled_lambda_le (by norm_num)
    have hX : K.level.frameApproximationError * (K.Q : ℝ) ≤ K.levelLambdaDivPow 60 :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith [h.one_le_q_real]) h.frameApproximationBounds.1) h.frameApproximationBounds.2
    have := mul_le_mul_of_nonneg_left hWtSumLe h.frameApproximationBounds.1
    rw [heDef]
    linarith [(h.scaled_lambda_pos 60).le]
  have hErrorRatioBound : e / K.levelLambdaDivPow 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (h.q_pow_pos 17)]
    have := h.q_pow_mul_scaled_lambda (a := 17) (i := 35) (j := 52) rfl
    linarith [mul_le_mul_of_nonneg_right he (h.q_pow_pos 17).le]
  have hErrorRatioSqBound : 2 * (e / K.levelLambdaDivPow 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.levelLambdaDivPow 35 := div_nonneg (dist_nonneg.trans hDistReductionW) hr.le
    have h1 := pow_le_pow_left₀ he0 hErrorRatioBound 2
    rw [show (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 by rw [div_pow, ← pow_mul]; norm_num]
      at h1
    rw [show 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) by ring]
    linarith
  have hNormalizedErrorBound : 2 * K.levelLambdaDivPow 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hHalfLambdaLeSqrt) (h.q_pow_pos 35)]
    have := h.q_pow_mul_scaled_lambda (a := 35) (i := 0) (j := 35) rfl
    rw [ScaleParameters.scaled_lambda_zero] at this
    linarith
  have hQBound := inv_pow_sum_le_inv_pow_thirty_two (K.Q : ℝ) h.hundred_le_q_real
  calc ValuedLattice.dist2 (A.red P (y.step l)) (w.step b)
      ≤ ValuedLattice.dist2 (A.red P (y.step l)) (w.step ((l : ℝ) / N)) +
          ValuedLattice.dist2 (w.step ((l : ℝ) / N)) (w.step b) := ValuedLattice.valDist_triangle _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.lambdaScale := by linarith

end PrimeFrame

end ArithBounds.PrimeFrameApproximation
