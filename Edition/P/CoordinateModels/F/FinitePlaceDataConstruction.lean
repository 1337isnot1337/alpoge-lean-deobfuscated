/- Reading edition
Constructs finite place data for growth scales from an admissible family and a parameter θ
in [1/2,1), with prescribed exponents (1−θ²)/2 and 1−θ and eventual admissibility at
primes.
-/

module
public import P.CoordinateModels.I.IntervalUnionFrameApproximation
public import P.Auxiliary.A.AdmissibleFiltrationsAndLevelWitnessesPart2
public import P.Auxiliary.F.FiniteFieldCombinationBounds
public import P.PrimeCoordinates.U.UniformArithmeticTowerApproximationPart2
public import P.Auxiliary.J.JointBoxLawShiftAndResidues
import P.Auxiliary.E.EventualBoundsAlongPrimeFilter
import P.CoordinateModels.C.CoordinateUpdateBoundsUnderFramePerturbation
import P.CoordinateModels.I.IntervalSumBoundsAndFrameApproximationData

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm EffectiveMixedShimuraModelForm.ScaleAssembly

theorem level_witness_frame_comparison {R : GrowthScale} (S : FinitePlace2 R) (numerator kappa42 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, PrimePowerCombination (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => numerator i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (hLimRatio : Tendsto (fun i => kappa42 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.indexedPrimeFilter, PrimePowerCombinationLaws (ζ p) (numerator p.1) (kappa42 p.1) (S.lam p.1))
    (controlled_approx_of_same_point : ∀ ε > 0, ∀ᶠ p in R.indexedPrimeFilter, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), Uniform2 (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : FinitePlace2 R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.numerator = numerator ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : PrimeCoordinates.ResidueClosureModel p.2, PrimePowerCombination (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.indexedPrimeFilter, q p _ (ζ p)) → ∀ᶠ p in R.indexedPrimeFilter, q p _ (S'.ζ p) := by
  refine ⟨{ S with
      numerator := numerator, kappa42 := kappa42, tendstoKappa := lim, tendstoRatio := hLimRatio, ζ := ζ, scheme_tensor_admissible := zeta,
      auxiliary_arithmetic_input := fun α γ a k ε hNonzero ha hε => FrameApproximation.eventually_coordinate_gram_bound lim controlled_approx_of_same_point k hNonzero ha hε,
      lift := fun z hz j => ?_ }, rfl, rfl, rfl, fun q h => h⟩
  obtain ⟨L, y, E, hL, hy, hD, hE, red⟩ := S.lift z hz j
  exact ⟨L, y, E, hL, hy, hD, hE, FrameApproximation.dist_to_close_frame_is_little_o controlled_approx_of_same_point hE.1 red⟩

theorem exists_levelWitness_eventually_spread {A : ArithmeticModel} (d : DegreeTheory A) {C} (hA : d.DegreeEstimates C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : GrowthScale) : ∃ S : FinitePlace2 R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.indexedPrimeFilter, IsAdmissibleZeta (S.ζ p) (S.numerator p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, hT, hκ, hκ₁⟩ := FrameApproximation.exists_scale_frame_approximations (separated_approx_of_degree_estimates d hA) R.n h0 h1
  have hJTendsto : Tendsto R.J (R.U : Filter ℕ) atTop := R.hIndexJ.mono_left R.hU
  have hLogLarge : ∀ᶠ i in atTop, 3 ≤ Real.log (R.J i) := R.hIndexJ.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  have hT₁ := hT.mono fun _ h => h.1
  let S : FinitePlace2 R :=
    { A := A, d := d, c₀ := C, hA := hA, lam := fun i => ceilLogPow b (R.J i)
      tendsto_lambda_atTop := tendsto_nat_ceil_atTop.comp ((tendsto_log_prime_pow_div_J (by omega)).comp R.hIndexJ)
      logEventually := hLogLarge.mono fun i h => (le_self_pow₀ (by linarith) (by omega)).trans log_pow_le_ceil
      eventualGrowthBound := by
        filter_upwards [hLogLarge, R.hIndexJ.eventually (log_pow_le_rpow_eventually (b + 1) (s := 1 / 20) (by norm_num))]
          with i h h'
        exact (ceil_log_pow_le h).trans h'
      κ := (1 - θ ^ 2) / 2, κ₁ := 1 - θ, growth := by nlinarith
      numerator := fun i => ackermannBound2 (R.J i) (Λ (R.J i)), kappa42 := fun i => linearBudget (R.J i) (Λ (R.J i))
      tendstoKappa := hκ.comp hJTendsto, tendstoRatio := hκ₁.comp hJTendsto
      ζ := fun p => ζ (R.J p.1) p.2
      scheme_tensor_admissible := eventually_tensor_admissible hT₁
      auxiliary_arithmetic_input := fun α γ a k ε hNonzero ha hε => eventually_pair_step hT₁ hκ k hNonzero ha hε
      lift := fun z hz j => nonempty_lift_int hA hb hT₁ hκ hz j }
  have hEventuallyScaleCondition : ∀ᶠ p in R.indexedPrimeFilter, FrameApproximation.FrameApproximationData (ScaleAssembly.etaOfScale (R.J p.1)) (Λ (R.J p.1)) (ceilLogPow b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [R.tendsto_fst_primesFilter.eventually (segmentPoint (R := R) hT), eventually_prime_in_window (R := R)] with p h hw
    exact h.2 p.2 hw.1 hw.2
  have hEventuallyEtaBounds : ∀ᶠ J in atTop, 0 < ScaleAssembly.etaOfScale J ∧ ScaleAssembly.etaOfScale J < 1 / 4 ∧ ∀ l ∈ Λ J, 0 < l :=
    hT₁.mono fun J h => ⟨(eta_of_scale_bounds h.hLogLarge).1, (eta_of_scale_bounds h.hLogLarge).2, fun l hl => (h.mem l hl).1⟩
  have lim : Tendsto (fun i => intervalFirstMomentSum (ScaleAssembly.etaOfScale (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 S.κ) := by
    refine (FrameApproximation.tendsto_div_of_scale_squeeze (f := fun J => ackermannBound2 J (Λ J)) (l := fun J => (ceilLogPow b J : ℝ) ^ 2)
      (g := fun J => intervalFirstMomentSum (ScaleAssembly.etaOfScale J) (Λ J)) 2 (fun _ => by positivity) hκ ?_).comp hJTendsto
    exact hEventuallyEtaBounds.mono fun J h => FrameApproximation.second_window_moment_bounds h.1 h.2.1 h.2.2
  have hLimRatio : Tendsto (fun i => intervalLengthSum (ScaleAssembly.etaOfScale (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ)) (R.U : Filter ℕ)
      (𝓝 S.κ₁) := by
    refine (FrameApproximation.tendsto_div_of_scale_squeeze (f := fun J => linearBudget J (Λ J)) (l := fun J => (ceilLogPow b J : ℝ))
      (g := fun J => intervalLengthSum (ScaleAssembly.etaOfScale J) (Λ J)) 1 (fun _ => by positivity) hκ₁ ?_).comp hJTendsto
    refine hEventuallyEtaBounds.mono fun J h => ?_
    obtain ⟨lo, hi⟩ := FrameApproximation.first_window_moment_bounds h.1 h.2.1 h.2.2
    exact ⟨lo, by rwa [pow_one]⟩
  have controlled_approx_of_same_point : ∀ ε > 0, ∀ᶠ p in R.indexedPrimeFilter, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), Uniform2 (fun ω α => E α ω) →
      dist (ζ' (R.J p.1) p.2 E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1 := by
    intro ε hε
    have small : ∀ᶠ J in atTop, √(2 * R.n) * ScaleAssembly.etaOfScale J ≤ ε :=
      ((tendsto_eta_of_scale.const_mul _).eventually (gt_mem_nhds (by rwa [mul_zero]))).mono fun _ h => h.le
    filter_upwards [hEventuallyScaleCondition, R.tendsto_fst_primesFilter.eventually (segmentPoint (R := R) small)] with p h hs σ _ _ E a hE
    refine (h.controlled_approx_of_same_point E a hE).trans ?_
    rw [NNReal.coe_natCast]
    gcongr
  obtain ⟨S', e, e₁, hkp, hq⟩ := level_witness_frame_comparison S _ _ (fun p => ζ' (R.J p.1) p.2) lim hLimRatio
    (hEventuallyScaleCondition.mono fun _ h => h.scheme_tensor_admissible) controlled_approx_of_same_point
  refine ⟨S', e, e₁, ?_⟩
  rw [hkp]
  exact hq (fun p _ c => IsAdmissibleZeta c (intervalFirstMomentSum (ScaleAssembly.etaOfScale (R.J p.1)) (Λ (R.J p.1)))) (hEventuallyScaleCondition.mono fun _ h => h.exact)

end AuxiliaryTheory.CoordinateModels
