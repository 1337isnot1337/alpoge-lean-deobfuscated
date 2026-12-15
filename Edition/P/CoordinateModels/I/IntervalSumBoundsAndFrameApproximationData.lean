/- Reading edition
Bounds window length and second-moment sums by the logarithmic scale, transfers ratio
limits under multiplicative error, and constructs approximating frame data from families
admitting frame approximations with controlled window counts.
-/

module
public import P.CoordinateModels.I.IntervalUnionFrameApproximation
public import P.Auxiliary.C.CeilLogPowerBounds
public import P.Auxiliary.G.GeometricLadderOfScaleCentresPart2
import P.Auxiliary.P.PatchWeightsForDyadicScaleSchemesPart2

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.FrameApproximation
open EffectiveMixedShimuraModelForm EffectiveMixedShimuraModelForm.ScaleAssembly PrimeCoordinates

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4)
include hη eta_le_one_div_fifty

theorem variance_le_two : dyadicScale η ≤ η := by
  linarith [Real.add_one_le_exp (dyadicScale η), ElementaryShear.exp_variance_le hη eta_le_one_div_fifty]

theorem lo_mul_variance_le_width (hx : 0 < x) : lo η x * dyadicScale η ≤ upperWindow η x - lo η x := by
  have ratio : upperWindow η x = lo η x * Real.exp (dyadicScale η) := by
    rw [dyadicScale, Real.exp_log (div_pos (by linarith) (by linarith)), lo, upperWindow, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  rw [ratio]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (dyadicScale η)) (ElementaryShear.lo_pos eta_le_one_div_fifty hx).le]

theorem upper_scale_le (hx : 0 < x) : upperWindow η x ≤ (1 + η) * lo η x := by
  rw [upperWindow, lo]
  nlinarith [mul_pos (mul_pos hx hη) (by linarith : (0 : ℝ) < 1 - η)]

private theorem sq_window_gap_bounds (hx : 0 < x) : lo η x ^ 2 * dyadicScale η ≤ (upperWindow η x ^ 2 - lo η x ^ 2) / 2 ∧
    (upperWindow η x ^ 2 - lo η x ^ 2) / 2 ≤ (1 + η) ^ 2 * (lo η x ^ 2 * dyadicScale η) := by
  have a₀ := ElementaryShear.lo_pos eta_le_one_div_fifty hx
  have h₁ := lo_mul_variance_le_width hη eta_le_one_div_fifty hx
  have h₂ := ElementaryShear.upper_sub_lo_le hη eta_le_one_div_fifty hx
  have h₃ := upper_scale_le hη eta_le_one_div_fifty hx
  have s₀ := ElementaryShear.lo_le_upper hη hx
  have w₀ := ElementaryShear.log_nonneg2 hη eta_le_one_div_fifty
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h₁ a₀.le, sq_nonneg (upperWindow η x - lo η x)]
  · nlinarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ upperWindow η x + lo η x),
      mul_le_mul_of_nonneg_left (show upperWindow η x + lo η x ≤ 2 * ((1 + η) * lo η x) by nlinarith)
        (by positivity : (0 : ℝ) ≤ (1 + η) * lo η x * dyadicScale η)]

theorem first_window_moment_bounds (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * dyadicScale η ≤ intervalLengthSum η Λ ∧
      intervalLengthSum η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * dyadicScale η := by
  rw [intervalLengthSum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => lo_mul_variance_le_width hη eta_le_one_div_fifty (hΛ l hl), Finset.sum_le_sum fun l hl =>
    (ElementaryShear.upper_sub_lo_le hη eta_le_one_div_fifty (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem second_window_moment_bounds (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * dyadicScale η ≤ intervalFirstMomentSum η Λ ∧
      intervalFirstMomentSum η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * dyadicScale η := by
  rw [intervalFirstMomentSum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => (sq_window_gap_bounds hη eta_le_one_div_fifty (hΛ l hl)).1,
    Finset.sum_le_sum fun l hl => (sq_window_gap_bounds hη eta_le_one_div_fifty (hΛ l hl)).2⟩

end Windows

theorem tendsto_div_of_scale_squeeze {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ))
    (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + etaOfScale J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have up : Tendsto (fun J => (1 + etaOfScale J) ^ m * (f J / l J)) atTop (𝓝 κ) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add ScaleAssembly.tendsto_eta_of_scale).pow m).mul lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim up ?_ ?_
  · exact h.mono fun J hIndexJ => div_le_div_of_nonneg_right hIndexJ.1 (hl J)
  · exact h.mono fun J hIndexJ => (div_le_div_of_nonneg_right hIndexJ.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4)
include h0 h1 hη eta_le_one_div_fifty

theorem scales_nonempty (hL : 0 < L) (small : 3 * η < 1 - θ) : (geometricGrid θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro e
  have s := linear_scale_sum_approx h0 h1 hη eta_le_one_div_fifty hL
  rw [e, Finset.sum_empty, zero_sub, abs_neg, abs_of_pos (mul_pos (by linarith) hL)] at s
  nlinarith

theorem scale_windows_subset_interior (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) :
    ∀ l ∈ geometricGrid θ η L, joinShiftedUnit η l ⊆ admissibleWindow p := by
  intro l hl μ hμ
  obtain ⟨low, high⟩ := mem_scales_bounds h0 h1 hη eta_le_one_div_fifty (by linarith) l hl
  have two : 2 < lo η l := by rw [lo]; nlinarith
  exact ⟨two.trans hμ.1, by linarith [hμ.2]⟩

theorem scales_card_mul_variance_le_two : (geometricGrid θ η L).card * dyadicScale η ≤ 2 := by
  exact (mul_le_mul (scales_card_le h0 h1 hη eta_le_one_div_fifty) (variance_le_two hη eta_le_one_div_fifty) (ElementaryShear.log_nonneg2 hη eta_le_one_div_fifty)
    (by positivity)).trans_eq (div_mul_cancel₀ 2 hη.ne')

end Side

structure FrameApproximationData {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ)
    (lam : ℝ≥0) (ζ' ζ : PrimePowerCombination W n) : Prop where
  scheme_tensor_admissible : PrimePowerCombinationLaws ζ' (intervalFirstMomentSum η Λ) (intervalLengthSum η Λ) lam
  exact : IsAdmissibleZeta ζ' (intervalFirstMomentSum η Λ)
  controlled_approx_of_same_point : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    Uniform2 (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem FrameApproximationData.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {lam : ℝ≥0} {ζ' ζ compositeMap ξ : PrimePowerCombination W n} (h : FrameApproximationData η Λ lam ζ' ζ) (e' : @compositeMap = @ζ')
    (e : @ξ = @ζ) : FrameApproximationData η Λ lam compositeMap ξ := by
  subst e' e
  exact h

theorem exists_frame_approx_of_density {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {𝒥 : CombinationSystem W n η Λ} (h : HasFrameApproximation 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty)
    (sub : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) (card : Λ.card * dyadicScale η ≤ 2) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, upperWindow η l ≤ lam) : ∃ ζ', FrameApproximationData η Λ lam ζ' (schemeTensor 𝒥) := by
  obtain ⟨ζ, zeta, exact, controlled_approx_of_same_point⟩ := h ne sub lam hl
  refine ⟨ζ, zeta, exact, fun E a hE => ?_⟩
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := controlled_approx_of_same_point E a hE
    _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by ring

theorem exists_scale_frame_approximations {A : ArithmeticModel} {d : DegreeTheory A}
    (hB : SeparatedScaleApproximation d fun p _ _ _ 𝒥 => HasFrameApproximation (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n),
      3 ≤ b ∧
      (∀ᶠ J in atTop, ScaleHypotheses d b C J (Λ J) (ζ J) ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          FrameApproximationData (etaOfScale J) (Λ J) (ceilLogPow b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => ackermannBound2 J (Λ J) / (ceilLogPow b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => linearBudget J (Λ J) / ceilLogPow b J) atTop (𝓝 (1 - θ)) := by
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨b, hThreeLeB, hBaseLeB⟩ : ∃ b, 3 ≤ b ∧ b₀ ≤ b := ⟨max b₀ 3, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C, hC⟩ := hb₀ b hBaseLeB
  have hb : b ≠ 0 := by omega
  have hEventuallyLogGeThree := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have below : ∀ᶠ J : ℝ in atTop, 2 * Real.log J ^ b ≤ J ^ 10 := by
    filter_upwards [log_pow_le_rpow_eventually b one_pos, eventually_ge_atTop (2 : ℝ)] with J h hIndexJ
    rw [Real.rpow_one] at h
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ J) (show 2 ≤ 10 by norm_num)]
  let K (P : Nat.Primes) := PrimePowerCombination (p := P) (A.res P) n
  have : ∀ P, Nonempty (K P) := fun P => by
    dsimp only [K, PrimePowerCombination]; exact ⟨fun _ _ => Classical.ofNonempty⟩
  let Λ J := geometricGrid θ (etaOfScale J) (Real.log J ^ b)
  have step : ∀ᶠ J : ℝ in atTop, ∃ z : (∀ P, K P) × (∀ P, K P), ScaleHypotheses d b C J (Λ J) z.1 ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          FrameApproximationData (etaOfScale J) (Λ J) (ceilLogPow b J) (z.2 P) (z.1 P) := by
    filter_upwards [hC, hEventuallyLogGeThree, (ScaleAssembly.tendsto_eta_of_scale.const_mul 3).eventually_lt_const
      (by linarith : (3 : ℝ) * 0 < 1 - θ), (tendsto_log_prime_pow_div_J hb).eventually_ge_atTop 27, below]
      with J hIndexJ h3 hs hBound45 hp
    obtain ⟨hLogLower, hLogAux⟩ := eta_of_scale_bounds h3
    have hL : 0 < Real.log J ^ b := pow_pos (by linarith) b
    have mem := mem_scales_bounds h0 h1 hLogLower hLogAux hL
    obtain ⟨𝒥, hK, lifts⟩ := hIndexJ (Λ J)
      (fun l hl => ⟨(mem l hl).1, le_trans (by rw [upperWindow]; nlinarith [(mem l hl).1]) (mem l hl).2⟩)
      (scales_separated h0 hLogLower hLogAux hL)
    have pick : ∀ P : Nat.Primes, ∃ z : K P × K P,
        ∀ h h', @z.1 = @schemeTensor _ _ _ _ _ _ _ (𝒥 P h h') ∧ FrameApproximationData (etaOfScale J) (Λ J) (ceilLogPow b J) z.2 z.1 :=
      fun P => by
        by_cases h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
        · obtain ⟨z, hz⟩ := exists_frame_approx_of_density (hK P h.1 h.2).2 hLogLower.le
            (scales_nonempty h0 h1 hLogLower hLogAux hL hs)
            (scale_windows_subset_interior h0 h1 hLogLower hLogAux hBound45 (by linarith [h.1])) (scales_card_mul_variance_le_two h0 h1 hLogLower hLogAux)
            (lam := ceilLogPow b J) fun l hl => by
              rw [NNReal.coe_natCast]; exact (mem l hl).2.trans log_pow_le_ceil
          exact ⟨(@schemeTensor _ _ _ _ _ _ _ (𝒥 P h.1 h.2), z), fun _ _ => ⟨rfl, hz⟩⟩
        · exact ⟨Classical.ofNonempty, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
    choose z hz using pick
    refine ⟨(fun P => (z P).1, fun P => (z P).2), ⟨h3, fun l hl => ⟨by linarith [(mem l hl).1],
      (mem l hl).2⟩, (scales_card_le h0 h1 hLogLower hLogAux).trans_eq ?_, 𝒥, fun P h h' => ⟨(hK P h h').1,
      (hz P h h').1⟩, lifts⟩, fun P h h' => (hz P h h').2⟩
    rw [ScaleAssembly.etaOfScale, inv_pow, div_inv_eq_mul]
  obtain ⟨z, hz⟩ := Filter.skolem.1 step
  refine ⟨b, C, Λ, fun J => (z J).1, fun J => (z J).2, hThreeLeB, hz, ?_, ?_⟩
  · exact tendsto_div_ceil_log_pow hb 2 (f := fun J => ackermannBound2 J (Λ J))
      (hEventuallyLogGeThree.mono fun J ht => quadratic_scale_sum_approx h0 h1 (eta_of_scale_bounds ht).1 (eta_of_scale_bounds ht).2
        (pow_pos (by linarith) b))
  · simpa only [pow_one] using tendsto_div_ceil_log_pow hb 1 (f := fun J => linearBudget J (Λ J))
      (hEventuallyLogGeThree.mono fun J ht => by
        simpa only [pow_one] using linear_scale_sum_approx h0 h1 (eta_of_scale_bounds ht).1 (eta_of_scale_bounds ht).2
          (pow_pos (by linarith) b))

end AuxiliaryTheory.CoordinateModels.FrameApproximation
