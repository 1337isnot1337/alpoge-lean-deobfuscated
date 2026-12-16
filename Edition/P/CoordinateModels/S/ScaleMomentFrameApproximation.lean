/- Reading edition
Bounds window moments and, from SeparatedScaleApproximation for HasFrameApproximation
with 1/2 <= θ < 1, builds scale frames with normalized limits (1-θ^2)/2 and 1-θ.
-/

module
public import P.CoordinateModels.S.SeparatedIntervalFrameApproximation
public import P.Auxiliary.C.CeilingLogPowerAsymptotics
public import P.Auxiliary.G.GeometricScaleLadder
import P.Auxiliary.S.ScaleParametersAndPatchWeights

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.FrameApproximation
open GrowthScaleModels GrowthScaleModels.ScaleAssembly PrimeCoordinates

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4)
include hη hEtaLtQuarter

theorem windowLogWidth_le_eta : windowLogWidth η ≤ η := by linarith [Real.add_one_le_exp (windowLogWidth η), ElementaryShear.exp_windowLogRatio_le hη hEtaLtQuarter]

theorem lo_mul_windowLogWidth_le_width (hx : 0 < x) : lo η x * windowLogWidth η ≤ upperWindow η x - lo η x := by
  have pos : 0 < 1 - η / 4 := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + η / 2) pos)
  refine (mul_le_mul_of_nonneg_left log (ElementaryShear.lo_pos hEtaLtQuarter hx).le).trans_eq ?_
  rw [lo, upperWindow, mul_sub, mul_assoc, mul_div_cancel₀ _ pos.ne', mul_one]

theorem upper_scale_le (hx : 0 < x) : upperWindow η x ≤ (1 + η) * lo η x := by
  rw [lo, upperWindow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le

theorem first_window_moment_bounds (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * windowLogWidth η ≤ intervalLengthSum η Λ ∧ intervalLengthSum η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * windowLogWidth η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => lo_mul_windowLogWidth_le_width hη hEtaLtQuarter (hΛ l hl),
    Finset.sum_le_sum fun l hl => (ElementaryShear.upper_sub_lo_le hη hEtaLtQuarter (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem second_window_moment_bounds (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * windowLogWidth η ≤ intervalFirstMomentSum η Λ ∧ intervalFirstMomentSum η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * windowLogWidth η := by
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l hl => ?_, Finset.sum_le_sum fun l hl => ?_⟩
  all_goals
    have pos := ElementaryShear.lo_pos hEtaLtQuarter (hΛ l hl)
    have le := ElementaryShear.lo_le_upper hη (hΛ l hl)
    rw [show (upperWindow η l ^ 2 - lo η l ^ 2) / 2 = (upperWindow η l + lo η l) / 2 * (upperWindow η l - lo η l) by ring]
  · rw [sq, mul_assoc]
    exact mul_le_mul (by linarith) (lo_mul_windowLogWidth_le_width hη hEtaLtQuarter (hΛ l hl)) (mul_nonneg pos.le (ElementaryShear.log_nonneg2 hη hEtaLtQuarter))
      (by linarith)
  · refine (mul_le_mul (show _ ≤ (1 + η) * lo η l by linarith [upper_scale_le hη hEtaLtQuarter (hΛ l hl)])
      (ElementaryShear.upper_sub_lo_le hη hEtaLtQuarter (hΛ l hl)) (by linarith) (by positivity)).trans_eq (by ring)
end Windows

theorem tendsto_div_of_scale_squeeze {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + etaOfScale J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((tendsto_eta_of_scale.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J hSqueeze => ?_) (h.mono fun J hSqueeze => ?_)
  · exact div_le_div_of_nonneg_right hSqueeze.1 (hl J)
  · exact (div_le_div_of_nonneg_right hSqueeze.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4)
include h0 h1 hη hEtaLtQuarter

theorem scales_nonempty (hL : 0 < L) (small : 3 * η < 1 - θ) : (geometricGrid θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro empty
  have sum := linear_scale_sum_approx h0 h1 hη hEtaLtQuarter hL
  rw [empty, Finset.sum_empty, zero_sub, abs_neg] at sum
  exact absurd ((le_abs_self _).trans sum) (not_le.2 (mul_lt_mul_of_pos_right small hL))

theorem scale_windows_subset_interior (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) : ∀ l ∈ geometricGrid θ η L, scaleWindow η l ⊆ admissibleWindow p := by
  intro l hl
  obtain ⟨low, high⟩ := mem_scales_bounds h0 h1 hη hEtaLtQuarter (by linarith) l hl
  refine Set.Ioo_subset_Ioo ?_ (by linarith)
  rw [lo]
  nlinarith

theorem scales_card_mul_windowLogWidth_le_two : (geometricGrid θ η L).card * windowLogWidth η ≤ 2 :=
  (mul_le_mul (scales_card_le h0 h1 hη hEtaLtQuarter) (windowLogWidth_le_eta hη hEtaLtQuarter) (ElementaryShear.log_nonneg2 hη hEtaLtQuarter) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hη.ne')
end Side

structure FrameApproximationData {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (ζ' ζ : PrimePowerCombination W n) : Prop where
  combinationLaws : PrimePowerCombinationLaws ζ' (intervalFirstMomentSum η Λ) (intervalLengthSum η Λ) lam
  exact : IsAdmissibleZeta ζ' (intervalFirstMomentSum η Λ)
  dist_le : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    Uniform2 (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem FrameApproximationData.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {lam : ℝ≥0}
    {ζ' ζ xiPrime ξ : PrimePowerCombination W n} (h : FrameApproximationData η Λ lam ζ' ζ) (e' : @xiPrime = @ζ') (e : @ξ = @ζ) : FrameApproximationData η Λ lam xiPrime ξ := by
  subst e' e
  exact h

theorem exists_frame_approx {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    {𝒥 : CombinationSystem W n η Λ} (h : HasFrameApproximation 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, scaleWindow η l ⊆ admissibleWindow p)
    (card : Λ.card * windowLogWidth η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, upperWindow η l ≤ lam) : ∃ ζ', FrameApproximationData η Λ lam ζ' (combinationFromSystem 𝒥) := by
  obtain ⟨ζ', combinationLaws, exact, hDistSq⟩ := h ne sub lam hl
  refine ⟨ζ', combinationLaws, exact, fun E a hE => le_of_sq_le_sq ((hDistSq E a hE).trans ?_) (by positivity)⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

theorem exists_scale_frame_approximations {A : ArithmeticModel} {d : DegreeTheory A} (hB : SeparatedScaleApproximation d fun p _ _ _ 𝒥 => HasFrameApproximation (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, ScaleHypotheses d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        FrameApproximationData (etaOfScale J) (Λ J) (ceilLogPow b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => quadraticScaleSum J (Λ J) / (ceilLogPow b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => linearBudget J (Λ J) / ceilLogPow b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => geometricGrid θ (etaOfScale J) (Real.log J ^ b)
  have hEventuallyLogGeThree := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * etaOfScale J < 1 - θ :=
    (tendsto_eta_of_scale.const_mul 3).eventually_lt_const (by linarith)
  have hEventuallyExistsZeta : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n, ScaleHypotheses d b C J (Λ J) ζ.1 ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        FrameApproximationData (etaOfScale J) (Λ J) (ceilLogPow b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, hEventuallyLogGeThree, small, log_pow_le_rpow_eventually b one_pos, eventually_ge_atTop 2]
      with J hSeparated ht small range hTwoLeJ
    obtain ⟨hη, hEtaLtQuarter⟩ := eta_of_scale_bounds ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := mem_scales_bounds h0 h1 hη hEtaLtQuarter hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := hSeparated (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (scales_separated h0 hη hEtaLtQuarter hL)
    have low : 27 ≤ Real.log J ^ b :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' frameApproximation using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      exists_frame_approx (hKN P h.1 h.2).2 hη.le (scales_nonempty h0 h1 hη hEtaLtQuarter hL small)
        (scale_windows_subset_interior h0 h1 hη hEtaLtQuarter low (high.trans h.1)) (scales_card_mul_windowLogWidth_le_two h0 h1 hη hEtaLtQuarter) (lam := ceilLogPow b J)
        fun l hl => (mem l hl).2.trans log_pow_le_ceil
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then combinationFromSystem (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (scales_card_le h0 h1 hη hEtaLtQuarter).trans_eq ?_, 𝒥,
        fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [etaOfScale, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (frameApproximation P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := hEventuallyExistsZeta.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ,
    tendsto_div_ceil_log_pow (by omega) 2 (hEventuallyLogGeThree.mono fun J ht => ?_), ?_⟩
  · exact quadratic_scale_sum_approx h0 h1 (eta_of_scale_bounds ht).1 (eta_of_scale_bounds ht).2 (by positivity)
  · simpa only [pow_one] using tendsto_div_ceil_log_pow (b := b) (by omega) 1 (f := fun J => linearBudget J (Λ J))
      (hEventuallyLogGeThree.mono fun J ht => by
        simpa only [pow_one] using linear_scale_sum_approx h0 h1 (eta_of_scale_bounds ht).1 (eta_of_scale_bounds ht).2 (by positivity))

end AuxiliaryTheory.CoordinateModels.FrameApproximation
