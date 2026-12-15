/- Reading edition
Combines uniform Siegel reduction with theta estimates at levels M and M/2 to obtain
admissibility for all sufficiently large multiples of four.
-/

module
public import P.AbelianHeights.E.ExplicitThetaApproximationBounds
public import P.AbelianHeights.W.WeightedThetaCosetTailEstimates
public import P.AbelianHeights.T.ThetaChartAlgebraAndReductionActions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

def IsAdmissibleThetaLevel (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  0 < c ∧ 0 < M ∧ 4 ∣ M ∧ (∀ g' ≤ g, hasReducedChartRepresentative g' M c) ∧ UniformThetaEstimates g c M ∧ UniformThetaEstimates g c (M / 2)

theorem IsAdmissibleThetaLevel.pos3 {g M : ℕ} {c : ℝ} (h : IsAdmissibleThetaLevel g c M) : 0 < c := h.1

theorem IsAdmissibleThetaLevel.scaled_adjoint_product_nonneg {g M : ℕ} {c : ℝ} (h : IsAdmissibleThetaLevel g c M) : 0 < M := h.2.1

theorem IsAdmissibleThetaLevel.four_dvd {g M : ℕ} {c : ℝ} (h : IsAdmissibleThetaLevel g c M) : 4 ∣ M := h.2.2.1

theorem IsAdmissibleThetaLevel.reduction_of_genus_le {g M : ℕ} {c : ℝ} (h : IsAdmissibleThetaLevel g c M) {g' : ℕ} (hg : g' ≤ g) :
    hasReducedChartRepresentative g' M c := h.2.2.2.1 g' hg

theorem IsAdmissibleThetaLevel.theta_estimates {g M : ℕ} {c : ℝ} (h : IsAdmissibleThetaLevel g c M) : UniformThetaEstimates g c M := h.2.2.2.2.1

theorem IsAdmissibleThetaLevel.half_level_theta_estimates {g M : ℕ} {c : ℝ} (h : IsAdmissibleThetaLevel g c M) : UniformThetaEstimates g c (M / 2) :=
  h.2.2.2.2.2

theorem hasReducedChartRepresentative.lower_left_trace_eq_zero {g M : ℕ} {c c' : ℝ} (h : hasReducedChartRepresentative g M c) (hc : c' ≤ c) : hasReducedChartRepresentative g M c' :=
  fun τ hτ => (h τ hτ).imp fun _ hΓ => IsReducedSiegel.lower_left_trace_eq_zero hc hΓ

theorem IsAdmissibleThetaLevel.mono {g g' M : ℕ} {c : ℝ} (h : IsAdmissibleThetaLevel g c M) (hg : g' ≤ g) : IsAdmissibleThetaLevel g' c M := by
  obtain ⟨hc, hM, h4, hr, ha, hLast⟩ := h
  exact ⟨hc, hM, h4, fun g'' hgLe => hr g'' (hgLe.trans hg), ha.mono hg le_rfl, hLast.mono hg le_rfl⟩

theorem theta_estimates_of_level_ge_bound {g D M : ℕ} (hD : 0 < D) (hM : thetaLevelThreshold g D ≤ M) : UniformThetaEstimates g (1 / D) M := by
  intro g' hg'
  have hPowLe : 3 ^ (g' + 16 * g' * D ^ 2) ≤ 3 ^ (g + 16 * g * D ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  have hle : thetaLevelThreshold g' D ≤ M := le_trans (by unfold thetaLevelThreshold; gcongr; exact theta_error_denominator_mono hg') hM
  have he : 0 < thetaErrorDenominator g' := lt_of_lt_of_le (by norm_num) (two_le_theta_error_denominator g')
  refine ⟨weighted_tail_bound_explicit_level (g := g') hD he hle, real_translate_bound_explicit_level (g := g') hD (le_trans ?_ hle)⟩
  unfold thetaLevelThreshold
  have h1 : 4 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 2 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 := by
    gcongr <;> norm_num
  have h2 : 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 * thetaErrorDenominator g' :=
    Nat.le_mul_of_pos_right _ he
  omega

theorem eventually_theta_estimates (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → UniformThetaEstimates g c M := by
  have hD : 0 < ⌈1 / c⌉₊ + 1 := Nat.succ_pos _
  have hlt : 1 / c < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have hInvCeilLe : 1 / ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) ≤ c := ((one_div_lt hc (by positivity)).mp hlt).le
  exact ⟨thetaLevelThreshold g (⌈1 / c⌉₊ + 1), fun M hM => (theta_estimates_of_level_ge_bound hD hM).mono le_rfl hInvCeilLe⟩

theorem exists_eventually_admissible_level (h : UniformThetaChartReduction) (g : ℕ) :
    ∃ (c : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → IsAdmissibleThetaLevel g c M := by
  choose c hc hClosedReduced using h
  have hRangeNonempty : (Finset.range (g + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos g)⟩
  have hpos : 0 < (Finset.range (g + 1)).inf' hRangeNonempty c :=
    (Finset.lt_inf'_iff hRangeNonempty).mpr fun b _ => hc b
  have hle : ∀ g' ≤ g, (Finset.range (g + 1)).inf' hRangeNonempty c ≤ c g' := fun g' hg' =>
    Finset.inf'_le c (Finset.mem_range.mpr (Nat.lt_succ_of_le hg'))
  obtain ⟨M₀, hM0Spec⟩ := eventually_theta_estimates g hpos
  exact ⟨_, 2 * M₀, fun M hM hM2 h4 =>
    ⟨hpos, hM2, h4, fun g' hg' => (hClosedReduced g' M hM2 h4).lower_left_trace_eq_zero (hle g' hg'), hM0Spec M (by omega),
      hM0Spec (M / 2) (by omega)⟩⟩

end ArithmeticCore.AbelianHeights2
