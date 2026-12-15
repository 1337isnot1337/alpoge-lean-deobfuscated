/- Reading edition
Derives an exponential lower bound for normalized theta size on the domain from the
profile and size statements. Combined with finite fundamental covers, this proves the
dependency assembly.
-/

import P.PureShimura.R.RationalActionChartData

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Lattice5
open Matrix Complex Filter Topology Metric PureShimura2.L
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
open PureShimura2.H
variable {D : Datum2}

theorem theta_size_exp_lower_bound (sys : AdaptedProfileScheme) (hSystem5 : ThetaRatioExponentialBounds) {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (hb : D.Base 3 θ 𝒯) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ D.X, Real.exp (-(C * (1 + ‖y‖))) ≤ thetaMonomialSum D θ 𝒯 y := by
  obtain ⟨𝒞, fin, cast_val_of_dvd, -⟩ := hb.low
  have k : ∀ᶠ C : ℝ in atTop, ∀ c ∈ 𝒞, ∀ y ∈ D.X, ∀ γ ∈ D.level2 3, act2 γ y ∈ c.set →
      Real.exp (-(C * (1 + ‖y‖))) ≤ thetaMonomialSum D θ 𝒯 y := (eventually_all_finite fin).2 fun c _ => by
    obtain ⟨C₁, h1⟩ := sys D c
    obtain ⟨C₂, p2, h2⟩ := hSystem5 D κ θ 𝒯 hb c
    filter_upwards [eventually_ge_atTop (C₂ * (1 + C₁))] with C hC y hy γ hγ m
    rw [← ratioSum_congruence_invariant hb hy hγ]
    refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans (h2 _ m).1
    have a := mul_le_mul_of_nonneg_left (h1 y hy γ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence hγ) m) p2.le
    have b := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 1 + ‖y‖)
    linarith [mul_nonneg p2.le (norm_nonneg y)]
  obtain ⟨C, C0, hC⟩ := ((eventually_gt_atTop 0).and k).exists
  exact ⟨C, C0, fun y hy => let ⟨γ, hγ, c, hc, m⟩ := cast_val_of_dvd y hy; hC c hc y hy γ hγ m⟩

theorem dependency_bound_assembly : DependencyBoundAssembly := fun _ bound_of_adapted_basis_and_cusp sys hSystem5 D κ _ θ 𝒯 hb m => by
  obtain ⟨𝒞, fin, hCover, cast_val_of_dvd⟩ := bound_of_adapted_basis_and_cusp D
  obtain ⟨C, C0, low⟩ := theta_size_exp_lower_bound sys hSystem5 hb
  have k : ∀ᶠ k : ℕ in atTop, ∀ c ∈ 𝒞, ∃ α, HasBoundedDenominator D k.factorial α ∧ ∀ y ∈ D.X, y ∈ c.set →
      1 / ((k : ℝ) + 1) * thetaMonomialSum D θ 𝒯 y ≤ thetaMonomialSum D θ 𝒯 (modularAction D α y) ^ m := (eventually_all_finite fin).2 fun c hc => by
    obtain ⟨C₂, p2, h2⟩ := hSystem5 D κ θ 𝒯 hb c
    obtain ⟨α, B, iso, hB⟩ := exists_equivariant_bound (hCover c hc) (ε := ((m + 1) * C * C₂)⁻¹) (by positivity)
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (α i j).den,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (ge_mem_nhds (by positivity : 0 < Real.exp (-(m * (C * (1 + B)))) / C₂))] with k k1_2 k2
    refine ⟨α, ⟨iso, fun i j => Nat.dvd_factorial (α i j).den_pos (k1_2 i j)⟩, fun y hy hs => ?_⟩
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (low _ (iso.2.2.2 y hy)) m)
    refine (mul_le_mul_of_nonneg_left (h2 y hs).2 (by positivity)).trans ((mul_le_mul_of_nonneg_right k2 (by positivity)).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ p2.ne', ← Real.exp_add, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have a := mul_le_mul_of_nonneg_left (hB y hs) (by positivity : 0 ≤ m * C)
    have b : (m + 1) * C * (((m + 1) * C * C₂)⁻¹ * ‖y‖) = ‖y‖ / C₂ := by field_simp
    have d : 0 ≤ C * (((m + 1) * C * C₂)⁻¹ * ‖y‖) := by positivity
    change _ ≤ m * -(C * (1 + ‖modularAction D α y‖))
    generalize ((m + 1) * C * C₂)⁻¹ * ‖y‖ = w at a b d
    linarith
  obtain ⟨k, hk⟩ := k.exists
  refine ⟨k.factorial, 1 / ((k : ℝ) + 1), k.factorial_pos, by positivity, fun y hy => ?_⟩
  obtain ⟨γ, hγ, c, hc, hs⟩ := cast_val_of_dvd y hy
  obtain ⟨α, a, b⟩ := hk c hc
  refine ⟨α * castMap2 γ, chartData_mul_arithAut a (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence hγ), ?_⟩
  rw [actOn_intCast_eq_arithmeticAction, ← ratioSum_congruence_invariant hb hy hγ]
  exact b _ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence hγ) hy) hs

end PureShimura2.Z.Lattice5
