/- Reading edition
Shows that under the stated exceptional j and series hypotheses, substituting j0 + X and
j0 + φ cannot annihilate a nonzero polynomial of second-variable degree at most p.
-/

module
public import P.Consequences.S.SpecialJAdaptedLiftUniqueness
public import P.Consequences.T.TaylorSeriesAlgebraAtZero
public import P.Consequences.P.PrimeDeterminantJRelationRigidity
public import P.Consequences.A.AnalyticDescentThroughCyclicQuotient
public import P.Consequences.P.PrimeDeterminantJLocalCoordinates
public import P.Consequences.M.MobiusLiftDifferentialEquation

namespace ArithmeticResults

open PowerSeries Complex Filter Topology

public theorem exceptional_j_series_eval_ne_zero : AdaptedLiftLowDegreeNonvanishing := by
  intro p j₀ u φ A hp h5 hu hφ hA hdeg hZeroTerm
  have hjZero : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨_, _, _, h | h⟩ := hu
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, θ, ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩⟩ := hu
    · have h4 : ((a : ℂ) + b * θ) ^ 4 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h4
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 + b ^ 2 : ℤ) : ℂ) = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b * θ) * h1 + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
    · have h6 : ((a : ℂ) + b * θ) ^ 6 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h6
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ)      = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b - ↑b * θ) * h1    + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
  obtain ⟨g, R, τ₀, ζ, e, a, b, c, d, he, hζ, hTauHalf, hDetAux4, hg, hg0, hg1, hR, hRBound, hMBound, hMAux3, hgAux,
    hSqrtBound2, hNotMem3⟩ := exists_prime_det_j_coordinate hp hu
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have : integerMobiusTransform a b c d τ₀ = 0 := by simp [integerMobiusTransform, h]
    rw [hMBound] at this
    simp [this] at hTauHalf
  have hMobAnalytic : AnalyticAt ℂ (integerMobiusTransform a b c d) τ₀ := by
    unfold integerMobiusTransform
    fun_prop (disch := exact hcd)
  obtain ⟨ψ, hψ, hPsiNonneg, hRegular2, hPsiExp⟩ :=
    analytic_descent_of_commuting_rotation he hζ hg hg0 hg1 hR hRBound hMobAnalytic hMBound hgAux hSqrtBound2
  rw [hMAux3] at hRegular2
  have hMobTendsto : Tendsto (integerMobiusTransform a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    simpa [hMBound] using hMobAnalytic.continuousAt.tendsto
  have hrel : ∀ᶠ τ in 𝓝 τ₀,
      complexModularJ (integerMobiusTransform a b c d τ) = j₀ + ψ (complexModularJ τ - j₀) := by
    filter_upwards [hNotMem3, hMobTendsto.eventually hNotMem3, hPsiExp] with τ h1 h2 h3
    rw [h2, h1, add_sub_cancel_left, ← h3]
  have hJAtTau : complexModularJ τ₀ = j₀ := by
    rw [hNotMem3.self_of_nhds, hg0, zero_pow he.ne', add_zero]
  have hnc : ∀ᶠ τ in 𝓝[≠] τ₀, complexModularJ τ ≠ j₀ := by
    filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne hg1,
      nhdsWithin_le_nhds hNotMem3] with τ h1 h2
    rw [h2, hg0] at *
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by simpa using h))
  have hpos : 0 < a * d - b * c := by rw [hDetAux4]; exact_mod_cast hp.pos
  have hOrdAux := lift_residual_vanishes_of_mobius hTauHalf hpos hJAtTau hψ hrel hnc
  have hAlong := taylor_series_solves_local_relation hψ hPsiNonneg hRegular2 hOrdAux
  obtain rfl := adapted_lift_unique_of_special_j hjZero hu0 hφ hAlong
  have hRealization := eventually_eval_zero_of_aeval_taylor hψ hZeroTerm
  have hJCont : ContinuousAt complexModularJ τ₀ := by
    have : ContinuousAt (fun τ ↦ (j₀ : ℂ) + g τ ^ e) τ₀ :=
      continuousAt_const.add (hg.continuousAt.pow e)
    exact this.congr (hNotMem3.mono fun τ h ↦ h.symm)
  have hJSubTendsto : Tendsto (fun τ ↦ complexModularJ τ - j₀) (𝓝 τ₀) (𝓝 0) := by
    have := hJCont.tendsto.sub_const (j₀ : ℂ)
    rwa [hJAtTau, sub_self] at this
  have hEvalZero : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![complexModularJ τ, complexModularJ (integerMobiusTransform a b c d τ)] A = 0 := by
    filter_upwards [hJSubTendsto.eventually hRealization, hrel] with τ h1 h2
    rw [h2]
    simpa using h1
  exact hA (j_relation_eq_zero_of_degree_le_prime hp hDetAux4 hdeg hTauHalf hEvalZero)

end ArithmeticResults
