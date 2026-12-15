/- Reading edition
Proves interval integrability and algebraic splitting for exponentially damped quadratic
integrals, then bounds a damped quadratic integral minus an error term by a discrete
flat-band sum for sufficiently large parameters.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.P.ParameterRegimeBounds
public import P.Zeta.E.ExponentialIntegralDiscretization
public import P.Zeta.U.UniformLocalCoverErrorBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.SectorPieceBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FlatQuadratic

theorem measurable_first_variable_coeff (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (shiftedStepFunction η ψ s) := by
  unfold shiftedStepFunction
  refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ measurable_const
  exact measurable_from_nat.comp (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem intervalIntegrable_pow_mul_exp_neg {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u)
    (hn : ∀ u, f u ≤ n) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u => f u ^ k * Real.exp (-u)) MeasureTheory.volume a b := by
  have hc : IntervalIntegrable (fun u => n ^ k * Real.exp (-u)) MeasureTheory.volume a b :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a b
  refine hc.mono_fun' ((hf.pow_const k).mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  show ‖f u ^ k * Real.exp (-u)‖ ≤ n ^ k * Real.exp (-u)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (h0 u) k) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 u) (hn u) k) (Real.exp_pos _).le

theorem integral_quadratic_exp_neg {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u) (hn : ∀ u, f u ≤ n)
    (a₀ r l : ℝ) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * f u - f u ^ 2 / 2) * Real.exp (-u) =
      r * a₀ * (∫ u in (0 : ℝ)..l, f u * Real.exp (-u)) - a₀ / 2 * ∫ u in (0 : ℝ)..l, f u ^ 2 * Real.exp (-u) := by
  have hAtOneZero := intervalIntegrable_pow_mul_exp_neg hf h0 hn 1 0 l
  have hAtTwoZero := intervalIntegrable_pow_mul_exp_neg hf h0 hn 2 0 l
  simp only [pow_one] at hAtOneZero
  have e1 : (fun u => (r * f u - f u ^ 2 / 2) * Real.exp (-u)) =
      fun u => r * (f u * Real.exp (-u)) - (1 / 2) * (f u ^ 2 * Real.exp (-u)) := by
    funext u; ring
  rw [e1, intervalIntegral.integral_sub (hAtOneZero.const_mul _) (hAtTwoZero.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

end FlatQuadratic

theorem damped_quadratic_le_flat_sum :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p ∈ R.attachedSuppAtQ, ∀ ν : Fin Support2.N,
      (R.r' * Support2.a₀ * dampedMass (Real.log Support2.x) (R.S (.inl ν)) -
          Support2.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) - Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) / (4 * (Fintype.card R.ComponentIndex2 : ℝ)) ≤
        ∑ τ, ∑ j ∈ Finset.range (R.L' p).index7, (R.L' p).bandWidth * (R.L' p).bandScale j *
          ((R.r' : ℝ) * ((R.L' p).flat Support2.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat Support2.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat Support2.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hF⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hS⟩ := ParameterRegimeBounds.eventually_rank_and_error_bounds (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, hN⟩ := LocalCoverErrorBounds.eventually_local_cover_error_le (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun bound5 secondParam windowProfileFamily2 upperExponent c B => ?_⟩
  have h1 : c₁ ≤ bound5 := le_of_max_le_left secondParam
  have h2 : c₂ ≤ bound5 := le_of_max_le_left (le_of_max_le_right secondParam)
  have h3 : c₃ ≤ bound5 := le_of_max_le_right (le_of_max_le_right secondParam)
  obtain ⟨x₁, hF'⟩ := hF bound5 h1 windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, hS'⟩ := hS bound5 h2 windowProfileFamily2 upperExponent c B
  obtain ⟨x₃, hN'⟩ := hN bound5 h3 windowProfileFamily2 upperExponent c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun Support2 R hx p hp ν => ?_⟩
  have hx₁ : x₁ ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₃ : x₃ ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hfl := (hF' Support2 R hx₁).1 p (Support2.matrixBlock ν)
  have hnr : (Support2.sc.n : ℝ) ≤ R.r' := by exact_mod_cast (hS' Support2 R hx₂).1
  have hnum := hN' Support2 R hx₃ p hp
  have hl : 0 ≤ Real.log Support2.x := Real.log_nonneg hx1
  set E := R.L' p
  set k : {k : R.ComponentIndex2 // R.pieceBlock k = Support2.matrixBlock ν} := ⟨.inl ν, rfl⟩
  have hmeas : ∀ τ, Measurable (R.S (.inl ν) τ) := fun τ =>
    FlatQuadratic.measurable_first_variable_coeff Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν)
  have h0 : ∀ τ u, 0 ≤ R.S (.inl ν) τ u := fun τ u => hfl.nonneg k τ u
  have hle : ∀ τ u, R.S (.inl ν) τ u ≤ Support2.sc.n := fun τ u => by
    have hs := hfl.sum_le τ u
    have hk' : R.S (.inl ν) τ u ≤ ∑ k' : {k : R.ComponentIndex2 // R.pieceBlock k = Support2.matrixBlock ν}, R.S k'.1 τ u :=
      Finset.single_le_sum (f := fun k' : {k : R.ComponentIndex2 // R.pieceBlock k = Support2.matrixBlock ν} => R.S k'.1 τ u)
        (fun k' _ => hfl.nonneg k' τ u) (Finset.mem_univ k)
    linarith
  have hcell : ∀ τ, Support2.a₀ * ∫ u in (0 : ℝ)..Real.log Support2.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.index7, E.bandWidth * E.bandScale j *
          ((R.r' : ℝ) * (E.flat Support2.a₀ (R.S (.inl ν)) τ j : ℝ) -
            (E.flat Support2.a₀ (R.S (.inl ν)) τ j : ℝ) * ((E.flat Support2.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) +
        R.r' * Support2.sc.n * Support2.a₀ * (2 * (E.N₁ * E.g.η) * Real.log Support2.x + (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * E.bandWidth +
          E.index7 * E.g.η) := fun τ =>
    IntegralDiscretization.leadingCoeffSpace_le_intStep hfl k τ hnr hl (hmeas τ)
  have hsplit : ∀ τ, Support2.a₀ * ∫ u in (0 : ℝ)..Real.log Support2.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * Support2.a₀ * (∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u * Real.exp (-u)) -
        Support2.a₀ / 2 * ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := fun τ =>
    FlatQuadratic.integral_quadratic_exp_neg (hmeas τ) (h0 τ) (hle τ) Support2.a₀ R.r' (Real.log Support2.x)
  clear hF hS hN hF' hS' hN'
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) => hcell τ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hlhs : ∑ τ, Support2.a₀ * ∫ u in (0 : ℝ)..Real.log Support2.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * Support2.a₀ * dampedMass (Real.log Support2.x) (R.S (.inl ν)) -
        Support2.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    rw [Finset.sum_congr rfl fun τ _ => hsplit τ, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hlhs] at hsum
  linarith

end ZetaTheory.SectorPieceBounds

end
