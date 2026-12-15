/- Reading edition
Computes the weight of a pair of indices and proves exponential lower bounds
C·exp(−K·t/M²) for a theta quantity on a reduced Siegel region, for admissible or
sufficiently large levels.
-/

module
public import P.AbelianHeights.T.ThetaCharacteristicAveraging
public import P.AbelianHeights.W.WeightedThetaCosetTailEstimates
public import P.AbelianHeights.W.WeightedThetaSeriesDerivatives
public import P.Arithmetic.D.DeterminantPerturbationAndPairProducts
public import P.AbelianHeights.E.ExplicitThetaApproximationBounds
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma tupleWeight_pair (a b : Fin g) (u : Fin g → ℝ) :
    multisetMonomial {a, b} u = (u a : ℂ) * u b := by
  simp only [multisetMonomial, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]

theorem theta_lower_bound_exp (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → UniformThetaEstimates g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ →
        C * Real.exp (-K * imaginaryTrace2 τ / M ^ 2) ≤ ‖thetaFrameDeterminant M τ‖ := by
  classical
  obtain ⟨v, hvSpec, hA⟩ := ArithmeticCore.HeightUnderFieldExtension.exists_small_vectors_pair_det_ne_zero g
  obtain ⟨A, hASpec⟩ : ∃ A : Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℂ,
      A = Matrix.of fun s t => t.elim (1 : ℂ) fun p => (v s p.1.1 : ℂ) * v s p.1.2 := ⟨_, rfl⟩
  rw [← hASpec] at hA
  have hA1 : ∀ s t, ‖A s t‖ ≤ 1 := by
    intro s t
    have hv1 : ∀ j, ‖(v s j : ℂ)‖ ≤ 1 := fun j => by
      rw [Complex.norm_intCast]
      exact_mod_cast hvSpec s j
    cases t with
    | none => simp [hASpec]
    | some p =>
      rw [hASpec, Matrix.of_apply, Option.elim_some, norm_mul]
      exact (mul_le_mul (hv1 _) (hv1 _) (norm_nonneg _) zero_le_one).trans (mul_one 1).le
  have hOneLeDet : 1 ≤ ‖A.det‖ := by
    obtain ⟨Z, hZSpec⟩ : ∃ Z : Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℤ,
        Z = Matrix.of fun s t => t.elim (1 : ℤ) fun p => v s p.1.1 * v s p.1.2 := ⟨_, rfl⟩
    have hDetCast : A.det = (Z.det : ℂ) := by
      rw [Int.cast_det]
      congr 1
      ext s t
      cases t <;> simp [hASpec, hZSpec]
    have hDetNe : Z.det ≠ 0 := fun h => hA (by rw [hDetCast, h, Int.cast_zero])
    rw [hDetCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hDetNe
  set δ : ℝ := 1 / thetaErrorDenominator g with hDeltaDef
  have hδ : 0 < δ := by
    have := two_le_theta_error_denominator g
    positivity
  have hBoundAll : ∀ B : Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℂ,
      (∀ i j, ‖B i j - A i j‖ ≤ δ) → ‖A.det‖ / 2 ≤ ‖B.det‖ := by
    intro B hB
    refine ArithmeticCore.HeightUnderFieldExtension.half_det_le_of_close_entries A B hA1 hOneLeDet fun i j => ?_
    have h := hB i j
    rw [hDeltaDef, thetaErrorDenominator, ← card_option_symmetric_index] at h
    push_cast at h ⊢
    exact h
  obtain ⟨K₀, hK₀, hUniformBound5⟩ := exists_exp_lower_bound_thetaTerm g hc
  refine ⟨Fintype.card (Option (SymmetricIndex g)) * K₀, by positivity, fun M hMLarge hG => ?_⟩
  have hM₁ := (hG g le_rfl).1
  have hMOne : 1 ≤ M := hMLarge
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hMOne
  have hMNeZero : (M : ℂ) ≠ 0 := by exact_mod_cast hMLarge.ne'
  obtain ⟨w, hw⟩ : ∃ w : Option (SymmetricIndex g) → Multiset (Fin g),
      w = fun t => t.elim 0 fun p => {p.1.1, p.1.2} := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Option (SymmetricIndex g) → ℂ,
      d = fun t => t.elim 1 fun _ => ((M : ℂ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hdNe : ∀ t, d t ≠ 0 := by
    intro t
    cases t <;> simp [hd, hMNeZero]
  have hnd : ∀ t, ‖d t‖ = t.elim 1 fun _ => ((M : ℝ) ^ 2)⁻¹ := by
    intro t
    cases t <;> simp [hd]
  have hmw : ∀ s t, multisetMonomial (w t) (fun j => (v s j : ℝ) / M) = A s t * d t := by
    intro s t
    cases t with
    | none => simp [hw, hd, hASpec, multisetMonomial]
    | some p =>
      simp only [hw, hd, hASpec, Option.elim, tupleWeight_pair, Matrix.of_apply]
      push_cast
      ring
  have hcard : ∀ t, (w t).card ≤ 2 := by
    intro t
    cases t <;> simp [hw]
  choose l hl hTauAux12 using fun s : Option (SymmetricIndex g) =>
    ArithmeticCore.AbelianHeights2.exists_bounded_theta_combination hMLarge (v s)
  have hDetPos : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  refine ⟨‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (SymmetricIndex g), by positivity,
    fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Option (SymmetricIndex g) → ℂ,
      θ = fun s => thetaExpTerm τ 0 fun j => (v s j : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℂ,
      P = Matrix.of fun s t => weightedCosetThetaSum (w t) M τ (fun j => (v s j : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℂ,
      B = Matrix.of fun s t => P s t / (θ s * d t) := ⟨_, rfl⟩
  have hThetaNe : ∀ s, θ s ≠ 0 := fun s => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have hBA : ∀ s t, ‖B s t - A s t‖ ≤ δ := by
    intro s t
    have h := hM₁ τ hτ (v s) (hvSpec s) (w t) (hcard t)
    rw [hmw] at h
    have he : B s t - A s t = (P s t - A s t * d t * θ s) / (θ s * d t) := by
      rw [hB, Matrix.of_apply]
      field_simp [hThetaNe s, hdNe t]
    have hDeltaBound : δ / (M : ℝ) ^ 2 ≤ δ * ‖d t‖ := by
      rw [hnd]
      cases t with
      | none =>
        simpa using div_le_self hδ.le (one_le_pow₀ hMr)
      | some p => simp [div_eq_mul_inv]
    have hpos : 0 < ‖θ s‖ * ‖d t‖ := mul_pos (norm_pos_iff.mpr (hThetaNe s)) (norm_pos_iff.mpr (hdNe t))
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P s t - A s t * d t * θ s‖ ≤ δ / (M : ℝ) ^ 2 * ‖θ s‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ δ * ‖d t‖ * ‖θ s‖ := mul_le_mul_of_nonneg_right hDeltaBound (norm_nonneg _)
      _ = δ * (‖θ s‖ * ‖d t‖) := by ring
  have hDetProd : P.det = (∏ s, θ s) * ((∏ t, d t) * B.det) := by
    have e1 : P = Matrix.of fun s t => θ s * (Matrix.of fun s t => d t * B s t) s t := by
      ext s t
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [hThetaNe s, hdNe t]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ t, ‖d t‖ = ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (SymmetricIndex g) := by
    rw [Fintype.prod_option]
    simp [hnd]
  have hE : Real.exp (-(Fintype.card (Option (SymmetricIndex g)) * K₀) * imaginaryTrace2 τ / M ^ 2) ≤
      ∏ s, ‖θ s‖ := by
    calc Real.exp (-(Fintype.card (Option (SymmetricIndex g)) * K₀) * imaginaryTrace2 τ / M ^ 2)
        = ∏ _s : Option (SymmetricIndex g), Real.exp (-K₀ * imaginaryTrace2 τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ s, ‖θ s‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun s _ => by
          rw [hθ]
          exact hUniformBound5 M τ hτ (v s) (hvSpec s)
  have hPl : P = Matrix.of fun s t => ∑ c, l s c *
      t.elim (thetaConstant M τ c) fun p => normalizedThetaDerivative M τ c p := by
    ext s t
    rw [hP, Matrix.of_apply, Matrix.of_apply, hTauAux12 s (w t) τ hτ.1 0]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    cases t with
    | none =>
      rw [hw]
      exact (theta_eq_weightedTheta_zero M τ 0 c).symm
    | some p =>
      rw [hw]
      exact (thetaNullTauDeriv_eq M hτ.1 c p).symm
  have hDetLe : ‖P.det‖ ≤ ‖thetaFrameDeterminant M τ‖ := by
    rw [hPl]
    exact ArithmeticCore.HeightUnderFieldExtension.norm_det_mix_le_sup_det l hl fun c t => t.elim (thetaConstant M τ c) fun p =>
      normalizedThetaDerivative M τ c p
  refine le_trans ?_ hDetLe
  rw [hDetProd, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc ‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (SymmetricIndex g) *
        Real.exp (-(Fintype.card (Option (SymmetricIndex g)) * K₀) * imaginaryTrace2 τ / M ^ 2)
      = Real.exp (-(Fintype.card (Option (SymmetricIndex g)) * K₀) * imaginaryTrace2 τ / M ^ 2) *
          (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (SymmetricIndex g) * (‖A.det‖ / 2)) := by ring
    _ ≤ (∏ s, ‖θ s‖) * (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (SymmetricIndex g) * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left (hBoundAll B hBA) (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem theta_lower_bound_large_level (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ →
        C * Real.exp (-K * imaginaryTrace2 τ / M ^ 2) ≤ ‖thetaFrameDeterminant M τ‖ := by
  obtain ⟨K, hK, hKM⟩ := theta_lower_bound_exp g hc
  obtain ⟨M₀, hM0Spec⟩ := eventually_theta_estimates g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    hKM M (le_trans (le_max_right _ _) hM) (hM0Spec M (le_trans (le_max_left _ _) hM))⟩

end ArithmeticCore.AbelianHeights2
