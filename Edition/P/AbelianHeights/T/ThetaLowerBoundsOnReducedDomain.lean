/- Reading edition
Proves exponential lower bounds in the imaginary trace for theta frames and theta
constants on reduced Siegel matrices, first per level and then for all large levels.
-/

module
public import P.AbelianHeights.T.ThetaChartTransformationInvariance
public import P.AbelianHeights.T.ThetaProductFrameDeterminantBound
public import P.AbelianHeights.E.ExplicitThetaApproximationBounds
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private theorem inv_reduction_constant_le (i : Fin g) :
    (1 : ℝ) / thetaErrorDenominator g ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) := by
  have hg : 0 < g := i.pos
  have hn : g ≤ symmetricIndexCount g + 1 := by
    unfold symmetricIndexCount
    have : 2 * g ≤ g * (g + 1) := by nlinarith
    omega
  have hle : 2 * g.factorial * g * 2 ^ g ≤ thetaErrorDenominator g := by
    unfold thetaErrorDenominator
    gcongr
  rw [Fintype.card_fin]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hle

theorem theta_frame_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → UniformThetaEstimates g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ →
        C * Real.exp (-K * imaginaryTrace2 τ / M ^ 2) ≤ ‖gradientThetaDet M τ‖ := by
  classical
  obtain ⟨K₀, hK₀, hUniformBound5⟩ := exists_exp_lower_bound_thetaTerm g hc
  refine ⟨g * K₀, by positivity, fun M hMGe hA => ?_⟩
  have hM₁ := (hA g le_rfl).1
  have hδ : (0 : ℝ) ≤ 1 / thetaErrorDenominator g := by positivity
  have hMOne : 1 ≤ M := hMGe
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hMOne
  have hMNeZero : (M : ℂ) ≠ 0 := by exact_mod_cast hMGe.ne'
  obtain ⟨v, hWitness⟩ : ∃ v : Fin g → Fin g → ℤ, v = fun i => Pi.single i 1 := ⟨_, rfl⟩
  have hv1 : ∀ i j, |v i j| ≤ 1 := by
    intro i j
    simp only [hWitness, Pi.single_apply]
    split_ifs <;> simp
  have hmw : ∀ i j, multisetMonomial {j} (fun k => (v i k : ℝ) / M) =
      (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ := by
    intro i j
    rw [hWitness]
    by_cases h : i = j
    · subst h
      simp [multisetMonomial]
    · simp [multisetMonomial, Matrix.one_apply_ne h, Pi.single_apply, Ne.symm h]
  choose l hl hTauAux12 using fun i : Fin g => exists_bounded_theta_combination hMGe (v i)
  refine ⟨1 / 2 * ((M : ℝ)⁻¹) ^ g, by positivity, fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin g → ℂ, θ = fun i => thetaExpTerm τ 0 fun k => (v i k : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin g) (Fin g) ℂ,
      P = Matrix.of fun i j => weightedCosetThetaSum {j} M τ (fun k => (v i k : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin g) (Fin g) ℂ,
      B = Matrix.of fun i j => P i j / (θ i * (M : ℂ)⁻¹) := ⟨_, rfl⟩
  have hThetaNeZero : ∀ i, θ i ≠ 0 := fun i => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have hMInvNeZero : (M : ℂ)⁻¹ ≠ 0 := inv_ne_zero hMNeZero
  have hBA : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤ 1 / thetaErrorDenominator g := by
    intro i j
    have h := hM₁ τ hτ (v i) (hv1 i) {j} (by simp)
    rw [hmw] at h
    have he : B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j =
        (P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i) / (θ i * (M : ℂ)⁻¹) := by
      rw [hB, Matrix.of_apply]
      field_simp [hThetaNeZero i, hMInvNeZero]
    have hScaleLe : 1 / thetaErrorDenominator g / (M : ℝ) ^ 2 ≤ 1 / thetaErrorDenominator g * ‖(M : ℂ)⁻¹‖ := by
      rw [norm_inv, Complex.norm_natCast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hδ (by positivity) (by nlinarith)
    have hpos : 0 < ‖θ i‖ * ‖(M : ℂ)⁻¹‖ := mul_pos (norm_pos_iff.mpr (hThetaNeZero i)) (norm_pos_iff.mpr hMInvNeZero)
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i‖ ≤ 1 / thetaErrorDenominator g / (M : ℝ) ^ 2 * ‖θ i‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ 1 / thetaErrorDenominator g * ‖(M : ℂ)⁻¹‖ * ‖θ i‖ := mul_le_mul_of_nonneg_right hScaleLe (norm_nonneg _)
      _ = 1 / thetaErrorDenominator g * (‖θ i‖ * ‖(M : ℂ)⁻¹‖) := by ring
  have hDetFactor : P.det = (∏ i, θ i) * ((∏ _j : Fin g, (M : ℂ)⁻¹) * B.det) := by
    have e1 : P = Matrix.of fun i j => θ i * (Matrix.of fun i j => (fun _ : Fin g => (M : ℂ)⁻¹) j * B i j) i j := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [hThetaNeZero i, hMInvNeZero]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ _j : Fin g, ‖(M : ℂ)⁻¹‖ = ((M : ℝ)⁻¹) ^ g := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_inv, Complex.norm_natCast]
  have hE : Real.exp (-(g * K₀) * imaginaryTrace2 τ / M ^ 2) ≤ ∏ i, ‖θ i‖ := by
    calc Real.exp (-(g * K₀) * imaginaryTrace2 τ / M ^ 2)
        = ∏ _i : Fin g, Real.exp (-K₀ * imaginaryTrace2 τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ i, ‖θ i‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
          rw [hθ]
          exact hUniformBound5 M τ hτ (v i) (hv1 i)
  have hPl : P = Matrix.of fun i j => ∑ c, l i c * weightedThetaSeries2 {j} M τ 0 c := by
    ext i j
    rw [hP, Matrix.of_apply, Matrix.of_apply, hTauAux12 i {j} τ hτ.1 0]
  have hDetLe : ‖P.det‖ ≤ ‖gradientThetaDet M τ‖ := by
    rw [hPl]
    exact ArithmeticCore.HeightUnderFieldExtension.norm_det_mix_le_sup_det l hl fun c j => weightedThetaSeries2 {j} M τ 0 c
  have hBNearOne : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) :=
    fun i j => (hBA i j).trans (inv_reduction_constant_le i)
  have hDetBound := ArithmeticCore.HeightUnderFieldExtension.half_det_le_of_close_entries 1 B (fun i j => by
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]) (by simp) hBNearOne
  rw [Matrix.det_one, norm_one] at hDetBound
  refine le_trans ?_ hDetLe
  rw [hDetFactor, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc 1 / 2 * ((M : ℝ)⁻¹) ^ g * Real.exp (-(g * K₀) * imaginaryTrace2 τ / M ^ 2)
      = Real.exp (-(g * K₀) * imaginaryTrace2 τ / M ^ 2) * (((M : ℝ)⁻¹) ^ g * (1 / 2)) := by ring
    _ ≤ (∏ i, ‖θ i‖) * (((M : ℝ)⁻¹) ^ g * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left hDetBound (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)


theorem theta_constant_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → UniformThetaEstimates g c (M / 2) → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ → ∀ s : ThetaCharacteristic g M,
        ∃ a, sameCharacteristicParity a s ∧ C * Real.exp (-K * imaginaryTrace2 τ / M ^ 2) ≤ ‖thetaConstant M τ a‖ := by
  classical
  obtain ⟨K₀, hK₀, hUniformBound5⟩ := exists_exp_lower_bound_thetaTerm g hc
  refine ⟨K₀, hK₀, fun M hM hA h2 => ⟨1 / 2, by norm_num, fun τ hτ s => ?_⟩⟩
  obtain ⟨N, rfl⟩ := h2
  have hR : RealTranslateThetaLowerBound g c N := by
    have h := (hA g le_rfl).2
    rwa [Nat.mul_div_cancel_left N two_pos] at h
  have hNPos : 0 < N := by omega
  have hNPosReal : (0 : ℝ) < N := by exact_mod_cast hNPos
  obtain ⟨v, hWitness⟩ : ∃ v : Fin g → ℕ, v = fun j => (s.1 j : ℕ) % 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin g → ℕ, e = fun j => (s.2 j : ℕ) % 2 := ⟨_, rfl⟩
  have hvLeOne : ∀ j, v j ≤ 1 := fun j => by rw [hWitness]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  have heLeOne : ∀ j, e j ≤ 1 := fun j => by rw [he]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  let a : (Fin g → Fin N) → ThetaCharacteristic g (2 * N) := fun b =>
    (fun j => ⟨v j, by have := hvLeOne j; omega⟩, fun j => ⟨e j + 2 * b j, by have := heLeOne j; have := (b j).isLt; omega⟩)
  have hCompat : ∀ b, sameCharacteristicParity (a b) s := fun b j => by
    constructor
    · show v j % 2 = _
      rw [hWitness]
      exact Nat.mod_mod _ _
    · show (e j + 2 * (b j : ℕ)) % 2 = _
      rw [he]
      dsimp only
      omega
  obtain ⟨u, hu⟩ : ∃ u : Fin g → ℝ, u = fun j => ((v j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin g → ℝ, r = fun j => ((e j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  have hScaledLe : ∀ j, |(N : ℝ) * u j| ≤ 1 := fun j => by
    have h1 : ((v j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hvLeOne j
    have h : (N : ℝ) * u j = (v j : ℝ) / 2 := by
      rw [hu]
      push_cast
      field_simp
    rw [h, abs_of_nonneg (by positivity)]
    linarith
  have hdom := hR τ hτ u r hScaledLe
  have hThetaLower : Real.exp (-K₀ * imaginaryTrace2 τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ ‖thetaExpTerm τ 0 u‖ := by
    have h := hUniformBound5 (2 * N) τ hτ (fun j => (v j : ℤ)) fun j => by
      have := hvLeOne j
      rw [abs_le]
      constructor <;> omega
    have hu' : (fun j => (((v j : ℤ) : ℝ)) / ((2 * N : ℕ) : ℝ)) = u := by
      rw [hu]
      funext j
      simp
    rwa [hu'] at h
  have hShiftSum : ∀ b : Fin g → Fin N, weightedShiftedThetaSum 0 τ u (fun j => (r j : ℂ) + ((b j : ℕ) : ℂ) / N) =
      thetaConstant (2 * N) τ (a b) := fun b => by
    rw [thetaConstant, theta_eq_weightedTheta_zero, weightedThetaSeries2]
    congr 1
    funext j
    show (r j : ℂ) + ((b j : ℕ) : ℂ) / N = (0 : Fin g → ℂ) j + (((e j + 2 * (b j : ℕ) : ℕ)) : ℂ) / ((2 * N : ℕ) : ℂ)
    rw [hr, Pi.zero_apply, zero_add]
    push_cast
    field_simp
  have hnorm : ∀ b : Fin g → Fin N,
      ‖exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / N))‖ = 1 := fun b => by
    have h : -(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / N) =
        ((-(2 * Real.pi * ∑ j, u j * ((b j : ℕ) : ℝ) / N) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [h, norm_exp_ofReal_mul_I]
  have hNormLe : ‖weightedCosetThetaSum 0 N τ u fun j => (r j : ℂ)‖ ≤
      ((N : ℝ) ^ g)⁻¹ * ∑ b : Fin g → Fin N, ‖thetaConstant (2 * N) τ (a b)‖ := by
    rw [thetaDeriv_eq_average_translates 0 hNPos hτ.1, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (by positivity)
    rw [norm_mul, hnorm b, one_mul, hShiftSum b]
  have hsum : ∑ _b : Fin g → Fin N, ‖weightedCosetThetaSum 0 N τ u fun j => (r j : ℂ)‖ ≤
      ∑ b : Fin g → Fin N, ‖thetaConstant (2 * N) τ (a b)‖ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact (le_inv_mul_iff₀ (by positivity)).mp hNormLe
  obtain ⟨b, -, hb⟩ := Finset.exists_le_of_sum_le ⟨fun _ => ⟨0, hNPos⟩, Finset.mem_univ _⟩ hsum
  refine ⟨a b, hCompat b, ?_⟩
  calc 1 / 2 * Real.exp (-K₀ * imaginaryTrace2 τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ 1 / 2 * ‖thetaExpTerm τ 0 u‖ :=
        mul_le_mul_of_nonneg_left hThetaLower (by norm_num)
    _ ≤ ‖weightedCosetThetaSum 0 N τ u fun j => (r j : ℂ)‖ := by linarith
    _ ≤ ‖thetaConstant (2 * N) τ (a b)‖ := hb


theorem theta_frame_lower_bound_eventually (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ →
        C * Real.exp (-K * imaginaryTrace2 τ / M ^ 2) ≤ ‖gradientThetaDet M τ‖ := by
  obtain ⟨K, hK, h⟩ := theta_frame_lower_bound g hc
  obtain ⟨M₀, hThreshold7⟩ := eventually_theta_estimates g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    h M (le_trans (le_max_right _ _) hM) (hThreshold7 M (le_trans (le_max_left _ _) hM))⟩

theorem theta_constant_lower_bound_eventually (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ → ∀ s : ThetaCharacteristic g M,
        ∃ a, sameCharacteristicParity a s ∧ C * Real.exp (-K * imaginaryTrace2 τ / M ^ 2) ≤ ‖thetaConstant M τ a‖ := by
  obtain ⟨K, hK, h⟩ := theta_constant_lower_bound g hc
  obtain ⟨M₀, hThreshold7⟩ := eventually_theta_estimates g hc
  exact ⟨2 * M₀ + 2, K, hK, fun M hM h2 => h M (by omega) (hThreshold7 _ (by omega)) h2⟩

end ArithmeticCore.AbelianHeights2
