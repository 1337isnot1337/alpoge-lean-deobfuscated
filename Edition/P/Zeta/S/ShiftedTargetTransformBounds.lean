/- Reading edition
Bounds target transforms using three shifted weight transforms, proves quadratic decay
estimates, and controls the absolute spectral weights uniformly against three shifted
kernels.
-/

module

public import P.Zeta.R.ReciprocalWeightFourierTransform
public import P.Zeta.U.UniformWeightedSpectralIntegrals

@[expose] public section

namespace ZetaTheory.SpectralPositivity

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem norm_target_transform_le_shift_sum {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T : ℝ}
    (hu0 : 0 < u0) (hT : 0 ≤ T) (τ : G) (t : ℝ) :
    ‖truncFourier T (target γ ψ u0 T τ) t‖ ≤
      ‖weightTransform u0 T t‖ + ‖weightTransform u0 T (t + γ)‖ + ‖weightTransform u0 T (t - γ)‖ := by
  rw [target_transform_eq_shift_sum γ ψ hu0 hT]
  have h1 : ‖ψ τ / 2 * weightTransform u0 T (t + γ)‖ ≤ ‖weightTransform u0 T (t + γ)‖ := by
    have e : ‖ψ τ / 2 * weightTransform u0 T (t + γ)‖ = ‖ψ τ‖ / 2 * ‖weightTransform u0 T (t + γ)‖ := by
      simp [norm_mul, norm_div]
    rw [e]
    nlinarith [hψ τ, norm_nonneg (weightTransform u0 T (t + γ)), norm_nonneg (ψ τ)]
  have h2 : ‖starRingEnd ℂ (ψ τ) / 2 * weightTransform u0 T (t - γ)‖ ≤ ‖weightTransform u0 T (t - γ)‖ := by
    have e : ‖starRingEnd ℂ (ψ τ) / 2 * weightTransform u0 T (t - γ)‖ =
        ‖ψ τ‖ / 2 * ‖weightTransform u0 T (t - γ)‖ := by
      simp [norm_mul, norm_div]
    rw [e]
    nlinarith [hψ τ, norm_nonneg (weightTransform u0 T (t - γ)), norm_nonneg (ψ τ)]
  have h3 := norm_add_le (weightTransform u0 T t + ψ τ / 2 * weightTransform u0 T (t + γ))
    (starRingEnd ℂ (ψ τ) / 2 * weightTransform u0 T (t - γ))
  have h4 := norm_add_le (weightTransform u0 T t) (ψ τ / 2 * weightTransform u0 T (t + γ))
  linarith

theorem sum_sq_target_transform_le {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T : ℝ}
    (hu0 : 0 < u0) (hT : 0 ≤ T) (t : ℝ) :
    ∑ τ : G, ‖truncFourier T (target γ ψ u0 T τ) t‖ ^ 2 ≤ 3 * Fintype.card G *
      (‖weightTransform u0 T t‖ ^ 2 + ‖weightTransform u0 T (t + γ)‖ ^ 2 + ‖weightTransform u0 T (t - γ)‖ ^ 2) := by
  have hτ : ∀ τ : G, ‖truncFourier T (target γ ψ u0 T τ) t‖ ^ 2 ≤ 3 *
      (‖weightTransform u0 T t‖ ^ 2 + ‖weightTransform u0 T (t + γ)‖ ^ 2 + ‖weightTransform u0 T (t - γ)‖ ^ 2) := by
    intro τ
    have h := norm_target_transform_le_shift_sum (γ := γ) hψ hu0 hT τ t
    have h0 := norm_nonneg (truncFourier T (target γ ψ u0 T τ) t)
    have hm := mul_self_le_mul_self h0 h
    nlinarith [sq_nonneg (‖weightTransform u0 T t‖ - ‖weightTransform u0 T (t + γ)‖),
      sq_nonneg (‖weightTransform u0 T t‖ - ‖weightTransform u0 T (t - γ)‖),
      sq_nonneg (‖weightTransform u0 T (t + γ)‖ - ‖weightTransform u0 T (t - γ)‖)]
  calc _ ≤ ∑ τ : G, 3 *
        (‖weightTransform u0 T t‖ ^ 2 + ‖weightTransform u0 T (t + γ)‖ ^ 2 + ‖weightTransform u0 T (t - γ)‖ ^ 2) :=
        Finset.sum_le_sum fun τ _ => hτ τ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem weightTransform_sq_decay {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) (ξ : ℝ) :
    ‖weightTransform u0 T ξ‖ ^ 2 ≤ 2 * (logScaleBound u0 T ^ 2 + 4) / (1 + ξ ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  have hn := norm_nonneg (weightTransform u0 T ξ)
  rcases le_or_gt |ξ| 1 with h | h
  · have h1 := norm_weightTransform_le_mass hu0 hT ξ
    have hXiSqLeOne : ξ ^ 2 ≤ 1 := by nlinarith [abs_nonneg ξ, sq_abs ξ]
    have hm := mul_self_le_mul_self hn h1
    nlinarith [mul_nonneg (sq_nonneg ‖weightTransform u0 T ξ‖) (sub_nonneg.2 hXiSqLeOne)]
  · have hpos : 0 < |ξ| := by linarith
    have hξ : ξ ≠ 0 := abs_pos.1 hpos
    have h1 := norm_weightTransform_le_two_div_abs         hu0 hT hξ
    have h2 : ‖weightTransform u0 T ξ‖ * |ξ| ≤ 2 := by rwa [le_div_iff₀ hpos] at h1
    have h3 : ‖weightTransform u0 T ξ‖ ^ 2 * ξ ^ 2 ≤ 4 := by
      rw [← sq_abs ξ]
      nlinarith [mul_self_le_mul_self (mul_nonneg hn hpos.le) h2]
    have hOneLeXiSq : 1 ≤ ξ ^ 2 := by nlinarith [sq_abs ξ]
    nlinarith [mul_nonneg (sq_nonneg ‖weightTransform u0 T ξ‖) (sub_nonneg.2 hOneLeXiSq),
      sq_nonneg (logScaleBound u0    T)]

theorem weightTransform_sq_decay_away {u0 T r ξ : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) (hr : 0 < r) (hr1 : r ≤ 1)
    (hξ : r ≤ |ξ|) : ‖weightTransform u0 T ξ‖ ^ 2 ≤ 8 / r ^ 2 / (1 + ξ ^ 2) := by
  rw [div_div, le_div_iff₀ (by positivity)]
  have hn := norm_nonneg (weightTransform u0 T ξ)
  have hpos : 0 < |ξ| := lt_of_lt_of_le hr hξ
  have h1 := norm_weightTransform_le_two_div_abs hu0 hT (abs_pos.1 hpos)
  have h2 : ‖weightTransform u0 T ξ‖ * |ξ| ≤ 2 := by rwa [le_div_iff₀ hpos] at h1
  have h3 : ‖weightTransform u0 T ξ‖ ^ 2 * ξ ^ 2 ≤ 4 := by
    rw [← sq_abs ξ]
    nlinarith [mul_self_le_mul_self (mul_nonneg hn hpos.le) h2]
  have hRSqLeXiSq : r ^ 2 ≤ ξ ^ 2 := by rw [← sq_abs ξ]; exact pow_le_pow_left₀ hr.le hξ 2
  have hRSqLeOne : r ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hRSqLeXiSq (sq_nonneg ‖weightTransform u0 T ξ‖),
    mul_le_mul_of_nonneg_left hRSqLeOne (mul_nonneg (sq_nonneg ‖weightTransform u0 T ξ‖) (sq_nonneg ξ))]

theorem norm_diagonal_le_sum_norm_mul_sum_sq (D : LogDerivDecomposition sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    ‖D.weightedGroupCorrelation T k F F t‖ ≤ (∑ σ : G, ‖D.coef σ k‖) * ∑ τ : G, ‖truncFourier T (F τ) t‖ ^ 2 := by
  unfold LogDerivDecomposition.weightedGroupCorrelation
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  obtain ⟨x, hx⟩ : ∃ x : G → ℝ, ∀ τ, x τ = ‖truncFourier T (F τ) t‖ := ⟨_, fun _ => rfl⟩
  have hSumSqMulLeftEq : ∑ τ : G, x (σ * τ) ^ 2 = ∑ τ : G, x τ ^ 2 :=
    Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)
  calc ∑ τ : G, ‖truncFourier T (F (σ * τ)) t * starRingEnd ℂ (truncFourier T (F τ) t)‖ =
        ∑ τ : G, x (σ * τ) * x τ := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [norm_mul, Complex.norm_conj, hx, hx]
    _ ≤ ∑ τ : G, (x (σ * τ) ^ 2 + x τ ^ 2) / 2 :=
        Finset.sum_le_sum fun τ _ => by nlinarith [sq_nonneg (x (σ * τ) - x τ)]
    _ = ∑ τ : G, ‖truncFourier T (F τ) t‖ ^ 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hSumSqMulLeftEq]
        simp only [hx]
        ring

theorem continuous_target_transform (γ : ℝ) (ψ : G → ℂ) {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T)
    (τ : G) : Continuous (truncFourier T (target γ ψ u0 T τ)) := by
  have h := continuous_weightTransform hu0 hT
  have e : truncFourier T (target γ ψ u0 T τ) = fun t => weightTransform u0 T t +
      ψ τ / 2 * weightTransform u0 T (t + γ) + starRingEnd ℂ (ψ τ) / 2 * weightTransform u0 T (t - γ) :=
    funext (target_transform_eq_shift_sum γ ψ hu0 hT τ)
  rw [e]
  exact (h.add (continuous_const.mul (h.comp (continuous_id.add continuous_const)))).add
    (continuous_const.mul (h.comp (continuous_id.sub continuous_const)))

theorem continuous_diagonal_of_continuous (D : LogDerivDecomposition sh) (T : ℝ) (k : D.idx) {F : G → ℝ → ℝ}
    (hF : ∀ τ, Continuous (truncFourier T (F τ))) : Continuous (fun t => D.weightedGroupCorrelation T k F F t) := by
  unfold LogDerivDecomposition.weightedGroupCorrelation
  exact continuous_finset_sum _ fun σ _ => continuous_const.mul
    (continuous_finset_sum _ fun τ _ => (hF (σ * τ)).mul (Complex.continuous_conj.comp (hF τ)))

theorem exists_uniform_shifted_weight_bound (D : LogDerivDecomposition sh) (γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : D.idx) (δ : ℝ),
    0 < δ → δ ≤ 1 → ∫⁻ t : ℝ, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| *
      (1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2))) ≤ ENNReal.ofReal C := by
  obtain ⟨C0, h0⟩ := exists_uniform_weight_integral_bound D 0
  obtain ⟨C1, h1⟩ := exists_uniform_weight_integral_bound D (-γ)
  obtain ⟨errorConst, h2⟩ := exists_uniform_weight_integral_bound D γ
  refine ⟨max C0 0 + max C1 0 + max errorConst 0, by positivity, fun k δ hδ hδ1 => ?_⟩
  have hw := continuous_spectral_weight D k hδ
  have hm : ∀ c : ℝ, Measurable fun t : ℝ => ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| / (1 + (t - c) ^ 2)) :=
    fun c => (hw.abs.div (by fun_prop) (fun t => by positivity)).measurable.ennreal_ofReal
  have e : (fun t : ℝ => ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| *
      (1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2)))) =
      fun t => ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| / (1 + (t - 0) ^ 2)) +
        ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| / (1 + (t - -γ) ^ 2)) +
        ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| / (1 + (t - γ) ^ 2)) := by
    funext t
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [sub_zero, sub_neg_eq_add]
    ring
  rw [e, lintegral_add_left (f := fun t => ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| / (1 + (t - 0) ^ 2)) +
      ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| / (1 + (t - -γ) ^ 2))) ((hm 0).add (hm (-γ))),
    lintegral_add_left (hm 0)]
  calc _ ≤ ENNReal.ofReal (max C0 0) + ENNReal.ofReal (max C1 0) + ENNReal.ofReal (max errorConst 0) := by
        gcongr
        · exact (h0 k δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        · exact (h1 k δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        · exact (h2 k δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

end ZetaTheory.SpectralPositivity
