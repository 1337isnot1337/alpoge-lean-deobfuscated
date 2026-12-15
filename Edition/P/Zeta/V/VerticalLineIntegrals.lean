/- Reading edition
Proves continuity and vertical-line integrability of the transforms, an inversion identity
against exponential integrals, and that the difference of two vertical integrals around
the pole at one recovers the residue.
-/

module

public import P.Zeta.C.CorrelationFourierInversion
public import P.Zeta.L.LaplaceEntireness

@[expose] public section

namespace ZetaTheory.ExplicitFormula

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace VerticalIntegrals

theorem exists_abs_le_of_bounded_variation_on {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ}
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) : ∃ M : ℝ, ∀ u ∈ Set.Icc 0 T, |F u| ≤ M := by
  refine ⟨|F 0| + (eVariationOn F (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
  have h0 : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have h1 := eVariationOn.edist_le F hu h0
  have h2 : dist (F u) (F 0) ≤ (eVariationOn F (Set.Icc 0 T)).toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono hbv h1
  rw [Real.dist_eq] at h2
  have := abs_sub_abs_le_abs_sub (F u) (F 0)
  linarith

theorem continuous_truncatedLaplace {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (τ : G) :
    Continuous (truncatedLaplace T (F τ)) := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_bounded_variation_on hT.le (hF τ).2.1
  exact (laplace_differentiable hT.le (hF τ).1 hM).continuous

theorem continuous_transform {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G) :
    Continuous (twistedCorrelationTransform T F σ) := by
  unfold twistedCorrelationTransform
  exact continuous_finsetSum _ fun τ _ =>
    (continuous_truncatedLaplace hT hF _).mul ((continuous_truncatedLaplace hT hF _).comp continuous_neg)

theorem integrable_on_vertical_line {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G) (c : ℝ) :
    Integrable (fun t : ℝ => twistedCorrelationTransform T F σ (c + t * I)) := by
  choose decayConst2 hDecay3 using fun τ => laplace_decay_on_strip hT (hF τ).1 (hF τ).2.1 (-|c|) |c|
  set S : ℝ := ∑ τ : G, decayConst2 (σ * τ) * decayConst2 τ with hS
  have hP : ∀ t : ℝ, ‖twistedCorrelationTransform T F σ (c + t * I)‖ ≤ S / (1 + |t|) ^ 2 := by
    intro t
    unfold twistedCorrelationTransform
    rw [hS, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    rw [norm_mul]
    have h1 := hDecay3 (σ * τ) c t (neg_abs_le c) (le_abs_self c)
    have h2 := hDecay3 τ (-c) (-t) (neg_le_neg (le_abs_self c)) (neg_le_abs c)
    have hneg : -((c : ℂ) + t * I) = ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [← hneg, abs_neg] at h2
    calc ‖truncatedLaplace T (F (σ * τ)) (c + t * I)‖ * ‖truncatedLaplace T (F τ) (-(c + t * I))‖
        ≤ decayConst2 (σ * τ) / (1 + |t|) * (decayConst2 τ / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = decayConst2 (σ * τ) * decayConst2 τ / (1 + |t|) ^ 2 := by field_simp
  have hg : Integrable (fun t : ℝ => |S| * (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul _
  refine hg.mono' ((continuous_transform hT hF σ).comp
    (by fun_prop : Continuous fun t : ℝ => (c : ℂ) + t * I)).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  have hx : 0 < 1 + |t| := by positivity
  calc ‖twistedCorrelationTransform T F σ (c + t * I)‖ ≤ S / (1 + |t|) ^ 2 := hP t
    _ ≤ |S| / (1 + |t|) ^ 2 := div_le_div_of_nonneg_right (le_abs_self S) (by positivity)
    _ ≤ |S| * (1 + t ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg S)
        apply inv_anti₀ (by positivity)
        nlinarith [abs_nonneg t, sq_abs t]

theorem vertical_integral_mul_exp_integral {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G) (c a : ℝ)
    {S : Set ℝ} (hExpIntegrable : IntegrableOn (fun y : ℝ => cexp (-(a : ℂ) * y)) S) :
    Integrable (fun t : ℝ =>
      twistedCorrelationTransform T F σ (c + t * I) * ∫ y in S, cexp (-((a + t * I) * y))) ∧
    IntegrableOn (fun y : ℝ => (shiftedCorrelation T F σ y : ℂ) * cexp (((c : ℂ) - a) * y)) S ∧
    ∫ t : ℝ, twistedCorrelationTransform T F σ (c + t * I) * ∫ y in S, cexp (-((a + t * I) * y)) =
      2 * Real.pi * ∫ y in S, (shiftedCorrelation T F σ y : ℂ) * cexp (((c : ℂ) - a) * y) := by
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hPi := integrable_on_vertical_line hT hF σ c
  have hcont : Continuous (fun z : ℝ × ℝ =>
      twistedCorrelationTransform T F σ (c + z.1 * I) * cexp (-((a + z.1 * I) * z.2))) :=
    ((continuous_transform hT hF σ).comp (by fun_prop)).mul (by fun_prop)
  have hint : Integrable (fun z : ℝ × ℝ =>
      twistedCorrelationTransform T F σ (c + z.1 * I) * cexp (-((a + z.1 * I) * z.2)))
      (volume.prod (volume.restrict S)) := by
    have hg := (Integrable.norm hPi).mul_prod (Integrable.norm hExpIntegrable)
    refine hg.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    show ‖twistedCorrelationTransform T F σ (c + z.1 * I) * cexp (-((a + z.1 * I) * z.2))‖ ≤
      ‖twistedCorrelationTransform T F σ (c + z.1 * I)‖ * ‖cexp (-(a : ℂ) * z.2)‖
    rw [norm_mul]
    apply le_of_eq
    congr 1
    rw [Complex.norm_exp, Complex.norm_exp]
    congr 1
    simp
  have hIntegralEq : ∀ y : ℝ, ∫ t : ℝ, twistedCorrelationTransform T F σ (c + t * I) * cexp (-((a + t * I) * y)) =
      2 * Real.pi * ((shiftedCorrelation T F σ y : ℂ) * cexp (((c : ℂ) - a) * y)) := by
    intro y
    have hsplit : ∀ t : ℝ, twistedCorrelationTransform T F σ (c + t * I) * cexp (-((a + t * I) * y)) =
        cexp (((c : ℂ) - a) * y) * (twistedCorrelationTransform T F σ (c + t * I) * cexp (-((c + t * I) * y))) := by
      intro t
      rw [show (-(((a : ℂ) + t * I) * y) : ℂ) = ((c : ℂ) - a) * y + -(((c : ℂ) + t * I) * y) by ring,
        Complex.exp_add]
      ring
    have hX : ∫ t : ℝ, twistedCorrelationTransform T F σ (c + t * I) * cexp (-((c + t * I) * y)) =
        2 * Real.pi * (shiftedCorrelation T F σ y : ℂ) := by
      rw [← correlation_inversion_formula hT hF σ c y, ← mul_assoc, mul_one_div_cancel hπ, one_mul]
    calc ∫ t : ℝ, twistedCorrelationTransform T F σ (c + t * I) * cexp (-((a + t * I) * y))
        = ∫ t : ℝ, cexp (((c : ℂ) - a) * y) *
            (twistedCorrelationTransform T F σ (c + t * I) * cexp (-((c + t * I) * y))) :=
          integral_congr_ae (ae_of_all _ hsplit)
      _ = cexp (((c : ℂ) - a) * y) *
            ∫ t : ℝ, twistedCorrelationTransform T F σ (c + t * I) * cexp (-((c + t * I) * y)) :=
          integral_const_mul _ _
      _ = 2 * Real.pi * ((shiftedCorrelation T F σ y : ℂ) * cexp (((c : ℂ) - a) * y)) := by rw [hX]; ring
  have hL : ∀ t : ℝ, twistedCorrelationTransform T F σ (c + t * I) * ∫ y in S, cexp (-((a + t * I) * y)) =
      ∫ y in S, twistedCorrelationTransform T F σ (c + t * I) * cexp (-((a + t * I) * y)) :=
    fun t => (integral_const_mul _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · exact hint.integral_prod_left.congr (ae_of_all _ fun t => (hL t).symm)
  · refine (hint.integral_prod_right.const_mul (1 / (2 * (Real.pi : ℂ)))).congr
      (ae_of_all _ fun y => ?_)
    show 1 / (2 * (Real.pi : ℂ)) *
        ∫ t : ℝ, twistedCorrelationTransform T F σ (c + t * I) * cexp (-((a + t * I) * y)) = _
    rw [hIntegralEq y, ← mul_assoc, one_div_mul_cancel hπ, one_mul]
  · calc ∫ t : ℝ, twistedCorrelationTransform T F σ (c + t * I) * ∫ y in S, cexp (-((a + t * I) * y))
        = ∫ t : ℝ, ∫ y in S, twistedCorrelationTransform T F σ (c + t * I) * cexp (-((a + t * I) * y)) :=
          integral_congr_ae (ae_of_all _ hL)
      _ = ∫ y in S, ∫ t : ℝ, twistedCorrelationTransform T F σ (c + t * I) * cexp (-((a + t * I) * y)) :=
          integral_integral_swap (f := fun (t : ℝ) (y : ℝ) =>
            twistedCorrelationTransform T F σ (c + t * I) * cexp (-((a + t * I) * y))) hint
      _ = ∫ y in S, 2 * Real.pi * ((shiftedCorrelation T F σ y : ℂ) * cexp (((c : ℂ) - a) * y)) :=
          integral_congr_ae (ae_of_all _ hIntegralEq)
      _ = _ := integral_const_mul _ _

end VerticalIntegrals

open VerticalIntegrals in
theorem vertical_difference_eq_residue {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G)
    {b c0 c1 : ℝ} (h0 : c0 < 1) (h1 : 1 < c1) :
    Integrable (fun t : ℝ => twistedCorrelationTransform T F σ (c1 - b + t * I) / (c1 - 1 + t * I)) ∧
    Integrable (fun t : ℝ => twistedCorrelationTransform T F σ (c0 - b + t * I) / (c0 - 1 + t * I)) ∧
    1 / (2 * Real.pi) * (∫ t : ℝ, twistedCorrelationTransform T F σ (c1 - b + t * I) / (c1 - 1 + t * I)) -
      1 / (2 * Real.pi) * (∫ t : ℝ, twistedCorrelationTransform T F σ (c0 - b + t * I) / (c0 - 1 + t * I)) =
      twistedCorrelationTransform T F σ (1 - b) := by
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hR : ∀ t : ℝ, ∫ y in Set.Ioi (0:ℝ), cexp (-((((c1 - 1 : ℝ) : ℂ) + t * I) * y)) =
      1 / (((c1 - 1 : ℝ) : ℂ) + t * I) := by
    intro t
    have hReEq7 : (-(((c1 - 1 : ℝ) : ℂ) + t * I)).re = -(c1 - 1) := by simp
    have hReEq4 : (-(((c1 - 1 : ℝ) : ℂ) + t * I)).re < 0 := by rw [hReEq7]; linarith
    simp_rw [← neg_mul]
    rw [integral_exp_mul_complex_Ioi hReEq4 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      neg_div_neg_eq]
  have hL : ∀ t : ℝ, ∫ y in Set.Iic (0:ℝ), cexp (-((((c0 - 1 : ℝ) : ℂ) + t * I) * y)) =
      -(1 / (((c0 - 1 : ℝ) : ℂ) + t * I)) := by
    intro t
    have hReEq7 : (-(((c0 - 1 : ℝ) : ℂ) + t * I)).re = -(c0 - 1) := by simp
    have hReEq4 : 0 < (-(((c0 - 1 : ℝ) : ℂ) + t * I)).re := by rw [hReEq7]; linarith
    simp_rw [← neg_mul]
    rw [integral_exp_mul_complex_Iic hReEq4 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_div_neg_eq_neg_one_div]
  have hIntExpIoi : IntegrableOn (fun y : ℝ => cexp (-((c1 - 1 : ℝ) : ℂ) * y)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
  have hIntExpIic : IntegrableOn (fun y : ℝ => cexp (-((c0 - 1 : ℝ) : ℂ) * y)) (Set.Iic 0) :=
    integrableOn_exp_mul_complex_Iic (by simp; linarith) 0
  obtain ⟨iR, hRightCond, hRightEq⟩ := vertical_integral_mul_exp_integral hT hF σ (c1 - b) (c1 - 1) hIntExpIoi
  obtain ⟨iL, hLeftCond, eL⟩ := vertical_integral_mul_exp_integral hT hF σ (c0 - b) (c0 - 1) hIntExpIic
  have hSubRightEq : ((c1 - b : ℝ) : ℂ) - ((c1 - 1 : ℝ) : ℂ) = 1 - b := by push_cast; ring
  have hSubLeftEq : ((c0 - b : ℝ) : ℂ) - ((c0 - 1 : ℝ) : ℂ) = 1 - b := by push_cast; ring
  rw [hSubRightEq] at hRightCond hRightEq
  rw [hSubLeftEq] at hLeftCond eL
  have hIntegrandEq : (fun t : ℝ => twistedCorrelationTransform T F σ (c1 - b + t * I) / (c1 - 1 + t * I)) =
      fun t : ℝ => twistedCorrelationTransform T F σ (((c1 - b : ℝ) : ℂ) + t * I) *
        ∫ y in Set.Ioi (0:ℝ), cexp (-((((c1 - 1 : ℝ) : ℂ) + t * I) * y)) := by
    funext t
    rw [hR t]
    push_cast
    ring
  have fL : (fun t : ℝ => twistedCorrelationTransform T F σ (c0 - b + t * I) / (c0 - 1 + t * I)) =
      fun t : ℝ => -(twistedCorrelationTransform T F σ (((c0 - b : ℝ) : ℂ) + t * I) *
        ∫ y in Set.Iic (0:ℝ), cexp (-((((c0 - 1 : ℝ) : ℂ) + t * I) * y))) := by
    funext t
    rw [hL t]
    push_cast
    ring
  have h2 : ∀ X : ℂ, 1 / (2 * (Real.pi : ℂ)) * (2 * Real.pi * X) = X := fun X => by
    rw [← mul_assoc, one_div_mul_cancel hπ, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hIntegrandEq]
    exact iR
  · rw [fL]
    exact iL.neg
  · rw [hIntegrandEq, fL, integral_neg, hRightEq, eL, ← integral_correlation_exp_eq_transform hT hF σ (1 - b),
      ← intervalIntegral.integral_Iic_add_Ioi hLeftCond hRightCond, mul_neg, h2, h2]
    ring

end ZetaTheory.ExplicitFormula
