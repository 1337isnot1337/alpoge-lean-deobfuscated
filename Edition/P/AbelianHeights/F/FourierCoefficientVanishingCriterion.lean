/- Reading edition
Proves that a degree-d theta-type form is zero when all transformed Fourier coefficients
of frequency at most C(d+1) vanish, giving existential, explicit and eventual versions of
the constant.
-/

module
public import P.AbelianHeights.F.FourierVanishingOrderLinearBounds
public import P.AbelianHeights.T.ThetaModularFormPeakNormalization
public import P.AbelianHeights.F.FourierCoefficientVanishing
public import P.AbelianHeights.D.DerivedThetaFourierExpansions
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private theorem admissible_expansion_of_mem_homogeneous {M d : ℕ} (hM : 0 < M) {G : SiegelChartAlgebra g}
    (hG : G ∈ boundedDegreeSpan2 g M d) : hasAdmissibleFourierExpansion ⊤ M G ∧ isHomogeneousInScale d G := by
  induction hG using Submodule.span_induction with
  | mem F hF =>
    exact ⟨(adjoin_has_fourier_expansion hM (minimal_algebra_le_generated g M hF.1)).mono le_top, hF.2⟩
  | zero =>
    exact ⟨by simpa using constant_has_fourier_expansion (g := g) (L := ⊤) M (Subfield.zero_mem _),
      is_homogeneous_in_scale_zero d⟩
  | add F G _ _ hF hG => exact ⟨hF.1.add hG.1, hF.2.add hG.2⟩
  | smul a F _ hF => exact ⟨hF.1.smul (Subfield.mem_top a), hF.2.smul a⟩

private theorem eq_zero_of_coefficient_vanishing_aux {g M : ℕ} {c C : ℝ} (hL : IsAdmissibleThetaLevel g c M) (hCNonneg : 0 ≤ C)
    (hC₁ : ∀ (H : SiegelChartAlgebra g) (B e : ℕ) (S : ℝ) (x₀ : siegelChartOpen g), hasAdmissibleFourierExpansion ⊤ M H →
      (∀ d m, frequencyTrace m < B → fourierCoeffFunctional M d m H = 0) → x₀.1 none = 1 →
      IsReducedSiegel c (symmetricMatrixOfCoordinates x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (thetaGenerator M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : lineThroughChart (fun p => x₀.1 (some p)) s ∈ siegelChartOpen g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (thetaGenerator M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1))
    (d : ℕ) (F : SiegelChartAlgebra g) (hF : F ∈ boundedDegreeSpan2 g M d)
    (hFrequencyBound : ∀ (Γ : ThetaChartTransformation g M) (G : SiegelChartAlgebra g), G ∈ boundedDegreeSpan2 g M d → Γ.comap7 G = F →
      ∀ m, (frequencyTrace m : ℝ) ≤ C * (d + 1) → fourierCoeffFunctional M d m G = 0) : F = 0 := by
  have hsup := exists_normalized_peak_point hL
  have hMPos10 : 0 < M := hL.scaled_adjoint_product_nonneg
  by_contra hF0
  obtain ⟨Γ, G, x₀, S, hG, hΓ, hx1, hS, hBound, hLowerAt, hUpperBound28⟩ := hsup d F hF hF0
  obtain ⟨hG1, hG2⟩ := admissible_expansion_of_mem_homogeneous hMPos10 hG
  have hx : 0 ≤ C * ((d : ℝ) + 1) := mul_nonneg hCNonneg (by positivity)
  have hCount : ∀ d' m, frequencyTrace m < ((⌊C * ((d : ℝ) + 1)⌋₊ + 1 : ℕ) : ℤ) →
      fourierCoeffFunctional M d' m G = 0 := by
    intro d' m hm
    rcases eq_or_ne d' d with rfl | hd
    · refine hFrequencyBound Γ G hG hΓ m ?_
      have hle : frequencyTrace m ≤ (⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) := by
        push_cast at hm
        omega
      calc (frequencyTrace m : ℝ) ≤ ((⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) : ℝ) := by exact_mod_cast hle
        _ = (⌊C * ((d' : ℝ) + 1)⌋₊ : ℝ) := by push_cast; rfl
        _ ≤ C * ((d' : ℝ) + 1) := Nat.floor_le hx
    · exact fourier_coeff_eq_zero_of_other_degree hMPos10 hG1 hG2 hd m
  have hB := hC₁ G _ d S x₀ hG1 hCount hx1 hS hBound hLowerAt fun s hs => hUpperBound28 _
  have hlt := Nat.lt_floor_add_one (C * ((d : ℝ) + 1))
  push_cast at hB
  linarith

theorem exists_vanishing_frequency_bound {g M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) : ∃ C : ℝ,
    ∀ (d : ℕ) (F : SiegelChartAlgebra g), F ∈ boundedDegreeSpan2 g M d →
      (∀ (Γ : ThetaChartTransformation g M) (G : SiegelChartAlgebra g), G ∈ boundedDegreeSpan2 g M d → Γ.comap7 G = F →
        ∀ m, (frequencyTrace m : ℝ) ≤ C * (d + 1) → fourierCoeffFunctional M d m G = 0) → F = 0 := by
  obtain ⟨C₁, hC₁⟩ := exists_vanishing_order_linear_bound hL.pos3 hL.scaled_adjoint_product_nonneg hL.theta_estimates
  refine ⟨max C₁ 0, eq_zero_of_coefficient_vanishing_aux hL (le_max_right _ _) fun H B e S x₀ hH hB hx₀ hS hSBound hLowerAt hUpperBound28 => ?_⟩
  exact (hC₁ H B e S x₀ hH hB hx₀ hS hSBound hLowerAt hUpperBound28).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem eq_zero_of_explicit_vanishing {g M : ℕ} (hL : IsAdmissibleThetaLevel g (1 / reductionDenominatorBound g) M) (d : ℕ) (F : SiegelChartAlgebra g)
    (hF : F ∈ boundedDegreeSpan2 g M d)
    (h : ∀ (Γ : ThetaChartTransformation g M) (G : SiegelChartAlgebra g), G ∈ boundedDegreeSpan2 g M d → Γ.comap7 G = F →
      ∀ m, frequencyTrace m ≤ (vanishingOrderSlopeBound g M : ℤ) * (d + 1) → fourierCoeffFunctional M d m G = 0) : F = 0 :=
  eq_zero_of_coefficient_vanishing_aux hL (Nat.cast_nonneg _) (vanishing_order_le_nat_bound hL.scaled_adjoint_product_nonneg hL.theta_estimates) d F hF
    fun Γ G hG hΓ m hm => h Γ G hG hΓ m (by exact_mod_cast hm)

theorem eventual_vanishing_frequency_bound (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∃ C : ℝ,
    ∀ (d : ℕ) (F : SiegelChartAlgebra g), F ∈ boundedDegreeSpan2 g M d →
      (∀ (Γ : ThetaChartTransformation g M) (G : SiegelChartAlgebra g), G ∈ boundedDegreeSpan2 g M d → Γ.comap7 G = F →
        ∀ m, (frequencyTrace m : ℝ) ≤ C * (d + 1) → fourierCoeffFunctional M d m G = 0) → F = 0 := by
  obtain ⟨c, M₀, hL⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hM hMPos10 h4 => exists_vanishing_frequency_bound (hL M hM hMPos10 h4)⟩

end ArithmeticCore.AbelianHeights2
