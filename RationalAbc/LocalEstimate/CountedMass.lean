import RationalAbc.LocalEstimate.UniformBoxes

/-!
# From the mass of one cell to a count of cells

The local argument counts weighted lattice points and multiplies by
the length of one cell. Here the cell length is a nonnegative real ℓ.
Its approximation to the reference density, after multiplication
by the grid weights, is the only input about the lift.

For the lower estimate, rounding down covers the cut simplex. For
the upper estimate, whole cells may protrude across both cutoffs by
the number of coordinates. The strip is wide enough that the growth
estimate absorbs both shifts at once.
-/

open MeasureTheory

noncomputable section

namespace RationalAbcReading.LocalEstimate.BoxParameters

variable {B : Type} [Fintype B] {P : BoxParameters} {j : B → ℕ} {κ : ℝ}

-- Project 11 · P.M06566 · lines 50–56 · adapted
theorem IsGood.tolerance_le_one (h : P.IsGood j κ) : P.ε ≤ 1 := by
  have pos : 0 ≤ Fintype.card B * P.ε := mul_nonneg (Nat.cast_nonneg _) h.ε_pos.le
  linarith [h.ε_small]

theorem IsGood.width_lower_bound (h : P.IsGood j κ) : 8 ≤ P.Δ := by
  nlinarith [h.width_lower, h.tolerance_le_one, h.width_pos]

-- Project 11 · P.M19465 · lines 24–25 · adapted
theorem IsGood.cutMass_mono (h : P.IsGood j κ) (τ : B → ℝ) {c c' N₁ N₂ : ℝ}
    (hc : c ≤ c') (hN : N₁ ≤ N₂) : P.cutMass τ c N₁ ≤ P.cutMass τ c' N₂ :=
  mul_le_mul_of_nonneg_left (volume_cutSimplex_mono hc hN) h.r_pos.le

-- Project 11 · P.M19465 · lines 61–73 · adapted
theorem IsGood.cutMass_le_count (h : P.IsGood j κ) {w τ : B → ℝ} {ℓ C₀ : ℝ}
    (hw : ∀ β, 1 ≤ w β) (hℓ : 0 ≤ ℓ)
    (approx : |(∏ β, w β) * ℓ - P.r| ≤ |C₀| * P.ε * P.r)
    (hτ : ∀ β, 0 ≤ τ β) (c : ℝ) :
    P.cutMass τ c P.N ≤ (latticePoints w τ c P.N).ncard * ℓ +
      2 * |C₀| * P.ε * P.retainedMass j κ := by
  have count := mul_le_mul_of_nonneg_right (scaled_volume_le_latticePoints hw hτ c P.N) hℓ
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 approx).1
    (measureReal_nonneg (μ := volume) (s := cutSimplex τ c P.N))
  have bound := mul_le_mul_of_nonneg_left (h.cut_le_twice_mass τ c)
    (mul_nonneg (abs_nonneg C₀) h.ε_pos.le)
  unfold cutMass at *
  linarith

-- Project 11 · P.M19465 · lines 75–95 · adapted
-- The two cutoffs c and c' can differ. It suffices that adding the
-- rounding error at c stays within the allowed enlargement at c'.
theorem exists_count_upper_bound (B : Type) [Fintype B] (C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : BoxParameters} {j : B → ℕ} {κ : ℝ}, P.IsGood j κ →
      ∀ {w : B → ℝ} {ℓ : ℝ}, (∀ β, 1 ≤ w β) → 0 ≤ ℓ →
      |(∏ β, w β) * ℓ - P.r| ≤ |C₀| * P.ε * P.r →
      ∀ (τ : B → ℝ) (c c' : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
        c + Fintype.card B ≤ c' + 4 * Fintype.card B * P.Δ →
        (latticePoints w τ c P.N).ncard * ℓ ≤ P.cutMass τ c' P.N + C * P.ε * P.retainedMass j κ := by
  obtain ⟨C, hC, growth⟩ := exists_cut_growth_constant B
  refine ⟨C + |C₀| * (2 + C), by positivity, ?_⟩
  intro P j κ h w ℓ hw hℓ approx τ c c' hτ hlarge hc
  have hε := h.ε_pos
  have hl := h.mass_pos
  have count := mul_le_mul_of_nonneg_right (latticePoints_le_scaled_volume hw hτ c P.N) hℓ
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 approx).2 (measureReal_nonneg (μ := volume)
    (s := cutSimplex τ (c + Fintype.card B) (P.N + Fintype.card B)))
  have wide : (Fintype.card B : ℝ) * 1 ≤ Fintype.card B * (4 * P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [h.width_lower_bound]) (Nat.cast_nonneg _)
  have shifted := (h.cutMass_mono τ hc (N₁ := P.N + Fintype.card B) (by linarith)).trans
    (growth h τ c' hτ hlarge)
  have small : C * P.ε * P.retainedMass j κ ≤ C * 1 * P.retainedMass j κ := by
    gcongr
    exact h.tolerance_le_one
  have bound : P.cutMass τ (c + Fintype.card B) (P.N + Fintype.card B) ≤ (2 + C) * P.retainedMass j κ := by
    linarith [h.cut_le_twice_mass τ c']
  have scaled := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold cutMass at *
  linarith

-- Project 11 · P.M19465 · lines 34–39 and 61–95 · adapted
-- At the same cutoff, the shifted estimate always applies. Combine
-- both directions with the error from replacing the density by r.
theorem exists_count_probability_bound (B : Type) [Fintype B] (C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : BoxParameters} {j : B → ℕ} {κ : ℝ}, P.IsGood j κ →
      ∀ {w τ : B → ℝ} {ℓ : ℝ}, (∀ β, 1 ≤ w β) → 0 ≤ ℓ →
      |(∏ β, w β) * ℓ - P.r| ≤ |C₀| * P.ε * P.r →
      (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) → ∀ c : ℝ,
        |(latticePoints w τ c P.N).ncard * ℓ -
          (gaussianPairs j κ).real (P.secondCylinder (cutSimplex τ c P.N))| ≤
            C * P.ε * P.retainedMass j κ := by
  obtain ⟨C, hC, upper⟩ := exists_count_upper_bound B C₀
  refine ⟨max C (2 * |C₀|) + 20 * Fintype.card B, by positivity, ?_⟩
  intro P j κ h w τ ℓ hw hℓ approx hτ hlarge c
  have wide : (Fintype.card B : ℝ) * 1 ≤ Fintype.card B * (4 * P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [h.width_lower_bound]) (Nat.cast_nonneg _)
  have hi := upper h hw hℓ approx τ c c hτ hlarge (by linarith)
  have lo := h.cutMass_le_count hw hℓ approx (fun β => (hτ β).1) c
  have hu := mul_le_mul_of_nonneg_right (le_max_left C (2 * |C₀|)) (mul_pos h.ε_pos h.mass_pos).le
  have hl := mul_le_mul_of_nonneg_right (le_max_right C (2 * |C₀|)) (mul_pos h.ε_pos h.mass_pos).le
  obtain ⟨low, high⟩ := abs_le.1 (h.cut_error τ c)
  apply abs_le.2
  constructor <;> linarith

end RationalAbcReading.LocalEstimate.BoxParameters
