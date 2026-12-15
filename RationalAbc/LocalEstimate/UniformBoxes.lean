import RationalAbc.LocalEstimate.FlatBoxes
import RationalAbc.LocalEstimate.Choice

/-!
# A lower bound on the probability of the retained region

Start where all pair sums are at least A and every z is nonnegative.
Removing the outer tail leaves the second-coordinate cylinder over a
simplex. The flatness estimate compares its probability with the
reference mass r times the volume of that simplex.

First choose a tolerance to fit a prescribed error budget. The center,
mass lower bound and minimum scale can then be chosen independently of
the scale σ and the natural number p ≥ σ³ used in the application.
-/

open MeasureTheory

noncomputable section

namespace RationalAbcReading.LocalEstimate

variable {B : Type} [Fintype B]

namespace BoxParameters

variable {P : BoxParameters} {j : B → ℕ} {κ : ℝ}

-- Project 11 · P.M06566 · lines 50–57 · adapted
theorem IsGood.width_pos (h : P.IsGood j κ) : 0 < P.Δ :=
  pos_of_mul_pos_left (by linarith [h.width_lower]) h.ε_pos.le

theorem IsGood.N_pos (h : P.IsGood j κ) : 0 < P.N :=
  pos_of_mul_pos_left (by linarith [h.width_eq, h.width_pos]) h.ε_pos.le

-- Project 11 · P.M06566 · lines 70–82 · adapted
-- The strict upper bounds come from removing a closed tail.
theorem retained_eq_cylinder (P : BoxParameters) :
    P.outerRegion \ P.outerTail = P.secondCylinder (simplex B P.N) := by
  ext ω
  simp only [outerTail, outerRegion, secondCylinder, strip, simplex, cutSimplex, Set.mem_sdiff,
    Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have hexclude := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => hexclude (.inl ⟨β, h⟩)⟩,
      fun β => (hM β).2, not_le.1 fun h => hexclude (.inr h)⟩
  · rintro ⟨hstrip, hx, hN⟩
    refine ⟨fun β => ⟨(hstrip β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (hstrip β).2.not_ge h
    · exact hN.not_ge h

-- Project 11 · P.M06566 · lines 83–91 · adapted
-- Work directly with the law of the Gaussian pairs. The geometric
-- realization of this probability as a relative length is separate.
def retainedMass (P : BoxParameters) (j : B → ℕ) (κ : ℝ) : ℝ :=
  (gaussianPairs j κ).real (P.outerRegion \ P.outerTail)

theorem IsGood.mass_error (h : P.IsGood j κ) :
    |P.retainedMass j κ - P.r * volume.real (simplex B P.N)| ≤
      10 * Fintype.card B * P.ε * (P.r * volume.real (simplex B P.N)) := by
  rw [retainedMass, retained_eq_cylinder]
  refine h.second_flat _ (measurableSet_cutSimplex _ _ _) fun x hx β =>
    ⟨(cutSimplex_coord_bounds _ _ _ x hx β).1, ?_⟩
  linarith [(cutSimplex_coord_bounds _ _ _ x hx β).2, h.N_pos]

-- Project 11 · P.M06566 · lines 92–106 · adapted
theorem IsGood.reference_le_twice_mass (h : P.IsGood j κ) :
    P.r * volume.real (simplex B P.N) ≤ 2 * P.retainedMass j κ := by
  have lower := (abs_le.1 h.mass_error).1
  have pos := (mul_pos h.r_pos (volume_simplex_pos (B := B) h.N_pos)).le
  have small : 10 * Fintype.card B * P.ε ≤ 1 / 2 := by linarith [h.ε_small, h.ε_pos]
  linarith [mul_le_mul_of_nonneg_right small pos]

theorem IsGood.mass_pos (h : P.IsGood j κ) : 0 < P.retainedMass j κ := by
  linarith [h.reference_le_twice_mass, mul_pos h.r_pos (volume_simplex_pos (B := B) h.N_pos)]

theorem IsGood.cube_le_twice_mass (h : P.IsGood j κ) :
    P.r * P.Δ ^ Fintype.card B ≤ 2 * P.retainedMass j κ := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (cube_le_volume_simplex h.N_pos)) h.r_pos.le).trans
    h.reference_le_twice_mass
  rcases Nat.eq_zero_or_pos (Fintype.card B) with hb | hb
  · rw [hb, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ h.width_pos.le ?_ _
    have small : P.ε * Fintype.card B ≤ 1 := by
      nlinarith [h.ε_small, h.ε_pos, Nat.cast_nonneg (α := ℝ) (Fintype.card B)]
    rw [le_div_iff₀ (Nat.cast_pos.2 hb), h.width_eq]
    nlinarith [h.N_pos]

-- Project 11 · P.M92652 · lines 63–66 · adapted
theorem IsGood.total_width_le (h : P.IsGood j κ) :
    Fintype.card B * P.Δ ≤ P.N / 100 := by
  rw [h.width_eq]
  have small : 100 * (Fintype.card B * P.ε) ≤ 1 := by linarith [h.ε_small, h.ε_pos]
  linarith [mul_le_mul_of_nonneg_right small h.N_pos.le]

-- Project 11 · P.M19465 · lines 15–39 · adapted
-- Compare each cut with the whole simplex to express the error in
-- units of the same retained mass, even when the cut has zero volume.
def cutMass (P : BoxParameters) (τ : B → ℝ) (c N : ℝ) : ℝ :=
  P.r * volume.real (cutSimplex τ c N)

theorem IsGood.cut_le_twice_mass (h : P.IsGood j κ) (τ : B → ℝ) (c : ℝ) :
    P.cutMass τ c P.N ≤ 2 * P.retainedMass j κ := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volume_cutSimplex_ne_top _ _ _))
    h.r_pos.le) h.reference_le_twice_mass
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩

theorem IsGood.cut_error (h : P.IsGood j κ) (τ : B → ℝ) (c : ℝ) :
    |(gaussianPairs j κ).real (P.secondCylinder (cutSimplex τ c P.N)) - P.cutMass τ c P.N| ≤
      20 * Fintype.card B * P.ε * P.retainedMass j κ := by
  have flat := h.second_flat _ (measurableSet_cutSimplex τ c P.N) fun x hx β =>
    ⟨(cutSimplex_coord_bounds τ c _ x hx β).1, by linarith [(cutSimplex_coord_bounds τ c _ x hx β).2, h.N_pos]⟩
  have pos : 0 ≤ 10 * Fintype.card B * P.ε := mul_nonneg (by positivity) h.ε_pos.le
  exact flat.trans ((mul_le_mul_of_nonneg_left (h.cut_le_twice_mass τ c) pos).trans_eq (by ring))

-- Project 11 · P.M19465 · lines 41–56 · adapted
-- Enlarge both cutoffs by the same amount. The growth constant only
-- depends on the set of coordinates and works for all the boxes.
theorem exists_cut_growth_constant (B : Type) [Fintype B] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : BoxParameters} {j : B → ℕ} {κ : ℝ}, P.IsGood j κ →
      ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
        P.cutMass τ (c + 4 * Fintype.card B * P.Δ) (P.N + 4 * Fintype.card B * P.Δ) ≤
          P.cutMass τ c P.N + C * P.ε * P.retainedMass j κ := by
  obtain ⟨C, hC, growth⟩ := exists_simplex_growth_constant B
  refine ⟨8 * Fintype.card B * C, by positivity, ?_⟩
  intro P j κ h τ c hτ hlarge
  have hΔ := h.width_pos
  have hε := h.ε_pos
  have bound := (growth P.N (4 * Fintype.card B * P.Δ) h.N_pos (by positivity)
    (by linarith [h.total_width_le, h.N_pos])).2 τ c hτ hlarge
  have ratio : 4 * Fintype.card B * P.Δ / P.N = 4 * Fintype.card B * P.ε := by
    rw [h.width_eq, div_eq_iff h.N_pos.ne']
    ring
  rw [ratio] at bound
  have hvol := mul_le_mul_of_nonneg_left bound h.r_pos.le
  have href := mul_le_mul_of_nonneg_left h.reference_le_twice_mass
    (show 0 ≤ C * (4 * Fintype.card B * P.ε) by positivity)
  unfold cutMass
  linarith

end BoxParameters

-- Project 11 · P.M21260 · lines 23–28
theorem eventually_below_cube {ρ a : ℝ} :
    ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

-- Project 11 · P.M21260 · lines 69–92 and 99–105 · adapted
-- Callers use k to bound the sum of two word sizes. Here k ≥ 0. The
-- same choice of ε controls every error of the form C · k · ε.
theorem exists_uniform_boxes (j : B → ℕ) {C k ε₀ η : ℝ}
    (hC : 0 ≤ C) (hk : 0 ≤ k) (hε₀ : 0 < ε₀) (hη : 0 < η) :
    ∃ (s : LocalParameters) (v σ₀ : ℝ), s.ε ≤ ε₀ ∧ C * k * s.ε ≤ η ∧ 0 < v ∧
      ∀ (σ : ℝ) (p : ℕ), σ₀ ≤ σ → σ ^ 3 ≤ p →
        ∃ P : BoxParameters, P.A = s.A * σ ∧ P.N = s.N * σ ∧ P.ε = s.ε ∧
          P.IsGood j (σ ^ 2) ∧ P.R + P.Δ + 3 ≤ p ∧ p ≠ 2 ∧ v ≤ P.retainedMass j (σ ^ 2) := by
  set b : ℝ := (Fintype.card B : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1)))
  have εpos : 0 < ε := by positivity
  have small : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have error : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hv, par⟩ := exists_flat_boxes j εpos small
  obtain ⟨σ₁, hcut⟩ := eventually_below_cube (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, min_le_left _ _, error, by positivity, ?_⟩
  intro σ p hσ hp
  obtain ⟨P, hPA, hPN, hPR, hPε, good, hvol⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hcut σ ((le_max_right _ _).trans hσ)
  refine ⟨P, hPA, hPN, hPε, good, ?_, ?_, ?_⟩
  · rw [hPR, good.width_eq, hPε, hPN, ← mul_assoc ε]
    exact cut.trans hp
  · rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  · linarith [good.reference_le_twice_mass]

end RationalAbcReading.LocalEstimate
