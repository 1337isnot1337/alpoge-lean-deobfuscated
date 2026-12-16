/- Reading edition
Compares Gaussian mass of weighted simplex regions with lattice point counts times block
dimensions under general position, giving monotonicity, perturbation bounds and two-sided
estimates used for threshold subspaces.
-/

module

public import P.CoordinateModels.F.FixedCellsAndThresholdMeasures
import P.CoordinateModels.L.LatticePointCountingInSimplex

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AffineWeightedSystem dep)

def weightedVolume (τ : WittPolynomials.CoordIndex dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (weightedSimplex τ c N')
def left_independent_input_proof (τ : WittPolynomials.CoordIndex dep → ℝ) (c : ℝ) : ℝ :=
  (weightedSimplexIndices (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def LaurentPoly (τ : WittPolynomials.CoordIndex dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem epsilon_le_one : S.P.ε ≤ 1 := by
  exact LatticePointCounting.epsilon_le_one S
theorem region_mass_mono (τ : WittPolynomials.CoordIndex dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) :
    weightedVolume S τ c N₁ ≤ weightedVolume S τ c' N₂ := by
  exact mul_le_mul_of_nonneg_left (weightedSimplex_volume_mono hc hN) S.ok.r_pos.le
theorem base_region_mass_le : S.P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ≤ 2 * S.X.relativeMass S.P := by
  exact LatticePointCounting.base_volume_mass_le_two_rel S
theorem weighted_volume_le_twice_bound (τ : WittPolynomials.CoordIndex dep → ℝ) (c : ℝ) : weightedVolume S τ c S.P.N ≤ 2 * S.X.relativeMass S.P := by
  exact (mul_le_mul_of_nonneg_left (measureReal_mono
    (show weightedSimplex τ c S.P.N ⊆ simplex _ S.P.N from fun x hx => ⟨hx.1, hx.2.1, by simp⟩)
    (volume_weightedSimplex_ne_top _ _ _)) S.ok.r_pos.le).trans (base_region_mass_le S)

theorem measure_real_near_const_density (τ : WittPolynomials.CoordIndex dep → ℝ) (c : ℝ) :
    |(coordinateFamily (coordLevel dep) S.κ).real (S.P.secondCoordSlice (weightedSimplex τ c S.P.N)) - weightedVolume S τ c S.P.N| ≤
    20 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε * S.X.relativeMass S.P := by
  refine (S.ok.hBoxMeasLo _ (measurableSet_weightedSimplex τ c S.P.N) fun x hx β => ⟨(weightedSimplex_coord_bounds _ _ _ x hx β).1, by
    linarith [(weightedSimplex_coord_bounds _ _ _ x hx β).2, S.N_pos]⟩).trans ?_
  have := mul_le_mul_of_nonneg_left (weighted_volume_le_twice_bound S τ c)
    (by positivity [S.ok.ε_pos] : (0 : ℝ) ≤ 10 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε)
  rw [weightedVolume] at this
  linarith

theorem exists_enlarged_region_mass_le (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : AffineWeightedSystem dep) (τ : WittPolynomials.CoordIndex dep → ℝ) (c : ℝ), LaurentPoly τ →
    weightedVolume S τ (c + 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) ≤
      weightedVolume S τ c S.P.N + C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C, hC, hWitness⟩ := exists_simplex_expansion_bound (WittPolynomials.CoordIndex dep)
  refine ⟨8 * Fintype.card (WittPolynomials.CoordIndex dep) * C, by positivity, fun S τ c hτ => ?_⟩
  set b := (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ)
  have hN := S.N_pos
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hε := S.ok.ε_pos
  have h := (hWitness S.P.N (4 * b * S.P.Δ) hN (by rw [S.ok.delta_eq_eps_mul_N]; positivity) (by
    rw [S.ok.delta_eq_eps_mul_N]; nlinarith [mul_le_mul_of_nonneg_right (LatticePointCounting.card_mul_epsilon_le_hundredth S) hN.le])).2
      τ c hτ.1 hτ.2
  rw [show 4 * b * S.P.Δ / S.P.N = 4 * b * S.P.ε by rw [S.ok.delta_eq_eps_mul_N]; field_simp] at h
  have h1 := mul_le_mul_of_nonneg_left h S.ok.r_pos.le
  have h3 := mul_le_mul_of_nonneg_left (base_region_mass_le S) (by positivity : 0 ≤ C * (4 * b * S.P.ε))
  simp only [weightedVolume]
  linarith

variable {S} {t : WittPolynomials.CoordIndex dep → ℕ} {C₀ : ℝ}
theorem abs_dim_scale_sub_rate_le (h : S.GeneralPosition2 t C₀) : |S.degreeScale * size2 (S.leadingCoefficientSpace t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r := by
  exact h.mass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) S.ok.ε_pos.le) S.ok.r_pos.le)

theorem region_mass_le_count_mul_dim (h : S.GeneralPosition2 t C₀) {τ : WittPolynomials.CoordIndex dep → ℝ} (hτ : LaurentPoly τ) (c : ℝ) :
    weightedVolume S τ c S.P.N ≤ left_independent_input_proof S τ c * size2 (S.leadingCoefficientSpace t) + 2 * |C₀| * S.P.ε * S.X.relativeMass S.P := by
  have h1 : S.degreeScale * volume.real (weightedSimplex τ c S.P.N) ≤ left_independent_input_proof S τ c :=
    scaled_volume_le_ncard_points (LatticePointCounting.one_le_prime_pow S) (fun β => (hτ.1 β).1) c S.P.N
  have h2 := (abs_le.1 (abs_dim_scale_sub_rate_le h)).1
  have h3 : S.P.r * volume.real (weightedSimplex τ c S.P.N) ≤ 2 * S.X.relativeMass S.P := weighted_volume_le_twice_bound S τ c
  have hWitness : 0 ≤ volume.real (weightedSimplex τ c S.P.N) := measureReal_nonneg
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  have h5 := mul_le_mul_of_nonneg_left h1 (dim_nonneg (S.leadingCoefficientSpace t))
  have h6 := mul_le_mul_of_nonneg_right
    (by linarith : S.P.r ≤ S.degreeScale * size2 (S.leadingCoefficientSpace t) + |C₀| * S.P.ε * S.P.r) hWitness
  rw [weightedVolume]
  linarith

theorem exists_count_mul_dim_le_mass (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : AffineWeightedSystem dep) t, S.GeneralPosition2 t C₀ →
    ∀ (τ : WittPolynomials.CoordIndex dep → ℝ) (c c' : ℝ), LaurentPoly τ →
      c + Fintype.card (WittPolynomials.CoordIndex dep) ≤
        c' + 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ →
      left_independent_input_proof S τ c * size2 (S.leadingCoefficientSpace t) ≤ weightedVolume S τ c' S.P.N + C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C, hC, hl⟩ := exists_enlarged_region_mass_le dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hcc => ?_⟩
  set b := (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ)
  have hV : 0 ≤ volume.real (weightedSimplex τ (c + b) (S.P.N + b)) := measureReal_nonneg
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hΔ : 1 ≤ S.P.Δ := by nlinarith [S.ok.hundred_le_lam, epsilon_le_one S, S.ok.ε_pos]
  have h1 : left_independent_input_proof S τ c ≤ S.degreeScale * volume.real (weightedSimplex τ (c + b) (S.P.N + b)) :=
    ncard_points_le_scaled_volume (LatticePointCounting.one_le_prime_pow S) hτ.1 c S.P.N
  have h2 := mul_le_mul_of_nonneg_right (abs_le.1 (abs_dim_scale_sub_rate_le h)).2 hV
  have h3 : S.P.r * volume.real (weightedSimplex τ (c + b) (S.P.N + b)) ≤
      weightedVolume S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) :=
    region_mass_mono S τ hcc (by nlinarith [mul_le_mul_of_nonneg_left hΔ hb, hb])
  have hk : 0 ≤ |C₀| * S.P.ε := mul_nonneg (abs_nonneg _) S.ok.ε_pos.le
  have h4 := hl S τ c' hτ
  have h5 := mul_le_mul_of_nonneg_left h3 hk
  have h6 := mul_le_mul_of_nonneg_left (show weightedVolume S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) ≤
    (2 + C) * S.X.relativeMass S.P by nlinarith [weighted_volume_le_twice_bound S τ c', mul_nonneg hC S.relativeMass_pos.le, epsilon_le_one S]) hk
  linarith [mul_le_mul_of_nonneg_right h1 (dim_nonneg (S.leadingCoefficientSpace t))]

variable (S)
theorem mem_period_points_zero_iff (ω : ι → ℝ) (c : ℝ) (a : WittPolynomials.WittMultiIndex dep) :
    a ∈ weightedSimplexIndices (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      WittPolynomials.dualIndexWeight S.p 1 a < S.P.N ∧ WittPolynomials.dualIndexWeight S.p ω a ≤ c := by
  rw [weighted_degree_eq_sum, weighted_degree_eq_sum]
  simp only [weightedSimplexIndices, weightedSimplex, Set.mem_ofPred_eq, Pi.one_apply, one_mul]
  exact ⟨fun h => h.2, fun h => ⟨fun β => by positivity, h⟩⟩

theorem dim_tensor_eq_finrank_mul (t : WittPolynomials.CoordIndex dep → ℕ)
    (b : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)) :
    size2 (S.partner t b) = Module.finrank (PrimeFieldClosure2 S.p) b * size2 (S.leadingCoefficientSpace t) := by
  rw [AffineWeightedSystem.partner, dim_tensor_span, LinearEquiv.finrank_map_eq]

theorem partner_mono (t : WittPolynomials.CoordIndex dep → ℕ)
    {b b' : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)} (h : b ≤ b') :
    S.partner t b ≤ S.partner t b' := by
  exact vectorTimesRow_le_iff.2 fun v hWitness => vectorTimesRow_le_iff.1 le_rfl v (Submodule.map_mono h hWitness)

theorem weighted_dual_mono (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') :
    S.translatedWeightAnnihilator z T θ ≤ S.translatedWeightAnnihilator z T θ' := by
  rw [AffineWeightedSystem.translatedWeightAnnihilator, AffineWeightedSystem.translatedWeightAnnihilator, ← S.h.dist.projMap2 _ S.size_le_prime, ← S.h.dist.projMap2 _ S.size_le_prime]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a ha => le_trans ha h))

theorem finrank_weighted_dual_eq_count (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (PrimeFieldClosure2 S.p) (S.translatedWeightAnnihilator z T θ) : ℝ) = left_independent_input_proof S (fun β => ratIndicator (coordinatesOverSlots dep T) β) θ := by
  rw [AffineWeightedSystem.translatedWeightAnnihilator, WittPolynomials.finrank_annihilator_vanishing, left_independent_input_proof]
  simp_rw [rat_indicator_eq_indicator_weight]
  congr 2
  ext a
  exact (mem_period_points_zero_iff S (WittPolynomials.indicatorWeight2 T) θ a).symm

theorem card_le_finrank_add_count (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (LayeredIndex S.p dep S.P.N) : ℝ) ≤
    Module.finrank (PrimeFieldClosure2 S.p) (S.lowerWeightAnnihilator ω γ) + left_independent_input_proof S (fun β => ω β.1.1) γ := by
  have hw := LatticePointCounting.one_le_prime_pow S
  rw [S.card_layeredIndex_eq_ncard_points, AffineWeightedSystem.lowerWeightAnnihilator, WittPolynomials.finrank_annihilator_weight_lt, left_independent_input_proof, ← Nat.cast_add, Nat.cast_le]
  refine (Set.ncard_le_ncard (fun a ha => ?_) (((finite_weighted_region_indices hw 0 0 S.P.N).subset
    fun a ha => LatticePointCounting.mem_period_points_zero_iff.2 ha.1).union (finite_weighted_region_indices hw _ γ S.P.N))).trans
    (Set.ncard_union_le _ _)
  have h1 := LatticePointCounting.mem_period_points_zero_iff.1 ha
  exact (le_total γ _).imp (⟨h1, ·⟩) fun h => (mem_period_points_zero_iff S (fun l => (ω l : ℝ)) γ a).2 ⟨h1, h⟩

theorem admissible_indicator_of_nonempty {T : Finset ι} (h : (coordinatesOverSlots dep T).Nonempty) :
    LaurentPoly fun β => (ratIndicator (coordinatesOverSlots dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  exact ⟨fun β' => by by_cases hb : β' ∈ coordinatesOverSlots dep T <;> simp [ratIndicator, hb], β, by norm_num [ratIndicator, hβ]⟩

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison
