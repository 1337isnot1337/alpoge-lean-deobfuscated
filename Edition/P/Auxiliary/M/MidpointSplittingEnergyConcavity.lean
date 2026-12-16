/- Reading edition
Splits a grid-bounded filtration into evenHalf and oddHalf with additive integrals and
adjustedFiltrationDegree. Under BoxDefectLowerBound C with 0 < δ ≤ r * δ and 0 ≤ Λ,
parallelogram norm bounds give an approximate midpoint energy bound on ExtendedGridPoint.
-/

module

public import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
public import P.Auxiliary.C.ConeGenerationAndReduction
public import P.Auxiliary.F.FiltrationTruncationGeometry

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace MidpointSplitting

section Lattice
variable {L : Type} [CompleteValuedLattice L] {δ : ℝ}

def evenHalf (hδ : 0 < δ) (w : Filtration2 L) : Filtration2 L := ((1 / 2 : ℝ≥0) • w).discretize δ 0 hδ
def oddHalf (hδ : 0 < δ) (w : Filtration2 L) : Filtration2 L := (((1 / 2 : ℝ≥0) • w).translate2 (δ / 2)).discretize δ 0 hδ

theorem evenHalf_step (hδ : 0 < δ) (w : Filtration2 L) (a : ℝ) :
    (evenHalf hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [evenHalf, Filtration2.step_discretize, Filtration2.smul_step_of_ne_zero (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem oddHalf_step (hδ : 0 < δ) (w : Filtration2 L) (a : ℝ) :
    (oddHalf hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [oddHalf, Filtration2.step_discretize, Filtration2.step_translate, Filtration2.smul_step_of_ne_zero (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem ceil_mul_div (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]

theorem bounded_of_step_formula (hδ : 0 < δ) {r : ℕ} {w y : Filtration2 L} (hw : GridBounded w δ (r * δ + r * δ)) {j : ℤ} (h₀ : 0 ≤ j)
    (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) : GridBounded y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => by rw [hy, hy, mul_comm δ, ceil_mul_div hδ], ?_, fun a ha => ?_⟩
  · rw [hy, show -(r * δ) = ((-r : ℤ) : ℝ) * δ by push_cast; ring, ceil_mul_div hδ, eq_top_iff, ← hw.2.1]
    refine w.anti ?_
    push_cast
    nlinarith
  · have lt : (r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rw [lt_div_iff₀ hδ]; exact_mod_cast ha)
    have le : (r : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast lt
    rw [hy]
    refine hw.2.2 _ ?_
    push_cast
    nlinarith

theorem evenHalf_bounded (hδ : 0 < δ) {r : ℕ} {w : Filtration2 L} (hw : GridBounded w δ (r * δ + r * δ)) :
    GridBounded (evenHalf hδ w) δ (r * δ) :=
  bounded_of_step_formula hδ hw le_rfl zero_le_one fun a => by rw [evenHalf_step, sub_zero]

theorem oddHalf_bounded (hδ : 0 < δ) {r : ℕ} {w : Filtration2 L} (hw : GridBounded w δ (r * δ + r * δ)) :
    GridBounded (oddHalf hδ w) δ (r * δ) :=
  bounded_of_step_formula hδ hw zero_le_one le_rfl (oddHalf_step hδ w)

theorem sum_even_add_sum_odd (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ)) (fun i => i % 2 = 0)]
  congr 1
  · refine Finset.sum_bij' (fun i _ => 2 * i) (fun i _ => i / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega
  · refine Finset.sum_bij' (fun i _ => 2 * i - 1) (fun i _ => (i + 1) / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega

theorem integral_evenHalf_add_oddHalf (hδ : 0 < δ) {r : ℕ} {w : Filtration2 L} (hw : GridBounded w δ (r * δ + r * δ)) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((evenHalf hδ w).step a)) + ∫ a, χ ((oddHalf hδ w).step a) = ∫ a, χ (w.step a) := by
  rw [(evenHalf_bounded hδ hw).integral_eq_sum hδ χ h₀ h₁ le_rfl, (oddHalf_bounded hδ hw).integral_eq_sum hδ χ h₀ h₁ le_rfl,
    hw.integral_eq_sum hδ χ h₀ h₁ (r := 2 * r) (by push_cast; linarith), ← mul_add,
    ← sum_even_add_sum_odd (fun i => χ (w.step (i * δ))) r]
  simp only [evenHalf_step, oddHalf_step, ceil_mul_div hδ]

theorem half_box_eq_mid (y z : Filtration2 L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]

variable (hm : mass2 L = 1)
include hm

theorem norm_truncation_discretize_le (hδ : 0 < δ) (x : Filtration2 L) : norm2 (x.discretize δ 0 hδ).centerByFirstMoment ≤ norm2 x.centerByFirstMoment + δ := by
  have hFiltrationBound := (Filtration2.dist_centerByFirstMoment_le hm _ _).trans (Filtration2.dist_discretize_le (θ := 0) hδ x)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at hFiltrationBound
  linarith [dist_triangle (x.discretize δ 0 hδ).centerByFirstMoment x.centerByFirstMoment 0, show norm2 x.centerByFirstMoment = dist x.centerByFirstMoment 0 from rfl,
    show norm2 (x.discretize δ 0 hδ).centerByFirstMoment = dist (x.discretize δ 0 hδ).centerByFirstMoment 0 from rfl]

theorem norm_centerByFirstMoment_le_of_grid {y : Filtration2 L} {R : ℝ} (hR : 0 ≤ R) (hy : GridBounded y δ R) : norm2 y.centerByFirstMoment ≤ R := by
  have := Filtration2.norm_sq_le_of_step_bounds hy.2.1 hy.2.2
  rw [hm, mul_one] at this
  exact (Filtration2.norm_centerByFirstMoment_le hm y).trans (abs_le_of_sq_le_sq' this hR).2

theorem sq_norm_le_parallelogram {y z u : Filtration2 L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) (hy : GridBounded y δ R) (hz : GridBounded z δ R)
    (hu : norm2 u.centerByFirstMoment ≤ norm2 (mid y z).centerByFirstMoment + δ) :
    norm2 u.centerByFirstMoment ^ 2 ≤ (norm2 y.centerByFirstMoment ^ 2 + norm2 z.centerByFirstMoment ^ 2) / 2 - dist y.centerByFirstMoment z.centerByFirstMoment ^ 2 / 4 + 3 * R * δ := by
  have hRNonneg : 0 ≤ R := hδ.le.trans hR
  have cn := Filtration2.normOf_centerByFirstMoment_mid_sq_le hm y z
  have ry := pow_le_pow_left₀ (normOf_nonneg _) (norm_centerByFirstMoment_le_of_grid hm hRNonneg hy) 2
  have hNormSqLe := pow_le_pow_left₀ (normOf_nonneg _) (norm_centerByFirstMoment_le_of_grid hm hRNonneg hz) 2
  have hMidNormLe : norm2 (mid y z).centerByFirstMoment ≤ R :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (dist y.centerByFirstMoment z.centerByFirstMoment)]) hRNonneg).2
  have := pow_le_pow_left₀ (normOf_nonneg _) hu 2
  nlinarith

theorem norm_evenHalf_box_le (hδ : 0 < δ) (y z : Filtration2 L) : norm2 (evenHalf hδ (y ⊞₂ z)).centerByFirstMoment ≤ norm2 (mid y z).centerByFirstMoment + δ := by
  rw [evenHalf, half_box_eq_mid]; exact norm_truncation_discretize_le hm hδ _

theorem norm_oddHalf_box_le (hδ : 0 < δ) (y z : Filtration2 L) : norm2 (oddHalf hδ (y ⊞₂ z)).centerByFirstMoment ≤ norm2 (mid y z).centerByFirstMoment + δ := by
  rw [oddHalf, half_box_eq_mid, ← Filtration2.centerByFirstMoment_translate hm (mid y z) (δ / 2)]; exact norm_truncation_discretize_le hm hδ _
end Lattice

variable {A : ArithmeticModel} (d : DegreeTheory A) (ν : A.LocalPointData)

def ExtendedGridPoint (A : ArithmeticModel) (δ R : ℝ) : Set A.M.F := {y | A.isFiniteBasic y ∧ GridBounded y δ R}

def energy (Λ : ℝ) (y : A.M.F) : ℝ := -d.adjustedFiltrationDegree ν y - Λ / 2 * norm2 y.centerByFirstMoment ^ 2

theorem mass_eq_one (A : ArithmeticModel) : mass2 (A.M.Sub Unit) = 1 := A.mass

theorem evenHalf_isFiniteBasic {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (hFiniteBasic3 : A.isFiniteBasic w) : A.isFiniteBasic (evenHalf hδ w) :=
  (hFiniteBasic3.smul _).discretize 0 hδ

theorem oddHalf_isFiniteBasic {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (hFiniteBasic3 : A.isFiniteBasic w) : A.isFiniteBasic (oddHalf hδ w) :=
  ((hFiniteBasic3.smul _).translate2 _).discretize 0 hδ

theorem height_evenHalf_add_oddHalf {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (hFiniteBasic3 : A.isFiniteBasic w) (hw : GridBounded w δ (r * δ + r * δ)) :
    d.adjustedFiltrationDegree ν (evenHalf hδ w) + d.adjustedFiltrationDegree ν (oddHalf hδ w) = d.adjustedFiltrationDegree ν w := by
  rw [d.adjustedD_eq_neg_integral ν hFiniteBasic3, d.adjustedD_eq_neg_integral ν (evenHalf_isFiniteBasic hδ hFiniteBasic3), d.adjustedD_eq_neg_integral ν (oddHalf_isFiniteBasic hδ hFiniteBasic3),
    ← integral_evenHalf_add_oddHalf hδ hw (d.adjustedSubspaceDegree ν) (d.adjustedDegree_bot ν) (d.adjustedDegree_top ν), neg_add]

theorem exists_midpoint_energy_bound {C δ Λ : ℝ} (hC : d.BoxDefectLowerBound C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ} (hr : δ ≤ r * δ)
    {y z : A.M.F} (hy : y ∈ ExtendedGridPoint A δ (r * δ)) (hz : z ∈ ExtendedGridPoint A δ (r * δ)) :
    ∃ u ∈ ExtendedGridPoint A δ (r * δ), (energy d ν Λ y + energy d ν Λ z) / 2 + Λ * dist y.centerByFirstMoment z.centerByFirstMoment ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ energy d ν Λ u := by
  have hFiniteBasic3 := hy.1.box hz.1
  have hw := GridBounded.box hδ hy.2 hz.2
  have box := d.adjustedD_boxplus_le ν hC hδ hr hy.1 hz.1 hy.2 hz.2
  have hAdjustedDSplit := height_evenHalf_add_oddHalf d ν hδ hFiniteBasic3 hw
  have even := mul_le_mul_of_nonneg_left
    (sq_norm_le_parallelogram (mass_eq_one A) hδ hr hy.2 hz.2 (norm_evenHalf_box_le (mass_eq_one A) hδ y z)) hΛ
  have odd := mul_le_mul_of_nonneg_left
    (sq_norm_le_parallelogram (mass_eq_one A) hδ hr hy.2 hz.2 (norm_oddHalf_box_le (mass_eq_one A) hδ y z)) hΛ
  rcases le_total (d.adjustedFiltrationDegree ν (evenHalf hδ (y ⊞₂ z))) (d.adjustedFiltrationDegree ν (oddHalf hδ (y ⊞₂ z))) with le | le
  · refine ⟨_, ⟨evenHalf_isFiniteBasic hδ hFiniteBasic3, evenHalf_bounded hδ hw⟩, ?_⟩
    simp only [energy]
    linarith
  · refine ⟨_, ⟨oddHalf_isFiniteBasic hδ hFiniteBasic3, oddHalf_bounded hδ hw⟩, ?_⟩
    simp only [energy]
    linarith

end MidpointSplitting
end AuxiliaryTheory
