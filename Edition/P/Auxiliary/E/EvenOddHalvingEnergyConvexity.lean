/- Reading edition
Splits a grid filtration into even and odd discretized halves preserving integrals and
degree sums, then derives a midpoint concavity estimate for a regularized energy on
bounded grid points.
-/

module

public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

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
def oddHalf (hδ : 0 < δ) (w : Filtration2 L) : Filtration2 L :=
  (((1 / 2 : ℝ≥0) • w).translate2 (δ / 2)).discretize δ 0 hδ

theorem evenHalf_step (hδ : 0 < δ) (w : Filtration2 L) (a : ℝ) :
    (evenHalf hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [evenHalf, Filtration2.step_discretize, Filtration2.smul_step_of_ne_zero (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem oddHalf_step (hδ : 0 < δ) (w : Filtration2 L) (a : ℝ) :
    (oddHalf hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [oddHalf, Filtration2.step_discretize, Filtration2.step_translate, Filtration2.smul_step_of_ne_zero (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem ceil_mul_div (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
theorem bounded_of_step_formula (hδ : 0 < δ) {r : ℕ} {w y : Filtration2 L} (hw : GridBounded w δ (r * δ + r * δ))
    {j : ℤ} (h₀ : 0 ≤ j) (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) :
    GridBounded y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy, hy, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hy, neg_div, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_neg, Int.floor_natCast]
    refine top_le_iff.1 (hw.2.1.ge.trans (w.anti ?_))
    push_cast
    nlinarith
  · rw [hy]
    have hc : (r : ℤ) + 1 ≤ ⌈a / δ⌉ := Int.lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])
    have hc' : (r : ℝ) + 1 ≤ (⌈a / δ⌉ : ℝ) := by exact_mod_cast hc
    refine hw.2.2 _ ?_
    push_cast
    nlinarith
theorem evenHalf_bounded (hδ : 0 < δ) {r : ℕ} {w : Filtration2 L} (hw : GridBounded w δ (r * δ + r * δ)) :
    GridBounded (evenHalf hδ w) δ (r * δ) :=
  bounded_of_step_formula hδ hw (j := 0) le_rfl zero_le_one fun a => by rw [evenHalf_step, sub_zero]
theorem oddHalf_bounded (hδ : 0 < δ) {r : ℕ} {w : Filtration2 L} (hw : GridBounded w δ (r * δ + r * δ)) :
    GridBounded (oddHalf hδ w) δ (r * δ) :=
  bounded_of_step_formula hδ hw (j := 1) zero_le_one le_rfl (oddHalf_step hδ w)
theorem sum_even_add_sum_odd (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : ℤ => Even i) f]
  congr 1
  · refine Finset.sum_nbij' (2 * ·) (· / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
  · refine Finset.sum_nbij' (2 * · - 1) ((· + 1) / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
theorem integral_evenHalf_add_oddHalf (hδ : 0 < δ) {r : ℕ} {w : Filtration2 L} (hw : GridBounded w δ (r * δ + r * δ))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((evenHalf hδ w).step a)) + ∫ a, χ ((oddHalf hδ w).step a) = ∫ a, χ (w.step a) := by
  have e := sum_even_add_sum_odd (fun i : ℤ => χ (w.step (i * δ))) r
  rw [(evenHalf_bounded hδ hw).integral_eq_sum hδ χ h₀ h₁ le_rfl,
    (oddHalf_bounded hδ hw).integral_eq_sum hδ χ h₀ h₁ le_rfl,
    hw.integral_eq_sum hδ χ h₀ h₁ (r := 2 * r) (le_of_eq (by push_cast; ring)), ← e, mul_add]
  congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [evenHalf_step, ceil_mul_div hδ]
  · rw [oddHalf_step, ceil_mul_div hδ]
theorem half_box_eq_mid (y z : Filtration2 L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul]
  norm_num
variable (hm : mass2 L = 1)
include hm

theorem norm_truncation_discretize_le (hδ : 0 < δ) (x : Filtration2 L) : norm2 (x.discretize δ 0 hδ).center2 ≤ norm2 x.center2 + δ := by
  have h₁ := Filtration2.dist_truncation_le hm (x.discretize δ 0 hδ) x
  have h₂ := Filtration2.dist_discretize_le hδ x (θ := 0)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at h₂
  have h₃ := dist_triangle (x.discretize δ 0 hδ).center2 x.center2 0
  simp only [norm2]
  linarith
theorem norm_truncation_le2 {y : Filtration2 L} {R : ℝ} (hR : 0 ≤ R) (hy : GridBounded y δ R) : norm2 y.center2 ≤ R :=
  (Filtration2.norm_truncation_le hm y).trans <| (sq_le_sq₀ (normOf_nonneg y) hR).1 <| by
    simpa [hm] using Filtration2.norm_sq_le_of_step_bounds hy.2.1 hy.2.2
theorem sq_norm_le_parallelogram {y z u : Filtration2 L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hy : GridBounded y δ R) (hz : GridBounded z δ R) (hu : norm2 u.center2 ≤ norm2 (mid y z).center2 + δ) :
    norm2 u.center2 ^ 2 ≤ (norm2 y.center2 ^ 2 + norm2 z.center2 ^ 2) / 2 - dist y.center2 z.center2 ^ 2 / 4 + 3 * R * δ := by
  have hc := Filtration2.normOf_truncation_mid_sq_le hm y z
  have ny := norm_truncation_le2 hm (hδ.le.trans hR) hy
  have nz := norm_truncation_le2 hm (hδ.le.trans hR) hz
  have u₀ := normOf_nonneg u.center2
  have hMidNormLe : norm2 (mid y z).center2 ≤ R := (sq_le_sq₀ (normOf_nonneg _) (hδ.le.trans hR)).1 (by
    nlinarith [sq_nonneg (dist y.center2 z.center2), normOf_nonneg y.center2, normOf_nonneg z.center2])
  nlinarith [mul_le_mul hu hu u₀ (u₀.trans hu), mul_le_mul_of_nonneg_right hMidNormLe hδ.le,
    mul_le_mul_of_nonneg_right hR hδ.le]
theorem norm_evenHalf_box_le (hδ : 0 < δ) (y z : Filtration2 L) :
    norm2 (evenHalf hδ (y ⊞₂ z)).center2 ≤ norm2 (mid y z).center2 + δ := by
  rw [evenHalf, half_box_eq_mid]
  exact norm_truncation_discretize_le hm hδ _
theorem norm_oddHalf_box_le (hδ : 0 < δ) (y z : Filtration2 L) :
    norm2 (oddHalf hδ (y ⊞₂ z)).center2 ≤ norm2 (mid y z).center2 + δ := by
  rw [oddHalf, half_box_eq_mid]
  simpa only [Filtration2.truncation_translate hm] using norm_truncation_discretize_le hm hδ ((mid y z).translate2 (δ / 2))
end Lattice

variable {A : ArithmeticModel} (d : DegreeTheory A) (ν : A.LocalPointData)

def ExtendedGridPoint (A : ArithmeticModel) (δ R : ℝ) : Set A.M.F := {y | A.isFiniteBasic y ∧ GridBounded y δ R}

def energy (Λ : ℝ) (y : A.M.F) : ℝ := -d.adjustedD ν y - Λ / 2 * norm2 y.center2 ^ 2

theorem mass_eq_one (A : ArithmeticModel) : mass2 (A.M.Sub Unit) = 1 := A.mass
theorem evenHalf_integral {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (hFinite31 : A.isFiniteBasic w) : A.isFiniteBasic (evenHalf hδ w) :=
  (hFinite31.smul _).discretize 0 hδ
theorem oddHalf_integral {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (hFinite31 : A.isFiniteBasic w) : A.isFiniteBasic (oddHalf hδ w) :=
  ((hFinite31.smul _).translate2 _).discretize 0 hδ
theorem height_evenHalf_add_oddHalf {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (hFinite31 : A.isFiniteBasic w)
    (hw : GridBounded w δ (r * δ + r * δ)) :
    d.adjustedD ν (evenHalf hδ w) + d.adjustedD ν (oddHalf hδ w) = d.adjustedD ν w := by
  have h := integral_evenHalf_add_oddHalf hδ hw (d.adjustedDegree2 ν) (d.adjustedDegree_bot ν) (d.adjustedDegree_top ν)
  rw [d.adjustedD_eq_neg_integral ν (evenHalf_integral hδ hFinite31), d.adjustedD_eq_neg_integral ν (oddHalf_integral hδ hFinite31),
    d.adjustedD_eq_neg_integral ν hFinite31]
  linarith
theorem exists_midpoint_energy_bound {C δ Λ : ℝ} (hC : d.BoxDefectLowerBound C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ}
    (hr : δ ≤ r * δ) {y z : A.M.F} (hy : y ∈ ExtendedGridPoint A δ (r * δ)) (hz : z ∈ ExtendedGridPoint A δ (r * δ)) :
    ∃ u ∈ ExtendedGridPoint A δ (r * δ), (energy d ν Λ y + energy d ν Λ z) / 2 + Λ * dist y.center2 z.center2 ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ energy d ν Λ u := by
  obtain ⟨hyPart, my⟩ := hy
  obtain ⟨hzPart, hzSubst⟩ := hz
  have hm := mass_eq_one A
  have hFinite31 := hyPart.box hzPart
  have hBox := my.box hδ hzSubst
  have hb := d.adjustedD_boxplus_le ν hC hδ hr hyPart hzPart my hzSubst
  have hs := height_evenHalf_add_oddHalf d ν hδ hFinite31 hBox
  have ne := mul_le_mul_of_nonneg_left
    (sq_norm_le_parallelogram hm hδ hr my hzSubst (norm_evenHalf_box_le hm hδ y z)) hΛ
  have no := mul_le_mul_of_nonneg_left
    (sq_norm_le_parallelogram hm hδ hr my hzSubst (norm_oddHalf_box_le hm hδ y z)) hΛ
  by_cases h : energy d ν Λ (oddHalf hδ (y ⊞₂ z)) ≤ energy d ν Λ (evenHalf hδ (y ⊞₂ z))
  · refine ⟨_, ⟨evenHalf_integral hδ hFinite31, evenHalf_bounded hδ hBox⟩, ?_⟩
    simp only [energy] at h ⊢
    linarith
  · refine ⟨_, ⟨oddHalf_integral hδ hFinite31, oddHalf_bounded hδ hBox⟩, ?_⟩
    simp only [energy] at h ⊢
    linarith
end MidpointSplitting
end AuxiliaryTheory
