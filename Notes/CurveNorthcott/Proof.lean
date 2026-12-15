import Statements.MordellPlaneCurves

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CurveNorthcott

open MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic

/-- The explicit upper bound on `max (absoluteLogHeight x) (absoluteLogHeight y)`
supplied by `MordellPlaneCurves.Statement`. -/
def explicitAbsoluteHeightBound (δ : ℕ) (K : Type) [Field K] [NumberField K] (η : ℝ) : ℝ :=
  (15 * δ * Module.finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * Module.finrank ℚ K) *
      (1 + η + Real.log |(NumberField.discr K : ℝ)|) +
    (15 * δ * Module.finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * Module.finrank ℚ K)

/-- The corresponding explicit upper bound on `Height.logHeight₁` for each coordinate,
obtained by multiplying `explicitAbsoluteHeightBound` by the field degree `[K : ℚ]`. -/
def explicitLogHeight₁Bound (δ : ℕ) (K : Type) [Field K] [NumberField K] (η : ℝ) : ℝ :=
  explicitAbsoluteHeightBound δ K η * (Module.finrank ℚ K : ℝ)

/-- If `max (a / d) (b / d) ≤ B` for `d > 0`, then both
`a` and `b` are bounded by `B * d`. Isolating this step keeps the explicit height bound
completely symbolic so its large exponents are never reduced. -/
lemma pair_le_mul_of_max_div_le {a b d B : ℝ} (hd : 0 < d)
    (hmax : max (a / d) (b / d) ≤ B) :
    a ≤ B * d ∧ b ≤ B * d := by
  have ha : a / d ≤ B := le_trans (le_max_left (a / d) (b / d)) hmax
  have hb : b / d ≤ B := le_trans (le_max_right (a / d) (b / d)) hmax
  exact ⟨(div_le_iff₀ hd).mp ha, (div_le_iff₀ hd).mp hb⟩

/-- Every `K`-point `(x, y)` on the plane curve `G(x, y) = 0`
satisfies the explicit upper bound `explicitLogHeight₁Bound δ K η` in both coordinates
for `Height.logHeight₁`. -/
theorem logHeight₁_pair_bound
    (mo : MordellPlaneCurves.Statement)
    (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (η : ℝ)
    (hδ : G.totalDegree ≤ δ)
    (hG : PlaneModel.HasLargeHeight (MvPolynomial.map i G))
    (hη : ∀ m, absoluteLogHeight (G.coeff m) ≤ η)
    (x y : K) (h : MvPolynomial.eval ![x, y] G = 0) :
    Height.logHeight₁ x ≤ explicitLogHeight₁Bound δ K η ∧
      Height.logHeight₁ y ≤ explicitLogHeight₁Bound δ K η := by
  -- Apply the explicit Mordell height bound to the point `(x, y)`.
  have hmax :
      max (absoluteLogHeight x) (absoluteLogHeight y) ≤
        explicitAbsoluteHeightBound δ K η :=
    mo δ K i G η hδ hG hη x y h
  dsimp only [absoluteLogHeight] at hmax
  have hdeg_nat : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hdeg : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr hdeg_nat
  -- Clear the positive denominator `[K : ℚ]` from both coordinates at once.
  exact pair_le_mul_of_max_div_le hdeg hmax

/-- Finiteness of the set of all affine `K`-points on `G(x, y) = 0` for explicit
degree and coefficient-height bounds `δ` and `η`. -/
theorem finite_curve_points_of_bounds
    (mo : MordellPlaneCurves.Statement)
    (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (η : ℝ)
    (hδ : G.totalDegree ≤ δ)
    (hG : PlaneModel.HasLargeHeight (MvPolynomial.map i G))
    (hη : ∀ m, absoluteLogHeight (G.coeff m) ≤ η) :
    {p : K × K | MvPolynomial.eval ![p.1, p.2] G = 0}.Finite := by
  let B : ℝ := explicitLogHeight₁Bound δ K η
  -- By Northcott, only finitely many elements of `K` have `logHeight₁ ≤ B`.
  have hS : {x : K | Height.logHeight₁ x ≤ B}.Finite :=
    NumberField.finite_setOfPred_logHeight₁_le K B
  -- By the two-coordinate bound, every `K`-point on the curve lies in `S ×ˢ S`.
  have hsub :
      {p : K × K | MvPolynomial.eval ![p.1, p.2] G = 0} ⊆
        {x : K | Height.logHeight₁ x ≤ B} ×ˢ {x : K | Height.logHeight₁ x ≤ B} := by
    intro p hp
    have hxy : Height.logHeight₁ p.1 ≤ B ∧ Height.logHeight₁ p.2 ≤ B :=
      logHeight₁_pair_bound mo δ K i G η hδ hG hη p.1 p.2 hp
    exact Set.mem_prod.mpr ⟨hxy.1, hxy.2⟩
  exact (hS.prod hS).subset hsub

/-- An explicit upper bound on `absoluteLogHeight (G.coeff m)` over all exponents `m`,
formed from `0` and the finite support of `G`. -/
def coeffHeightBound (K : Type) [Field K] [NumberField K] (G : MvPolynomial (Fin 2) K) : ℝ :=
  |absoluteLogHeight (0 : K)| +
    ∑ m ∈ G.support, |absoluteLogHeight (G.coeff m)|

/-- Every coefficient of `G` has absolute logarithmic height at most
`coeffHeightBound K G`. -/
lemma absoluteLogHeight_coeff_le_coeffHeightBound
    (K : Type) [Field K] [NumberField K] (G : MvPolynomial (Fin 2) K)
    (m : Fin 2 →₀ ℕ) :
    absoluteLogHeight (G.coeff m) ≤ coeffHeightBound K G := by
  unfold coeffHeightBound
  by_cases h0 : G.coeff m = 0
  · -- Coefficients outside the support vanish and are bounded by the `0` term.
    rw [h0]
    have hsum : 0 ≤ ∑ n ∈ G.support, |absoluteLogHeight (G.coeff n)| :=
      Finset.sum_nonneg fun n _ => abs_nonneg (absoluteLogHeight (G.coeff n))
    exact le_trans (le_abs_self (absoluteLogHeight (0 : K))) (le_add_of_nonneg_right hsum)
  · -- Nonzero coefficients belong to `G.support`, so their absolute height is a summand.
    have hm : m ∈ G.support := MvPolynomial.mem_support_iff.mpr h0
    have hsingle :
        |absoluteLogHeight (G.coeff m)| ≤
          ∑ n ∈ G.support, |absoluteLogHeight (G.coeff n)| :=
      Finset.single_le_sum (fun n _ => abs_nonneg (absoluteLogHeight (G.coeff n))) hm
    exact le_trans (le_abs_self (absoluteLogHeight (G.coeff m)))
      (le_trans hsingle (le_add_of_nonneg_left (abs_nonneg (absoluteLogHeight (0 : K)))))

/-- Finiteness of the set of all affine `K`-points on the plane curve `G(x, y) = 0`,
instantiating `δ = G.totalDegree` and `η = coeffHeightBound K G`. -/
theorem finite_curve_points
    (mo : MordellPlaneCurves.Statement)
    (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K)
    (hG : PlaneModel.HasLargeHeight (MvPolynomial.map i G)) :
    {p : K × K | MvPolynomial.eval ![p.1, p.2] G = 0}.Finite :=
  finite_curve_points_of_bounds mo G.totalDegree K i G (coeffHeightBound K G)
    le_rfl hG (absoluteLogHeight_coeff_le_coeffHeightBound K G)

end CurveNorthcott

end
