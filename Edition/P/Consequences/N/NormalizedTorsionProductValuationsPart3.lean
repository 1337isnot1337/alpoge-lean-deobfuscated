/- Reading edition
For a short good reduction model, bounds the normalized torsion product valuation for
integral x-coordinates and computes it exactly when every x-coordinate valuation exceeds
one.
-/

module
public import P.Consequences.L.LocalReductionAndInertiaDefinitionsPart3

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma two_cubic_eq_four_mul_short_cubic (hW : ShortGoodReductionModel val W) (x : K) :
    importedTwoCubic W x = 4 * (x ^ 3 + W.a₄ * x + W.a₆) := by
  simp only [importedTwoCubic, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, hW.a₁_eq,
    hW.a₂_eq, hW.a₃_eq]
  ring

private lemma valuation_four_eq_one2 (hW : ShortGoodReductionModel val W) : val (4 : K) = 1 := by
  have h : (4 : K) = 2 * 2 := by norm_num
  rw [h, map_mul, hW.valTwo, one_mul]

private lemma valuation_two_cubic_le_one (hW : ShortGoodReductionModel val W) {x : K} (hx : val x ≤ 1) :
    val (importedTwoCubic W x) ≤ 1 := by
  rw [two_cubic_eq_four_mul_short_cubic hW, map_mul, valuation_four_eq_one2 hW, one_mul]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_))
    hW.valA6Le)
  · rw [map_pow]
    exact pow_le_one' hx 3
  · rw [map_mul]
    exact mul_le_one' hW.valA4Le hx

private lemma valuation_two_cubic_eq_cube (hW : ShortGoodReductionModel val W) {x : K} (hx : 1 < val x) :
    val (importedTwoCubic W x) = val x ^ 3 := by
  rw [two_cubic_eq_four_mul_short_cubic hW, map_mul, valuation_four_eq_one2 hW, one_mul, add_assoc]
  have hValLinearLtCube : val (W.a₄ * x + W.a₆) < val (x ^ 3) := by
    have h1 : val (W.a₄ * x + W.a₆) ≤ val x := by
      refine (Valuation.map_add _ _ _).trans (max_le ?_ (hW.valA6Le.trans hx.le))
      rw [map_mul]
      exact mul_le_of_le_one_left' hW.valA4Le
    refine h1.trans_lt ?_
    rw [map_pow]
    calc val x = val x ^ 1 := (pow_one _).symm
      _ < val x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [Valuation.map_add_eq_of_lt_left _ hValLinearLtCube, map_pow]

open Classical in
private lemma valuation_torsion_product_eq_sq (hW : ShortGoodReductionModel val W) (p : ℕ) (T : W.toAffine.Point) :
    val (normalizedTorsionProduct W p T) = (∏ k ∈ Finset.Ico 1 p, val (importedTwoCubic W ((k • T).xRep 0))) ^ 2 := by
  rw [normalizedTorsionProduct, map_div₀, map_pow, map_pow, hW.valDisc, one_pow, div_one, map_prod]

open Classical in
theorem valuation_torsion_product_le_one (hW : ShortGoodReductionModel val W) {p : ℕ} {T : W.toAffine.Point}
    (h : ∀ k ∈ Finset.Ico 1 p, val ((k • T).xRep 0) ≤ 1) :
    val (normalizedTorsionProduct W p T) ≤ 1 := by
  rw [valuation_torsion_product_eq_sq hW]
  exact pow_le_one' (Finset.prod_le_one fun k hk => valuation_two_cubic_le_one hW (h k hk)) 2

open Classical in
theorem valuation_torsion_product_eq_prod_pow (hW : ShortGoodReductionModel val W) {p : ℕ} {T : W.toAffine.Point}
    (h : ∀ k ∈ Finset.Ico 1 p, 1 < val ((k • T).xRep 0)) :
    val (normalizedTorsionProduct W p T) = ∏ k ∈ Finset.Ico 1 p, val ((k • T).xRep 0) ^ 6 := by
  rw [valuation_torsion_product_eq_sq hW, Finset.prod_congr rfl fun k hk => valuation_two_cubic_eq_cube hW (h k hk),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← pow_mul]

end ArithmeticResults
