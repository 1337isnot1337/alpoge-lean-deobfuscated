/- Reading edition
Constructs a plane model of degree at most 8g − 8 from a height-bounded four-canonical
spanning family, with coefficient heights controlled by four growth jumps.
-/

module
public import P.Arithmetic.F.FourCanonicalPlaneEquationSize
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.P.PlaneModelHeightsFromFourCanonicalBases

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

private theorem HasPlaneModel2.mono' {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : HasPlaneModel2 F K n B) (hB : B ≤ B') : HasPlaneModel2 F K n B' := by
  obtain ⟨z, P, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, P, h1, h2, h3, h4, h5.trans hB⟩

theorem Datum3.IsHeightBoundedBasis.has_plane_model_of_bounded_basis {G : ℕ → ℕ} (hG : Good G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b) (hd : d ≤ b)
    {X : Datum3 g d} {J : ℝ} {e : Fin (gridDimension g d) → X.K} (he : X.IsHeightBoundedBasis J e) :
    HasPlaneModel2 X.F X.K (8 * g - 8) ((jump2^[4] G b : ℕ) * max 1 J) := by
  obtain ⟨la, -, E, -, hE, -⟩ := Datum3.exists_covering_chart_pair (c := 8 * (8 * g - 8) ^ 4) hg le_rfl he.span_eq
  have hEightLe : 8 ≤ G^[2] b := hG.le_iterate_add_two_of_le_thousand2 (i := 0) (by norm_num)
  have hEightGLe : 8 * g ≤ G^[3] b := hG.val_prod_le_add hEightLe (hG.of_le2 2 hgb)
  have hn : 8 * g - 8 ≤ G^[3] b := hG.scheme_sub_le_sum_pair hEightGLe
  have h4 : 4 ≤ G^[3] b := hG.le_iterate_add_two_of_le_thousand2 (i := 1) (by norm_num)
  have hPowLe : (8 * g - 8) ^ 4 ≤ G^[4] b := hG.twice_pow_le hn h4
  have hc : 8 * (8 * g - 8) ^ 4 ≤ G^[5] b := hG.val_prod_le_add (hG.up hEightLe (by omega)) hPowLe
  have hAuxBound2 := Datum3.IsFourCanonicalChart.lower_bound_projectiveStarNorm_hat_sq hG hg (hG.of_le2 5 hgb) (hG.of_le2 5 hd) hc he hE
  have hCoeffHeight : ∀ i j, StatementData.ht ((E.coeff j).coeff i) ≤ ((G^[37] b : ℕ) : ℝ) * max 1 J := fun i j =>
    scaled_height_size_le_iff.1 ((scaledHeightSize X.F J).size_coeff_le_iterate hG ((scaledHeightSize X.F J).doubleCoverPoly.size_coeff_le_iterate hG hAuxBound2 j) i)
  have hDegBound := has_plane_model_of_coeff_heights hE.plane_model (hE.total_degree_le hg) hCoeffHeight
  have hs : 8 * g - 8 + 1 ≤ G^[4] b := hG.add_one_le_iterate_succ hn
  have hSqLe : (8 * g - 8 + 1) ^ 2 ≤ G^[5] b := hG.twice_pow_le hs (hG.le_iterate_add_two_of_le_thousand2 (i := 2) (by norm_num))
  have hN : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ G^[38] b := hG.val_prod_le_add (hG.up hSqLe (by omega)) le_rfl
  have hProdLe : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ jump2^[4] G b := by
    have h1 : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ jump2^[1] G b := hG.le_jump_of_billion_iterates (by norm_num) hN
    exact hG.le_jump_iterate_of_le_count h1 (by norm_num)
  refine hDegBound.mono' ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _))
  exact_mod_cast hProdLe

end ArithmeticCore.FrobeniusProjectiveFiltration
