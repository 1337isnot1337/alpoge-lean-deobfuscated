/- Reading edition
Combines plane presentation and section height bounds with nonnegativity of arithmetic
terms to absorb errors into a family height estimate.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace family_height_bound
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain

theorem mem_subsystem_iff {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem empty_pair_good_outside_of_curve (G : BaseIngredients) {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F)
    (x : C.RationalPoint2) {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.IsGoodOutside2 S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).IsGoodOutside2 S := fun l hl => by
  have := ((G.curve_good_reduction_iff F C x (FinitePlace.mk l) _ (mem_subsystem_iff l)).1).mp (hS l hl)
  simpa [Pair.HasEtaleReductionAt] using this

theorem log_norm_sum_and_discr_nonneg {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) ∧ 0 ≤ Real.log |(discr F : ℝ)| := by
  refine ⟨Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _, ?_⟩
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem coefficientHeightSum_nonneg2 {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) :
    0 ≤ coefficientHeightSum3 G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem linear_bound_of_error_estimate {D X Y baseTerm7 q e f d A offsetConst c c' δ m k ε : ℝ} (hm : 0 < m) (hk : 1 ≤ k) (hε : 0 < ε)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 ≤ e) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hfNonneg3 : 0 ≤ f)
    (hfd : f ≤ d) (hq : q = e * f) (hPG : baseTerm7 ≤ A * X + A * Y + A)
    (hDeltaTerm : δ * c * max A 0 ≤ ε * m / 2)
    (key : m * D ≤ k * (m * e * ((1 + ε / 2) * X + (1 + ε / 2) * Y + offsetConst)) +
      δ * (c * (e * baseTerm7 + q)) + c' * q) :
    D ≤ k * e * ((1 + ε) * X + (1 + ε) * Y +
      (|offsetConst| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m)) := by
  set A' := max A 0 with hA'
  set R := δ * c * A' + δ * c * d + |c'| * d with hR
  have hANonneg : 0 ≤ A' := le_max_right _ _
  have hALe : A ≤ A' := le_max_left _ _
  have hdNonneg : 0 ≤ d := hfNonneg3.trans hfd
  have hRNonneg : 0 ≤ R := by positivity
  have hmPos5 : m * (R / m) = R := mul_div_cancel₀ R hm.ne'
  have hRepresentation8 : baseTerm7 ≤ A' * X + A' * Y + A' := by
    have h1 : A * X ≤ A' * X := mul_le_mul_of_nonneg_right hALe hX
    have h2 : A * Y ≤ A' * Y := mul_le_mul_of_nonneg_right hALe hY
    linarith
  have hFactorNonneg7 : 0 ≤ δ * c * e := by positivity
  have hScaledLe : δ * c * e * baseTerm7 ≤ δ * c * e * (A' * X + A' * Y + A') :=
    mul_le_mul_of_nonneg_left hRepresentation8 hFactorNonneg7
  have hqLe : q ≤ e * d := hq ▸ mul_le_mul_of_nonneg_left hfd he
  have hqNonneg : 0 ≤ q := hq ▸ mul_nonneg he hfNonneg3
  have hScaledQLe : δ * c * q ≤ δ * c * (e * d) := mul_le_mul_of_nonneg_left hqLe (by positivity)
  have hAbsMulLe : c' * q ≤ |c'| * (e * d) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c') hqNonneg).trans
      (mul_le_mul_of_nonneg_left hqLe (abs_nonneg _))
  have hAbsLe : k * m * e * offsetConst ≤ k * m * e * |offsetConst| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have hexy : 0 ≤ e * (X + Y) := by positivity
  have hMainLe : δ * c * A' * (e * (X + Y)) ≤ ε * m / 2 * (e * (X + Y)) :=
    mul_le_mul_of_nonneg_right hDeltaTerm hexy
  have hMainNonneg : 0 ≤ ε * m / 2 * (e * (X + Y)) := by positivity
  have hMulKLe : ε * m / 2 * (e * (X + Y)) ≤ k * (ε * m / 2 * (e * (X + Y))) :=
    le_mul_of_one_le_left hMainNonneg hk
  have hERLe : e * R ≤ k * (e * R) := le_mul_of_one_le_left (by positivity) hk
  refine le_of_mul_le_mul_left ?_ hm
  have hgoal : m * (k * e * ((1 + ε) * X + (1 + ε) * Y + (|offsetConst| + R / m))) =
      k * m * e * ((1 + ε) * X + (1 + ε) * Y) + k * m * e * |offsetConst| + k * e * (m * (R / m)) := by
    ring
  rw [hgoal, hmPos5]
  nlinarith [key, hScaledLe, hScaledQLe, hAbsMulLe, hAbsLe, hMainLe, hMulKLe, hERLe]

end family_height_bound

theorem family_height_bound : FamilyHeightStep := by
  intro hG hCP hCB hFAuxiliary g hCAux hSP Φ ν ν' s r k hgen hfin hk hpres d ε hε
  obtain ⟨n, A, hA⟩ := hSP d
  obtain ⟨m, hm, M, c, N, hBound⟩ := hFAuxiliary Φ ν ν' s r k n hgen hfin hpres
  set δ : ℝ := ε * m / (2 * (c * max A 0 + 1)) with hDeltaDef
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hden : 0 < 2 * ((c : ℝ) * max A 0 + 1) := by positivity
  have hmPos5 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hδ : 0 < δ := div_pos (mul_pos hε hmPos5) hden
  have hDeltaTerm : δ * c * max A 0 ≤ ε * m / 2 := by
    have h1 : δ * (2 * ((c : ℝ) * max A 0 + 1)) = ε * m := div_mul_cancel₀ _ hden.ne'
    nlinarith [h1, hδ.le]
  obtain ⟨c', hc'⟩ := hCB m k M N δ hm hδ
  obtain ⟨offsetConst, hB0⟩ := hCAux d (ε / 2) (by positivity)
  refine ⟨|offsetConst| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m, ?_⟩
  intro F E _ _ _ _ _ C x C' p x' S t i a b hd hg hS hbc hx hpb ha hb
  obtain ⟨z, G, hzSpec, hPG⟩ := hA F C S hd hg hS
  obtain ⟨z', G', hEnlargement, hRepresentation8⟩ := hCP F E C C' p n z G hbc hzSpec
  let φ : Φ.RelativeHeightBounds E := ⟨C', t, i, hpb⟩
  have hcell := hBound E φ x' z' G' a b hEnlargement ha hb
  have hcan := hB0 F E ⟨C, x, ∅, by simp, by simp⟩ C' p x' S hd hg rfl
    (by simp [Pair.degree3]) hbc hx (family_height_bound.empty_pair_good_outside_of_curve hG C x hS) m hm
  have hT : p ⁻¹' (((∅ : Finset C.X)) : Set C.X) = ∅ := by simp
  rw [hT] at hcan
  have hH : 0 ≤ (c : ℝ) * (coefficientHeightSum3 G' + Module.finrank ℚ E) :=
    mul_nonneg hc0 (add_nonneg (family_height_bound.coefficientHeightSum_nonneg2 G') (Nat.cast_nonneg _))
  have key := hc' E C' x' ν ν' a b _ _ ha.1 hb.1 hH hcell hcan
  obtain ⟨hX, hY⟩ := family_height_bound.log_norm_sum_and_discr_nonneg S
  have hFinrankMul : (Module.finrank ℚ E : ℝ) = Module.finrank F E * Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  rw [hRepresentation8, hFinrankMul] at key
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold bound at hPG key ⊢
  exact family_height_bound.linear_bound_of_error_estimate (q := Module.finrank F E * Module.finrank ℚ F) hmPos5 hkOne hε hX hY
    (Nat.cast_nonneg _) hc0 hδ.le (Nat.cast_nonneg _) (by exact_mod_cast hd) rfl hPG hDeltaTerm
    key

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
