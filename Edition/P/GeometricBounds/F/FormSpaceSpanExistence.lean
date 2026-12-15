/- Reading edition
Derives existence of a bounded spanning family for form spaces, using that polynomial
evaluations at a coordinate of large valuation are bounded by that valuation raised to the
total degree.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialLogJacobianPipelineSpec

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

namespace derive_form_space_span_exists

theorem alg_of_size_mono2 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (polynomial_bound_properties2 _ Empty g g' P P).1 h hb, h0⟩

theorem valuation_aeval_le_coord_pow_total_degree2 {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end derive_form_space_span_exists

theorem derive_form_space_span_exists : DeriveFormSpaceSpanExists := by
  intro hPL G G' hLift2 hEstimates hIndep9 hSum2 g d m X hy hm
  obtain ⟨H, hHNonneg, hErrorBound, hHAux11⟩ := hIndep9 g d X hy
  have hG : Good G := hLift2.1
  have hg₁ : g ≤ g * G g := Nat.le_mul_of_pos_right g (by have := hG.lowerTail g; omega)
  have hy₁ : X.StructuralData (g * G g) X.y :=
    ⟨hy.1.trans hg₁, fun i => derive_form_space_span_exists.alg_of_size_mono2 hg₁ (hy.2 i)⟩
  obtain ⟨N, e, he, hSpan⟩ := hSum2 (g * G g) d X hy₁
  have hTauNonneg : ∀ i, X.τ i ≠ 0 := fun i => X.basis.1.ne_zero i
  have hc : aeval X.τ H ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply hHNonneg
    have := (injective_iff_map_eq_zero _).1 X.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have key : ∀ f, X.IsForm2 m f → ∀ l O, IsCoordinatePole X.τ l O →
      aeval X.τ H ^ m * f / X.τ l ^ (g * G g) ∈ O := by
    intro f hf l O hO
    obtain ⟨hDivEq2, hlog⟩ := (hPL d X O).2 l hO
    obtain ⟨u, -, hu⟩ := hf O hDivEq2
    have hf1 : O.valuation f ≤ 1 :=
      hu.trans (pow_le_one' ((O.valuation_le_one_iff _).2 (hlog u)) m)
    obtain ⟨⟨-, hz⟩, hz4, -⟩ := hO 0
    have hkStep : ∀ k, k ≠ l → X.τ k ∈ O := fun k hk => by
      simpa [Function.update_of_ne hk] using hz k
    have hSmall18 : O.valuation (X.τ l)⁻¹ < 1 := by simpa using hz4
    have hl : 1 ≤ O.valuation (X.τ l) := le_of_lt ((Valuation.one_lt_val_iff _ (hTauNonneg l)).2 hSmall18)
    have hH := derive_form_space_span_exists.valuation_aeval_le_coord_pow_total_degree2 O X.τ l hkStep hl H
    have hdeg : H.totalDegree * m ≤ g * G g := by
      rw [Nat.mul_comm g]; exact Nat.mul_le_mul hErrorBound.1 hm
    have hle : O.valuation (aeval X.τ H) ^ m * O.valuation f ≤
        O.valuation (X.τ l) ^ (g * G g) :=
      calc _ ≤ (O.valuation (X.τ l) ^ H.totalDegree) ^ m * 1 :=
            mul_le_mul' (pow_le_pow_left' hH m) hf1
        _ = O.valuation (X.τ l) ^ (H.totalDegree * m) := by rw [mul_one, pow_mul]
        _ ≤ _ := pow_le_pow_right₀ hl hdeg
    rw [← O.valuation_le_one_iff, map_div₀, map_mul, map_pow, map_pow]
    have hpos : 0 < O.valuation (X.τ l) ^ (g * G g) :=
      lt_of_lt_of_le zero_lt_one (one_le_pow₀ hl)
    exact (div_le_one₀ hpos).2 hle
  set c := aeval X.τ H ^ m with hcEq
  have hc' : c ≠ 0 := pow_ne_zero _ hc
  let E : IndependentParameterField := IndependentParameterField.mk (K := X.K) (τ := Fin X.n) X.τ X.basis.1
  have hMAux8 : Size2.ArithmeticSizeBounds G := hEstimates.1
  have hResult2 : Size2.QuotientClosure G := hEstimates.2.1
  have hTauLe5 : ∀ k, AlgOfSize2 (G (g * G g)) X.τ (X.τ k) := fun k =>
    (hMAux8 E (g * G g) (X.y 0) (X.y 0) (hy₁.2 0) (hy₁.2 0)).2.2.2.2.1 k
  have b1 : G g ≤ G^[1] g := le_rfl
  have prodB : g ≤ G^[1] g := hG.le_growth_iterate 1 g
  have b2 : g * G g ≤ G^[2] g := hG.val_prod_le_add prodB b1
  have first_index_card_le_two_pow_T : G (g * G g) ≤ G^[3] g := hG.growth_le_step b2
  have first_construction_cost_le_size : G (G (g * G g)) ≤ G^[4] g := hG.growth_le_step first_index_card_le_two_pow_T
  have hBLe : Bounded2 (G (g * G g)) (H ^ m) := by
    have := (polynomial_bound_properties2 _ Empty (G g) 0 H H).2.2.2.2.2.2.2.1 hErrorBound m
    refine (polynomial_bound_properties2 _ Empty _ _ (H ^ m) (H ^ m)).1 ?_ this
    calc m * G g ≤ g * G g := Nat.mul_le_mul_right _ hm
      _ ≤ G (g * G g) := (hG.lowerTail _).le
  refine ⟨N, fun i => e i * c⁻¹,
    ⟨he.1.trans ((hG.le_growth_iterate 0 _).trans ?_), fun i => ?_⟩, ?_⟩
  · exact hLift2.le (i := 3) first_index_card_le_two_pow_T (by norm_num)
  · let w : Option (Fin X.n) → X.K := fun o => o.elim (e i) X.τ
    have hw : ∀ o, AlgOfSize2 (G (g * G g)) E.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact hTauLe5 k
    have hq : QuotOfSize2 (G (g * G g)) w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some (H ^ m), ?_,
        (polynomial_bound_properties2 (Fin X.n) (Option (Fin X.n)) (G (g * G g)) 0 (H ^ m)
          (H ^ m)).2.2.2.2.2.2.2.2.2.1
          hBLe some,
        ?_, ?_⟩
      · have h1 := (polynomial_bound_properties2 (Option (Fin X.n)) Empty 0 0 0 0).2.2.1 none
        exact (polynomial_bound_properties2 _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.lowerTail (g * G g); omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, hcEq] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) (H ^ m) = c := by simp [w, Function.comp_def, hcEq]
        rw [this]; simp [w]; field_simp
    have := (hResult2 E (G (g * G g)) (Option (Fin X.n))).1 w (e i * c⁻¹) hw hq
    exact derive_form_space_span_exists.alg_of_size_mono2 (hLift2.le (i := 4) first_construction_cost_le_size (by norm_num)) this
  · intro f hf
    have hx := hSpan (c * f) (hHAux11 m f hf) (key f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
