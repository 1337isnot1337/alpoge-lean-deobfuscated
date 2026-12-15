/- Reading edition
Produces weighted-homogeneous integer polynomials of bounded size evaluating to a common
positive multiple of frame products and determinant forms, using uniqueness of weights for
nonzero elements.
-/

module
public import P.AbelianHeights.C.ChartDataToConeDatum

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem weight_unique_of_ne_zero {d e : ℕ} {x : FunctionField3 g} (hd : IsHomogeneousFraction d x)
    (he : IsHomogeneousFraction e x) (hx : x ≠ 0) : d = e := by
  by_contra hde
  have hs : ∀ k ∈ ({d, e} : Finset ℕ), IsHomogeneousFraction k (if k = d then x else -x) := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simpa using hd
    · rw [Finset.mem_singleton.1 hk]
      have h := he.int_cast_mul2 (-1)
      simpa [Ne.symm hde] using h
  have hsum : ∑ k ∈ ({d, e} : Finset ℕ), (if k = d then x else -x) = 0 := by
    simp [Finset.sum_pair hde, Ne.symm hde]
  have h := IsHomogeneousFraction.eq_zero_of_sum_eq_zero hs hsum d (Finset.mem_insert_self _ _)
  simp only [↓reduceIte] at h
  exact hx h

private theorem one_le_and_le_iterate_two {G : ℕ → ℕ} (hG : Good G) (s : ℕ) : 1 ≤ G^[2] s ∧ s ≤ G^[2] s := by
  have hle : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
  constructor <;> linarith [hle s, hle (G s)]

private theorem bounded_X {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded2 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem bounded_zero {σ : Type} (b : ℕ) : Bounded2 b (0 : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_zero]; exact Nat.zero_le _, by simp⟩

private theorem exists_weighted_presentation_variable {P : NormalThetaPresentation g M} {d n : ℕ} (hn : 0 < n) {F : SiegelChartAlgebra g}
    (hF : isHomogeneousInScale d F) {y : P.η} (hy : P.gen y = n * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F) :
    ∃ W : MvPolynomial P.PresentationVariable2 ℤ, W.IsWeightedHomogeneous P.lossWeight d ∧ (W = 0 ∨ W = X (Sum.inr y)) ∧
      aeval P.generator4 W = n * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F := by
  by_cases h0 : algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F = 0
  · exact ⟨0, isWeightedHomogeneous_zero _ _ _, Or.inl rfl, by rw [map_zero, h0, mul_zero]⟩
  · have hn' : (n : FunctionField3 g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (FunctionField3 g))]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn.ne')
    have hGenNe : P.gen y ≠ 0 := by
      rw [hy]
      exact mul_ne_zero hn' h0
    have hfr : IsHomogeneousFraction d (P.gen y) := by
      rw [hy]
      exact_mod_cast (homogeneous_fraction_of_algebra_map hF).int_cast_mul2 n
    have hwt : P.wt y = d := weight_unique_of_ne_zero (P.weightSpec y) hfr hGenNe
    refine ⟨X (Sum.inr y), ?_, Or.inr rfl, by rw [aeval_X]; exact hy⟩
    have h := isWeightedHomogeneous_X ℤ P.lossWeight (Sum.inr y : P.PresentationVariable2)
    rwa [show P.lossWeight (Sum.inr y) = d from hwt] at h

theorem exists_weighted_frame_determinant_polys {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) {P : NormalThetaPresentation g M} {s : ℕ}
    (hP : BoundedPresentation2 P s) (hGood : IsAdmissibleLevel g M) :
    ∃ c : ℕ, 0 < c ∧ c ≤ G^[2] s ∧ ∃ W : Frame g M → MvPolynomial P.PresentationVariable2 ℤ,
      (∀ f, (W f).IsWeightedHomogeneous P.lossWeight (thetaFrameExponent g) ∧ Bounded2 (G^[2] s) (W f)) ∧
      (∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f)) ∧
      ∃ D : (Fin g → ThetaCharacteristic g M) → MvPolynomial P.PresentationVariable2 ℤ,
        (∀ E, (D E).IsWeightedHomogeneous P.lossWeight (g + 2) ∧ Bounded2 (G^[2] s) (D E)) ∧
        ∀ E, aeval P.generator4 (D E) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaledGradientDet M E) := by
  obtain ⟨n, hn, hns, hf, hE⟩ := hP.forms2
  choose witness16 hyf using hf
  choose data5 hData21 using hE
  choose W hW using fun f => exists_weighted_presentation_variable hn (theta_frame_homogeneous M f) (hyf f)
  choose D hD using fun E => exists_weighted_presentation_variable hn (scaled_gradient_det_homogeneous M E) (hData21 E)
  obtain ⟨h1, hs⟩ := one_le_and_le_iterate_two hG s
  have hb : ∀ (V : MvPolynomial P.PresentationVariable2 ℤ) (y : P.η), (V = 0 ∨ V = X (Sum.inr y)) → Bounded2 (G^[2] s) V := by
    rintro V y (rfl | rfl)
    · exact bounded_zero _
    · exact bounded_X h1 _
  exact ⟨n, hn, hns.trans hs, W, fun f => ⟨(hW f).1, hb _ _ (hW f).2.1⟩, fun f => (hW f).2.2,
    D, fun E => ⟨(hD E).1, hb _ _ (hD E).2.1⟩, fun E => (hD E).2.2⟩

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
