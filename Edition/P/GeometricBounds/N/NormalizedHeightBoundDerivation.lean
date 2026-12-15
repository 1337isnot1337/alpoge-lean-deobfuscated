/- Reading edition
Derives the normalized height bound with polylogarithmic degree dependence, using growth
function lower bounds, monotone iterates, and the inequality 1 ≤ (1 + 1/(g+1))(1 −
2/(s+1)) for large s.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.H.HeightInequalityForms

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticModel
open NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticModel

namespace derive_normalized_height_bound

theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (hx : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, h0, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, h0, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, h3⟩

theorem four_mul_add_three_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 4 * b + 3 ≤ G b := by
  have h1 := hG.2 b
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem le_growth_iterate {G : ℕ → ℕ} (hG : Good G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((four_mul_add_three_le_growth hG _).trans' (by omega))

theorem iterate_le_iterate_of_le39 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (le_growth_iterate hG k b)

theorem one_le_product_of_scale_factors (g s : ℕ) (hs : 4 * g + 3 ≤ s) :
    1 ≤ (1 + 1 / ((g : ℝ) + 1)) * (1 - 2 / ((s : ℝ) + 1)) := by
  have hs' : (4 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
  have ha : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have e : (1 + 1 / ((g : ℝ) + 1)) * (1 - 2 / ((s : ℝ) + 1)) =
      (((g : ℝ) + 2) * ((s : ℝ) - 1)) / (((g : ℝ) + 1) * ((s : ℝ) + 1)) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  have hg0 : (0 : ℝ) ≤ g := by positivity
  nlinarith

end derive_normalized_height_bound

theorem derive_normalized_height_bound : NormalizedBoundFromPolylogForm := by
  intro sums2 norm G G₁ G' hG hlift hdesc hRoot5 g d third_joint_of_generation_and_bounds F _ _ y hy
  have hr0 : 0 < finrank ℚ F := Module.finrank_pos
  have hr : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast hr0
  have hrPos : (0 : ℝ) < (finrank ℚ F : ℝ) := by linarith
  have hL : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h1
  have hP : 0 ≤ primeSum2 (collisionPlaces y) := (sums2.1 F (collisionPlaces y) (collisionPlaces y)).1
  have ht : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have := Real.log_nonneg hr
    linarith
  have hε : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  have hLeOne : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g := by positivity
    linarith
  have hB0 : (0 : ℝ) ≤ (G' g : ℝ) := by positivity
  have hWitness : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ) :=
    Real.one_le_rpow ht hB0
  have hA : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) :=
    div_nonneg hL hrPos.le
  rcases norm F d y hy with h0 | ⟨d', y', rfl, hy', hAtZero, hFirst, hClosed4, hdiff⟩
  · rw [h0, zero_div]
    refine add_nonneg (mul_nonneg (by linarith) (div_nonneg hP hrPos.le)) (mul_nonneg hB0 ?_)
    linarith
  obtain ⟨s, X, hs, hsG, hFrameCond, hspec, hErrorBound3⟩ := hdesc (4 * g + 3) d' F y' (by omega) hy' hAtZero hFirst
  have hGProperty : G s ≤ G^[9] s := derive_normalized_height_bound.iterate_le_iterate_of_le39 hG (i := 1) (by norm_num) s
  rcases hRoot5 s d' X hFrameCond F y' hy' hspec with hE | hineq
  · exact absurd (derive_normalized_height_bound.exceptional_mono hGProperty hE) hErrorBound3
  simp only [] at hineq
  rw [hClosed4] at hineq
  have hG₁ := hlift.1
  have hEstimate20 : 2 * G s + 1 ≤ G' g := by
    have a1 : G s ≤ G₁ (4 * g + 3) := hGProperty.trans hsG
    have a2 : G₁ (4 * g + 3) ≤ G₁ (G₁ g) :=
      hG₁.1 (derive_normalized_height_bound.four_mul_add_three_le_growth hG₁ g)
    have a3 : 2 * G₁ (G₁ g) + 1 ≤ G₁ (G₁ (G₁ g)) := by
      have := derive_normalized_height_bound.four_mul_add_three_le_growth hG₁ (G₁ (G₁ g))
      omega
    have hMulLeftLe : G₁^[3] g ≤ G₁^[99] g := derive_normalized_height_bound.iterate_le_iterate_of_le39 hG₁ (by norm_num) g
    have hMulRightLe := hlift.2 g
    have hGrowth10 : G₁^[3] g = G₁ (G₁ (G₁ g)) := rfl
    omega
  have hGrowthBound2 : 2 * (G s : ℝ) + 1 ≤ (G' g : ℝ) := by exact_mod_cast hEstimate20
  have hNonneg27 : (0 : ℝ) ≤ (G s : ℝ) := by positivity
  have hu1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ (G s) := one_le_pow₀ ht
  have huv : (1 + Real.log (finrank ℚ F)) ^ (G s) ≤
      (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have hhNonneg2 : 0 ≤ logHeight y' / (finrank ℚ F : ℝ) := div_nonneg (logHeight_nonneg y') hrPos.le
  have hAux := derive_normalized_height_bound.one_le_product_of_scale_factors g s hs
  have hc0 : 0 ≤ 1 - 2 / ((s : ℝ) + 1) := by
    have : (4 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
    rw [sub_nonneg, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g := by positivity
    linarith
  have hd : diffHeight2 y / (finrank ℚ F : ℝ) ≤ logHeight y' / (finrank ℚ F : ℝ) + 1 := by
    rw [div_add_one hrPos.ne', div_le_div_iff_of_pos_right hrPos]
    exact hdiff
  set h := logHeight y' / (finrank ℚ F : ℝ)
  set Q := primeSum2 (collisionPlaces y) / (finrank ℚ F : ℝ)
  set A := Real.log |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ)
  set u := (1 + Real.log (finrank ℚ F)) ^ (G s)
  set v := (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ)
  set ε := 1 / ((g : ℝ) + 1)
  set c := 1 - 2 / ((s : ℝ) + 1)
  have hQ : 0 ≤ Q := div_nonneg hP hrPos.le
  have hENonneg : 0 ≤ (G s : ℝ) * (A + u) := mul_nonneg hNonneg27 (by linarith)
  have h1 : h ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) := by
    calc h ≤ h * ((1 + ε) * c) := le_mul_of_one_le_right hhNonneg2 hAux
      _ = (1 + ε) * (c * h) := by ring
      _ ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) :=
          mul_le_mul_of_nonneg_left hineq (by linarith)
  have h2 : (1 + ε) * ((G s : ℝ) * (A + u)) + 1 ≤ (G' g : ℝ) * (A + v) := by
    have b1 : (1 + ε) * ((G s : ℝ) * (A + u)) ≤ 2 * ((G s : ℝ) * (A + v)) := by
      apply mul_le_mul (by linarith) _ hENonneg (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) hNonneg27
    have b2 : (2 * (G s : ℝ) + 1) * (A + v) ≤ (G' g : ℝ) * (A + v) :=
      mul_le_mul_of_nonneg_right hGrowthBound2 (by linarith)
    nlinarith
  calc diffHeight2 y / (finrank ℚ F : ℝ) ≤ h + 1 := hd
    _ ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) + 1 := by linarith
    _ = (1 + ε) * Q + ((1 + ε) * ((G s : ℝ) * (A + u)) + 1) := by ring
    _ ≤ (1 + ε) * Q + (G' g : ℝ) * (A + v) := by linarith

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
