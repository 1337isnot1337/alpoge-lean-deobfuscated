/- Reading edition
Controls degrees and coefficient heights of iterated projective coordinate forms and their
linear combinations before applying the homogeneous dehomogenization bound.
-/

module

public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open MvPolynomial ProjectiveDynamics StatementData ArithmeticCore.V.Vojta

variable {F : Type} [Field F] [NumberField F]

private theorem variable_bound_succ (g : ℕ) (e : Fin 2) :
    BivariatePolynomialBound (g + 1) (X e : MvPolynomial (Fin 2) F) := by
  refine ⟨by rw [totalDegree_X]; omega, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp only [ht_one, ht_zero] <;> positivity

private theorem iterate_form_bound {G : ℕ → ℕ} (hG : Good G) (hC : BivariateSubstitutionBound G) {g d : ℕ}
    {f : ProjectiveDynamics F d} (hf : ProjectiveMapHeightBound g f) (j : ℕ) (e : Fin 2) :
    BivariatePolynomialBound (G^[j] (g + 1)) (f.iterateForms j e) := by
  induction j generalizing e with
  | zero => exact variable_bound_succ g e
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hC _ F _ _ ((hf.2 e).mono ((Nat.le_succ g).trans (hG.le_growth_iterate j _))) ih

private theorem bound_sub_scalar_mul {s g : ℕ} {A B : MvPolynomial (Fin 2) F} {β : F}
    (hA : BivariatePolynomialBound s A) (hB : BivariatePolynomialBound s B) (hβ : ht β ≤ g) :
    BivariatePolynomialBound (2 * s + g + 1) (A - C β * B) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (hA.1.trans (by omega)) ?_), fun m => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hB.1.trans (by omega)
  · rw [coeff_sub, coeff_C_mul]
    have h₁ := ht_sub_le (A.coeff m) (β * B.coeff m)
    have h₂ := ht_mul_le β (B.coeff m)
    have h₃ := hA.2 m
    have h₄ := hB.2 m
    have h₅ : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    push_cast
    linarith

theorem derive_iterate_fiber_poly_bound : IterateHeightFromSubstitution := by
  intro G G' hGrowth hD hC g F _ _ d f β i hf hβ hi
  have hG := hGrowth.1
  have hIterLe : G^[99] (G^[i] (g + 1)) ≤ G' g := by
    refine (hG.iterate_growth_bound2 (x := fun j => G^[j] (g + 1)) ?_ ?_ fun j _ => ?_).trans (hGrowth.2 g)
    · exact hi.trans (hG.le_growth_iterate 97 g)
    · have := hG.add_le_iterate 99 g
      simp only [Function.iterate_zero_apply]
      omega
    · simp only [Function.iterate_succ_apply']
      exact hG.iterate_growth_le_tower (i := 1) (j := 99) (by norm_num) le_rfl
  have hsize : 2 * G^[i] (g + 1) + g + 1 ≤ G' g := by
    have h₁ : G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[1] (G^[i] (g + 1)) :=
      hG.val_add_le (i := 0) le_rfl le_rfl
    have h₂ : G^[i] (g + 1) + G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[2] (G^[i] (g + 1)) :=
      hG.val_add_le h₁ (hG.le_growth_iterate 1 _)
    have h₃ := hG.le_growth_iterate i (g + 1)
    have h₄ := hG.iterate_growth_le_tower (i := 2) (j := 99) (b := G^[i] (g + 1)) (by norm_num) le_rfl
    omega
  have hA := iterate_form_bound hG hC hf i
  refine ⟨(hD _ _ F _ (f.preimage_form_isHomogeneous β i)
    (bound_sub_scalar_mul (hA 0) (hA 1) hβ)).mono hsize,
    (hD _ _ F _ (iterate_forms_isHomogeneous f i 1) (hA 1)).mono ?_⟩
  have := hG.le_growth_iterate 99 (G^[i] (g + 1))
  omega

end ArithmeticResults.HomogeneousMap
