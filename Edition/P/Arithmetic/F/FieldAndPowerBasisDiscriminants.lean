/- Reading edition
Uses linear independence of powers and integrality of basis coordinates to bound the
absolute field discriminant by the absolute discriminant of an integral primitive element.
-/

module

public import P.Arithmetic.P.PrimitiveElementAndDiscriminantCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Module

private lemma linearIndependent_powers_of_generator {F : Type} [Field F] [NumberField F] {α : F}
    (hα : IsIntegral ℤ α) (hgen : IntermediateField.adjoin ℚ {α} = ⊤) :
    LinearIndependent ℚ (fun i : Fin (finrank ℚ F) => α ^ (i : ℕ)) := by
  have hMinpolyDeg : (minpoly ℚ α).natDegree = finrank ℚ F := by
    rw [← IntermediateField.adjoin.finrank hα.tower_top, hgen, IntermediateField.finrank_top']
  have h := (linearIndependent_pow (K := ℚ) α).comp (Fin.cast hMinpolyDeg.symm) (Fin.cast_injective _)
  simpa [Function.comp_def] using h

private lemma isIntegral_integralBasis_repr {F : Type} [Field F] [NumberField F] {x : F}
    (hx : IsIntegral ℤ x) (k : Free.ChooseBasisIndex ℤ (𝓞 F)) :
    IsIntegral ℤ ((integralBasis F).repr x k) := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, algebraMap (𝓞 F) F y = x :=
    ⟨⟨x, (mem_integralClosure_iff ℤ F).mpr hx⟩, rfl⟩
  rw [integralBasis_repr_apply]
  exact isIntegral_algebraMap

theorem abs_field_discr_le_abs_power_discr : FieldDiscriminantLePowerDiscriminant := by
  intro F _ _ α hα hgen
  classical
  have hli := linearIndependent_powers_of_generator hα hgen
  let B : Basis (Fin (finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank' _ hli (Fintype.card_fin _)
  have hB : ⇑B = fun i : Fin (finrank ℚ F) => α ^ (i : ℕ) :=
    coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = finrank ℚ F := by
    rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  set b' := (integralBasis F).reindex (Fintype.equivFinOfCardEq hcard) with hb'
  have hM : ∀ i j, IsIntegral ℤ (b'.toMatrix B i j) := by
    intro i j
    rw [Basis.toMatrix_apply, hb', Basis.repr_reindex_apply, hB]
    exact isIntegral_integralBasis_repr (hα.pow _) _
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det hM)
  have hdisc : Algebra.discr ℚ B = (b'.toMatrix B).det ^ 2 * (discr F : ℚ) := by
    have h := Algebra.discr_of_matrix_vecMul (A := ℚ) (⇑b') (b'.toMatrix B)
    rw [b'.toMatrix_map_vecMul] at h
    rw [h, coe_discr, hb', Basis.coe_reindex, Algebra.discr_reindex]
  have hr0 : r ≠ 0 := by
    rintro rfl
    have h := Algebra.discr_not_zero_of_basis ℚ B
    rw [hdisc, ← hr] at h
    simp at h
  have key : ((Algebra.discr ℚ (fun i : Fin (finrank ℚ F) => α ^ (i : ℕ)) : ℚ) : ℝ) =
      (r : ℝ) ^ 2 * (discr F : ℝ) := by
    rw [← hB, hdisc, ← hr]
    simp
  rw [key, abs_mul, abs_pow]
  have h1 : (1 : ℝ) ≤ |(r : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hr0
  have h2 : (1 : ℝ) ≤ |(r : ℝ)| ^ 2 := one_le_pow₀ h1
  nlinarith [abs_nonneg (discr F : ℝ)]

end ArithmeticCore.UniformDegreeBound2
