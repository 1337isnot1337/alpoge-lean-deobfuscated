/- Reading edition
Defines erased products of conjugated linear forms and block diagonal matrices, proving
the vertex and flagged product equals this block matrix with nonzero constant terms.
-/

module
public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.Auxiliary.P.PolynomialCoefficientMatrices

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace ZetaTheory.GridApproximation.Scatter.ConjugateBlockProducts

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field ZetaTheory.GridApproximation.Scatter
open AuxiliaryTheory.LocalModels.PolynomialAction2 (val val_eq_sum_coeff mem_and_val_mul val_linearForm_pow linear_form_mul map_linearForm natDegree_linear_form_pow_le)

section Subst

variable {A : Type} [CommRing A]

theorem val_prod_eq_prod_val {ι : Type} (s : Finset ι) (p : A × A) (f : ι → A[X]) (n : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    val p (∑ i ∈ s, n i) (∏ i ∈ s, f i) = ∏ i ∈ s, val p (n i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_eq_sum_coeff]
  | @insert a s ha ih =>
    have hNatDegreeProdLe : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i :=
      (Polynomial.natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      mem_and_val_mul p (hf a (Finset.mem_insert_self a s)) hNatDegreeProdLe,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem sum_coeff_eq_val_map {e : ℕ} (he : 0 < e) (F : A[X]) (a c : A[X]) :
    ∑ j : Fin e, C (F.coeff j) * (a ^ (j : ℕ) * c ^ (e - 1 - j)) = val (a, c) (e - 1) (F.map C) := by
  rw [val_eq_sum_coeff]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem val_linearForm_pow2 (γ g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val (LocalModels.linearForm γ 0, LocalModels.linearForm γ 1) n ((LocalModels.linearForm g i ^ n).map C) = LocalModels.linearForm (g * γ) i ^ n := by
  rw [Polynomial.map_pow, map_linearForm, val_linearForm_pow, linear_form_mul]
  simp [Matrix.map_apply]

end Subst

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

def otherLinearFormsProduct (E : h.ExpansionData k) (b : ℕ) (v : Fin k) : (𝓞 L)[X] :=
  ∏ w ∈ Finset.univ.erase v, LocalModels.linearForm (E.mappedLift w * (E.mappedLift v)⁻¹) 0 ^ (2 * b)

def blockDiagonalProduct (E : h.ExpansionData k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  Matrix.of fun p p' => if p.1 = p'.1 then LocalModels.multMatrix (otherLinearFormsProduct E b p.1) (2 * b) (2 * b) p.2 p'.2 else 0

theorem mappedLift_mul_inv (E : h.ExpansionData k) (v : Fin k) : E.mappedLift v * (E.mappedLift v)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [E.one v]; exact isUnit_one)

theorem vertex_mul_flagged_eq_block (E : h.ExpansionData k) (b : ℕ) : vertexProduct E b * expansionCoeffMatrix E b = blockDiagonalProduct E b := by
  refine Matrix.ext fun p p' => ?_
  obtain ⟨v, i⟩ := p
  obtain ⟨v', i'⟩ := p'
  have hb : 0 < b := by have := i.2; omega
  have hk : 0 < k := Fin.pos v
  have he : 0 < expansionSize k b := by unfold expansionSize; positivity
  have hsum : (vertexProduct E b * expansionCoeffMatrix E b) (v, i) (v', i') =
      (∑ j : Fin (expansionSize k b), C ((shiftOverlap E v' ^ (i' : ℕ) * secondLinearForm E v' ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', shiftOverlap E w ^ (2 * b)).coeff j) *
        (LocalModels.linearForm (E.mappedLift v)⁻¹ 0 ^ (j : ℕ) * LocalModels.linearForm (E.mappedLift v)⁻¹ 1 ^ (expansionSize k b - 1 - j))).coeff i := by
    simp only [Matrix.mul_apply, vertexProduct, expansionCoeffMatrix, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hDegreeSplit : expansionSize k b - 1 = ((i' : ℕ) + (2 * b - 1 - i')) + ∑ w ∈ Finset.univ.erase v', 2 * b := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    unfold expansionSize
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hi := i'.2
    have h2 : 2 * (k' + 1) * b = (k' + 1 - 1) * (2 * b) + 2 * b := by
      simp only [Nat.add_sub_cancel]; ring
    rw [h2]
    generalize (k' + 1 - 1) * (2 * b) = M
    omega
  have hMonomialProduct : (shiftOverlap E v' ^ (i' : ℕ) * secondLinearForm E v' ^ (2 * b - 1 - i') *
      ∏ w ∈ Finset.univ.erase v', shiftOverlap E w ^ (2 * b)).map C =
      ((LocalModels.linearForm (E.mappedLift v') 0 ^ (i' : ℕ)).map C * (LocalModels.linearForm (E.mappedLift v') 1 ^ (2 * b - 1 - i')).map C) *
        ∏ w ∈ Finset.univ.erase v', (LocalModels.linearForm (E.mappedLift w) 0 ^ (2 * b)).map C := by
    simp only [shiftOverlap, secondLinearForm, Polynomial.map_mul, Polynomial.map_prod]
  have hFirstFormPowDegreeLe : ((LocalModels.linearForm (E.mappedLift v') 0 ^ (i' : ℕ)).map C).natDegree ≤ i' :=
    Polynomial.natDegree_map_le.trans (natDegree_linear_form_pow_le _ _ _)
  have hSecondFormPowDegreeLe : ((LocalModels.linearForm (E.mappedLift v') 1 ^ (2 * b - 1 - i')).map C).natDegree ≤ 2 * b - 1 - i' :=
    Polynomial.natDegree_map_le.trans (natDegree_linear_form_pow_le _ _ _)
  have hOtherFormPowDegreeLe : ∀ w ∈ Finset.univ.erase v', ((LocalModels.linearForm (E.mappedLift w) 0 ^ (2 * b)).map C).natDegree ≤ 2 * b :=
    fun w _ => Polynomial.natDegree_map_le.trans (natDegree_linear_form_pow_le _ _ _)
  have hFormPairDegreeLe : ((LocalModels.linearForm (E.mappedLift v') 0 ^ (i' : ℕ)).map C *
      (LocalModels.linearForm (E.mappedLift v') 1 ^ (2 * b - 1 - i')).map C).natDegree ≤ (i' : ℕ) + (2 * b - 1 - i') :=
    Polynomial.natDegree_mul_le.trans (add_le_add hFirstFormPowDegreeLe hSecondFormPowDegreeLe)
  have hOtherProdDegreeLe : (∏ w ∈ Finset.univ.erase v', (LocalModels.linearForm (E.mappedLift w) 0 ^ (2 * b)).map C).natDegree ≤
      ∑ w ∈ Finset.univ.erase v', 2 * b :=
    (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum hOtherFormPowDegreeLe)
  have hAppliedToProduct := sum_coeff_eq_val_map he (shiftOverlap E v' ^ (i' : ℕ) * secondLinearForm E v' ^ (2 * b - 1 - i') *
      ∏ w ∈ Finset.univ.erase v', shiftOverlap E w ^ (2 * b)) (LocalModels.linearForm (E.mappedLift v)⁻¹ 0) (LocalModels.linearForm (E.mappedLift v)⁻¹ 1)
  have hInverseFormsVal : val (LocalModels.linearForm (E.mappedLift v)⁻¹ 0, LocalModels.linearForm (E.mappedLift v)⁻¹ 1) (expansionSize k b - 1)
      ((shiftOverlap E v' ^ (i' : ℕ) * secondLinearForm E v' ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', shiftOverlap E w ^ (2 * b)).map C) =
      LocalModels.linearForm (E.mappedLift v' * (E.mappedLift v)⁻¹) 0 ^ (i' : ℕ) * LocalModels.linearForm (E.mappedLift v' * (E.mappedLift v)⁻¹) 1 ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', LocalModels.linearForm (E.mappedLift w * (E.mappedLift v)⁻¹) 0 ^ (2 * b) := by
    rw [hMonomialProduct, hDegreeSplit, mem_and_val_mul _ hFormPairDegreeLe hOtherProdDegreeLe, mem_and_val_mul _ hFirstFormPowDegreeLe hSecondFormPowDegreeLe, val_prod_eq_prod_val _ _ _ _ hOtherFormPowDegreeLe]
    simp only [val_linearForm_pow2]
  rw [hsum, hAppliedToProduct, hInverseFormsVal]
  have hX : LocalModels.linearForm (E.mappedLift v * (E.mappedLift v)⁻¹) 0 = X := by
    rw [mappedLift_mul_inv]; simp [LocalModels.linearForm]
  by_cases hWitness : v = v'
  · subst hWitness
    have h1 : LocalModels.linearForm (E.mappedLift v * (E.mappedLift v)⁻¹) 1 = 1 := by
      rw [mappedLift_mul_inv]; simp [LocalModels.linearForm]
    rw [hX, h1, one_pow, mul_one]
    simp only [blockDiagonalProduct, Matrix.of_apply, if_true, LocalModels.multMatrix, otherLinearFormsProduct]
    rw [mul_comm]
  · have hmem : v ∈ Finset.univ.erase v' := Finset.mem_erase.mpr ⟨hWitness, Finset.mem_univ _⟩
    have hdvd : (X : (𝓞 L)[X]) ^ (2 * b) ∣ ∏ w ∈ Finset.univ.erase v',
        LocalModels.linearForm (E.mappedLift w * (E.mappedLift v)⁻¹) 0 ^ (2 * b) := by
      have := Finset.dvd_prod_of_mem (fun w => LocalModels.linearForm (E.mappedLift w * (E.mappedLift v)⁻¹) 0 ^ (2 * b)) hmem
      simpa only [hX] using this
    have h0 := Polynomial.X_pow_dvd_iff.mp (Dvd.dvd.mul_left hdvd
      (LocalModels.linearForm (E.mappedLift v' * (E.mappedLift v)⁻¹) 0 ^ (i' : ℕ) * LocalModels.linearForm (E.mappedLift v' * (E.mappedLift v)⁻¹) 1 ^ (2 * b - 1 - i')))
      i i.2
    rw [h0]
    simp [blockDiagonalProduct, hWitness]

theorem mul_inv_zero_one_eq_cross (E : h.ExpansionData k) (v w : Fin k) :
    (E.mappedLift w * (E.mappedLift v)⁻¹) 0 1 = E.mappedLift w 0 1 * E.mappedLift v 0 0 - E.mappedLift w 0 0 * E.mappedLift v 0 1 := by
  rw [Matrix.inv_def, E.one v, Ring.inverse_one, one_smul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.adjugate_fin_two]
  simp
  ring

theorem erasedProduct_coeff_zero_ne_zero (E : h.ExpansionData k) (b : ℕ) (v : Fin k) : (otherLinearFormsProduct E b v).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, otherLinearFormsProduct, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => ?_
  rw [Polynomial.eval_pow]
  refine pow_ne_zero _ ?_
  have hw' : w ≠ v := Finset.ne_of_mem_erase hw
  have hc : ∀ u i j, E.g u i j = ((E.mappedLift u i j : 𝓞 L) : L) := fun u i j => by rw [E.cast u]; rfl
  simp only [LocalModels.linearForm, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_add]
  rw [mul_inv_zero_one_eq_cross]
  intro h0
  apply E.pairwise_first_rows_independent hw'
  rw [hc, hc, hc, hc]
  exact_mod_cast (show E.mappedLift w 0 0 * E.mappedLift v 0 1 = E.mappedLift w 0 1 * E.mappedLift v 0 0 by linear_combination -h0)

end ZetaTheory.GridApproximation.Scatter.ConjugateBlockProducts
