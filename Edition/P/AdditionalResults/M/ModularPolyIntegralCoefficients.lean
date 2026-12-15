/- Reading edition
Shows each coefficient of the modular polynomial equals a polynomial in j(τ) whose
coefficients are all algebraic integers.
-/

module

public import P.AdditionalResults.M.ModularPolynomialBasicProperties
public import P.AdditionalResults.H.HeckeJIntegralQExpansion
public import P.AdditionalResults.I.InvariantPolynomialsInJ
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace ModularInvariant

theorem exists_integral_coeff_poly (m k : ℕ) :
    ∃ P : ℂ[X], (∀ n, IsIntegral ℤ (P.coeff n)) ∧
      ∀ τ, (modularPoly m τ).coeff k = P.eval (jInvariant τ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨C ((1 : ℂ[X]).coeff k), fun n ↦ ?_, fun τ ↦ ?_⟩
    · rw [coeff_C, coeff_one]
      split_ifs <;> first | exact isIntegral_one | exact isIntegral_zero
    · simp [modularPoly, heckeReps]
  have hProdBound : ∀ τ, modularPoly m τ =
      ((Finset.univ.val.map fun x : heckeReps m ↦ jInvariant (heckeAct x τ)).map
        fun t ↦ X - C t).prod := by
    intro τ
    rw [Multiset.map_map, modularPoly, ← Finset.prod_coe_sort]
    rfl
  have hcard : ∀ τ, Multiset.card (Finset.univ.val.map fun x : heckeReps m ↦
      jInvariant (heckeAct x τ)) = (heckeReps m).card := by
    intro τ
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
  rcases lt_or_ge (heckeReps m).card k with hk | hk
  · refine ⟨0, fun n ↦ by simpa using isIntegral_zero, fun τ ↦ ?_⟩
    rw [eval_zero, hProdBound]
    apply coeff_eq_zero_of_natDegree_lt
    rwa [natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  choose c hc using fun x : heckeReps m ↦ exists_integral_qExpansion_heckeJ x.2
  have hF : ∀ γ : SL(2, ℤ), ∃ π : Equiv.Perm (heckeReps m), ∀ (i : heckeReps m) τ,
      jInvariant (heckeAct i (γ • τ)) = jInvariant (heckeAct (π i) τ) := by
    intro γ
    obtain ⟨e, he⟩ := exists_perm_heckeReps_smul m γ
    choose δ hδ using he
    exact ⟨e, fun i τ ↦ by rw [hδ i τ, jInvariant_smul]⟩
  obtain ⟨Q, -, -, hQ⟩ := exists_esymm_polynomial_in_j (⊤ : Ideal (integralClosure ℤ ℂ))
    (ι := heckeReps m) (F := fun x τ ↦ jInvariant (heckeAct x τ)) hm hF
    (fun _ _ ↦ Submodule.mem_top) hc ((heckeReps m).card - k)
  refine ⟨C ((-1 : ℂ) ^ ((heckeReps m).card - k)) * Q.map (algebraMap _ ℂ), fun n ↦ ?_,
    fun τ ↦ ?_⟩
  · rw [coeff_C_mul, coeff_map]
    exact (isIntegral_one.neg.pow _).mul (Q.coeff n).2
  · rw [hProdBound, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hk), hcard, eval_mul, eval_C,
      eval_map_algebraMap, ← hQ]

end ModularInvariant
