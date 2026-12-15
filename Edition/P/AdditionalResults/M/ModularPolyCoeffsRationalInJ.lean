/- Reading edition
Shows each coefficient of the modular polynomial is a rational polynomial in j(τ), by
expressing elementary symmetric functions through power sums of the conjugate j-values.
-/

module

public import P.AdditionalResults.M.ModularPolynomialBasicProperties
public import P.AdditionalResults.P.PowerSumQExpansions
public import P.AdditionalResults.I.InvariantPolynomialsInJ
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace ModularInvariant

private def jPolyAlgebra : Subalgebra ℚ (ℍ → ℂ) :=
  (Polynomial.aeval (R := ℚ) (jInvariant : ℍ → ℂ)).range

private theorem mem_jPolyAlgebra_iff {f : ℍ → ℂ} :
    f ∈ jPolyAlgebra ↔ ∃ P : ℚ[X], ∀ τ, f τ = (P.map (algebraMap ℚ ℂ)).eval (jInvariant τ) := by
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨P, fun τ ↦ ?_⟩, fun ⟨P, hP⟩ ↦ ⟨P, funext fun τ ↦ ?_⟩⟩
  · rw [← hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) jInvariant P).symm
  · rw [hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) jInvariant P).symm

private def modularFunctionAt (m : ℕ) (x : heckeReps m) : ℍ → ℂ := fun τ ↦ jInvariant (heckeAct x τ)

private theorem aeval_heckeJ_apply (m : ℕ) (p : MvPolynomial (heckeReps m) ℚ) (τ : ℍ) :
    MvPolynomial.aeval (modularFunctionAt m) p τ = MvPolynomial.aeval (fun x ↦ modularFunctionAt m x τ) p :=
  MvPolynomial.comp_aeval_apply (f := modularFunctionAt m) (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) p

private theorem psum_heckeJ_mem (m r : ℕ) :
    MvPolynomial.aeval (modularFunctionAt m) (MvPolynomial.psum (heckeReps m) ℚ r) ∈ jPolyAlgebra := by
  have hFun : MvPolynomial.aeval (modularFunctionAt m) (MvPolynomial.psum (heckeReps m) ℚ r) =
      fun τ ↦ ∑ x ∈ heckeReps m, jInvariant (heckeAct x τ) ^ r := by
    funext τ
    rw [aeval_heckeJ_apply, ← Finset.sum_coe_sort (heckeReps m)]
    simp [MvPolynomial.psum, modularFunctionAt]
  rw [hFun]
  obtain ⟨c, hc⟩ := exists_qExpansion_power_sum m r
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      ∑ x ∈ heckeReps m, jInvariant (heckeAct x (γ • τ)) ^ r =
        ∑ x ∈ heckeReps m, jInvariant (heckeAct x τ) ^ r := by
    intro γ τ
    obtain ⟨e, he⟩ := exists_perm_heckeReps_smul m γ
    rw [← Finset.sum_coe_sort (heckeReps m), ← Finset.sum_coe_sort (heckeReps m)]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    obtain ⟨δ, hδ⟩ := he x
    rw [hδ, jInvariant_smul]
  obtain ⟨P, -, -, hP⟩ :=
    exists_polynomial_in_j_of_invariant (⊤ : Ideal ℤ) one_pos hinv (fun _ ↦ Submodule.mem_top) hc
  refine mem_jPolyAlgebra_iff.mpr ⟨P.map (algebraMap ℤ ℚ), fun τ ↦ (hP τ).trans ?_⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap]

private theorem esymm_heckeJ_mem (m k : ℕ) :
    MvPolynomial.aeval (modularFunctionAt m) (MvPolynomial.esymm (heckeReps m) ℚ k) ∈ jPolyAlgebra := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [jPolyAlgebra.one_mem]
  have h := congrArg (MvPolynomial.aeval (modularFunctionAt m))
    (MvPolynomial.mul_esymm_eq_sum (heckeReps m) ℚ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at h
  have hmem : (k : ℍ → ℂ) *
      MvPolynomial.aeval (modularFunctionAt m) (MvPolynomial.esymm (heckeReps m) ℚ k) ∈ jPolyAlgebra := by
    rw [h]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun a ha ↦ ?_)
    exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ (Finset.mem_filter.mp ha).2))
      (psum_heckeJ_mem m a.2)
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ] at hmem
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  simpa [smul_smul, inv_mul_cancel₀ hk'] using jPolyAlgebra.smul_mem hmem (k : ℚ)⁻¹

theorem coeff_modularPoly_rational_in_j (m k : ℕ) :
    ∃ P : ℚ[X], ∀ τ,
      (modularPoly m τ).coeff k = (P.map (algebraMap ℚ ℂ)).eval (jInvariant τ) := by
  refine mem_jPolyAlgebra_iff (f := fun τ ↦ (modularPoly m τ).coeff k) |>.mp ?_
  rcases le_or_gt k (heckeReps m).card with hk | hk
  · have h : (fun τ ↦ (modularPoly m τ).coeff k) = (-1) ^ ((heckeReps m).card - k) *
        MvPolynomial.aeval (modularFunctionAt m)
          (MvPolynomial.esymm (heckeReps m) ℚ ((heckeReps m).card - k)) := by
      funext τ
      have hProdBound : modularPoly m τ = ((Finset.univ.val.map fun x : heckeReps m ↦
          jInvariant (heckeAct x τ)).map fun t ↦ X - C t).prod := by
        rw [modularPoly, ← Finset.prod_coe_sort, Finset.prod_eq_multiset_prod, Multiset.map_map]
        rfl
      have hcard : Multiset.card (Finset.univ.val.map fun x : heckeReps m ↦
          jInvariant (heckeAct x τ)) = (heckeReps m).card := by
        rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
      rw [hProdBound, Multiset.prod_X_sub_C_coeff _ (hcard ▸ hk), hcard]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
      rw [aeval_heckeJ_apply, MvPolynomial.aeval_esymm_eq_multiset_esymm]
      rfl
    rw [h]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (esymm_heckeJ_mem m _)
  · have h : (fun τ ↦ (modularPoly m τ).coeff k) = 0 := funext fun τ ↦
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_modularPoly]; exact hk)
    rw [h]
    exact zero_mem _

end ModularInvariant
