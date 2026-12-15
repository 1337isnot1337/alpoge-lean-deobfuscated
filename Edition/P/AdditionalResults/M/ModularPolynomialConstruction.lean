/- Reading edition
Constructs the classical modular polynomial from coset representatives of level n+1,
bounding its degrees, showing its leading coefficient is a nonzero constant, and proving
its zeros are exactly modular related pairs.
-/

import Mathlib
import P.AdditionalResults.M.ModularPolynomialFromNorms
import P.AdditionalResults.Z.ZilberPinkReductionInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.ZilberPinkReductionInterfaces.ModularPolynomialConstruction

open UpperHalfPlane ModularForm ModularUnlikelyIntersections.J.ModularPolynomialConstruction2
open scoped MatrixGroups Pointwise

noncomputable section

def firstColumnMod (N : ℕ) (γ : SL(2, ℤ)) : ZMod N × ZMod N :=
  (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ZMod N), ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod N))

theorem mapGL_coe_matrix2 (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j => (((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) := by
  ext i j
  rfl

theorem mem_bounded_rep_of_dvd (n : ℕ) (δ : SL(2, ℤ))
    (h : ((n + 1 : ℕ) : ℤ) ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) :
    Matrix.SpecialLinearGroup.mapGL ℝ δ ∈ BoundedRepresentation n := by
  obtain ⟨c, hc⟩ := h
  have hDetOne : (δ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := δ.2
  rw [Matrix.det_fin_two, hc] at hDetOne
  let δ' : SL(2, ℤ) := ⟨!![(δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
      ((n + 1 : ℕ) : ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1; c, (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1],
    by rw [Matrix.det_fin_two_of]; linear_combination hDetOne⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
  refine ⟨δ', ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, mapGL_coe_matrix2, mapGL_coe_matrix2, diagScaleR_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [δ', Matrix.mul_apply, Fin.sum_univ_two, hc] <;> ring

theorem coset_eq_of_vector_eq (n : ℕ) (γ γ' : SL(2, ℤ)) (h : firstColumnMod (n + 1) γ = firstColumnMod (n + 1) γ') :
    cosetOf n γ = cosetOf n γ' := by
  unfold cosetOf
  refine QuotientGroup.eq.mpr ?_
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← map_inv, ← map_mul]
  apply mem_bounded_rep_of_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [firstColumnMod, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  rw [← h1, ← h2]
  ring

theorem card_coset_reps_le (n : ℕ) : Nat.card (BoundedFormData n) ≤ (n + 1) ^ 2 := by
  have hinj : Function.Injective
      (fun q : BoundedFormData n => firstColumnMod (n + 1) (Classical.choose (rep n q))) := by
    intro q q' hq
    calc q = cosetOf n (Classical.choose (rep n q)) := Classical.choose_spec (rep n q)
      _ = cosetOf n (Classical.choose (rep n q')) := coset_eq_of_vector_eq n _ _ hq
      _ = q' := (Classical.choose_spec (rep n q')).symm
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_zmod] at h
  rw [sq]
  exact h

theorem linear_poly_degree_leading (a b : ℂ) (hb : b ≠ 0) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree = 1 ∧
      (Polynomial.C a - Polynomial.C b * Polynomial.X).leadingCoeff = -b := by
  have e : Polynomial.C a - Polynomial.C b * Polynomial.X =
      Polynomial.C (-b) * Polynomial.X + Polynomial.C a := by
    rw [Polynomial.C_neg]; ring
  rw [e]
  exact ⟨Polynomial.natDegree_linear (neg_ne_zero.mpr hb),
    Polynomial.leadingCoeff_linear (neg_ne_zero.mpr hb)⟩

theorem slash_discriminant_ne_zero (n : ℕ) (q : BoundedFormData n) (τ : ℍ) : extendModuli discForm n q τ ≠ 0 := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [cosetValue_cosetOf, discForm_apply]
  exact mul_ne_zero (slashFactor_ne_zero n γ τ) (discriminant_ne_zero _)

theorem modular_poly_leading_ne_zero (n : ℕ) (τ : ℍ) : (modularNormPoly n τ).coeff (Nat.card (BoundedFormData n)) ≠ 0 := by
  let _ := Fintype.ofFinite (BoundedFormData n)
  have hd : ∀ q : BoundedFormData n, (Polynomial.C (extendModuli GeometricPointStabilizers n q τ) - Polynomial.C (extendModuli discForm n q τ) *
      Polynomial.X).natDegree = 1 ∧ (Polynomial.C (extendModuli GeometricPointStabilizers n q τ) - Polynomial.C (extendModuli discForm n q τ) *
      Polynomial.X).leadingCoeff = -extendModuli discForm n q τ := fun q => linear_poly_degree_leading _ _ (slash_discriminant_ne_zero n q τ)
  have hCoeffFactor : ∀ q ∈ (Finset.univ : Finset (BoundedFormData n)), (Polynomial.C (extendModuli GeometricPointStabilizers n q τ) -
      Polynomial.C (extendModuli discForm n q τ) * Polynomial.X) ≠ 0 := by
    intro q _ h0
    have := (hd q).1
    rw [h0, Polynomial.natDegree_zero] at this
    exact zero_ne_one this
  have hdeg : (modularNormPoly n τ).natDegree = Nat.card (BoundedFormData n) := by
    rw [modularNormPoly, Polynomial.natDegree_prod _ _ hCoeffFactor, Nat.card_eq_fintype_card]
    simp [fun q => (hd q).1]
  rw [← hdeg, Polynomial.coeff_natDegree, modularNormPoly, Polynomial.leadingCoeff_prod,
    Finset.prod_ne_zero_iff]
  intro q _
  rw [(hd q).2]
  exact neg_ne_zero.mpr (slash_discriminant_ne_zero n q τ)

theorem modular_poly_coeff_eval (n : ℕ) (τ : ℍ) (i : ℕ) :
    ((constrainedValue n).coeff i).eval (ModularUnlikelyIntersections.jScaled τ) =
      (modularNormPoly n τ).coeff i * (discriminant τ ^ Nat.card (BoundedFormData n))⁻¹ := by
  have e : (constrainedValue n).map (Polynomial.evalRingHom (ModularUnlikelyIntersections.jScaled τ)) =
      modularNormPoly n τ * Polynomial.C (discriminant τ ^ Nat.card (BoundedFormData n))⁻¹ := by
    apply Polynomial.funext
    intro y
    rw [Polynomial.map_evalRingHom_eval, evalEval_modularPoly, Polynomial.eval_mul, Polynomial.eval_C,
      div_eq_mul_inv]
  have := congrArg (fun p => Polynomial.coeff p i) e
  simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_mul_C] at this
  exact this

theorem j_surjective2 (x : ℂ) : ∃ τ : ℍ, ModularUnlikelyIntersections.jScaled τ = x := ModularUnlikelyIntersections.J.siegel_action_properties x

theorem leading_coeff_const (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ (constrainedValue n).coeff (Nat.card (BoundedFormData n)) = Polynomial.C c := by
  set p := (constrainedValue n).coeff (Nat.card (BoundedFormData n))
  have hEvalNeZero : ∀ x : ℂ, p.eval x ≠ 0 := by
    intro x
    obtain ⟨τ, rfl⟩ := j_surjective2 x
    rw [modular_poly_coeff_eval]
    exact mul_ne_zero (modular_poly_leading_ne_zero n τ) (inv_ne_zero (pow_ne_zero _ (discriminant_ne_zero τ)))
  have h0 : p.natDegree = 0 := by
    by_contra h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree (fun h' => by rw [h'] at h; exact h rfl)]
      exact_mod_cast h)
    exact hEvalNeZero z (by rw [Polynomial.IsRoot.def] at hz; exact hz)
  refine ⟨p.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
  intro hc
  apply hEvalNeZero 0
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, Polynomial.eval_C]

theorem modular_poly_degree_le (n : ℕ) : (constrainedValue n).natDegree ≤ Nat.card (BoundedFormData n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  apply Polynomial.funext
  intro x
  obtain ⟨τ, rfl⟩ := j_surjective2 x
  rw [modular_poly_coeff_eval, Polynomial.eval_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (modularNormPoly_natDegree_le n τ) (by exact_mod_cast hi)),
    zero_mul]

theorem modular_poly_coeff_degree_le (n i : ℕ) : ((constrainedValue n).coeff i).natDegree ≤ Nat.card (BoundedFormData n) := by
  rw [constrainedValue, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
  exact (Classical.choose_spec (level_one_form_eq_disc_pow_poly_j _ (HeightElimination n k))).1

theorem modular_poly_zero_iff_related (n : ℕ) (x y : ℂ) :
    Polynomial.evalEval x y (constrainedValue n) = 0 ↔ ModularUnlikelyIntersections.IsModularRelated (n + 1) x y := by
  have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (BoundedFormData n) ≠ 0 :=
    fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
  constructor
  · intro h
    obtain ⟨τ, rfl⟩ := ModularUnlikelyIntersections.J.siegel_action_properties x
    rw [evalEval_modularPoly, div_eq_zero_iff, or_iff_left (hΔ τ), modularNormPoly_eval_eq_zero_iff] at h
    obtain ⟨γ, hγ⟩ := h
    refine ⟨γ⁻¹ • τ, scaleMatReal n • (γ⁻¹ • τ), ?_, ?_, hγ.symm⟩
    · exact diagScaleR_smul n _
    · exact ((ModularUnlikelyIntersections.J.JAnalyticFacts.j_invariant_and_discriminant_transform γ⁻¹ τ).1).symm
  · rintro ⟨σ, σ', hσ', rfl, rfl⟩
    rw [evalEval_modularPoly, div_eq_zero_iff, or_iff_left (hΔ σ), modularNormPoly_eval_eq_zero_iff]
    refine ⟨1, ?_⟩
    have h1 : scaleMatReal n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
      apply UpperHalfPlane.ext
      rw [inv_one, one_smul, diagScaleR_smul, hσ']
    rw [h1]

theorem modular_poly_exists_holds : ModularFiniteness.ZilberPinkReductionInterfaces.modularPolyExists := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨c, hc0, hc⟩ := leading_coeff_const n
  have hdeg : (constrainedValue n).natDegree = Nat.card (BoundedFormData n) := by
    refine le_antisymm (modular_poly_degree_le n) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hc]
    exact Polynomial.C_ne_zero.mpr hc0
  refine ⟨Nat.card (BoundedFormData n), constrainedValue n * Polynomial.C (Polynomial.C c⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · calc Nat.card (BoundedFormData n) ≤ (n + 1) ^ 2 := card_coset_reps_le n
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff, hdeg, hc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1]
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (modular_poly_degree_le n)
  · intro i
    rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (modular_poly_coeff_degree_le n i)
  · intro x y
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C,
      mul_eq_zero, or_iff_left (inv_ne_zero hc0)]
    exact modular_poly_zero_iff_related n x y

end

end ModularFiniteness.ZilberPinkReductionInterfaces.ModularPolynomialConstruction
