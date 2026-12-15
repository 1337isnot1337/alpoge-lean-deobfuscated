/- Reading edition
Uses degree bounds for resultants and leading coefficients to find a natural shift at most
2δ² + δ giving a separable fiber of unchanged degree.
-/

import P.Arithmetic.S.ShiftedReciprocalMonicModel
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module D

section Helpers

variable {S : Type*} [CommRing S]

private lemma coeff_coeff_as_polynomial_in_y2 (G : MvPolynomial (Fin 2) S) (j k : ℕ) :
    ((toBivariate4 G).coeff j).coeff k = G.coeff (Finsupp.single 0 k + Finsupp.single 1 j) := by
  refine MvPolynomial.induction_on' G (fun s c => ?_) (fun p q hp hq => ?_)
  · have hs : toBivariate4 (MvPolynomial.monomial s c) = C (C c * X ^ s 0) * X ^ s 1 := by
      simp [toBivariate4, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, C_mul, C_pow, mul_assoc]
    have key : s = Finsupp.single 0 k + Finsupp.single 1 j ↔ j = s 1 ∧ k = s 0 := by
      constructor
      · rintro rfl
        simp
      · rintro ⟨h1, h0⟩
        ext i
        fin_cases i <;> simp [h0, h1]
    rw [hs, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases h : j = s 1 ∧ k = s 0
    · rw [ite_eq_left h.1, coeff_C_mul_X_pow, ite_eq_left h.2, ite_eq_left (key.mpr h)]
    · rw [ite_eq_right (mt key.mp h)]
      by_cases h1 : j = s 1
      · rw [ite_eq_left h1, coeff_C_mul_X_pow, ite_eq_right (fun h0 => h ⟨h1, h0⟩)]
      · rw [ite_eq_right h1, coeff_zero]
  · rw [show toBivariate4 (p + q) = toBivariate4 p + toBivariate4 q from MvPolynomial.eval₂_add _ _, coeff_add, coeff_add, hp, hq]
    simp

private lemma exponent_sum_le_of_nested_coeff_ne_zero (G : MvPolynomial (Fin 2) S) {j k : ℕ}
    (h : ((toBivariate4 G).coeff j).coeff k ≠ 0) : k + j ≤ G.totalDegree := by
  rw [coeff_coeff_as_polynomial_in_y2] at h
  have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  simpa [Finsupp.sum_add_index', Finsupp.sum_single_index] using this

private lemma nat_degree_coeff_as_polynomial_in_y_le (G : MvPolynomial (Fin 2) S) (j : ℕ) :
    ((toBivariate4 G).coeff j).natDegree ≤ G.totalDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra h
  have := exponent_sum_le_of_nested_coeff_ne_zero G h
  omega

private lemma nat_degree_to_bivariate_le_total_degree (G : MvPolynomial (Fin 2) S) :
    (toBivariate4 G).natDegree ≤ G.totalDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext k
  by_contra h
  have := exponent_sum_le_of_nested_coeff_ne_zero G h
  omega

private lemma as_polynomial_in_y_map {T : Type*} [CommRing T] (f : S →+* T) (G : MvPolynomial (Fin 2) S) :
    toBivariate4 (MvPolynomial.map f G) = (toBivariate4 G).map (mapRingHom f) := by
  ext j k
  simp [coeff_coeff_as_polynomial_in_y2, Polynomial.coeff_map, MvPolynomial.coeff_map]

private def asPolynomialInYEquiv : MvPolynomial (Fin 2) S ≃+* S[X][X] :=
  RingEquiv.ofRingHom
    (MvPolynomial.eval₂Hom ((C : S[X] →+* S[X][X]).comp (C : S →+* S[X])) ![C X, X])
    (eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1))
    (by
      refine ringHom_ext' (ringHom_ext' ?_ ?_) ?_
      · ext r
        simp
      · simp
      · simp)
    (by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp
      · fin_cases i <;> simp)

private lemma nat_degree_det_le_card_mul4 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n S[X]) (d : ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d) : A.det.natDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def]
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : n, d := Finset.sum_le_sum (fun i _ => h _ _)
    _ = Fintype.card n * d := by simp

private lemma nat_degree_resultant_le4 (f g : S[X][X]) (m n d : ℕ) (hf : ∀ k, (f.coeff k).natDegree ≤ d)
    (hg : ∀ k, (g.coeff k).natDegree ≤ d) : (resultant f g m n).natDegree ≤ (m + n) * d := by
  rw [resultant]
  refine (nat_degree_det_le_card_mul4 _ d (fun i j => ?_)).trans (by simp)
  induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right] <;> split_ifs <;> simp [hf, hg]

end Helpers

variable {K : Type} [Field K] [NumberField K]

theorem exists_small_separable_specialization2 (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (i : K →+* AlgNumbers) (δ : ℕ) (hδ : G₀.totalDegree ≤ δ)
    (hirr : Irreducible (MvPolynomial.map (i.comp (algebraMap (𝓞 K) K)) G₀)) (hy : 0 < (toBivariate4 G₀).natDegree) :
    ∃ e : ℕ, e ≤ 2 * δ ^ 2 + δ ∧ (toBivariate4 G₀).leadingCoeff.eval (e : 𝓞 K) ≠ 0 ∧
      (((toBivariate4 G₀).map (evalRingHom (e : 𝓞 K))).map (algebraMap (𝓞 K) K)).Separable := by
  classical
  set A := toBivariate4 G₀ with hA
  set φ : 𝓞 K →+* AlgNumbers := i.comp (algebraMap (𝓞 K) K) with hPhiEq4
  have hφ : Function.Injective φ := i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hMapRingHomInj : Function.Injective (mapRingHom φ) := map_injective φ hφ
  obtain ⟨B, hB⟩ : ∃ B : AlgNumbers[X][X], B = A.map (mapRingHom φ) := ⟨_, rfl⟩
  have hDegreeBEqA : B.natDegree = A.natDegree := by rw [hB]; exact natDegree_map_eq_of_injective hMapRingHomInj A
  have hBIrreducible : Irreducible B := by
    have := (MulEquiv.irreducible_iff (asPolynomialInYEquiv (S := AlgNumbers))).mpr hirr
    rwa [show asPolynomialInYEquiv (MvPolynomial.map φ G₀) = B from hB ▸ as_polynomial_in_y_map φ G₀] at this
  have hprim : B.IsPrimitive := hBIrreducible.isPrimitive (by omega)
  have hMapBSeparable : (B.map (algebraMap AlgNumbers[X] (FractionRing AlgNumbers[X]))).Separable :=
    ((hprim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing AlgNumbers[X])).mp hBIrreducible).separable
  have hψ : Function.Injective (algebraMap AlgNumbers[X] (FractionRing AlgNumbers[X])) := IsFractionRing.injective _ _
  have hResultantNe : resultant B (derivative B) ≠ 0 := by
    intro h0
    have h1 : resultant (B.map (algebraMap AlgNumbers[X] (FractionRing AlgNumbers[X])))
        (derivative (B.map (algebraMap AlgNumbers[X] (FractionRing AlgNumbers[X])))) =
        algebraMap AlgNumbers[X] (FractionRing AlgNumbers[X]) (resultant B (derivative B)) := by
      rw [derivative_map, natDegree_map_eq_of_injective hψ, natDegree_map_eq_of_injective hψ,
        resultant_map_map]
    exact resultant_ne_zero _ _ hMapBSeparable (by rw [h1, h0, map_zero])
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant B (derivative B) le_rfl le_rfl
    (Or.inl (by omega))
  have hCoeffDegree : ∀ k, (A.coeff k).natDegree ≤ δ := fun k => (nat_degree_coeff_as_polynomial_in_y_le G₀ k).trans hδ
  have hADegreeLe : A.natDegree ≤ δ := (nat_degree_to_bivariate_le_total_degree G₀).trans hδ
  have hBCoeffDegree : ∀ k, (B.coeff k).natDegree ≤ δ := fun k => by
    rw [hB, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (hCoeffDegree k)
  have hDerivativeCoeffDegree : ∀ k, ((derivative B).coeff k).natDegree ≤ δ := fun k => by
    rw [coeff_derivative]
    have : ((k : AlgNumbers[X]) + 1).natDegree = 0 := by rw [← Nat.cast_succ, natDegree_natCast]
    exact natDegree_mul_le.trans (by rw [this, add_zero]; exact hBCoeffDegree (k + 1))
  have hResultantDegreeLe : (resultant B (derivative B)).natDegree ≤ (A.natDegree + (A.natDegree - 1)) * δ := by
    refine (nat_degree_resultant_le4 B (derivative B) _ _ δ hBCoeffDegree hDerivativeCoeffDegree).trans ?_
    have := natDegree_derivative_le B
    exact Nat.mul_le_mul_right _ (by omega)
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hLeadingCoeffNe : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have hLeadingCoeffDegreeLe : B.leadingCoeff.natDegree ≤ δ := hBCoeffDegree _
  have hLeadingCoeffMap : B.leadingCoeff = A.leadingCoeff.map φ := by
    rw [hB, leadingCoeff_map_of_injective hMapRingHomInj, coe_mapRingHom]
  have hLeadingMulResultantNe : B.leadingCoeff * resultant B (derivative B) ≠ 0 := mul_ne_zero hLeadingCoeffNe hResultantNe
  have hProductDegreeLe : (B.leadingCoeff * resultant B (derivative B)).natDegree ≤ 2 * δ ^ 2 := by
    refine natDegree_mul_le.trans ?_
    have h2 : (A.natDegree + (A.natDegree - 1)) * δ + δ = 2 * A.natDegree * δ := by
      have : A.natDegree + (A.natDegree - 1) + 1 = 2 * A.natDegree := by omega
      rw [← this]
      ring
    have h3 : 2 * A.natDegree * δ ≤ 2 * δ ^ 2 := by
      rw [sq, mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right δ hADegreeLe)
    linarith
  obtain ⟨e, he, hEval⟩ : ∃ e ∈ Finset.range (2 * δ ^ 2 + δ + 1),
      (B.leadingCoeff * resultant B (derivative B)).eval (e : AlgNumbers) ≠ 0 := by
    by_contra! h
    have hsub : (Finset.range (2 * δ ^ 2 + δ + 1)).image (Nat.cast : ℕ → AlgNumbers) ⊆
        (B.leadingCoeff * resultant B (derivative B)).roots.toFinset := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hLeadingMulResultantNe]
      exact h e he
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at h1
    have h2 := (Multiset.toFinset_card_le _).trans (card_roots' (B.leadingCoeff * resultant B (derivative B)))
    linarith
  rw [eval_mul, mul_ne_zero_iff] at hEval
  obtain ⟨hEvalNe, hEvalAux⟩ := hEval
  refine ⟨e, Nat.lt_succ_iff.mp (Finset.mem_range.mp he), fun h0 => hEvalNe ?_, ?_⟩
  · rw [hLeadingCoeffMap, eval_map, ← map_natCast φ e, eval₂_at_apply, h0, map_zero]
  ·
    rw [← separable_map i, Polynomial.map_map, Polynomial.map_map]
    have hcomp : (i.comp (algebraMap (𝓞 K) K)).comp (evalRingHom (e : 𝓞 K)) =
        (evalRingHom (e : AlgNumbers)).comp (mapRingHom φ) := by
      refine RingHom.ext fun q => ?_
      simp only [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom]
      rw [eval_map, ← map_natCast φ e, eval₂_at_apply]
      rfl
    rw [hcomp, ← Polynomial.map_map, ← hB]
    have hMapEvalEq := congrArg (Polynomial.map (evalRingHom (e : AlgNumbers))) hPQ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, coe_evalRingHom] at hMapEvalEq
    rw [← derivative_map] at hMapEvalEq
    refine ⟨C ((resultant B (derivative B)).eval (e : AlgNumbers))⁻¹ * P.map (evalRingHom (e : AlgNumbers)),
      C ((resultant B (derivative B)).eval (e : AlgNumbers))⁻¹ * Q.map (evalRingHom (e : AlgNumbers)), ?_⟩
    have hc : C ((resultant B (derivative B)).eval (e : AlgNumbers))⁻¹ * C ((resultant B (derivative B)).eval (e : AlgNumbers)) =
        (1 : AlgNumbers[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hEvalAux, C_1]
    linear_combination C ((resultant B (derivative B)).eval (e : AlgNumbers))⁻¹ * hMapEvalEq + hc

end ArithmeticCore.PlaneModel2
