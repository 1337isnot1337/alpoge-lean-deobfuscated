/- Reading edition
Uses Fourier coefficient vanishing and bihomogeneous decomposition to show every
polynomial relation among theta functions lies in the span of relations with cyclotomic
coefficients.
-/

module
public import P.AbelianHeights.T.ThetaPolynomialExponentialExpansion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private def monomialSum2 {X : Type*} (S : Finset (X →₀ ℕ)) :
    (S → ℂ) →ₗ[ℂ] MvPolynomial X ℂ where
  toFun q := ∑ m : S, monomial (m : X →₀ ℕ) (q m)
  map_add' q q' := by simp [Finset.sum_add_distrib]
  map_smul' c q := by simp [Finset.smul_sum, smul_monomial]

private theorem coeff_monomialSum_self {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    (m : S) :
    (monomialSum2 S q).coeff m = q m := by
  classical
  change (∑ m' : S, monomial (m' : X →₀ ℕ) (q m')).coeff m = q m
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp [coeff_monomial]
  · intro b _ hb
    have hb' : (b : X →₀ ℕ) ≠ m := fun h => hb (Subtype.ext h)
    simp [coeff_monomial, hb']
  · exact fun h => absurd (Finset.mem_univ m) h

private theorem coeff_monomialSum_mem {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    {K : Subfield ℂ} (hq : ∀ m, q m ∈ K) (n : X →₀ ℕ) :
    (monomialSum2 S q).coeff n ∈ K := by
  classical
  change (∑ m : S, monomial (m : X →₀ ℕ) (q m)).coeff n ∈ K
  rw [coeff_sum]
  refine sum_mem fun m _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq m
  · exact zero_mem _

private theorem support_monomialSum_subset {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ) :
    (monomialSum2 S q).support ⊆ S := by
  classical
  intro n hn
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp (support_sum hn)
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  exact m.2

private theorem monomialSum_coeff_eq {X : Type*} (Q : MvPolynomial X ℂ) :
    monomialSum2 Q.support (fun m => Q.coeff m) = Q := by
  change ∑ m : Q.support, monomial (m : X →₀ ℕ) (Q.coeff m) = Q
  rw [Finset.sum_coe_sort Q.support (fun m => monomial m (Q.coeff m))]
  exact support_sum_monomial_coeff Q

private theorem bihomogeneousPart_eq_self_or_zero
    {Q : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, constantDegree m = d ∧ functionDegree2 m = e) (d' e' : ℕ) :
    bihomogeneousPart d' e' Q = Q ∨ bihomogeneousPart d' e' Q = 0 := by
  unfold bihomogeneousPart
  by_cases hde : d' = d ∧ e' = e
  · left
    obtain ⟨rfl, rfl⟩ := hde
    rw [Finset.filter_true_of_mem hQ]
    exact support_sum_monomial_coeff Q
  · right
    rw [Finset.filter_false_of_mem]
    · simp
    · rintro m hm ⟨h1, h2⟩
      exact hde ⟨h1.symm.trans (hQ m hm).1, h2.symm.trans (hQ m hm).2⟩

private theorem mem_relationIdeal_of_bihomogeneous
    (hcomp : ideal_mem_iff_parts_vanish g M) (hCompat49 : poly_hasSum_expansion g M) (hM : 0 < M)
    {Q : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, constantDegree m = d ∧ functionDegree2 m = e)
    (hF : ∀ A v, polyFourierCoeff Q A v = 0) : Q ∈ thetaImageVanishingIdeal g M := by
  rw [hcomp]
  intro d' e' τ z hτ
  have hEvalQ : eval (thetaEvalVector M τ z) Q = 0 := by
    obtain ⟨-, hs⟩ := hCompat49 hM Q τ z hτ
    simp only [hF, zero_mul] at hs
    exact hs.unique hasSum_zero
  rcases bihomogeneousPart_eq_self_or_zero hQ d' e' with h | h
  · rw [h]; exact hEvalQ
  · rw [h]; exact map_zero _

private theorem fourierCoeff_vanish_of_eval_zero
    (hfin : exponent_fibers_finite g M) (hCompat49 : poly_hasSum_expansion g M)
    (huniq : exp_series_coeffs_unique g) (hScaleEq24 : coeff_cyclotomic_and_integral g M) (hM : 0 < M)
    {Q : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ}
    (hQ : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), sourceSiegel τ →
      eval (thetaEvalVector M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : polyFourierCoeff Q A v = 0 := by
  have h := huniq (M ^ 2) (fun shiftPair3 => polyFourierCoeff Q shiftPair3.1 shiftPair3.2) (pow_pos hM 2) ?_ ?_
  · exact congrFun h (A, v)
  · intro shiftPair3 hSumNe
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSumNe
    exact (hScaleEq24 hfin hM m shiftPair3.1 shiftPair3.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hh⟩ := hCompat49 hM Q τ z hτ
    rw [hQ τ z hτ] at hh
    exact ⟨hs, hh⟩

private theorem mem_span_rational_relations
    (hcomp : ideal_mem_iff_parts_vanish g M) (hfin : exponent_fibers_finite g M)
    (hCompat49 : poly_hasSum_expansion g M) (hScaleEq24 : coeff_cyclotomic_and_integral g M)
    (hSpan29 : kernel_span_over_subfield) (hM : 0 < M)
    {Q : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, constantDegree m = d ∧ functionDegree2 m = e)
    (hF : ∀ A v, polyFourierCoeff Q A v = 0) :
    Q ∈ Submodule.span ℂ {P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ |
      P ∈ thetaImageVanishingIdeal g M ∧ ∀ m, P.coeff m ∈ levelSquaredCyclotomicField M} := by
  classical
  set S := Q.support
  let a : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → S → ℂ :=
    fun shiftPair3 m =>
      monomialFourierCoeff (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) shiftPair3.1 shiftPair3.2
  have ha : ∀ j s, a j s ∈ levelSquaredCyclotomicField M := fun j s => (hScaleEq24 hfin hM s.1 j.1 j.2).1
  have hsum : ∀ q : S → ℂ, ∀ shiftPair3, polyFourierCoeff (monomialSum2 S q) shiftPair3.1 shiftPair3.2 =
      ∑ s, q s * a shiftPair3 s := by
    intro q shiftPair3
    unfold polyFourierCoeff
    rw [Finset.sum_subset (support_monomialSum_subset S q)]
    · rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [coeff_monomialSum_self]
    · intro m _ hm
      rw [notMem_support_iff.mp hm, zero_mul]
  have hp : ∀ j, ∑ s, (fun m : S => Q.coeff m) s * a j s = 0 := by
    intro j
    rw [← hsum, monomialSum_coeff_eq]
    exact hF j.1 j.2
  have hMem := hSpan29 (levelSquaredCyclotomicField M) S _ a ha _ hp
  have hMapMem := Submodule.mem_map_of_mem (f := monomialSum2 S) hMem
  rw [Submodule.map_span, monomialSum_coeff_eq] at hMapMem
  refine Submodule.span_mono ?_ hMapMem
  rintro _ ⟨q, ⟨hqMem, hqProp⟩, rfl⟩
  refine ⟨mem_relationIdeal_of_bihomogeneous hcomp hCompat49 hM (d := d) (e := e) ?_ ?_, ?_⟩
  · intro m hm
    exact hQ m (support_monomialSum_subset S q hm)
  · intro A v
    rw [hsum q (A, v)]
    exact hqProp (A, v)
  · exact coeff_monomialSum_mem S q hqMem

theorem relations_spanned_by_cyclotomic : ideal_over_subfield_assembly := by
  intro g M hcomp hfin hCompat49 huniq hScaleEq24 hSpan29 hM P hP
  classical
  set B := P.support.image fun m => (constantDegree m, functionDegree2 m)
  have hsum : ∑ de ∈ B, bihomogeneousPart de.1 de.2 P = P := by
    unfold bihomogeneousPart
    calc ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => constantDegree m = de.1 ∧ functionDegree2 m = de.2), monomial m (P.coeff m)
        = ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => (constantDegree m, functionDegree2 m) = de), monomial m (P.coeff m) := by
          refine Finset.sum_congr rfl fun de _ => ?_
          congr 1
          ext m
          simp [Prod.ext_iff]
      _ = ∑ m ∈ P.support, monomial m (P.coeff m) :=
          Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm) _
      _ = P := support_sum_monomial_coeff P
  rw [← hsum]
  refine Submodule.sum_mem _ fun de _ => ?_
  refine mem_span_rational_relations hcomp hfin hCompat49 hScaleEq24 hSpan29 hM (d := de.1) (e := de.2) ?_ ?_
  · intro m hm
    have hm' := support_sum hm
    obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp hm'
    rw [Finset.mem_singleton.mp (support_monomial_subset hmn)]
    exact (Finset.mem_filter.mp hn).2
  · exact fourierCoeff_vanish_of_eval_zero hfin hCompat49 huniq hScaleEq24 hM
      (fun τ z hτ => (hcomp P).1 hP de.1 de.2 τ z hτ)

end ArithmeticCore.AbelianHeights2
