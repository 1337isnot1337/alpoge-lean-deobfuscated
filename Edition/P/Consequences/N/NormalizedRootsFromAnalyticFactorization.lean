/- Reading edition
Uses analytic vanishing of factors in a polynomial family evaluated at two j-values to
identify continuous normalized factor values as roots of the normalized specialization.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.N.NormalizedSpecializationAndRootValuations
public import P.Consequences.A.AnalyticVanishingImpliesJDivisibility
public import P.Consequences.L.LocalFactorizationByModularJ
public import P.Consequences.R.RootsOfNormalizedSpecialization
public import P.Consequences.D.DerivativesOfJAndEisensteinSeries

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open Polynomial UpperHalfPlane Filter

private lemma analytic_at_modular_j (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => modularJ (ofComplex z)) (τ : ℂ) :=
  (DifferentiableOn.analyticOnNhd (fun z hz =>
    (hasDerivAt_j ⟨z, hz⟩).differentiableAt.differentiableWithinAt)
    isOpen_upperHalfPlaneSet) τ τ.im_pos

private lemma eval_specialization_hom_eq {K : Subfield ℂ} (x₀ : K) (y : ℂ) :
    (evalRingHom y).comp ((mapRingHom K.subtype).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (RingHom.id K)) ![Polynomial.C x₀, Polynomial.X])) =
    (MvPolynomial.eval ![(x₀ : ℂ), y]).comp (MvPolynomial.map K.subtype) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro i
    fin_cases i <;> simp

private lemma map_eval_specialize_first {K : Subfield ℂ} (Q : Polynomial (MvPolynomial (Fin 2) K))
    (x₀ : K) (y : ℂ) :
    ((specializeFirstVariable (RingHom.id K) Q x₀).map (mapRingHom K.subtype)).map (evalRingHom y) =
      Q.map ((MvPolynomial.eval ![(x₀ : ℂ), y]).comp (MvPolynomial.map K.subtype)) := by
  rw [specializeFirstVariable, Polynomial.map_map, Polynomial.map_map, RingHom.comp_assoc,
    ← eval_specialization_hom_eq x₀ y]

theorem normalized_factor_is_root {K : Subfield ℂ} (Q : Polynomial (MvPolynomial (Fin 2) K))
    (hQ : Q.Monic) {ιF : Type} [Fintype ιF] (F : ιF → ℍ → ℍ → ℂ)
    (hProdBound : ∀ z₁ z₂ : ℍ, Q.map ((MvPolynomial.eval ![modularJ z₁, modularJ z₂]).comp
      (MvPolynomial.map K.subtype)) = ∏ k, (X - C (F k z₁ z₂)))
    (τ₀ τ₁ : ℍ) (x₀ x₁ : K) (hx₀ : (x₀ : ℂ) = modularJ τ₀) (hx₁ : (x₁ : ℂ) = modularJ τ₁)
    (h0 : modularJ τ₁ ≠ 0) (h1728 : modularJ τ₁ ≠ 1728) (e : ℕ)
    (hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁) :
    (∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (specializeFirstVariable (RingHom.id K) Q x₀).coeff i) ∧
    ∀ (k₀ : ιF) (H : ℂ → ℂ), ContinuousAt H τ₁ →
      (∀ᶠ z in nhds (τ₁ : ℂ), F k₀ τ₀ (ofComplex z) = (modularJ (ofComplex z) - modularJ τ₁) ^ e * H z) →
      ∀ h : H τ₁ ∈ K, (normalizedSpecialization2 (specializeFirstVariable (RingHom.id K) Q x₀) x₁ e).IsRoot ⟨H τ₁, h⟩ := by
  classical
  set S := specializeFirstVariable (RingHom.id K) Q x₀ with hS
  have hSMonic : S.Monic := hQ.map _
  have hSSpec6 : S.natDegree = Q.natDegree := hQ.natDegree_map _
  have hcard : Fintype.card ιF = Q.natDegree := by
    have h := congrArg natDegree (hProdBound τ₀ τ₀)
    rw [hQ.natDegree_map, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)] at h
    simpa using h.symm
  have hP : ∀ w : ℍ, (S.map (mapRingHom K.subtype)).map (evalRingHom (modularJ w)) =
      ∏ k, (X - C (F k τ₀ w)) := by
    intro w
    rw [hS, map_eval_specialize_first, hx₀]
    exact hProdBound τ₀ w
  have hCoeffBound : ∀ i ≤ Q.natDegree, ∀ z : ℂ,
      ((S.coeff i).map K.subtype).eval (modularJ (ofComplex z)) =
        ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
          ∏ k ∈ t, -F k τ₀ (ofComplex z) := by
    intro i hi z
    have h3 := congrArg (fun p => p.coeff i) (hP (ofComplex z))
    simp only [coeff_map, coe_mapRingHom, coe_evalRingHom] at h3
    rw [h3]
    simp_rw [sub_eq_add_neg, ← map_neg C]
    rw [Finset.prod_X_add_C_coeff _ _ (by simpa [hcard] using hi)]
    simp only [Finset.card_univ, hcard]
  have hdvd : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ S.coeff i := by
    intro i
    by_cases hi : i ≤ Q.natDegree
    swap
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]
    apply linear_pow_dvd_of_j_analytic_order K.subtype _ τ₁ x₁ hx₁ h0 h1728
    rw [show (fun z : ℂ => ((S.coeff i).map K.subtype).eval (modularJ (ofComplex z))) =
      fun z => ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
          ∏ k ∈ t, -F k τ₀ (ofComplex z) from funext (hCoeffBound i hi)]
    have hg : ∀ k, ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₁ ∧
        ∀ᶠ z in nhds (τ₁ : ℂ), F k τ₀ (ofComplex z) = (z - τ₁) ^ e • g z :=
      fun k => (natCast_le_analyticOrderAt (hF k).1).mp (hF k).2
    choose g hga hgEq5 using hg
    refine (natCast_le_analyticOrderAt ?_).mpr
      ⟨fun z => ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
        ∏ k ∈ t, -g k z, ?_, ?_⟩
    · exact Finset.analyticAt_fun_sum _ fun t _ =>
        Finset.analyticAt_fun_prod _ fun k _ => (hF k).1.neg
    · exact Finset.analyticAt_fun_sum _ fun t _ =>
        Finset.analyticAt_fun_prod _ fun k _ => (hga k).neg
    · filter_upwards [Filter.eventually_all.mpr hgEq5] with z hz
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_powersetCard] at ht
      rw [Finset.prod_congr rfl fun k _ => show -F k τ₀ (ofComplex z) =
        (z - τ₁) ^ e * -g k z by rw [hz k, smul_eq_mul]; ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ht.2, ← pow_mul, mul_comm e]
  refine ⟨hdvd, ?_⟩
  intro k₀ H hHEstimate hHeightEq10 hmem
  have hq : ∀ k, ∃ AbsoluteProjectiveHeight : ℂ → ℂ, AnalyticAt ℂ AbsoluteProjectiveHeight τ₁ ∧
      (∀ᶠ z in nhds (τ₁ : ℂ), F k τ₀ (ofComplex z) = (modularJ (ofComplex z) - modularJ τ₁) ^ e * AbsoluteProjectiveHeight z) ∧
      (analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ = e → AbsoluteProjectiveHeight τ₁ ≠ 0) :=
    fun k => exists_analytic_factor_modular_j_pow (hF k).1 h0 h1728 e (hF k).2
  choose AbsoluteProjectiveHeight hContinuous10 hEventually22 _ using hq
  let H' : ιF → ℂ → ℂ := fun k => if k = k₀ then H else AbsoluteProjectiveHeight k
  have hApprox11 := analytic_at_modular_j τ₁
  have hJNe : ∀ᶠ z in nhdsWithin (τ₁ : ℂ) {(τ₁ : ℂ)}ᶜ, modularJ (ofComplex z) ≠ (x₁ : ℂ) := by
    rcases hApprox11.eventually_eq_or_eventually_ne (analyticAt_const (v := (x₁ : ℂ))) with h | h
    · exfalso
      have htop : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt
          (fun z : ℂ => ((X - C x₁).map K.subtype).eval (modularJ (ofComplex z))) (τ₁ : ℂ) := by
        rw [analyticOrderAt_eq_top.mpr]
        · exact le_top
        · filter_upwards [h] with z hz
          simp [hz]
      have hd := linear_pow_dvd_of_j_analytic_order K.subtype (X - C x₁) τ₁ x₁ hx₁ h0 h1728 2 htop
      have := natDegree_le_of_dvd hd (X_sub_C_ne_zero x₁)
      simp at this
    · exact h
  have hRoot5 := is_root_of_continuous_normalization (Q := S.map (mapRingHom K.subtype))
    (hSMonic.map _) (x := (x₁ : ℂ)) (z₀ := (τ₁ : ℂ)) (e := e)
    (J := fun z => modularJ (ofComplex z)) hApprox11.continuousAt
    (by simp only [ofComplex_apply, hx₁]) hJNe
    (F := fun k z => F k τ₀ (ofComplex z)) (H := H')
    (fun k => by
      by_cases hk : k = k₀
      · simp only [H', hk, ite_true]; exact hHEstimate
      · simp only [H', hk, ite_false]; exact (hContinuous10 k).continuousAt)
    (by
      refine Filter.eventually_all.mpr fun k => ?_
      by_cases hk : k = k₀
      · subst hk
        filter_upwards [hHeightEq10] with z hz
        simp only [H', ite_true, hz, hx₁]
      · filter_upwards [hEventually22 k] with z hz
        simp only [H', hk, ite_false, hz, hx₁])
    (Filter.Eventually.of_forall fun z => hP (ofComplex z))
    (by
      intro i
      rw [(hSMonic).natDegree_map, hSSpec6, coeff_map, coe_mapRingHom]
      simpa using Polynomial.map_dvd K.subtype (hdvd i))
    k₀
  simp only [H', ite_true] at hRoot5
  rw [← isRoot_map_iff (f := K.subtype) Subtype.coe_injective, map_normalized_specialization]
  exact hRoot5

end ArithmeticResults.DegreeTheory
