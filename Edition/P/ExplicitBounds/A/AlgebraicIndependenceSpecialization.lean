/- Reading edition
Separates parameter coefficients from independent variables to transfer polynomial
vanishing under specialization and establishes finite dimensionality over the jointly
generated field.
-/

import P.ExplicitBounds.F.FrameSpecializationPrinciples

section

noncomputable section

namespace ArithBounds.FrameSpecialization

open MvPolynomial

private theorem int_mv_polynomial_hom_ext {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A}
    (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

private def separateParameters (γ ι : Type) :
    MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

private theorem eval_eq_eval_separated_parameters {γ ι S : Type} [CommRing S] (c : γ → S)
    (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParamsAndVars c x f = (separateParameters γ ι f).eval₂ (aeval c).toRingHom x := by
  have h : evalParamsAndVars c x =
      (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
        (separateParameters γ ι).toRingHom :=
    int_mv_polynomial_hom_ext fun i => by cases i <;> simp [evalParamsAndVars, separateParameters]
  exact RingHom.congr_fun h f

theorem finite_dimensional_adjoin_params_vars (X : TranscendenceDerivationData) (γ : Type) (c : γ →
    X.K)
    (hc : X.κ = IntermediateField.adjoin ℚ (Set.range c)) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K := by
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))
  have hKappaLeL : X.κ ≤ L := by
    rw [hc]
    exact IntermediateField.adjoin.mono _ _ _
      (by rw [Set.Sum.elim_range]; exact Set.subset_union_left)
  have hTMemL : ∀ i, X.T i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
  have hle : (Algebra.adjoin X.κ (Set.range X.T)).restrictScalars ℚ ≤ L.toSubalgebra :=
    fun _ hz => (Algebra.adjoin_le (S := (IntermediateField.extendScalars hKappaLeL).toSubalgebra)
      (Set.range_subset_iff.2 hTMemL)) hz
  have hint : ∀ y : X.K, IsIntegral L y := fun y => by
    have h : IsAlgebraic ((Algebra.adjoin X.κ (Set.range X.T)).restrictScalars ℚ) y :=
      X.basis.isAlgebraic.isAlgebraic y
    exact (IsAlgebraic.tower_top_of_subalgebra_le hle h).isIntegral
  obtain ⟨S, hS⟩ := X.fg
  have htop : IntermediateField.adjoin L (S : Set X.K) = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff]
    have hAdjoinEqTop : (IntermediateField.adjoin X.κ (S : Set X.K)).restrictScalars ℚ = ⊤ := by
      rw [hS, IntermediateField.restrictScalars_top]
    rw [← hAdjoinEqTop, IntermediateField.restrictScalars_adjoin]
    exact IntermediateField.adjoin.mono _ _ _
      (Set.union_subset_union_left _ (SetLike.coe_subset_coe.2 hKappaLeL))
  have := IntermediateField.finiteDimensional_adjoin (K := L) (S := (S : Set X.K))
    fun y _ => hint y
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem independent_variable_specialization : IndependentVariableSpecialization := by
  intro K _ _ κ γ ι c x hc hx S _ c' x' hSpecialization f hf
  set F := separateParameters γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom = (aeval c).toRingHom :=
    int_mv_polynomial_hom_ext fun g => by simp [φ]
  have hMapPhiZero : map φ.toRingHom F = 0 := by
    refine algebraicIndependent_iff.mp hx _ ?_
    rw [aeval_def, eval₂_map, hcomp, hF, ← eval_eq_eval_separated_parameters]
    exact hf
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := fun m => by
    have h := RingHom.congr_fun hcomp (F.coeff m)
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      simpa [coeff_map] using congrArg (fun p => p.coeff m) hMapPhiZero
    rw [RingHom.comp_apply, h1, map_zero] at h
    exact h.symm
  have hMapAevalZero : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    simpa [coeff_map] using hSpecialization _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [eval_eq_eval_separated_parameters, eval₂_eq_eval_map, ← hF, hMapAevalZero, map_zero]

end ArithBounds.FrameSpecialization
