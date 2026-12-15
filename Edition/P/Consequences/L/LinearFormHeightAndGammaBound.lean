/- Reading edition
Defines an integer polynomial combining squared variables with a scaled extra variable,
computes its coefficients, degree and coefficient size 7p, and uses it to derive a lower
bound for an algebraic sum.
-/

module
public import P.Consequences.I.IsogenyEstimateStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate

open StatementData Real Module MvPolynomial

namespace GammaLowerBound

noncomputable def sixSumSquaresSubPrimeMulVar (p : ℕ) [NeZero p] : MvPolynomial (Option (ZMod p)) ℤ :=
  ∑ t : ZMod p, C 6 * X (some t) ^ 2 - C (p : ℤ) * X none

variable {p : ℕ} [NeZero p]

theorem aeval_line_poly (v : Option (ZMod p) → ℂ) :
    aeval v (sixSumSquaresSubPrimeMulVar p) = ∑ t : ZMod p, 6 * v (some t) ^ 2 - p * v none := by
  simp [sixSumSquaresSubPrimeMulVar]

theorem coeff_line_poly (m : Option (ZMod p) →₀ ℕ) :
    (sixSumSquaresSubPrimeMulVar p).coeff m = (∑ t : ZMod p, if Finsupp.single (some t) 2 = m then 6 else 0) -
      if Finsupp.single none 1 = m then (p : ℤ) else 0 := by
  classical
  rw [sixSumSquaresSubPrimeMulVar, coeff_sub, coeff_sum, coeff_C_mul, coeff_X]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

theorem total_degree_le_two : (sixSumSquaresSubPrimeMulVar p).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X_pow]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    norm_num

theorem coeff_abs_sum_eq :
    ∑ m ∈ (sixSumSquaresSubPrimeMulVar p).support, |((sixSumSquaresSubPrimeMulVar p).coeff m : ℝ)| = 7 * p := by
  classical
  set T : Finset (Option (ZMod p) →₀ ℕ) :=
    insert (Finsupp.single none 1) (Finset.univ.image fun t : ZMod p => Finsupp.single (some t) 2)
  have hsq : ∀ t s : ZMod p, Finsupp.single (some t) 2 = Finsupp.single (some s) 2 ↔ t = s := by
    intro t s
    constructor
    · intro h
      exact Option.some_injective _ (Finsupp.single_left_injective two_ne_zero h)
    · rintro rfl
      rfl
  have hSingleNe : ∀ t : ZMod p, Finsupp.single (some t) 2 ≠ Finsupp.single (none : Option (ZMod p)) 1 := by
    intro t h
    have := congrArg (fun f : Option (ZMod p) →₀ ℕ => f none) h
    simp at this
  have hsub : (sixSumSquaresSubPrimeMulVar p).support ⊆ T := by
    intro m hm
    by_contra hT
    apply (mem_support_iff.1 hm)
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hT
    rw [coeff_line_poly, ite_eq_right (Ne.symm hT.1), Finset.sum_eq_zero fun t _ => ite_eq_right (hT.2 t)]
    simp
  rw [Finset.sum_subset hsub fun m _ hm => by rw [notMem_support_iff.1 hm]; simp]
  rw [Finset.sum_insert (by simpa using fun t => hSingleNe t),
    Finset.sum_image fun t _ s _ h => (hsq t s).1 h]
  have h1 : (sixSumSquaresSubPrimeMulVar p).coeff (Finsupp.single none 1) = -p := by
    rw [coeff_line_poly, ite_eq_left rfl, Finset.sum_eq_zero fun t _ => ite_eq_right (hSingleNe t)]
    simp
  have h2 : ∀ s : ZMod p, (sixSumSquaresSubPrimeMulVar p).coeff (Finsupp.single (some s) 2) = 6 := by
    intro s
    rw [coeff_line_poly, ite_eq_right (hSingleNe s).symm]
    simp [hsq]
  simp only [h1, h2]
  simp
  ring

end GammaLowerBound

open GammaLowerBound in
theorem gamma_lower_bound_holds : GammaLowerBound := by
  intro hL p _ L _ j Λ ν h γ hp hReductionBound hGalois hγ hGamma
  obtain ⟨-, -, hlv⟩ := hL p L j Λ (rowLineStabilizer ν) _ hp hReductionBound hGalois rfl
  set v : Option (ZMod p) → ℂ := fun i =>
    i.elim (Λ.g₂ / 2) fun t => Λ.weierstrassP (halfPeriodAddTorsionLift Λ h (t • ν)) with hWitness
  have hCases : ∀ i, v i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      v i = Λ.weierstrassP (halfPeriodAddTorsionLift Λ h a) ∨ v i = Λ.derivWeierstrassP (halfPeriodAddTorsionLift Λ h a) := by
    rintro (_ | t)
    · exact Or.inl rfl
    · exact Or.inr ⟨h, t • ν, Or.inl rfl⟩
  have heval : ((γ : AlgebraicNumbers2) : ℂ) = aeval v (sixSumSquaresSubPrimeMulVar p) := by
    rw [hγ, aeval_line_poly, Finset.sum_sub_distrib]
    simp [hWitness, Finset.card_univ, ZMod.card]
  have key := hlv _ (sixSumSquaresSubPrimeMulVar p) v γ hCases heval hGamma
  rw [coeff_abs_sum_eq] at key
  refine le_trans ?_ key
  have hDegLe : ((sixSumSquaresSubPrimeMulVar p).totalDegree : ℝ) ≤ 2 := by exact_mod_cast total_degree_le_two
  have hHtNonneg : 0 ≤ ht j := by
    unfold ht
    positivity
  have hl : 0 ≤ torsionHeightBound (finrank ℚ L) (ht j) p := by
    unfold torsionHeightBound
    have : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    positivity
  nlinarith

end ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate
