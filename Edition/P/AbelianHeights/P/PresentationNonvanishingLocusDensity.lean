/- Reading edition
Proves that for a prime ideal with an integral presentation, points where the separant and
a polynomial outside the ideal are nonzero are dense in the complex zero locus, using
monic relations and a nullstellensatz argument.
-/

module

public import P.AbelianHeights.T.ThetaJacobianDescentCriteria
public import P.AbelianHeights.G.GenericLocusDenseInVariety

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {ι : Type} {d : ℕ}

private lemma eval_aeval_coord2 (𝒢 : PrimitiveElementPresentation ι d) (x : ι → ℂ) (R : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.coordProjection2 x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp, PrimitiveElementPresentation.coordProjection2]

private lemma eval_eval2_coord_eq_chart_pair (𝒢 : PrimitiveElementPresentation ι d) (x : ι → ℂ) (q : MvPolynomial ι ℂ)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (E.eval₂ (aeval 𝒢.coord).toRingHom q) = nestedEval E (𝒢.coordProjection2 x) (eval x q) := by
  rw [nestedEval, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (eval x).comp (aeval 𝒢.coord).toRingHom = eval (𝒢.coordProjection2 x) from
      RingHom.ext fun R => eval_aeval_coord2 𝒢 x R]

private lemma mem_prime_of_vanishes_on_locus [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (q : MvPolynomial ι ℂ) (hq : ∀ x ∈ zeroLocus ℂ P, eval x q = 0) :
    q ∈ P := by
  have : q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simpa [MvPolynomial.coe_aeval_eq_eval] using hq x hx
  rwa [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at this

private lemma exists_monic_relation_mem_prime [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : PrimitiveElementPresentation ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, nestedEval E (𝒢.coordProjection2 x) (x i) = 0) (B : MvPolynomial ι ℂ) :
    ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      E.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
  set φ : MvPolynomial (Fin d) ℂ →+* MvPolynomial ι ℂ := (aeval 𝒢.coord).toRingHom
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp φ).toAlgebra
  have hPolynomialEval : ∀ (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial ι ℂ),
      Polynomial.aeval (Ideal.Quotient.mk P q) p = Ideal.Quotient.mk P (p.eval₂ φ q) := by
    intro p q
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hX : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, hEBound20, hE⟩ := hint i
    refine ⟨E, hEBound20, ?_⟩
    rw [← Polynomial.aeval_def, hPolynomialEval, Ideal.Quotient.eq_zero_iff_mem]
    refine mem_prime_of_vanishes_on_locus hP _ fun x hx => ?_
    rw [eval_eval2_coord_eq_chart_pair, eval_X]
    exact hE x hx
  have hB : IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P B) := by
    induction B using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk P (C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) := by
        simp [RingHom.algebraMap_toAlgebra, φ]
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      exact hp.mul (hX i)
  obtain ⟨E, hEBound20, hE⟩ := hB
  refine ⟨E, hEBound20, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hPolynomialEval, Polynomial.aeval_def]
  exact hE

private lemma exists_guard_coeff_nonvanishing [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : PrimitiveElementPresentation ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, nestedEval E (𝒢.coordProjection2 x) (x i) = 0)
    {B : MvPolynomial ι ℂ} (hB : B ∉ P) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) c ≠ 0 → eval x B ≠ 0 := by
  obtain ⟨E, hEBound20, hE⟩ := exists_monic_relation_mem_prime hP 𝒢 hint B
  obtain ⟨q, hFactorization, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd E hEBound20.ne_zero 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq
  rw [map_zero, sub_zero] at hFactorization
  have hEvalQMemP : q.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
    rw [hFactorization, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hE
    exact (hP.mem_or_mem hE).resolve_left fun h => hB (hP.mem_of_pow_mem _ h)
  refine ⟨q.coeff 0, hq, fun x hx hc h0 => hc ?_⟩
  have h : eval x (q.eval₂ (aeval 𝒢.coord).toRingHom B) = 0 := by
    simpa [MvPolynomial.coe_aeval_eq_eval] using hx _ hEvalQMemP
  rw [eval_eval2_coord_eq_chart_pair, h0, nestedEval,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h

private def PrimitiveElementPresentation.mulDenominator (𝒢 : PrimitiveElementPresentation ι d) (c : MvPolynomial (Fin d) ℂ) :
    PrimitiveElementPresentation ι d :=
  { 𝒢 with additional_joint_input_proof := 𝒢.additional_joint_input_proof * c, polys := fun i => Polynomial.C c * 𝒢.polys i }

private lemma eval_ne_zero_of_scaled (𝒢 : PrimitiveElementPresentation ι d) (c : MvPolynomial (Fin d) ℂ)
    (s : Fin d → ℂ) (hs : eval s (𝒢.mulDenominator c).additional_joint_input_proof ≠ 0) :
    eval s 𝒢.additional_joint_input_proof ≠ 0 ∧ eval s c ≠ 0 := by
  change eval s (𝒢.additional_joint_input_proof * c) ≠ 0 at hs
  rw [map_mul] at hs
  exact mul_ne_zero_iff.mp hs

private lemma is_presentation_scaled {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ}
    (𝒢 : PrimitiveElementPresentation ι d) (hG : 𝒢.IsGenericProjection P h) {c : MvPolynomial (Fin d) ℂ}
    (hc : c ≠ 0) : (𝒢.mulDenominator c).IsGenericProjection P h := by
  obtain ⟨hm, hirr, hD, hind, hint, hF, hnum, hAuxCondition, hsep⟩ := hG
  refine ⟨hm, hirr, mul_ne_zero hD hc, hind, hint, hF, fun x hx hx0 => ?_,
    fun s y hs hy => hAuxCondition s y (eval_ne_zero_of_scaled 𝒢 c s hs).1 hy,
    fun s hs => hsep s (eval_ne_zero_of_scaled 𝒢 c s hs).1⟩
  obtain ⟨hhx, hNumSpec⟩ := hnum x hx (eval_ne_zero_of_scaled 𝒢 c _ hx0).1
  refine ⟨hhx, fun i => ?_⟩
  change eval (𝒢.coordProjection2 x) (𝒢.additional_joint_input_proof * c) * x i =
    nestedEval (Polynomial.C c * 𝒢.polys i) (𝒢.coordProjection2 x) (eval x 𝒢.sep)
  rw [map_mul, nestedEval, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C,
    Polynomial.eval_C, ← nestedEval, ← hNumSpec i]
  ring

public theorem presentation_nonzero_locus_dense : presentationNonzeroLocusDense := by
  intro ι _ P h d 𝒢 B hP hG hB
  obtain ⟨c, hc, hcSpec⟩ := exists_guard_coeff_nonvanishing hP 𝒢 hG.2.2.2.2.1 hB
  refine (generic_locus_dense ι P h d (𝒢.mulDenominator c) hP
    (is_presentation_scaled 𝒢 hG hc)).trans (closure_mono ?_)
  rintro x ⟨hx, hx0⟩
  obtain ⟨hD, hcx⟩ := eval_ne_zero_of_scaled 𝒢 c _ hx0
  exact ⟨hx, hD, hcSpec x hx hcx⟩

end ArithmeticCore.AbelianHeights2
