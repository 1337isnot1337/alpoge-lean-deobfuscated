import P.M46214

/-!
# From elimination to a homogeneous certificate

A harmonic inequality supplies an auxiliary polynomial P over the algebraic
closure of the prime field. Elimination in two variables produces a nonzero
homogeneous polynomial h. To certify h, write its lift as a linear combination
of products of derivatives of P and multipliers of bounded weight.

The two inputs are the auxiliary polynomial theorem (P.M53904, lines 56–59)
and the elimination theorem (P.M18430, lines 34–39). The target is the
implication in P.M41697, line 110, using the certificate in lines 48–53.
-/

open MvPolynomial
noncomputable section
namespace RationalAbcReading.Original

-- Keep aliases local so the statements still use the original definitions.
open w357961.w560388.w846893 renaming
  v129527 → WittCoordinatePolynomial,
  w158898 → constantDepth,
  v174850 → WittMultiIndex,
  v957260 → indexWeight,
  w502878 → indicatorWeight,
  D → wittDerivative,
  w548977 → exactWeight,
  w271546 → weightAtMost,
  w530030 → vanishingConditions,
  w755000 → supportLowerBound,
  w201001 → mem_vanishingConditions_iff,
  w073840 → indexWeight_nonneg,
  w780248 → derivative_weightAtMost,
  w606670 → mem_weightAtMost_iff,
  w423200 → mem_exactWeight_iff,
  w584588 → derivative_vanishingConditions,
  w202732 → mem_span_derivative_products,
  w952297 → homogeneous_lift_exactWeight
open w357961.w080701 renaming
  w702044 → PrimeFieldClosure
open w439130.w564828 renaming
  w096497 → certificateSpace

-- Project 11 · P.M58921 · lines 10–18
-- Lowering the threshold weakens every support inequality after substitution.
private theorem weaken_vanishing_threshold {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {v : Fin 3}
    {e : ℕ} {g g' : ℝ}
    {P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))} (h : P ∈ vanishingConditions p K m v e g) (hg : g' ≤ g) :
        P ∈ vanishingConditions p K m v e g' := by
  refine mem_vanishingConditions_iff.2 fun I => ?_
  have hI := mem_vanishingConditions_iff.1 h I
  rw [supportLowerBound, mem_restrictSupport_iff] at hI ⊢
  intro a ha
  exact (sub_le_sub_right hg _).trans (hI ha)

-- Project 11 · P.M58921 · lines 20–39
-- The certificate space in P.M41697, lines 36–38, imposes three conditions.
-- A derivative of weight at most 4m + 3 satisfies all three.
private theorem derivative_mem_certificateSpace {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m d i N : ℕ}
    {P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))} (hr : r < p) (hi : 1 ≤ i) (hPN : P ∈ exactWeight p _ K 1 N)
    (hCoordinateBounds : ∀ j : Fin 2, P ∈ weightAtMost p _ K (indicatorWeight {j}) (N - d - i))
    (hVanishing : ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ vanishingConditions p K m v e ((e - 1) * d))
    {I : WittMultiIndex (constantDepth 2 (m + 1))} (hI : indexWeight p 1 I ≤ 4 * m + 3) :
        wittDerivative p K I P ∈ certificateSpace p K r m d N := by
  have h1 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  simp only [certificateSpace, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he heUpper => ?_⟩
  -- Total weight cannot increase when taking a derivative.
  · have hD := derivative_weightAtMost I (mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hPN a ha).le)
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hD a ha).trans (by linarith)
  -- For each coordinate the auxiliary bound N − d − i is stronger than N − d.
  · have hj : 0 ≤ indexWeight p (indicatorWeight {j}) I := indexWeight_nonneg
      (fun l => by unfold indicatorWeight; split_ifs <;> norm_num) I
    have hD := derivative_weightAtMost I (hCoordinateBounds j)
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hD a ha).trans (by linarith)
  -- Since 1 ≤ e ≤ r < p, the vanishing estimate applies. Differentiation costs
  -- at most (e + m + 1)(4m + 3) in the vanishing threshold.
  · have hpe : ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine weaken_vanishing_threshold (derivative_vanishingConditions (hVanishing v e hpe) I) ?_
    have : (0 : ℝ) ≤ e + m + 1 := by positivity
    nlinarith

-- Project 11 · P.M58921 · lines 41–50
theorem certificate_of_elimination : w403962.w233010.w854193.w265599 := by
  intro constructAuxiliary eliminate r m d i N T hT hm hi hN hBalance p _ hr hκ
  obtain ⟨P, hP0, hPN, hCoordinateBounds, hVanishing⟩ :=
    constructAuxiliary p (PrimeFieldClosure p) m d i N T hT hm hi hBalance
  -- Eliminate with two coordinates. The derivative budget is 2(2m) + 1 + 2.
  obtain ⟨h, δ, hNonzero, hh, hδ, hI⟩ :=
    eliminate p (PrimeFieldClosure p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, hNonzero, hh, hδ, ?_⟩
  -- It suffices to test each product in the span. The multiplier already
  -- has the required weight, so only the derivative factor needs checking.
  refine Submodule.span_le.2 ?_
    (mem_span_derivative_products hPN (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (derivative_mem_certificateSpace hr hi hPN hCoordinateBounds hVanishing ?_) hA
  push_cast at hIc
  linarith

end RationalAbcReading.Original

end
