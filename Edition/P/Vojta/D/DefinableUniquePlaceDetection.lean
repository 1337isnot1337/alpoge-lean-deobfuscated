/- Reading edition
Characterizes when a function has exactly one zero place using a common-zero relation on
bounded Riemann–Roch functions, and deduces this unique-zero property is uniformly
definable in families.
-/

import P.Vojta.D.DefinableCommonZeroRelation
noncomputable section
namespace ArithmeticCore.Vojta.PlaceFamilyExtensions
open ValuedFunctionFields

def rationalTestDegree (g n : ℕ) : ℕ := g + 1 + (n + 1) ^ 2

theorem unique_zero_iff_bounded_rational_test (L : FunctionFieldInputs) (fd : frameDifferentialAxiomsHold) (rep : FiltrationDegreeBounds) {C : PlaneCurveField} {n g : ℕ} (hn : C.HasBoundedRelation3 n)
    (hg : genus2 ℂ C.K ≤ g) (u : C.K) :
    (∃ P : Place5 ℂ C.K, ∀ Q, Q.OrderAtLeast3 1 u ↔ Q = P) ↔ Z u u ∧ ∀ y, C.rationalEval (rationalTestDegree g n) y ≠ 0 →
      Z u (C.rationalEval (rationalTestDegree g n) y) → ¬Z u (C.rationalEval (rationalTestDegree g n) y)⁻¹ ∧
        ∀ a : ℂ, a ≠ 0 → ¬Z u (C.rationalEval (rationalTestDegree g n) y - algebraMap ℂ C.K a) := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨⟨P, (hP P).2 rfl, (hP P).2 rfl⟩, fun y hy ⟨Q, hQMem, hQf⟩ => ⟨?_, ?_⟩⟩
    · rintro ⟨Q', hQMem27, hQWitness4⟩
      have e : Q' = Q := ((hP Q').1 hQMem27).trans ((hP Q).1 hQMem).symm
      rw [e] at hQWitness4
      rw [upper_tail_iff_le_ord Q hy] at hQf
      rw [upper_tail_iff_le_ord Q (inv_ne_zero hy), ord_inv3 L Q hy] at hQWitness4
      omega
    · rintro a ha ⟨Q', hQMem27, hQWitness4⟩
      have e : Q' = Q := ((hP Q').1 hQMem27).trans ((hP Q).1 hQMem).symm
      rw [e] at hQWitness4
      have := upper_tail_sub2 L Q hQf hQWitness4
      rw [sub_sub_cancel] at this
      exact not_upper_tail_one_algebra_map L Q ha this
  · rintro ⟨⟨P, hPMem, -⟩, h⟩
    refine ⟨P, fun Q => ⟨fun hQ => ?_, fun e => e ▸ hPMem⟩⟩
    by_contra hNonzero
    obtain ⟨f, hfd, hf⟩ := (fd ℂ C.K).single P
    obtain ⟨y, rfl⟩ := (rep C n hn).2 f (rationalTestDegree g n)
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right hg 1)) _)
    have hCoeffNeZero : C.rationalEval (rationalTestDegree g n) y ≠ 0 := fun h0 => hNonzero ((hf Q).1 (Or.inl h0))
    obtain ⟨h1, h2⟩ := h y hCoeffNeZero ⟨P, hPMem, (hf P).2 rfl⟩
    have hQf : ¬Q.OrderAtLeast3 1 (C.rationalEval (rationalTestDegree g n) y) := fun h' => hNonzero ((hf Q).1 h')
    by_cases h0 : Q.OrderAtLeast3 0 (C.rationalEval (rationalTestDegree g n) y)
    · have hValAux := L.valMul ℂ C.K Q _ h0
      by_cases ha : Q.val (C.rationalEval (rationalTestDegree g n) y) = 0
      · rw [ha, map_zero, sub_zero] at hValAux
        exact hQf hValAux
      · exact h2 _ ha ⟨Q, hQ, hValAux⟩
    · refine h1 ⟨Q, hQ, Or.inr ?_⟩
      rw [ord_inv3 L Q hCoeffNeZero]
      rw [upper_tail_iff_le_ord Q hCoeffNeZero] at h0
      omega

theorem definable_unique_zero_place (L : FunctionFieldInputs) (dl : DefinableLogic) (complexDefinable : DefinableComplexFunctions) (fd : frameDifferentialAxiomsHold) (rep : FiltrationDegreeBounds)
    (rel : CommonZeroAndDerivativeCriterion) (kl : DefinableFieldArithmetic) {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField} {u : ∀ π x, (C π x).K}
    (hc : UniformlyFilteredDefinable Γ C) (hu : definableFunctionFamily Γ C u) :
    UniformlyDefinable Γ fun π x => ∃ P : Place5 ℂ (C π x).K, ∀ Q, Q.OrderAtLeast3 1 (u π x) ↔ Q = P := by
  obtain ⟨n, hnSpec, hn⟩ := hc.1
  obtain ⟨g, tg, hg⟩ := kl.inverse4 hc
  have hComputable : ShiftChainCondition fun π => rationalTestDegree (g π) (n π) :=
    (tg.add (.const 1)).add ((hnSpec.add (.const 1)).pow (.const 2))
  refine UniformlyDefinable.congr ?_ fun π x => unique_zero_iff_bounded_rational_test L fd rep (hn π x) (hg π x) (u π x)
  refine dl.and (definable_common_zero dl complexDefinable rel kl hc hu hu) (dl.existsFunction fun Γ' ρ a ha => ?_)
  have hc' := hc.pull ρ
  have hf := kl.el hc' (hComputable.comp ρ.components2) ha
  refine dl.imp (dl.not (kl.eq hc' hf (kl.zero hc'))) (dl.imp (definable_common_zero dl complexDefinable rel kl hc' (hu.pull ρ) hf)
    (dl.and (dl.not (definable_common_zero dl complexDefinable rel kl hc' (hu.pull ρ) (kl.inv hc' hf)))
      (dl.existsScalar fun Γ'' ρ' b hb => ?_)))
  have hPull := hc'.pull ρ'
  exact dl.imp (complexDefinable.ne hb complexDefinable.zero) (dl.not (definable_common_zero dl complexDefinable rel kl hPull ((hu.pull ρ).pull ρ')
    (kl.sub hPull (hf.pull ρ') (kl.const hPull hb))))

end ArithmeticCore.Vojta.PlaceFamilyExtensions
