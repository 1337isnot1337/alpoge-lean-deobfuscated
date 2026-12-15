/- Reading edition
Shows that bounded annihilating polynomials are preserved under predicate case splits and
matrix column or row updates, then derives the matrix height ratio rule and weighted ratio
rule from the closure axioms.
-/

import P.Vojta.C.CurveFrameRulesAndAssemblyStatements

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory.HasDefinableGraph (weightedMaxMinor distortionFactor weightedCramerRatio top)

namespace MatrixRatioRules

variable {P : Type} [HasSize P] {V : P → Type}

theorem ite_of_predicate (al : AlgebraicClosureRules) {f g : ∀ π (τ : ValuedPoint (V π)), τ.k} (p : P → Prop) [∀ π, Decidable (p π)]
    (hf : IsRegularFamily2 V f) (hg : IsRegularFamily2 V g) : IsRegularFamily2 V fun π τ => if p π then f π τ else g π τ := by
  refine al.cases p ?_ ?_
  · convert al.pull (ρ := fun π : {π // p π} => π.1) hf ShiftChainCondition.id'.val using 2 with π
    exact funext fun τ => if_pos π.2
  · convert al.pull (ρ := fun π : {π // ¬p π} => π.1) hg ShiftChainCondition.id'.val using 2 with π
    exact funext fun τ => if_neg π.2

theorem updateCol_entry (al : AlgebraicClosureRules) {r : P → ℕ} (M : ∀ π (τ : ValuedPoint (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : ValuedPoint (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : IsRegularFamily2 V fun π τ => M π τ (i π) (j π)) (hp : IsRegularFamily2 V fun π τ => p π τ (i π)) :
    IsRegularFamily2 V fun π τ => (M π τ).updateCol (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateCol_apply]
  exact ite_of_predicate al _ hp hM

theorem updateRow_entry (al : AlgebraicClosureRules) {r : P → ℕ} (M : ∀ π (τ : ValuedPoint (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : ValuedPoint (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : IsRegularFamily2 V fun π τ => M π τ (i π) (j π)) (hp : IsRegularFamily2 V fun π τ => p π τ (j π)) :
    IsRegularFamily2 V fun π τ => (M π τ).updateRow (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateRow_apply]
  exact ite_of_predicate al _ hp hM

theorem matrix_height_ratio_rules_hold (al : AlgebraicClosureRules) (hAtom2 : RatioClosureRules) : matrixHeightRatioRules := by
  intro P _ V J r A ω hr hCond hA hω
  have h1 : IsRatioOfValuationSuprema V fun π τ => weightedMaxMinor τ.v (A π τ) (ω π τ) :=
    (hAtom2.many (I := fun π => Fin (r π) → J π)
      (f := fun π τ σ => τ.v ((A π τ).submatrix id σ).det * ∏ j, ω π τ (σ j)) ((IsAdmissible8.fin hr).arrow2 hCond)
      fun _ _ ρ hρ σ => hAtom2.mul
        (hAtom2.atom (al.det (M := fun π τ => (A (ρ π) τ).submatrix id (σ π)) (hr.comp hρ) fun _ _ ρ' hRhoInj3 j =>
          hA _ (fun π => ρ (ρ' π)) (hρ.comp hRhoInj3) fun π => ((j π).1, σ (ρ' π) (j π).2)))
        ((hAtom2.many (f := fun π τ j => ω (ρ π) τ (σ π j)) (IsAdmissible8.fin (hr.comp hρ)) fun _ _ ρ' hRhoInj3 j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp hRhoInj3) fun π => σ (ρ' π) (j π)).2.2 fun _ => Finset.univ)).1
  have h2 : IsRatioOfValuationSuprema V fun π τ => top τ.v (A π τ) (ω π τ) :=
    (hAtom2.many (I := fun π => Fin (r π) × J π) (f := fun π τ q => τ.v (A π τ q.1 q.2) * ω π τ q.2)
      ((IsAdmissible8.fin hr).abelianProd hCond) fun _ _ ρ hρ q => hAtom2.mul (hAtom2.atom (hA _ ρ hρ q)) (hω _ ρ hρ fun π => (q π).2)).1
  refine ⟨h1, hAtom2.mul (hAtom2.pow (hAtom2.max hAtom2.one h2) hr) (hAtom2.max hAtom2.one (hAtom2.inv h1)), fun p hp => ?_⟩
  simp only [weightedCramerRatio, div_eq_mul_inv]
  exact hAtom2.mul (hAtom2.many (I := fun π => (Fin (r π) → J π) × Fin (r π))
      (f := fun π τ x => τ.v (((A π τ).submatrix id x.1).updateCol x.2 (p π τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω π τ (x.1 j)) (((IsAdmissible8.fin hr).arrow2 hCond).abelianProd (IsAdmissible8.fin hr))
      fun _ _ ρ hρ x => hAtom2.mul
        (hAtom2.atom (al.det (M := fun π τ => ((A (ρ π) τ).submatrix id (x π).1).updateCol (x π).2 (p (ρ π) τ))
          (hr.comp hρ) fun _ _ ρ' hRhoInj3 j => updateCol_entry al
            (fun π τ => (A (ρ (ρ' π)) τ).submatrix id (x (ρ' π)).1) (fun π τ => p (ρ (ρ' π)) τ) _ _ _
            (hA _ (fun π => ρ (ρ' π)) (hρ.comp hRhoInj3) fun π => ((j π).1, (x (ρ' π)).1 (j π).2))
            (al.pull hp.2 ((hρ.comp hRhoInj3).sigma_mk fun π => (j π).1))))
        ((hAtom2.many (f := fun π τ j => ω (ρ π) τ ((x π).1 j)) (IsAdmissible8.fin (hr.comp hρ)) fun _ _ ρ' hRhoInj3 j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp hRhoInj3) fun π => (x (ρ' π)).1 (j π)).2.2
            fun π => Finset.univ.erase (x π).2)).1 (hAtom2.inv h1)

theorem weight_ratio_rule_holds (al : AlgebraicClosureRules) (hAtom2 : RatioClosureRules) : weightRatioRule := fun _ _ _ _ _ _ b ξ j hs hw =>
  hAtom2.pow (hAtom2.many (f := fun π τ l => τ.v (τ.φ (ξ π (j π)) - τ.φ (b π l))) (IsAdmissible8.fin hs) fun _ _ ρ _ l =>
    hAtom2.atom (al.sub (al.atom fun π => ξ (ρ π) (j (ρ π))) (al.atom fun π => b (ρ π) (l π)))).2.1 hw

end MatrixRatioRules

theorem matrix_rules_statement_holds : matrixRulesStatement := fun al hAtom2 => ⟨MatrixRatioRules.matrix_height_ratio_rules_hold al hAtom2, MatrixRatioRules.weight_ratio_rule_holds al hAtom2⟩

end ArithmeticCore.Vojta
