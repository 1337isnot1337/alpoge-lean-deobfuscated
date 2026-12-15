/- Reading edition
Clears denominators in joint polynomial evaluations and reduces modulo a monic polynomial
to transfer vanishing relations through specialization at a root.
-/

import P.ExplicitBounds.F.FrameSpecializationPrinciples

section

noncomputable section

namespace ArithBounds.FrameSpecialization

open _root_.MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

private def HasClearedRootExpression (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S)
    (x : ι → S) (Θ : S) (v : Φ → S), (∀ f, evalParamsAndVars c x dl * v f = evalAtRoot c x Θ
        (el f)) →
      evalParamsAndVars c x dl ^ N * aeval (jointAssignment c x Θ v) g = evalAtRoot c x Θ a

private theorem cleared_root_expression_constant (n : ℤ) : HasClearedRootExpression dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun _ _ _ _ _ _ _ => by
    rw [evalAtRoot, Polynomial.eval₂_C]; simp [evalParamsAndVars]⟩

private theorem cleared_root_expression_variable (n : (γ ⊕ ι) ⊕ Option Φ) : HasClearedRootExpression dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m),
      fun _ _ _ _ _ _ _ => by simp [jointAssignment, evalAtRoot, evalParamsAndVars]⟩
  · exact ⟨0, Polynomial.X, fun _ _ _ _ _ _ _ => by simp [jointAssignment, evalAtRoot]⟩
  · exact ⟨1, el f, fun _ _ _ _ _ _ hWitness => by simpa [jointAssignment] using hWitness f⟩

private theorem cleared_root_expression_add {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : HasClearedRootExpression dl el g)
    (hh : HasClearedRootExpression dl el h) : HasClearedRootExpression dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v hWitness => ?_⟩
  have h1 := ha S c x Θ v hWitness
  have h2 := hb S c x Θ v hWitness
  simp only [evalAtRoot, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, map_pow, map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

private theorem cleared_root_expression_mul {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : HasClearedRootExpression dl el g)
    (hh : HasClearedRootExpression dl el h) : HasClearedRootExpression dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v hWitness => ?_⟩
  have h1 := ha S c x Θ v hWitness
  have h2 := hb S c x Θ v hWitness
  simp only [evalAtRoot, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

private theorem has_cleared_root_expression (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : HasClearedRootExpression dl el g :=
  g.induction_on (cleared_root_expression_constant dl el) (fun _ _ => cleared_root_expression_add dl el)
    fun _ n hp => cleared_root_expression_mul dl el hp (cleared_root_expression_variable dl el n)

private theorem eval_at_root_mod_by_monic {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : evalAtRoot c x Θ W = 0) :
    evalAtRoot c x Θ (a %ₘ W) = evalAtRoot c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [evalAtRoot, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

private theorem eval_at_root_zero_of_coeff_zero {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, evalParamsAndVars c x (r.coeff k) = 0) :
    evalAtRoot c x Θ r = 0 := by
  have hMapZero : r.map (evalParamsAndVars c x) = 0 := Polynomial.ext fun k => by simp [hr k]
  rw [evalAtRoot, ← Polynomial.eval_map, hMapZero, Polynomial.eval_zero]

theorem root_relation_specialization : RootRelationSpecialization := by
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW hSmallDeg hX hWitness hrel hunit hΘ hv' g hg
  rw [integerRelationIdeal, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := has_cleared_root_expression dl el g
  have hK := ha K c x ϑ v hWitness
  rw [hg, mul_zero, ← eval_at_root_mod_by_monic c x ϑ a W hX] at hK
  have hRem := hSmallDeg (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hK.symm
  have hr := eval_at_root_zero_of_coeff_zero c' x' Θ _ fun k => hrel _ (hRem k)
  rw [eval_at_root_mod_by_monic c' x' Θ a W hΘ, ← ha S c' x' Θ v' hv'] at hr
  exact (hunit.pow N).mul_right_eq_zero.mp hr

end ArithBounds.FrameSpecialization
