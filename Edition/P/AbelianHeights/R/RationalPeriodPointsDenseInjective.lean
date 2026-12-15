/- Reading edition
Embeds rational coordinate pairs into real pairs injectively with dense range, factors the
period point map through this embedding, and uses it to establish the listed
theta-function properties.
-/

import P.AbelianHeights.S.ScaledThetaTorsionEmbedding
import P.AbelianHeights.T.ThetaFunctionNonvanishing

namespace ArithmeticCore.AbelianHeights2.Dual

open PeriodLatticeRealization Matrix

namespace ThetaAnalyticFacts

variable {g : ℕ}

private def ratToRealPair (g : ℕ) (q : Fin g ⊕ Fin g → ℚ) : Transcendence.K.V (Fin g) :=
  (fun i => (q (.inl i) : ℝ), fun i => (q (.inr i) : ℝ))

private theorem periodPoint_eq_comp (τ : Matrix (Fin g) (Fin g) ℂ) : remaining_condition τ = Transcendence.K.remaining_condition τ ∘ ratToRealPair g := by
  funext q
  have hc : ∀ v : Fin g → ℚ, (Transcendence.K.hcLe2 fun i => (v i : ℝ)) = fun i => (v i : ℂ) := fun v => by
    funext i
    simp [Transcendence.K.hcLe2]
  simp [Function.comp_def, Transcendence.K.remaining_condition, ratToRealPair, hc, remaining_condition, fromCols_mulVec]

private theorem ratToRealPair_injective : Function.Injective (ratToRealPair g) := by
  intro q q' h
  funext j
  cases j with
  | inl i =>
    have e : ((q (.inl i) : ℚ) : ℝ) = q' (.inl i) := congrFun (congrArg Prod.fst h) i
    exact_mod_cast e
  | inr i =>
    have e : ((q (.inr i) : ℚ) : ℝ) = q' (.inr i) := congrFun (congrArg Prod.snd h) i
    exact_mod_cast e

private theorem ratToRealPair_denseRange : DenseRange (ratToRealPair g) := by
  have e : ratToRealPair g = Homeomorph.sumArrowHomeomorphProdArrow ∘ fun (q : Fin g ⊕ Fin g → ℚ) j => (q j : ℝ) := rfl
  rw [e]
  exact Homeomorph.sumArrowHomeomorphProdArrow.surjective.denseRange.comp
    (DenseRange.piMap fun _ => Rat.denseRange_cast) Homeomorph.sumArrowHomeomorphProdArrow.continuous

end ThetaAnalyticFacts

open ThetaAnalyticFacts in
theorem theta_properties_hold : thetaAxiomsStatement := by
  intro _ g M hM τ hE hτ
  have T := tor hM hE hτ
  have s : Transcendence.K.CellAssignment τ := hτ.1
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  have hper : remaining_condition τ = P ∘ ratToRealPair g := by rw [periodPoint_eq_comp, ← hP]
  refine ⟨T.ne, fun z w => (T.inj z w).trans (mem_scaled_period_pair_iff _), fun σ z => ?_, ?_, ?_, fun c =>
    ⟨differentiable_theta_series s c, theta_not_identically_zero g M τ hτ.1 c⟩⟩
  · have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap AlgebraicNumbers3 ℂ) = algebraMap AlgebraicNumbers3 ℂ := RingHom.ext fun a => σ.commutes a
    obtain ⟨w, c, hc⟩ := T.closure_subset2 (y := fun i => σ (thetaSeries M τ z i)) (fun h => T.ne z (funext fun i =>
      (map_eq_zero_iff σ σ.injective).1 (congrFun h i))) fun p d _ hp => by
        have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap AlgebraicNumbers3 ℂ) (thetaSeries M τ z) p
        rw [hcomp, hp z, map_zero] at e
        exact e.symm
    exact ⟨w, c, hc⟩
  · rw [hper]
    exact P.surjective.denseRange.comp ratToRealPair_denseRange P.continuous
  · rw [hper]
    exact P.injective.comp ratToRealPair_injective

end ArithmeticCore.AbelianHeights2.Dual
