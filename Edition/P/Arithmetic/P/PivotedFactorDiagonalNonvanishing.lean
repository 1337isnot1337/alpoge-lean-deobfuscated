/- Reading edition
Shows pivoted triangular factors have nonzero diagonal entries and auxiliary denominators
are nonzero, deducing that stage leading data are nonzero for every exponent choice.
-/

import P.Arithmetic.P.PairedTorsionEvaluationConditions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField

private lemma reduction_diag_ne_zero (hD : TriangularFactorization) {F ι : Type} [Field F] {n : ℕ}
    (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (i : Fin n) : (reductionPair M τ).2 i i ≠ 0 := by
  unfold reductionPair
  split_ifs with h
  · obtain ⟨Y, B, hYB⟩ := hD F ι n M τ h
    have hs : PivotedFactorizationConditions M τ (Classical.epsilon fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        PivotedFactorizationConditions M τ p.1 p.2).1 (Classical.epsilon fun p : Matrix ι (Fin n) F ×
        Matrix (Fin n) (Fin n) F => PivotedFactorizationConditions M τ p.1 p.2).2 :=
      Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        PivotedFactorizationConditions M τ p.1 p.2) ⟨(Y, B), hYB⟩
    intro h0
    have hi := hs.2.2.1 i
    rw [h0, zero_mul] at hi
    exact h i.succ hi.symm
  · simp

private lemma inverse_scale_ne_zero {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : HeightSetup F s r)
    (b : Bool) : d.inverseScale2 b ≠ 0 := by
  have hLevelNeZero : d.scale_transfer_props ≠ 0 := (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  cases b <;> simp [HeightSetup.inverseScale2, hLevelNeZero]

theorem torsion_nonvanishing_condition : TorsionNonvanishingCondition := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hPComponent, -, -, -, -, hK, -⟩ := hP
  refine ⟨fun l => hPComponent.ne_zero l, fun a => ⟨(hK.1 a).1, inverse_scale_ne_zero d a⟩, fun j => ⟨?_, ?_⟩⟩
  · exact hC.2.2.1 j
  · intro f i
    exact reduction_diag_ne_zero hD _ _ i

end ArithmeticCore.FixedDegree2
