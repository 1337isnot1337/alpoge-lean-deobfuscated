/- Reading edition
Proves that the quantitative rational-approximant existence property for a number-field limit datum is monotone in its second exponent parameter. Warning: `hNonzero` in the proof binds that a finset is not nonempty.
-/

module

public import P.Zeta.G.GridParameterDefinitions

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PrimeScaleAux

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem quantApprox_mono_right {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {c₁ c c' : ℕ} (h : HasApproximants L w c₁ c) (hc : c ≤ c') :
    HasApproximants L w c₁ c' := by
  intro β sc g hW a q hQPos hst hon hA hq hQLeT
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hScaleAtT : w.HasWitnessAtScale c sc g sc.T := ZeroEstimates.Field.Quantitative2.Setup2.HasWitnessAtScale.antitone_exponent2 w hW hT hc
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.1.2.2.1
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hS : sc.ω.S.Nonempty := by
    by_contra hNonzero
    rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
    have h1 := sc.ω.weightSum3
    rw [hNonzero, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := hS
  have hY : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans (sc.bounded2 P hP).2
  have hq' : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT hc) (pow_nonneg hY _)) hq
  obtain ⟨J⟩ := h β sc g hScaleAtT a q hst hon hA hq' hQLeT
  have hTPowLeTPowPrime : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hc
  refine ⟨⟨J.Y, J.eqv, J.outputNode, J.fix, fun X hX => ?_, J.names⟩⟩
  obtain ⟨y, hy, hd⟩ := J.approx X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hTPowLeTPowPrime,
    hy.ht.trans (mul_le_mul_of_nonneg_left hTPowLeTPowPrime (by linarith))⟩, hd⟩

end ZetaTheory.PrimeScaleAux
