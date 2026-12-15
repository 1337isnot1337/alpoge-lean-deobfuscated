/- Reading edition
Shows that a certain quantity attached to the data is nonnegative when its index count is
zero, by exploiting emptiness of the index type and a choice hypothesis.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.CorrelationBound

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}

theorem D_nonneg (hN : Support2.N = 0) : 0 ≤ Support2.D := by
  haveI : IsEmpty (Fin Support2.N) := by rw [hN]; infer_instance
  obtain ⟨y, hy, -⟩ := Support2.hChoice4 (fun ν => isEmptyElim ν) (by
    refine ⟨⟨∅, ?_⟩, fun c => ?_⟩
    · intro x x' _
      exact Subsingleton.elim _ _
    · simp only [Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_one, div_one]
      have hc : ∀ ω : SampleDomain, (fun ν : Fin Support2.N => (isEmptyElim ν : SampleDomain → ResidueVector Support2.w.D Support2.q) ω) = c :=
        fun ω => Subsingleton.elim _ _
      simp only [hc, eq_self_iff_true, prob, Set.setOf_true]
      simp)
  exact (Ext.height_nonneg30 _ hy.fin).trans hy.ht

end ZetaTheory.CorrelationBound
