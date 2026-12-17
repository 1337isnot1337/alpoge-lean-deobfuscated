/- Reading edition
For `c : Core W`, shows that `c.shiftIncrement` transports scaled signed-digit
addition from the `c.W'` model to `W`, provided `B.Is G` and `Loc G`. The same
transport holds for `contractChain` over a family of expansions indexed by
`Fin (r + 1)` when each expansion satisfies the corresponding `Is` and `Loc`
hypotheses.
-/

module

public import P.Zeta.I.IteratedContractionDistance
public import P.ZeroEstimates.C.CorePushforwardCompatibility

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.GridApproximation.SignedDigitTransport

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.GridApproximation

variable {K : Type} [Field K] {W : EquivariantModel K} (c : Core W)

theorem map_signed_digit_correction {Γ : Type} {B : SignedDigitExpansion} {G : SampleDomain → Γ} (hB : B.Is G) (hG : Loc G) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.shiftIncrement (addScaledSignedDigits c.W' B ϱ y) = addScaledSignedDigits W B ϱ (c.shiftIncrement y) := by
  simp only [addScaledSignedDigits, c.pushforward_add, c.pushforward_smul, SignedDigitExpansion.neg2, c.pushforward_action, ZeroEstimates.shift_increment_index_element2 c B.I,
    SignedDigitExpansion.Is.top (W := c.W') hB, SignedDigitExpansion.Is.top (W := W) hB, c.pushforward_partitionElement hG]

theorem map_iterated_digit_correction {r : ℕ} (B : Fin (r + 1) → SignedDigitExpansion) {Γ : Fin (r + 1) → Type} {G : ∀ l, SampleDomain → Γ l}
    (hB : ∀ l, (B l).Is (G l)) (hG : ∀ l, Loc (G l)) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.shiftIncrement (contractChain c.W' B ϱ y) = contractChain W B ϱ (c.shiftIncrement y) := by
  unfold contractChain
  generalize (List.finRange (r + 1)).reverse = l
  induction l generalizing y with
  | nil => rfl
  | cons k l ih => simp only [List.foldl]; rw [ih, map_signed_digit_correction c (hB k) (hG k)]

end ZetaTheory.GridApproximation.SignedDigitTransport
