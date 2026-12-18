/- Reading edition
Defines scalar multiplication and equality of represented top differential forms, together
with infima of logarithmic norm sets over suitable valuation subrings.
-/

module
public import P.AbelianHeights.T.TopFormHeightOverThetaFields

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

namespace ImportedTopFormModel

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

def smul (m : ImportedTopFormModel L K g) (c : L) (hc : c ≠ 0) : ImportedTopFormModel L K g where
  ring := m.ring
  ringFinitelyGenerated := m.ringFinitelyGenerated
  isFractionRing := m.isFractionRing
  coord := m.coord
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := algebraMap L m.ring c * m.coeff
  coeff_ne_zero := by
    refine mul_ne_zero ?_ m.coeff_ne_zero
    intro h
    apply hc
    have h' := congrArg (fun x : m.ring => (x : K)) h
    simpa using h'

def tripleForm (m : ImportedTopFormModel L K g) : ⋀[K]^g Ω[K⁄L] :=
  (m.coeff : K) • exteriorPower.ιMulti K g fun j => KaehlerDifferential.D L K (m.coord j : K)

def representsSameForm (m m' : ImportedTopFormModel L K g) : Prop := m.tripleForm = m'.tripleForm

end ImportedTopFormModel

namespace ImportedTopFormModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g)

open IsDedekindDomain NumberField

def localLogNormInfima {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L'] [Field K'] [Algebra L K']
    [Algebra L' K'] [Algebra K K'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) :
    Set ℝ :=
  {s : ℝ | ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
    (∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O) ∧
    (m.logNormSet2 w w' O).Nonempty ∧ BddBelow (m.logNormSet2 w w' O) ∧ s = sInf (m.logNormSet2 w w' O)}

end ImportedTopFormModel

end ArithmeticCore.AbelianHeights2
