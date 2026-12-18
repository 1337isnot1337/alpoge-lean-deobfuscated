/- Reading edition
Proves two top-form models over the same fields can be enlarged to share a common finitely
generated ring, keeping coordinates and coefficient, by passing to the join of their
rings.
-/

module

public import P.AbelianHeights.H.HeightAndThetaIdealStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

namespace ImportedTopFormModel

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem isFractionRing_of_le {A B : Subalgebra L K} [IsFractionRing A K] (hAB : A ≤ B) :
    IsFractionRing B K := by
  refine IsFractionRing.of_field B K fun z ↦ ?_
  obtain ⟨x, y, -, hz⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨Subalgebra.inclusion hAB x, Subalgebra.inclusion hAB y, hz.symm⟩

private def enlargeRing (m : ImportedTopFormModel L K g) (R : Subalgebra L K) (hR : R.FG)
    (hle : m.ring ≤ R) : ImportedTopFormModel L K g :=
  haveI := m.isFractionRing
  { ring := R
    ringFinitelyGenerated := hR
    isFractionRing := isFractionRing_of_le hle
    coord := fun j ↦ Subalgebra.inclusion hle (m.coord j)
    isTranscendenceBasis := m.isTranscendenceBasis
    coeff := Subalgebra.inclusion hle m.coeff
    coeff_ne_zero := by
      intro h
      apply m.coeff_ne_zero
      exact Subalgebra.inclusion_injective hle (by simpa using h) }

end ImportedTopFormModel

open ImportedTopFormModel in
theorem common_ring_enlargement : commonRingEnlargement := by
  intro g L K _ _ _ m m'
  have hfg : (m.ring ⊔ m'.ring).FG := Subalgebra.FG.sup m.ringFinitelyGenerated m'.ringFinitelyGenerated
  refine ⟨m.enlargeRing _ hfg le_sup_left, m'.enlargeRing _ hfg le_sup_right, le_sup_left,
    fun _ ↦ rfl, rfl, le_sup_right, fun _ ↦ rfl, rfl, rfl⟩

end ArithmeticCore.AbelianHeights2
