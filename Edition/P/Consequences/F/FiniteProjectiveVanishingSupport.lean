/- Reading edition
Proves that a number field element has nonzero projective vanishing order at only finitely
many prime ideals.
-/

module
public import P.Consequences.T.TruncatedPrimeSumsAndJHeightStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

theorem finite_projective_vanishing_support {L : Type} [Field L] [NumberField L] (x : L) :
    {v : HeightOneSpectrum (𝓞 L) | projectiveVanishingOrder v x ≠ 0}.Finite := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · convert Set.finite_empty
    ext v
    simp [projectiveVanishingOrder]
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union
    (HeightOneSpectrum.Support.finite (𝓞 L) x⁻¹)).subset ?_
  intro v hWitness
  simp only [Set.mem_ofPred_eq] at hWitness
  have h1 : v.valuation L x ≠ 1 := by
    intro h
    apply hWitness
    simp [projectiveVanishingOrder, h]
  have h0 : v.valuation L x ≠ 0 := by simpa using hx
  rcases lt_or_gt_of_ne h1 with h | h
  · right
    change 1 < v.valuation L x⁻¹
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, h⟩
  · left
    exact h

end ArithmeticResults
