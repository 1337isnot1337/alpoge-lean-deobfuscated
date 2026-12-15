/- Reading edition
Shows that multiplying all coordinates by a nonzero scalar preserves both the height tail
condition and the logarithmic boundary count.
-/

module
public import P.Consequences.L.LogCotangentSystemsAndHeightConjectures

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField IsDedekindDomain

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem importedLogForms.heightLeftTail_smul_iff (ω : importedLogForms ρ) {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) {c : E}
    (hc : c ≠ 0) : ω.HasFullRankDifferentialModel (c • z) ↔ ω.HasFullRankDifferentialModel z := by
  have hSmulNeZeroIff : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have hSmulRatioEq : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold importedLogForms.HasFullRankDifferentialModel
  simp_rw [hSmulNeZeroIff, hSmulRatioEq]

theorem importedLogForms.boundaryCount_smul (ω : importedLogForms ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {c : F} (hc : c ≠ 0) : ω.boundaryCount2 (c • z) = ω.boundaryCount2 z := by
  have hlt : ∀ (v : HeightOneSpectrum (𝓞 F)) (a b : F),
      v.valuation F (c * a) < v.valuation F (c * b) ↔ v.valuation F a < v.valuation F b := by
    intro v a b
    have hValCPos : 0 < v.valuation F c := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
    rw [map_mul, map_mul]
    exact mul_lt_mul_iff_of_pos_left hValCPos
  unfold importedLogForms.boundaryCount2
  simp only [Pi.smul_apply, smul_eq_mul, hlt]

end ArithmeticResults.LogCotangent2
