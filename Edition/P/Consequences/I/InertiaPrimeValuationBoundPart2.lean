/- Reading edition
Shows that data describing a scalar inertia action on p-torsion forces the prime p to be
at most 24 times the valuation of p plus one, by case analysis on inertia elements.
-/

module
public import P.Consequences.R.RamificationBoundFromScalarInertiaPart2
public import P.Consequences.I.InertiaFixedTorsionRamificationBoundPart2

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

theorem prime_le_24_mul_valuation_add_one (hD : InertiaScalarActionData p v P u W e ρ) :
    (p : ℤ) ≤ 24 * projectiveVanishingOrder v (p : F) + 1 := by
  classical
  by_cases h : ∃ σ ∈ inertiaSubgroup2 F P, σ u = u ∧ ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
      ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  · have h₁ := ramification_bound_of_scalar_inertia hD h
    have h₂ := hD.vanishingOrder_pos_of_lt_one
    omega
  · refine prime_le_of_inertia_fixes_torsion_x hD fun σ hσ hu a => ?_
    obtain ⟨c, hc0, hc⟩ := hD.scalar σ hσ hu
    rw [hc a]
    by_cases h1 : c = 1
    · rw [h1, one_smul]
    by_cases hm1 : c = -1
    · rw [hm1, neg_one_smul, map_neg, Affine.Point.xRep_neg]
    exact absurd ⟨σ, hσ, hu, c, hc0, h1, hm1, hc⟩ h

end ArithmeticResults
