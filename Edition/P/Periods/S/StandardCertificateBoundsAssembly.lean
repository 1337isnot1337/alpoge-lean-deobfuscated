/- Reading edition
Combines padded cover refinements, frame and linearity hypotheses with theta reduction and
spanning criteria to prove the existence of computable standard certificate bounds.
-/

import P.Periods.B.BalancedThetaCertificatesAndEnumeration
import P.Periods.E.EffectiveThetaCertificateConstruction

namespace PeriodLatticeRealization

open Module NumberField AbelianVarietyGalois

theorem UniformTorsionCoverBound.exists_computable_cover_level {β : ℕ → ℕ} (h : UniformTorsionCoverBound β) (r : ℕ) : ∃ H : ℕ → ℕ, Computable H ∧ (∀ n, r ≤ H n) ∧
    ∀ n, HoldsForBoundedFields (β n) n fun {_ _ _ g} F => ∃ X : ThetaCoverData g (H n).factorial _ _, F.IsUniformizedBy X := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => H n + r, AbelianVarietyArithmetic.tailComplementSum.add hH (.const r), fun _ => le_add_self, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨X, hX⟩ := h n K A e g F a b c d
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.le_add_right (H n) r)
  exact ⟨{ X with
    ne_zero := Nat.factorial_ne_zero _
    exponent := fun l => by rw [hq, mul_nsmul, map_nsmul, X.exponent, nsmul_zero] }, hX⟩

attribute [local irreducible] Computable in
theorem computable_standard_certificate_bounds {β : ℕ → ℕ} (hβ : Computable β) (frames : AdelicRepresentationExists) (linear : TateIsogenyStatement)
    (covers : UniformTorsionCoverBound β) (exists_bounded_split_torsion_values : ComputableThetaValueHeights β) (thetaReduction : ThetaReductionCriterion) (exists_exceptional_primes_of_discr : InertiaDiscriminantCriterion)
    (thetaSpanning : LatticeThetaSpanning) : ComputableStandardCertificateBounds β := by
  obtain ⟨k, hk, hCover, covers⟩ := covers.exists_computable_cover_level 6
  obtain ⟨B, hB, exists_bounded_split_torsion_values⟩ := exists_bounded_split_torsion_values
  have h₁ : Computable fun n => presentationTorsionLevel (β n) (k n).factorial := by
    unfold presentationTorsionLevel relationDegree2
    fun_prop
  have h₂ : Computable fun n => B n (presentationTorsionLevel (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, degreeHeightBound2 (β n) n (k n).factorial
      (B n (presentationTorsionLevel (β n) (k n).factorial)) + n * B n (presentationTorsionLevel (β n) (k n).factorial) *
        (2 * presentationTorsionLevel (β n) (k n).factorial ^ 2) + B n (presentationTorsionLevel (β n) (k n).factorial) = D n :=
    ⟨_, AbelianVarietyArithmetic.tailComplementSum.add (AbelianVarietyArithmetic.tailComplementSum.add (computable_presentation_bound hβ (by fun_prop) h₂) (AbelianVarietyArithmetic.tailComplementSum.mul (AbelianVarietyArithmetic.tailComplementSum.mul .id h₂)
      (AbelianVarietyArithmetic.tailComplementSum.mul (.const 2) (AbelianVarietyArithmetic.tailComplementSum.pow h₁ (.const 2))))) h₂, fun _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, 3 ^ (D n * D n) = H n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (H n * H n) ^ H n * 2 ^ H n * H n ^ H n + H n + ((k n).factorial + D n + D n), by fun_prop,
    fun K _ n A hn hd hd2 ⟨d₂, good⟩ => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) hd2
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgNumbers →+* ℂ := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := exists_bounded_split_torsion_values n (presentationTorsionLevel (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (presentationTorsionLevel (dim A) (k n).factorial) X (by unfold presentationTorsionLevel relationDegree2; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (theta_dimension_bound_mono (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, p, q, r, -⟩ := exists_small_standard_certificate frames linear thetaReduction thetaSpanning cover d₂ hn hK.1
    ((exists_exceptional_primes_of_discr K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans hd2))
    ⟨le_rfl, good⟩ c₀ h low (eq n) (eq' n)
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (hCover n)), p, q, r⟩

end PeriodLatticeRealization
