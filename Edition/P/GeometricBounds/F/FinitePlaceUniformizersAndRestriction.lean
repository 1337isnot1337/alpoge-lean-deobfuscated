/- Reading edition
Constructs a uniformizer with prescribed logarithmic value at each finite place and shows
that restriction to a number subfield gives a positive power of a finite place.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

namespace ArithmeticCore.MilnorWood2.Cone
open NumberField IsDedekindDomain Real

private lemma le_exp_neg_one_of_lt_one {m : WithZero (Multiplicative ℤ)} (h : m < 1) :
    m ≤ WithZero.exp (-1) := by
  rcases eq_or_ne m 0 with rfl | h0
  · exact zero_le
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, m = WithZero.exp n := ⟨_, (WithZero.exp_log h0).symm⟩
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [WithZero.exp_le_exp]
  omega

theorem uniformizer_and_restriction_facts : UniformizerAndRestrictionFacts := by
  intro E _ _ v
  set Q := v.maximalIdeal
  have hN : 1 < (Ideal.absNorm Q.asIdeal : ℝ) := mod_cast HeightOneSpectrum.one_lt_absNorm Q
  have hWitness : ∀ x, v x =
      (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero Q) (Q.valuation E x) : ℝ) := by
    intro x
    rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_embedding']
  constructor
  · obtain ⟨ϖ, hϖ⟩ := Q.valuation_exists_uniformizer E
    have hVarpiPos : ϖ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hϖ
      exact WithZero.exp_ne_zero hϖ.symm
    have hValPiNe : v ϖ = (Ideal.absNorm Q.asIdeal : ℝ)⁻¹ := by
      rw [hWitness, hϖ, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
      rw [show (WithZero.unzero (WithZero.exp_ne_zero (a := (-1 : ℤ)))).toAdd = -1 from rfl]
      simp
    refine ⟨ϖ, hVarpiPos, ?_, ?_, ?_⟩
    · rw [hValPiNe]
      exact inv_lt_one_of_one_lt₀ hN
    · rw [hValPiNe, Real.log_inv]
      rfl
    · intro x hx
      have hmono := WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal Q)
      rw [hWitness] at hx
      rw [hWitness, hWitness, hϖ]
      have hx' : Q.valuation E x < 1 := by
        rw [← hmono.lt_iff_lt, map_one]
        exact_mod_cast hx
      exact_mod_cast hmono.monotone (le_exp_neg_one_of_lt_one hx')
  · intro F _ _ _
    let p : HeightOneSpectrum (𝓞 F) :=
      ⟨Q.asIdeal.under (𝓞 F), inferInstance, Ideal.IsMaximal.ne_bot_of_isIntegral_int _⟩
    have : Q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
    refine ⟨FinitePlace.mk p, Q.asIdeal.ramificationIdx (𝓞 F) * Q.asIdeal.inertiaDeg (𝓞 F),
      mul_pos (Q.asIdeal.ramificationIdx_pos (𝓞 F)) (Q.asIdeal.inertiaDeg_pos (𝓞 F)),
      ⟨FinitePlace.mk p, rfl, by rw [FinitePlace.maximalIdeal_mk]⟩, fun x => ?_⟩
    have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap p Q x
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply]
      at h
    rw [← FinitePlace.norm_embedding_eq v, FinitePlace.mk_apply]
    exact h

end ArithmeticCore.MilnorWood2.Cone
