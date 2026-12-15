/- Reading edition
Constructs residue representatives including zero with house at most T⁶² whose conjugates
have distinct residue images and avoid negative integers.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.R.ResidueRepresentativesAndFrobenius
public import P.AuxiliaryBounds.B.BoxEstimatesForConjugateBases

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.BoundedResidueRepresentatives
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem exists_bounded_residue_reps (K : PrimePowerSetup w c cF sc g cardBound σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ 2 ≤ Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧ Function.Injective (fun v => p.1.ι (σ • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → σ • ul v ≠ (n : 𝓞 L)) ∧ ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  have hb := BoxEstimates.conjugate_basis_bound w.reduction8 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, -, hcard, h2, hCAux, hneg⟩ := LowerBound.exists_bounded_residue_reps _ hb p
  obtain ⟨hnorm, hf1, hfd⟩ := absNorm_eq_pow_and_degree_bounds p
  have hd : Module.finrank ℚ L = Fintype.card w.D := Module.finrank_eq_card_basis w.b
  have hOneLeCardBound : (1 : ℝ) ≤ cardBound := le_trans (by norm_num) K.cardBound_ge_hundred
  have hP1 : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hPPowLeCardBound : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ cardBound := K.prime_pow_card_le
  have hCardCLeCardBound : (Fintype.card C : ℝ) ≤ cardBound := by
    have e : (Fintype.card C : ℝ) = ((p.1.P : ℕ) : ℝ) ^ residueDegree2 L p.1.P p.1.kernelIdeal2 := by
      rw [hcard, hnorm]; push_cast; rfl
    rw [e]
    calc ((p.1.P : ℕ) : ℝ) ^ residueDegree2 L p.1.P p.1.kernelIdeal2 ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D :=
          pow_le_pow_right₀ hP1 (hd ▸ hfd)
      _ ≤ cardBound := hPPowLeCardBound
  have hCardBoundLeT : cardBound ≤ sc.T := by
    rw [K.T_eq]
    calc cardBound = cardBound ^ 1 := (pow_one _).symm
      _ ≤ cardBound ^ 30 := pow_le_pow_right₀ hOneLeCardBound (by norm_num)
  have hOneLeCardD : 1 ≤ Fintype.card w.D := by
    rw [← hd]; exact Module.finrank_pos
  have hPLeCardBound : ((p.1.P : ℕ) : ℝ) ≤ cardBound := by
    calc ((p.1.P : ℕ) : ℝ) = ((p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 hOneLeCardD
      _ ≤ cardBound := hPPowLeCardBound
  have hc1 : 1 ≤ w.supportedSet := hb.one_le
  have hCFifthLeCardBound : w.supportedSet ^ 5 ≤ cardBound :=
    le_trans (pow_le_pow_right₀ hc1 (by norm_num)) K.scale_le_S
  refine ⟨C, hC, Classical.decEq C, c₀, ul, h0, ?_, h2, le_trans hCardCLeCardBound hCardBoundLeT, injective_frobenius_residue_reps p K.frob hinj,
    ?_, ?_⟩
  · rw [hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  · intro v n hn h
    have hSmulIntCast : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
    have hUlEqCast : ul v = (n : 𝓞 L) := by
      rw [← hSmulIntCast] at h
      exact MulAction.injective σ h
    have := hneg v n hUlEqCast
    omega
  · intro v
    have hCardBoundNonneg : (0 : ℝ) ≤ cardBound := le_trans zero_le_one hOneLeCardBound
    calc NumberField.house (ul v : L) ≤ w.supportedSet ^ 5 * ((p.1.P : ℕ) : ℝ) := hCAux v
      _ ≤ cardBound * cardBound := mul_le_mul hCFifthLeCardBound hPLeCardBound (by positivity) hCardBoundNonneg
      _ = cardBound ^ 2 := by ring
      _ ≤ cardBound ^ (30 * 62) := pow_le_pow_right₀ hOneLeCardBound (by norm_num)
      _ = sc.T ^ 62 := by rw [K.T_eq, pow_mul]

end ZeroEstimates.Field.Quantitative2.LowerBound.BoundedResidueRepresentatives
