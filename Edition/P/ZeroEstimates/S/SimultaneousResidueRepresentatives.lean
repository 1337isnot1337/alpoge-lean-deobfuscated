/- Reading edition
Constructs representatives including zero with house at most T⁶² that remain distinct
modulo the prime and avoid negative integers under both the identity and the specified
automorphism.
-/

module
public import P.ZeroEstimates.S.ShiftedModelSwapData
public import P.ZeroEstimates.B.BoundedConjugateResidueRepresentatives
public import P.ZeroEstimates.R.ResidueRepresentativesAndFrobenius

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.UniformBounds3

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem exists_residue_representatives (K : PrimePowerSetup w c cF sc g cardBound σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ Fintype.card C = underlyingPrime p ^ residueDegree3 p ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧
      (∀ τ : L ≃ₐ[ℚ] L, τ = σ ∨ τ = 1 → Function.Injective (fun v => p.1.ι (τ • ul v)) ∧
        ∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) ∧
      ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  obtain ⟨C, hF, hD, c₀, ul, h0, hcard, -, hT, hinj, hneg, hFinalSpec⟩ :=
    ZeroEstimates.Field.Quantitative2.LowerBound.FiniteModel.exists_bounded_residue_reps K
  have hq : Ideal.absNorm (RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfix : ∀ n : ℤ, σ • (n : 𝓞 L) = n := fun n => by
    have h := map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) n
    rwa [MulSemiringAction.toRingHom_apply] at h
  refine ⟨C, hF, hD, c₀, ul, h0, hcard, ?_, hT, ?_, hFinalSpec⟩
  · have hN : Ideal.absNorm (RingHom.ker p.1.ι) =
        (p.1.P : ℕ) ^ residueDegree2 L p.1.P (RingHom.ker p.1.ι) := (absNorm_eq_pow_and_degree_bounds p).1
    show Fintype.card C = (p.1.P : ℕ) ^ residueDegree2 L p.1.P (RingHom.ker p.1.ι)
    rw [← hcard, ← hq]
    exact hN
  · intro τ hτ
    rcases hτ with rfl | rfl
    · exact ⟨hinj, hneg⟩
    · refine ⟨fun v v' h => hinj ?_, fun v n hn h => hneg v n hn ?_⟩
      · have h' : p.1.ι (ul v) = p.1.ι (ul v') := by simpa only [one_smul] using h
        show p.1.ι (σ • ul v) = p.1.ι (σ • ul v')
        rw [K.frob, K.frob, h']
      · have h' : ul v = (n : 𝓞 L) := by simpa only [one_smul] using h
        rw [h', hfix]

end ZeroEstimates.Field.Quantitative2.LowerBound.UniformBounds3
