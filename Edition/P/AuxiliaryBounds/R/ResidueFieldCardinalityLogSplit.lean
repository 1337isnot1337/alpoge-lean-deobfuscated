/- Reading edition
Proves the residue prime power is at least one and that the log of the residue ring
cardinality splits as its log plus the log of the underlying prime.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ResidueNorm
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {c c₂ cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tA : κ → ℕ} {S : κ → RectangleRepresentation g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, SampleDomain → ResidueVector w.D (q α)}
  {V : ∀ α, SampleDomain → Θ α} {Ps : Finset (Place2 L)}

open Classical in
theorem residue_card_log_split (p : Place2 L) :
    1 ≤ residuePrimePower p ∧ Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) = Real.log (residuePrimePower p) + Real.log (underlyingPrime p : ℝ) := by
  have hPp : (underlyingPrime p).Prime := p.1.P.2
  have hP1 : 1 < underlyingPrime p := hPp.one_lt
  have hCastPPos : (0 : ℝ) < (underlyingPrime p : ℝ) := by exact_mod_cast hPp.pos
  have hle : Ideal.span {((underlyingPrime p : ℕ) : 𝓞 L)} ≤ RingHom.ker p.1.ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact natCast_mem_ker p.1.ι
  have hnorm : Ideal.absNorm (Ideal.span {((underlyingPrime p : ℕ) : 𝓞 L)}) =
      underlyingPrime p ^ Module.finrank ℤ (𝓞 L) := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap]
    simp
  have hdvd : Ideal.absNorm (RingHom.ker p.1.ι) ∣ underlyingPrime p ^ Module.finrank ℤ (𝓞 L) :=
    hnorm ▸ Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hPp).1 hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact RingHom.ker_ne_top p.1.ι (Ideal.absNorm_eq_one_iff.1 (by simpa using hm))
  have hf : residueDegree3 p = m := by
    change Nat.log (underlyingPrime p) (Ideal.absNorm (RingHom.ker p.1.ι)) = m
    rw [hm]
    exact Nat.log_pow hP1 m
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = underlyingPrime p ^ m := by
    rw [← hm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hQ : residuePrimePower p = (underlyingPrime p : ℝ) ^ (m - 1) := by
    rw [residuePrimePower, hf]
  refine ⟨?_, ?_⟩
  · rw [hQ]
    exact one_le_pow₀ (by exact_mod_cast hP1.le)
  · rw [hcard, hQ, ← Real.log_mul (pow_pos hCastPPos _).ne' hCastPPos.ne', ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
    push_cast
    rfl

end ZeroEstimates.Field.Quantitative2.LowerBound.ResidueNorm
