/- Reading edition
Proves that the quotient of the ring of integers of a number field by the kernel of a
reduction homomorphism has cardinality equal to a positive power of the associated prime.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZetaTheory.ZeroDensityData2.DualChainSymmetry
open ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L]

theorem exists_card_quotient_ker_eq_pow (p : Pair (𝓞 L)) :
    ∃ f : ℕ, 1 ≤ f ∧ Nat.card (𝓞 L ⧸ RingHom.ker p.ι) = (p.P : ℕ) ^ f := by
  classical
  have hPp : (p.P : ℕ).Prime := p.P.2
  have hmem : ((p.P : ℕ) : 𝓞 L) ∈ RingHom.ker p.ι := natCast_mem_ker p.ι
  have hKerNeBot : RingHom.ker p.ι ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hmem
    exact hPp.ne_zero hmem
  have hprime : (RingHom.ker p.ι).IsPrime := RingHom.ker_isPrime p.ι
  have : (RingHom.ker p.ι).IsMaximal := hprime.isMaximal hKerNeBot
  let : Field (𝓞 L ⧸ RingHom.ker p.ι) := Ideal.Quotient.field _
  have : Finite (𝓞 L ⧸ RingHom.ker p.ι) := Ideal.finiteQuotientOfFreeOfNeBot _ hKerNeBot
  let : Fintype (𝓞 L ⧸ RingHom.ker p.ι) := Fintype.ofFinite _
  have : CharP (𝓞 L ⧸ RingHom.ker p.ι) (p.P : ℕ) := by
    rw [CharP.charP_iff_prime_eq_zero hPp]
    have := (Ideal.Quotient.eq_zero_iff_mem (I := RingHom.ker p.ι)).2 hmem
    simpa using this
  obtain ⟨n, -, hcard⟩ := FiniteField.card (𝓞 L ⧸ RingHom.ker p.ι) (p.P : ℕ)
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hcard]⟩

end ZetaTheory.ZeroDensityData2.DualChainSymmetry

end
