/- Reading edition
Shows that every rational prime satisfying the given growth predicate admits a
corresponding object over the field lying above it, using maximality of the principal
prime ideal.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.ZeroEstimates.R.ResidueHomomorphismsAndFrobenius
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

noncomputable section

open scoped NumberField

namespace ZetaTheory.PrimesAbove2

open ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_prime_over_of_growth (P : Nat.Primes) (hP : Good L P) : ∃ p : Place2 L, p.1.P = P := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hmax : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp P.2).irreducible
  obtain ⟨𝔓, hMaxP, hLiesOver2⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) (Ideal.span {((P : ℕ) : ℤ)})
  have hmem : ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    have h1 : ((P : ℕ) : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {((P : ℕ) : ℤ)})]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.under, Ideal.mem_comap] at h1
    simpa using h1
  obtain ⟨ι, -⟩ := exists_hom_algClosure_ker_eq (L := L) (P : ℕ) 𝔓 hmem
  exact ⟨⟨⟨P, ι⟩, hP⟩, rfl⟩

end ZetaTheory.PrimesAbove2
