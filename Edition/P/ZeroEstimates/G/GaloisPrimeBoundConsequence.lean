/- Reading edition
Derives a target proposition from uniform shifted prime-sum bounds for Frobenius densities
over totally split primes in every Galois number field.
-/

module

public import P.ZeroEstimates.D.DedekindZetaRingIsoInvariance
public import P.ZeroEstimates.I.IntermediateFieldBoundTransfer

@[expose] public section

namespace ZeroEstimates

open NumberField

theorem target_of_galois_prime_bounds
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      shareKernelBound (frobeniusShare L) (splitPrimes L) δ) :
    dedekindZeroFreeRightOfHalf := by
  intro K _ _
  obtain ⟨L, _, _, _, K', ⟨e⟩⟩ := exists_galois_closure K
  have hK' := intermediate_bound_of_galois_bound L K' (h L)
  unfold hasZeroFreeHalfPlane at hK' ⊢
  rwa [dedekindZeta_eq_of_ringEquiv e]

end ZeroEstimates
