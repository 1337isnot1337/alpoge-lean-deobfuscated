/- Reading edition
Combines the local Vandermonde order lower bound with the weighted prime logarithm
estimate to bound primes outside the exceptional and reference supports.
-/

module
public import P.Arithmetic.R.ReciprocalHeightBoundStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.ReciprocalDifferenceHeights

open NumberField IsDedekindDomain Real Module

theorem new_prime_bound_of_local_and_weighted : NewPrimeBoundAssembly := by
  intro hLocal8 hSumAux L _ _ N k ρ x x₀ z hρ hx hx₀ hz
  have h := hSumAux L k ρ x (pointDifferencePlaces ρ x \ (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀))
    (fun _ => N / Nat.gcd N (k + 2) * (k + 2).choose 2) hρ hx
    (fun v hWitness m hm => hLocal8 L N k ρ x x₀ z v hρ hx hx₀ hz
      (fun hb => hWitness.2 (Or.inl hb)) (fun hm₀ => hWitness.2 (Or.inr hm₀)) hWitness.1 m hm)
  rw [placeLogNormSum, mul_comm, finsum_mem_mul]
  simpa only [mul_comm] using h

end ArithmeticCore.ReciprocalDifferenceHeights
