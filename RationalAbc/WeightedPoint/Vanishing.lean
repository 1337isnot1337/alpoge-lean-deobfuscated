import RationalAbc.WeightedPoint.Basic
import RationalAbc.Certificates.Construction

/-!
# The terminal vanishing condition at a selected prime

Start from the relations between the coordinates of the integer point.
At each stage, every factor gives a membership test modulo the relations
and the previous space. A polynomial that passes all tests and the two
weight bounds is added to the space.

Prime selection requires every polynomial in the last space to vanish
at the chosen integer Witt point. For rational abc there are two stages.
The remaining algebraic input puts the lift of a power of Y(X + Y) in
the second space. This file states that input explicitly.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.WeightedPoint

-- Project 11 · P.M36453 · line 89
def integerWittPoint (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type}
    (z : ι → ℤ) : WittFamily p ι K := fun l => (z l : WittVector p K)

-- Project 11 · P.M44118 · lines 75–76
theorem integerWittPoint_coeff_zero {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type}
    (z : ι → ℤ) (l : ι) : (integerWittPoint p K z l).coeff 0 = (z l : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) (z l)

-- Project 11 · P.M56484 · lines 78–87
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)

-- Substitute the relations into polynomials of weight between 1 and k.
def relationSpace (r : WittFamily p κ (WittCoordinatePolynomial K fun _ : ι => n)) :
    Submodule K (WittCoordinatePolynomial K fun _ : ι => n) :=
  (weightAtLeast p (fun _ : κ => n) K 1 1 ⊓ weightAtMost p (fun _ : κ => n) K 1 k).map
    (evalWitt K (fun _ : κ => n) r).toLinearMap

-- Start with the zero space. At step j take the sum with a space cut out
-- by two upper weight bounds and one membership test for every f.
-- Each test allows multiples of U j f, relations and earlier elements,
-- with multipliers of weight at most k.
def nullFiltration (r : WittFamily p κ (WittCoordinatePolynomial K fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → WittCoordinatePolynomial K fun _ : ι => n) :
    ℕ → Submodule K (WittCoordinatePolynomial K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => nullFiltration r τ γ U j ⊔ weightAtMost p _ K 1 k ⊓ weightAtMost p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ relationSpace p K n k r ⊔ nullFiltration r τ γ U j) * weightAtMost p _ K 1 k
end

-- Project 11 · P.M56484 · lines 99–101 · adapted
-- Restore the last clause of the prime selection statement as a predicate.
def terminalVanishing : PrimeVanishing :=
  fun ι _κ _φ _ _ _ n s k z ρ u g τ γ p hp =>
    letI := hp
    ∀ F ∈ nullFiltration p (PrimeFieldClosure p) n k
        (fun i => aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) (ρ i)) τ γ
        (fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
      evalWitt (PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeFieldClosure p) z) F = 0

-- Project 11 · P.M41697 · lines 41–46
section Prime

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def wittRelations : WittFamily p (Fin 3) (WittCoordinatePolynomial K fun _ : VariableIndex r => m + 1) :=
  fun v => aeval (wittVariables p (fun _ : VariableIndex r => m + 1) K) (relationPoly r v)

-- The recursive filtration itself comes from P.M56484, lines 82–87.
def stageSpace (D N κ k : ℕ) (τ : VariableIndex r → ℝ) :
    ℕ → Submodule K (WittCoordinatePolynomial K fun _ : VariableIndex r => m + 1) :=
  nullFiltration p K (m + 1) k (wittRelations p K r m) τ (stageWeight D N κ τ)
    fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom K) (stageFactor r j f))
      ^ stageExponent r m D κ j f
end Prime

-- Project 11 · P.M41697 · lines 83–85
-- The certificate controls membership of this particular lifted polynomial.
def SecondStageMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : VariableIndex r → ℝ), homogeneousCertificate r m D N κ →
  1 ≤ m → 2 * D ≤ N → requiredSize r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  liftForm p _ (PrimeFieldClosure p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈
    stageSpace p (PrimeFieldClosure p) r m D N κ k τ 2

end RationalAbcReading.WeightedPoint
