/- Reading edition
Combines place-reduction isometry, rational approximability of an equivariant mean-zero
map, and pairwise disjoint coordinate projections to estimate local point data realized by
finite box sums at finitely many primes.
-/

module

public import P.ZeroEstimates.L.LocalPointDataFromCenteredInputs
public import P.ZeroEstimates.M.MultiPrimePairingApproximation
public import P.Auxiliary.T.TwistedEnergyUnderRenamingAction

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable (w : Setup2)

theorem weighted_prime_pairing_bound (hI : AdaptedPathDistanceIdentity w.A) {Γ Index8 : Type} [Fintype Γ] [Fintype Index8] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (evalMap8 : (SampleDomain → Γ) → w.A.M.F) (hEquivariant4 : Eqv evalMap8) (hMeanZero9 : ∀ X, Uniform2 X → (evalMap8 X).mean2 = 0)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, Uniform2 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (evalMap8 X) ≤ ε') (hζ : ∀ X, Uniform2 X → norm2 (evalMap8 X) ≤ ζ)
    (t : Nat.Primes → (SampleDomain → Γ × Index8) → w.A.M.F) (ht : ∀ P, EquivariantPolarFamily (t P))
    (htp : ∀ P E, Uniform2 E → InAdaptedPathRange w.A (t P E))
    (r : (P : Nat.Primes) → (SampleDomain → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, Uniform2 G → (r P G).mean2 = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : SampleDomain → Γ) (Rx : SampleDomain → Index8) (G : SampleDomain → Θ P), Uniform2 (pair2 (pair2 X Rx) G) →
      γ P ≤ (w.A.pl P).b (evalMap8 X) ((w.A.pl P).nu2 (t P (pair2 X Rx) ⊞₂ r P G)))
    (hGammaLe10 : ∀ P ∈ Ps, ∀ (X : SampleDomain → Γ) (Rx : SampleDomain → Index8) (G : SampleDomain → Θ P), Uniform2 (pair2 (pair2 X Rx) G) →
      norm2 (t P (pair2 X Rx) ⊞₂ r P G) ≤ ϱ P ∧ norm2 (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (inputVars : Fin N → SampleDomain → Γ) (auxVar2 : Fin N → SampleDomain → Index8)
    (hU : Uniform2 fun ω i => (inputVars i ω, auxVar2 i ω))
    (I : Fin N → Finset CoordSlot) (hIn : ∀ i, DependsOn (pair2 (inputVars i) (auxVar2 i)) (I i : Set CoordSlot))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : ArithmeticModel.LocalPointData w.A) (hν : ν.supp = Ps)
    (hNuEq7 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).nu2 (coneSum Finset.univ fun i => t P (pair2 (inputVars i) (auxVar2 i)))) :
    let S : ℝ := N * (R + 2)
    let errorTerm : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + errorTerm) ∧
      dist y (coneSum Finset.univ fun i => evalMap8 (inputVars i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.adjustedD ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + errorTerm := by
  obtain ⟨y, x, hYProp, hy, hyb, hb, hx0, hxb, hxn, hXAux⟩ := exists_local_approximants_with_norm_bounds w hI Θ Ps evalMap8 hEquivariant4 hMeanZero9 hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ hGammaLe10 hN inputVars auxVar2 hU I hIn hId ν hNuEq7
  exact local_point_approximation_of_is_rat w hN Ps ν hν hR hδ hδ1 γ ϱ hYProp _ y hy hyb hb x hx0 hxb hxn hXAux

end ZeroEstimates
