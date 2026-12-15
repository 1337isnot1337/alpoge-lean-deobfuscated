/- Reading edition
Combines rational approximation, equivariance, vanishing mean and norm bounds for a coding
map with prime-indexed data to produce an averaged local point whose components match
prescribed projective values.
-/

module

public import P.ZeroEstimates.I.IndependentSectionMassDefect
public import P.ZeroEstimates.R.RationalApproximationOfFiniteBoxSums
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.ZeroEstimates.E.EquivariantBoxSumLocalPointEstimate

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable (w : Setup2)

theorem exists_rounded_average (hI : AdaptedPathDistanceIdentity w.A) {Γ Index8 : Type} [Fintype Γ] [Fintype Index8] (Θ : Nat.Primes → Type)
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
    {N : ℕ} (hN : 1 ≤ N) (variables : Fin N → SampleDomain → Γ) (auxVar2 : Fin N → SampleDomain → Index8)
    (hU : Uniform2 fun ω i => (variables i ω, auxVar2 i ω)) (ν : ArithmeticModel.LocalPointData w.A) (hν : ν.supp = Ps)
    (hNuEq7 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).nu2 (coneSum Finset.univ fun i => t P (pair2 (variables i) (auxVar2 i)))) :
    let S : ℝ := N * (R + 2)
    let exponent_le_vanishing_bound : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + exponent_le_vanishing_bound) ∧
      dist y (coneSum Finset.univ fun i => evalMap8 (variables i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.adjustedD ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + exponent_le_vanishing_bound := by
  intro S exponent_le_vanishing_bound
  obtain ⟨hUFirst, hUSecond⟩ := (nondegenerate_family_iff (E := fun i => pair2 (variables i) (auxVar2 i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := hUSecond.exists_injective_variable_code
  have hU' : Uniform2 fun ω i => (rename2 g (variables i) ω, rename2 g (auxVar2 i) ω) := hU.rename2 g
  have hMove : ∀ P ∈ Ps, (MidpointSplitting.move ν g).n P =
      (w.A.pl P).nu2 (coneSum Finset.univ fun i => t P (pair2 (rename2 g (variables i)) (rename2 g (auxVar2 i)))) := by
    intro P hP
    show g • ν.n P = _
    rw [hNuEq7 P hP, ← ((w.A.placeData_actOn P g _ 0 (ν.n P)).1), ← EquivariantModel.smul_eq_actOn, smul_finset_box_sum]
    congr 2
    funext i
    exact (ht P).eqv g _ (hUFirst i)
  obtain ⟨y', hYPrimeRat, hYPrimeBound, hYPrimeAux⟩ := weighted_prime_pairing_bound w hI Θ Ps evalMap8 hEquivariant4 hMeanZero9 hR hδ hδ1 hy₀ hζ t ht htp r hr hr0 γ ϱ
    hγ hGammaLe10 hN (fun i => rename2 g (variables i)) (fun i => rename2 g (auxVar2 i)) hU' I hIn hId (MidpointSplitting.move ν g) hν hMove
  refine ⟨g⁻¹ • y', IsRat.g w.additionLawsExistIff hYPrimeRat g⁻¹, ?_, ?_⟩
  · have hB : g • coneSum Finset.univ (fun i => evalMap8 (variables i)) = coneSum Finset.univ fun i => evalMap8 (rename2 g (variables i)) := by
      rw [smul_finset_box_sum]
      congr 1
      funext i
      exact hEquivariant4 g (variables i) (nondegenerate_pair_iff.mp (hUFirst i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact hYPrimeBound
  · have hfin : w.A.isFiniteBasic (g⁻¹ • y') := (IsRat.g w.additionLawsExistIff hYPrimeRat g⁻¹).fin
    rw [← MidpointSplitting.height_move_modular_action w.d ν g hfin, ← EquivariantModel.smul_eq_actOn, smul_inv_smul]
    exact hYPrimeAux

end ZeroEstimates
