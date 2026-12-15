/- Reading edition
Shows encoding properties weaken monotonically in their error parameters and under
perturbation, and that rational approximant families produce polar and equivariant
outputs.
-/

module
public import P.AuxiliaryBounds.N.NondegenerateModApproxBasics
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace Setup2
variable (w : Setup2)

theorem EncodesPermutation.mono {ω : PrimeWeights2} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} {X : SampleDomain → ZMod q} {x : w.A.M.F}
    {e e' τ τ' ε ε' : ℝ} (h : w.EncodesPermutation ω n a X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ) (hε : ε ≤ ε') :
    w.EncodesPermutation ω n a X x e' τ' ε' := by
  unfold EncodesPermutation PrimeWeights2.ForMostGoodPrimes at *
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P

theorem EncodesPermutation.of_dist_le3 {ω : PrimeWeights2} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} {X : SampleDomain → ZMod q} {x x' : w.A.M.F}
    {e τ ε r : ℝ} (h : w.EncodesPermutation ω n a X x e τ ε) (hx : dist x x' ≤ r) : w.EncodesPermutation ω n a X x' (e + r) τ ε := by
  unfold EncodesPermutation PrimeWeights2.ForMostGoodPrimes at *
  classical
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => ?_⟩
    calc dist (w.A.restrictValue P x') (w.cone2 P n a E)
        ≤ dist (w.A.restrictValue P x') (w.A.restrictValue P x) + dist (w.A.restrictValue P x) (w.cone2 P n a E) := dist_triangle _ _ _
      _ ≤ r + e := by
        gcongr
        · exact (lipschitz_reduce P x' x).trans (by rw [dist_comm]; exact hx)
        · exact hQ E hE
      _ = e + r := add_comm _ _
  · intro P _ _
    exact ω.nonneg P

theorem RationalApproximantFamily.mono {ω : PrimeWeights2} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.RationalApproximantFamily ω q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.RationalApproximantFamily ω q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.mean, ζ.fix, fun X hX => ?_, fun X hX => EncodesPermutation.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem RationalApproximantFamily.outputNode {ω : PrimeWeights2} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.RationalApproximantFamily ω q n a R B e τ ε) {X : SampleDomain → ZMod q} (hX : Uniform2 X) : InFixedPolar (ζ.Y X) := by
  exact polar_of_firstMoment_eq_zero (ζ.mean X hX)

theorem RationalApproximantFamily.symmetric2 {ω : PrimeWeights2} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.RationalApproximantFamily ω q n a R B e τ ε) : EquivariantPolarFamily ζ.Y := by
  exact ⟨ζ.eqv, fun E hE => ζ.outputNode w hE⟩

end Setup2

end ZeroEstimates
