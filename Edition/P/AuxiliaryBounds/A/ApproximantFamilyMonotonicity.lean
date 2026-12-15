/- Reading edition
Shows reduction to prime components is distance nonincreasing, and that permutation
encodings and rational approximant families stay valid when error parameters are loosened
or the point moves slightly.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

private theorem dist_reduceAt_le2 (P : Nat.Primes) (x y : w.W.M.F) : dist (w.reduce2 P x) (w.reduce2 P y) ≤ dist x y := by
  unfold reduce2
  split_ifs with hP
  · exact w.lipschitz_reduce _ x y
  · simp only [dist_self]
    exact dist_nonneg

theorem EncodesPermutation.mono {ω : PrimeWeights2} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : SampleDomain → ResidueVector w.D q}
    {x : w.W.M.F} {e e' τ τ' ε ε' : ℝ} (h : w.EncodesPermutation ω n a β X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ)
    (hε : ε ≤ ε') : w.EncodesPermutation ω n a β X x e' τ' ε' := by
  unfold EncodesPermutation PrimeWeights2.ForMostGoodPrimes at *
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P

theorem EncodesPermutation.of_dist_le3 {ω : PrimeWeights2} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : SampleDomain → ResidueVector w.D q}
    {x x' : w.W.M.F} {e τ ε r : ℝ} (h : w.EncodesPermutation ω n a β X x e τ ε) (hx : dist x x' ≤ r) :
    w.EncodesPermutation ω n a β X x' (e + r) τ ε := by
  unfold EncodesPermutation PrimeWeights2.ForMostGoodPrimes at *
  classical
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => ?_⟩
    calc dist (w.reduce2 P x') (w.toBase5.cone2 P n a E)
        ≤ dist (w.reduce2 P x') (w.reduce2 P x) + dist (w.reduce2 P x) (w.toBase5.cone2 P n a E) := dist_triangle _ _ _
      _ ≤ r + e := by
        gcongr
        · exact (dist_reduceAt_le2 w P x' x).trans (by rw [dist_comm]; exact hx)
        · exact hQ E hE
      _ = e + r := add_comm _ _
  · intro P _ _
    exact ω.nonneg P

theorem RationalApproximantFamily.mono {ω : PrimeWeights2} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.RationalApproximantFamily ω β q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.RationalApproximantFamily ω β q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.outputNode, ζ.fix, fun X hX => ?_, fun X hX => EncodesPermutation.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem RationalApproximantFamily.mean2 {ω : PrimeWeights2} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.RationalApproximantFamily ω β q n a R B e τ ε) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) : (ζ.Y X).mean2 = 0 := by
  exact (ζ.outputNode X hX).mean2

theorem RationalApproximantFamily.symmetric2 {ω : PrimeWeights2} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.RationalApproximantFamily ω β q n a R B e τ ε) : EquivariantPolarFamily ζ.Y := by
  exact ⟨ζ.eqv, fun E hE => ζ.outputNode E hE⟩

end Setup2

end ZeroEstimates.Field.Quantitative2
