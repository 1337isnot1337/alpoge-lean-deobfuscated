/- Reading edition
Bounds a quantity attached to nondegenerate maps into filtered residue data by 3z times
the number of coordinates when moduli are products of primes with total logarithm at most
2z.
-/

module
public import P.Zeta.C.ChannelCoordinateSplitting
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ResidueAssembly.PrimeModulusEntropy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

theorem entropy_le_of_prime_product_moduli {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) (ch : Finset σ) (q degreeVec : σ → ℕ)
    [∀ α, NeZero (q α)] [∀ α, NeZero (degreeVec α)] {z : ℝ} (hz : 0 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (hSizeCeilingEq : ∀ α ∈ ch, degreeVec α = primeProductOf Q A α)
    (hL : ∑ j, Real.log (Q j) ≤ 2 * z) (C : SampleDomain → SelectedCoordinatePairs N ch q degreeVec) (hC : Uniform2 C) :
    AuxiliaryTheory.PrimeCoordinates.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
  have hLogQMulSizeLeThreeZ : ∀ k : {k : σ × Fin N // k.1 ∈ ch},
      Real.log (((q k.1.1 : ℕ) : ℝ) * ((degreeVec k.1.1 : ℕ) : ℝ)) ≤ 3 * z := by
    intro k
    have hQCastNeZero : ((q k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    have hSizeCastNeZero : ((degreeVec k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    rw [Real.log_mul hQCastNeZero hSizeCastNeZero]
    have hLogSizeLeTwoZ : Real.log ((degreeVec k.1.1 : ℕ) : ℝ) ≤ 2 * z := by
      rw [hSizeCeilingEq _ k.2, primeProductOf, Nat.cast_prod, Real.log_prod]
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hL
        intro j _ _
        exact Real.log_nonneg (by exact_mod_cast (Q j).2.one_lt.le)
      · intro j _
        exact_mod_cast (Q j).2.ne_zero
    linarith [hq k.1.1]
  rw [AuxiliaryTheory.PrimeCoordinates.Uniform2.H hC, Fintype.card_pi]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_prod, Nat.cast_mul]
  rw [Real.log_prod (fun k _ => mul_ne_zero (by exact_mod_cast NeZero.ne _) (by exact_mod_cast NeZero.ne _))]
  have hcard : (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) ≤ (Fintype.card σ : ℝ) * N := by
    exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (by rw [Fintype.card_prod, Fintype.card_fin]))
  calc ∑ k : {k : σ × Fin N // k.1 ∈ ch}, Real.log (((q k.1.1 : ℕ) : ℝ) * ((degreeVec k.1.1 : ℕ) : ℝ))
        ≤ ∑ _k : {k : σ × Fin N // k.1 ∈ ch}, 3 * z := Finset.sum_le_sum fun k _ => hLogQMulSizeLeThreeZ k
    _ = (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) * (3 * z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ : ℝ) * N * (3 * z) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = 3 * z * ((Fintype.card σ : ℝ) * N) := by ring

end ZetaTheory.ResidueAssembly.PrimeModulusEntropy
