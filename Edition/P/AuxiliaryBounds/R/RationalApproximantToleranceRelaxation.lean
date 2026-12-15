/- Reading edition
Shows that a rational approximant family with tolerance τ can be replaced by one with a
larger tolerance τ′ ≤ 1/2 and the same outputs, adding an entropy-type error term.
-/

module
public import P.AuxiliaryBounds.M.MonotonicityOfEncodingAndApproximants
public import P.AuxiliaryBounds.N.NondegenerateModApproxBasics
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem Setup2.RationalApproximantFamily.of_radius_le (w : Setup2) {ω : PrimeWeights2} {q n : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    {R B e τ ε τ' h : ℝ} (J : w.RationalApproximantFamily ω q n a R B e τ ε) (ha : IsDecreasingProfile n a) (hCoeffLeOne3 : ∀ m μ, a m μ ≤ 1)
    (hτ : τ ≤ τ') (hτ' : 2 * τ' ≤ 1) (hq : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n / q ≤ τ)
    (hh : ∀ P ∈ ω.S, n * Real.log P ≤ h) :
    ∃ J' : w.RationalApproximantFamily ω q n a R B (e + 4 * hKBound6 (2 * τ') h) τ' ε, J'.Y = J.Y := by
  have hκ : ∀ t s, 0 ≤ hKBound6 t s := fun _ _ => Real.sqrt_nonneg _
  refine ⟨⟨J.Y, J.eqv, J.mean, J.fix,
    fun X hX => Setup2.PathApproximation.mono w (J.approx X hX) le_rfl le_rfl
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hκ (2 * τ') h))),
    fun X hX => ?_⟩, rfl⟩
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (J.names X hX) le_rfl ?_
  intro P hP hPAux E hE
  have hTauNonneg : 0 ≤ τ := le_trans (by positivity) (hq P hP)
  obtain ⟨E₀, hResidueWitness⟩ := exists_nondegenerate_mod_approx2 (m := (P : ℕ) ^ n) hX
  have hResidueApprox : IsApproximateReduction τ E₀ (lift2 X) := hResidueWitness.mono (by push_cast; exact hq P hP)
  have hDisagreementLe : prob (fun o => E o ≠ E₀ o) ≤ 2 * τ' := by linarith [hE.disagreement_le_add2 hResidueApprox]
  have hU : ∀ F : SampleDomain → ZMod ((P : ℕ) ^ n), Uniform2 F → Uniform2 fun o (_ : Unit) => F o := fun F hF => by
    have h' := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hF (Equiv.funUnique Unit (ZMod ((P : ℕ) ^ n))).symm
    convert h' using 1
    funext o u
    simp
  have hd := w.dist_conePoint_le_of_prob_ne P (a := fun _ => a) (fun _ => ha) (ϱ := 1) (fun _ m μ => by exact_mod_cast hCoeffLeOne3 m μ)
    (E := fun _ => E) (E' := fun _ => E₀) (hU E hE.exists_uniform_multiplier_of_lifts) (hU E₀ hResidueWitness.exists_uniform_multiplier_of_lifts) (by linarith) hτ' (fun _ => hDisagreementLe)
  have hUnitFormula : ∀ F : Unit → SampleDomain → ZMod ((P : ℕ) ^ n), w.coneSum2 P n (fun _ => a) F = w.cone2 P n a (F ()) := by
    intro F
    simp only [Setup2.coneSum2, Finset.univ_unique]
    exact finsetBoxSum_singleton _ _
  rw [hUnitFormula, hUnitFormula] at hd
  have hk : hKBound6 (2 * τ') (n * Real.log P) ≤ hKBound6 (2 * τ') h := by
    unfold hKBound6
    gcongr
    · linarith
    · exact hh P hP
  calc dist (w.A.restrictValue P (J.Y X)) (w.cone2 P n a E)
      ≤ dist (w.A.restrictValue P (J.Y X)) (w.cone2 P n a E₀) + dist (w.cone2 P n a E₀) (w.cone2 P n a E) := dist_triangle _ _ _
    _ ≤ e + 4 * hKBound6 (2 * τ') h := by
      rw [dist_comm (w.cone2 P n a E₀)]
      have := hPAux E₀ hResidueApprox
      simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hd
      linarith

end ZeroEstimates
