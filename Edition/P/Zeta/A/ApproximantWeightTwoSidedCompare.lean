/- Reading edition
Shows that a cell approximant and a weight-system approximant for the same profile and
modulus approximate each other within 2/T in both directions, given logarithmic modulus
bounds and an auxiliary larger modulus.
-/

module

public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.R.RegularFamilyUniqueness

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.StageAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

open Classical

variable {w : ZeroEstimates.Setup2}

theorem approx_two_sided_of_weights {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {q : ℕ} [NeZero q] {p : ℕ → ℝ → ℝ≥0}
    (hq : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∃ (Q : ℕ) (_ : NeZero Q), (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.VanishingWeights sc Q p))
    (ζ : CellStableFamily w sc q p) (J : w.VanishingWeights sc q p) :
    ControlledApprox ζ.toStructuralData J.toRationalApproximantFamily.toStructuralData (2 / sc.T) ∧ ControlledApprox J.toRationalApproximantFamily.toStructuralData ζ.toStructuralData (2 / sc.T) := by
  obtain ⟨Q, _, hQq, hLogQ, ⟨qWitness⟩⟩ := hQ
  obtain ⟨approxScale, hApproxScaleSpec, -⟩ := PrimePowerApproximation.exists_regular_of_approximant hT hq J
  have h1 := PrimePowerApproximation.regular_families_close hQq hLogQ qWitness ζ approxScale
  rw [hApproxScaleSpec] at h1
  refine ⟨h1, fun X hX => ?_⟩
  rw [dist_comm]
  exact h1 X hX

end ZetaTheory.DefectVanishesOn.StageAssembly
