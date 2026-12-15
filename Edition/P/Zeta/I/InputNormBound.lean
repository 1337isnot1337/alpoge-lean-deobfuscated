/- Reading edition
Shows that a family satisfying polynomial-input bounds with radius R and error o has
evaluation norm at most R + o on every nondegenerate input.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.B.BoxAssociativityGramBounds
public import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates
public import P.PrimeCoordinates.F.ForwardGridAndOrbitApproximation

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem norm_eval_le_of_inputs {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {R D o : ℝ} (h : HasUniformPathApproximation y R D o)
    (X : SampleDomain → Γ) (hX : Uniform2 X) : norm2 (y.Y X) ≤ R + o := by
  obtain ⟨u, hu, hd⟩ := h X hX
  have h1 : norm2 u ≤ R := GenericFiberSampling.norm_le_of_bounded2 w.A.mass (ForwardStep.IsRat.radius_nonneg3 hu) hu.range
  have h2 := PrimePowerApproximation.ThreeTermComparison2.norm_le_norm_add_dist2 (y.Y X) u
  rw [dist_comm] at h2
  linarith

end ZetaTheory.SieveParams.towerOutputBound
