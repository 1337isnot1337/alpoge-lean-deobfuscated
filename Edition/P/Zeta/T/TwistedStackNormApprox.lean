/- Reading edition
`twistedStack_norm_sq_approx_energy` bounds the absolute difference between
`norm2 ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData)
u).Y V) ^ 2` and `totalSelfEnergy sc.n st`. The bound is
`Fintype.card σ * (100 * sc.e * sc.T)`. The theorem assumes
`PairDecomposition Pl Rest σ`, `VanishingWeights` data `J`, and `Uniform2 V`.
Warnings: `TransferCertificate.nondegenerate_comp_balanced` concludes `Uniform2`
uniformity, and `nondegenerate_family_iff` characterizes a `Uniform2` family
hypothesis. Neither states nondegeneracy.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
public import P.ZeroEstimates.W.WeightPairingNormEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.TwistedStackNormApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem twistedStack_norm_sq_approx_energy {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {Pl Rest σ : Type} [Fintype σ] [DecidableEq σ]
    (e : PairDecomposition Pl Rest σ) {st : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ) (V : SampleDomain → Box Q) (hV : Uniform2 V) :
    |norm2 ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y V) ^ 2 - totalSelfEnergy sc.n st| ≤
      Fintype.card σ * (100 * sc.e * sc.T) := by
  set X : SampleDomain → Box Q := fun o => e.shearMatrix u (V o) with hX
  have hUniformX : Uniform2 X := TransferCertificate.nondegenerate_comp_balanced (e.shear_matrix_balanced u) V hV
  have hpi := nondegenerate_family_iff.mp (show Uniform2 fun ω α => (fun α ω => X ω α) α ω from hUniformX)
  have hc : ∀ α, ((J α).Y (fun o => X o α)).mean2 = 0 ∧ Invariant2 (fun o => X o α) ((J α).Y (fun o => X o α)) :=
    fun α => ⟨(J α).mean _ (hpi.1 α), (J α).fix _ (hpi.1 α)⟩
  obtain ⟨-, hn, -⟩ := splitPowerCoordinates hpi.2 hc hc
  have hY : (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y V =
      coneSum Finset.univ fun α => (J α).Y (fun o => X o α) := rfl
  rw [hY, hn, totalSelfEnergy, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ α, |norm2 ((J α).Y (fun o => X o α)) ^ 2 - crossEnergy sc.n (st α) (st α)|
      ≤ ∑ _α : σ, 100 * sc.e * sc.T :=
        Finset.sum_le_sum fun α _ => (J α).normSq_sub_crossEnergy_le w (hpi.1 α)
    _ = Fintype.card σ * (100 * sc.e * sc.T) := by simp

end ZetaTheory.IsAdmissibleZeta.TwistedStackNormApprox
