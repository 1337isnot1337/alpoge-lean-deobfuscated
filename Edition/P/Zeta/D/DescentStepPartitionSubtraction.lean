/- Reading edition
Proves marginal pair nondegeneracy and monotonicity of the stability predicate, then
bounds the pairing of the combined target and partition element above by the target
pairing plus the entropy term and error.
-/

module

public import P.Zeta.D.DescentStepOppositeCancellationBound
public import P.Zeta.O.OppositePairingLowerBound
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStep2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nondegenerate_swap_pair_of_triple {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {a : SampleDomain → Γ} {b : SampleDomain → Δ}
    {c : SampleDomain → Θ} (h : Uniform2 fun ω => (a ω, b ω, c ω)) : Uniform2 (pair2 b a) := by
  let e : Γ × Δ × Θ ≃ (Δ × Γ) × Θ :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun q => (q.1.2, q.1.1, q.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : Uniform2 (pair2 (pair2 b a) c) := DigitPartitions.nondegenerate_comp_bijective h e.bijective
  exact Uniform2.toPaired h2

theorem monotone5 {E : ZeroDensityData2 L} {m r : ℕ} {δ δ' : ℝ} {a : GaloisWeightFamily L} (h : E.liftStable m r δ a) (hδ : δ ≤ δ') :
    E.liftStable m r δ' a := by
  intro q q' _ _ X X' hs hs' hX hX' hp
  exact (h q q' X X' hs hs' hX hX' hp).trans hδ

theorem pairing_add_partition_sub_entropy_le (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V) (E.S.nu2 F.digitPartitionSum) - F.σ 0 * H F.X.V - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.gatheredWeight (E.S.nu2 F.digitPartitionSum) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := OppositeUpperBound.sup2 hH k
  obtain ⟨k₂, c₂, h₂⟩ := OppositeUpperBound.pairing_lower_bound_of_band_approximant hH k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE F hR => ?_⟩
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hR₁ : E.liftStable F.m F.r (E.Z ^ k₁)⁻¹ (E.weight3 F.v) :=
    monotone5 hR (inv_anti₀ (pow_pos hZPos _) (pow_le_pow_right₀ hOneLeZ (le_max_left _ _)))
  have hR₂ : E.liftStable F.m F.r (E.Z ^ k₂)⁻¹ (E.weight3 F.v) :=
    monotone5 hR (inv_anti₀ (pow_pos hZPos _) (pow_le_pow_right₀ hOneLeZ (le_max_right _ _)))
  have hU : Uniform2 (pair2 F.X.V F.X.baseCoord7) := nondegenerate_swap_pair_of_triple F.X.exists_uniform_multiplier_of_lifts
  obtain ⟨u', hp, hOpposite, hfix, hUPrimeSpec⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hU 1
  rw [one_smul] at hOpposite hfix hUPrimeSpec
  have a := h₁ E (hE.mono (le_max_left _ _)) F hR₁ u' hp hOpposite hfix hUPrimeSpec
  have b := h₂ E (hE.mono (le_max_right _ _)) F hR₂ u' hp hOpposite hfix hUPrimeSpec
  linarith

end ZetaTheory.ZeroDensityData2.DescentStep2

end
