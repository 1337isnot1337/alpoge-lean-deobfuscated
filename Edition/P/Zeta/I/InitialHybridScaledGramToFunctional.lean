/- Reading edition
Proves that for sufficiently large scale parameters the scaled Gram pairing of the initial
hybrid gather is bounded above by the pairing functional evaluated at its scaled image.
-/

module

public import P.Zeta.H.HybridGatherDefinitionAndEndpoint
public import P.Zeta.P.PolarFirstMomentAndGramCentering

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mul_gram_mixRows_zero_le_b : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    (E.A : ℝ) * pairing2 F.B (mixRows F 0) ≤ E.S.b F.B (E.S.nu2 (E.A • mixRows F 0)) := by
  refine ⟨0, fun E _ F => ?_⟩
  have hFSpec := F.initialSizeParams
  have hParams : ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨hFSpec.1, hFSpec.2.1, E.g, E.width_params_exist, E.hAdmit, hFSpec.2.2.2.1⟩
  have hu0 := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
  have hu1 : Uniform2 fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    Locality.nondegenerate_snd_of_pair (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : Uniform2 fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    Locality.nondegenerate_fst_of_pair (E' := F.X.U) hu1
  have hu3 := (nondegenerate_family_iff
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have hunif : Uniform2 (F.X.X 0) := by simpa using hu3
  have hn : InFixedPolar F.B := E.ℛ.outputNode (F.X.X 0) hParams hFSpec.2.2.2.2 hunif
  have hB : F.B.mean2 = 0 := PolarCentering.firstMoment_eq_zero_of_inFixedPolar E.w.toExt hn
  have key := (E.S.stageFactor.inner_le_busemann F.B (E.A • mixRows F 0)).1
  rw [PolarCentering.gram_centered_eq_of_firstMoment_zero E.w.toExt hB, inner_smul_right2] at key
  exact key

end ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound

end
