/- Reading edition
Proves that for each good prime and index there is an equivariant map with vanishing fixed
projection, polar and stabilizer-fixed values, lying within the first digit-sum error of
the prime-fibre interpolation.
-/

module

public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PrimeFibreInterpolation
public import P.Zeta.P.PrimeWeightLowDigitBound
public import P.Zeta.T.ThreePartDecompositionBounds
public import P.Zeta.T.ThreePartLayerPolarEquivariance
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.averagedWeightProfile

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

theorem exists_fixed_polar_approx : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      ∃ u₀ : (SampleDomain → Unit × Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F,
        Eqv u₀ ∧ ∀ E, Uniform2 E → InFixedPolar (u₀ E) ∧ Invariant2 E (u₀ E) ∧
          dist (primeFibreInterp h η β r k₀ w sc.n i P E) (u₀ E) ≤ PrimePowerApproximation.lowDigitSum sc 1 := by
  obtain ⟨c₁, h₁⟩ := PrimeFibreInterpolation.primeFibreInterp_eq_interpolatedLayer
  obtain ⟨c₂, h₂⟩ := PrimeWeightBound.inv_weight_mul_sqrt_le_lowDigitSum
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc hSumMul hTail P hP i
  obtain ⟨h7, L, B, N, ℓ, s, hn, hrp, hsSpec, hℓ, hB, hFinal⟩ :=
    h₁ hSumMul (ScaleConditions2.mono (le_max_left _ _) hTail) P hP i
  have hStep := h₂ hSumMul (ScaleConditions2.mono (le_max_right _ _) hTail) P hP
  haveI : (w.core P).W'.IsDense := (w.core P).dense
  obtain ⟨u, hu⟩ := ZetaTheory.LayerDecomposition.exists_decomposition_dist_sq_le (w.sys P h7) w.uniform_zilber_pink_of_reduction hn h7 hrp L hsSpec ℓ hℓ hB s
  have hT := ZetaTheory.LayerDecomposition.threePart_polar_fixed_equivariant (w.sys P h7) w.uniform_zilber_pink_of_reduction hn h7 hrp L hB s u
  let unitEquiv : (Unit × Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
    Equiv.arrowCongr (Equiv.punitProd (Fin (segmentDegree β r + 1))) (Equiv.refl _)
  set t : ℝ≥0 := (((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ with ht
  refine ⟨fun E => t • ZetaTheory.LayerDecomposition.threePartDecomposition (w.sys P h7) L B (fun o l => E o ((), l)) s u, ?_, fun E hE => ?_⟩
  · intro g E hE
    have h1 := Eqv.comp hT.2 (PrimeCoordinates.uniform_fibers_equiv unitEquiv) g E hE
    rw [smul_comm]
    exact congrArg (t • ·) h1
  · have hENondeg : Uniform2 fun o l => E o ((), l) := Uniform2.comp hE (PrimeCoordinates.uniform_fibers_equiv unitEquiv)
    obtain ⟨hIn, hTSpec⟩ := hT.1 _ hENondeg
    have hF : Invariant2 E (ZetaTheory.LayerDecomposition.threePartDecomposition (w.sys P h7) L B (fun o l => E o ((), l)) s u) :=
      Invariant2.mono hTSpec fun ω ω' hω => by simp only [hω]
    refine ⟨hIn.smul t, fun g hg => ?_, ?_⟩
    · rw [smul_comm, hF g hg]
    · rw [hFinal E hE, MetricCone.dist_smul_smul]
      have hd : dist (ZetaTheory.LayerDecomposition.interpolatedLayer (w.sys P h7) L (segmentDegree β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s)
          (ZetaTheory.LayerDecomposition.threePartDecomposition (w.sys P h7) L B (fun o l => E o ((), l)) s u) ≤
            Real.sqrt (ZetaTheory.LayerDecomposition.logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) := by
        have h2 := hu _ hENondeg
        rw [ImportedGap.forty_sigma_le_two_hundred_sq, box_zero] at h2
        exact Real.le_sqrt_of_sq_le h2
      calc (t : ℝ) * dist _ _ ≤ t * Real.sqrt (ZetaTheory.LayerDecomposition.logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) :=
            mul_le_mul_of_nonneg_left hd t.coe_nonneg
        _ ≤ PrimePowerApproximation.lowDigitSum sc 1 := hStep

end ZetaTheory.SieveParams.averagedWeightProfile
