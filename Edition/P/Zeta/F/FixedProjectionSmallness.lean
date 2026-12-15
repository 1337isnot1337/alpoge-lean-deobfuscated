/- Reading edition
Shows that if a regular family is compatible with equivariant prime models, then for most
primes the fixed-point projection of each model output has small norm, bounded by the
compatibility error plus small terms.
-/

module
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.P.ProjectionNormReduction
public import P.Zeta.U.UniformCompatibility
public import P.Zeta.M.ModularDigitReductionErrors
public import P.ZeroEstimates.C.CorePushforwardCompatibility
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.U.UpperScaleNormBoundsAndLiftExistence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem fixedProj_norm_small_of_compat (hT : PrimePowerApproximation.isAdmissible2 sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ') (hTauLe5 : τ' ≤ sc.τ)
    (hCardSigmaBound : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {y : StructuralData w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hyR : TransferCertificate.HasUniformPathApproximation y sc.G sc.G o)
    {yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (hYPrimeEqv : ∀ P, Eqv (yp P))
    (hy : HasPrimewiseApproximation sc τ' y yp ε) :
    sc.ω.ForMostGoodPrimes (ε + PrimePowerApproximation.lowDigitSum sc 1) fun P =>
      ∀ E : SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n), Uniform2 E → norm2 (fixedProj (yp P E)) ≤ ε + 4 * o + PrimePowerApproximation.lowDigitSum sc 1 := by
  classical
  obtain ⟨Z, hZSpec, -⟩ := exists_nondegenerate_indep ((∀ α, ZMod (q α)) × (∀ α, ZMod (q α))) (Z := fun _ : SampleDomain => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : SampleDomain → ∀ α, ZMod (q α) := fun o => (Z o).1 with hAConditions
  set X : SampleDomain → ∀ α, ZMod (q α) := fun o => (Z o).2 with hdStep
  have hPairAXNondeg : Uniform2 fun o => (A o, X o) := hZSpec
  have hX : Uniform2 X := nondegenerate_snd_of_pair hPairAXNondeg
  have hM := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (CompatSwap.compat_uniform_in_inputs hYPrimeEqv hy)
    (ProjectionNormReduction.proj_norm_reduction_most_primes hT hΛ hX (y.mean X hX) (y.fix X hX) ho (hyR X hX))
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hM le_rfl ?_
  rintro P hPMem ⟨hg, hr⟩ E hE
  obtain ⟨-, auxFamily, comparisonFamily, hPairNondeg, -, hDetermined, -⟩ := DigitReduction2.carry_digit_decomposition ((P : ℕ) ^ sc.n) hPairAXNondeg
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hPMem).2
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY _
  have hYPowNonneg : (0 : ℝ) ≤ sc.Y ^ sc.n := (Nat.cast_nonneg _).trans hm
  have hPPowDivQLeTauPrime : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' := fun α => by
    have hQCastPos : (0 : ℝ) < q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ hQCastPos]
    nlinarith [hq α]
  have hComparisonNondeg : Uniform2 comparisonFamily := nondegenerate_snd_of_pair hPairNondeg
  have hd := hg X hX comparisonFamily hComparisonNondeg fun α => (hDetermined α).trans (hPPowDivQLeTauPrime α)
  rw [TowerApproximation.fixed_proj_eq_of_equivariant (hYPrimeEqv P) hE hComparisonNondeg]
  have h0 : (w.core P).shiftIncrement 0 = 0 := by
    simpa [coneSum] using ZeroEstimates.shift_finsetBoxSum (w.core P) (∅ : Finset Unit) fun _ => 0
  have hn : norm2 (fixedProj (yp P comparisonFamily)) = norm2 (fixedProj ((w.core P).shiftIncrement (yp P comparisonFamily))) := by
    rw [← ZeroEstimates.shiftIncrement_fixedProj]
    unfold norm2
    rw [← h0, (w.core P).isometry_pushforward.dist_eq]
  rw [hn]
  have hl := EquivariantPartitions.norm_global_proj_le_add_dist ((w.core P).shiftIncrement (yp P comparisonFamily)) (w.A.restrictValue P (y.Y X))
  rw [dist_comm] at hd
  linarith

end ZetaTheory.Full2
