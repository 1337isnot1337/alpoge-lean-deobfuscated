/- Reading edition
Shows that split channel variables stay nondegenerate and gives, for each selected prime
near T, a lower bound on the prime pairing of the scaled lifted channel combination.
-/

module
public import P.Zeta.C.ChannelCoordinateSplitting
public import P.Zeta.C.CellStableGradedFamily
public import P.Zeta.G.GradedFamilyProjection
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.Zeta.P.PolarCombinationPathApproximation
public import P.Zeta.L.LiftedInputsLocalPairingBound
public import P.Zeta.B.BalancedScalePathApproximations
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs
public import P.ZeroEstimates.C.ConeStabilizerProjectionAndScaleBounds
public import P.Auxiliary.U.UniformCoordinateCouplings
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ResidueAssembly.PrimePairingLowerBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

private theorem nondegenerate_assembled_coordinates {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' degreeVec : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (degreeVec α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1))
    (X' : ∀ k : σ × Fin N, SampleDomain → ZMod (q' k.1)) (hU : Uniform2 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    Uniform2 (fun ω k => liftedInputs ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (degreeVec k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((degreeVec k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.nondegenerate_comp_equiv hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (liftedInputs ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, liftedInputs]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact nondeg_of_pair_nondeg h1

theorem prime_pairing_lower_bound (hH : BandApproximantExists) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)]
      (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1), Uniform2 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, totalProfileMass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.localPairing2 (Q j) (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω (Q j) (A j) X)) →
    ∀ (degreeVec : σ → ℕ) [∀ α, NeZero (degreeVec α)], (∀ α ∈ ch, degreeVec α = primeProductOf Q A α) →
      (∀ α ∈ ch, (degreeVec α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : SampleDomain → SelectedCoordinatePairs N ch q degreeVec) (Z : SampleDomain → IsFiberStable N ch q q'), Uniform2 (pair2 C Z) →
    ∀ (y₀ : w.A.M.F) (ε Hx : ℝ), 0 ≤ ε →
      dist y₀ (w.stackedOutput N J fun k ω => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) ≤
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      norm2 (partitionValue w.A.toEquivariantModel C) ^ 2 ≤ Hx →
    ∀ j, N * ∑ α ∈ A j, totalProfileMass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 -
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * heightScale5 sc g * Real.sqrt Hx ≤
      w.localPairing2 (Q j) y₀ ((heightScale5 sc g).toNNReal • partitionValue w.A.toEquivariantModel C) := by
  obtain ⟨c₀, hR⟩ := liftedInputs_localPairing_lower_bound hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z hMid σ _ _ N a q Ω _ hFApplied J ch q' _ m Q A hQ hLogQ hA hyp degreeVec _ hNatCast hQBound C Z hCZ y₀ ε Hx
    hε hy₀ hHx j
  obtain ⟨X₁, E, X', hU, hrm, hDecompSpec, -, -⟩ := ResidueAssembly.exists_coordinate_extension N ch q q' degreeVec w C Z hCZ
  have hUV : Uniform2 (fun ω k => liftedInputs ch X₁ E X' k ω) := nondegenerate_assembled_coordinates ch X₁ E X' hU
  have h1 := hyp j (liftedInputs ch X₁ E X') hUV
  have h2 := hR c hc w hw sc g S z hMid σ N a q Ω hFApplied J ch q' degreeVec m Q A hQ hLogQ hA hNatCast hQBound X₁ E X' hU j
  rw [← hDecompSpec] at h2
  have hDecompEq : w.stackedOutput N J (fun k ω => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) = w.stackedOutput N J (liftedInputs ch X₁ E X') := by
    congr 1; funext k ω; exact hrm k ω
  rw [hDecompEq] at hy₀
  set y := w.stackedOutput N J (liftedInputs ch X₁ E X') with hy
  set t : ℝ := heightScale5 sc g with ht
  set x := t.toNNReal • partitionValue w.A.toEquivariantModel C with hx
  have hTNonneg : 0 ≤ t := by
    rw [ht]; unfold heightScale5
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.betaPos.le) (Real.exp_pos _).le
  have hxm : x.mean2 = 0 := by
    rw [hx, Filtration2.degree_smul, firstMoment_partitionElement w.A.toEquivariantModel (Locality.nondegenerate_fst_of_pair hCZ).1, mul_zero]
  have key := ((w.A.pl (Q j)).center_properties y y₀).2.2.2.2 ((w.A.pl (Q j)).nu2 x) ImportedChain.o
    ((w.A.pl (Q j)).center_properties x x).2.1 (w.A.pl (Q j)).height_origin
  simp only [(w.A.pl (Q j)).busemann_origin, sub_zero] at key
  rw [(w.A.pl (Q j)).dist_center_origin, centered_of_first_moment_zero hxm] at key
  have hc' : dist y.center2 y₀.center2 ≤ dist y y₀ := Filtration2.dist_truncation_le (mass_sub_eq_one w.A) y y₀
  have hPartitionNormLeSqrt : norm2 (partitionValue w.A.toEquivariantModel C) ≤ Real.sqrt Hx := by
    have := Real.abs_le_sqrt hHx
    rwa [abs_of_nonneg (MetricCone.normOf_nonneg _)] at this
  have hnx : norm2 x = t * norm2 (partitionValue w.A.toEquivariantModel C) := by
    rw [hx, MetricCone.normOf_smul, Real.coe_toNNReal _ hTNonneg]
  have hd : dist y y₀ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by rw [dist_comm]; exact hy₀
  have hCenteredDistNormBound : dist y.center2 y₀.center2 * norm2 x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    rw [hnx]
    calc dist y.center2 y₀.center2 * (t * norm2 (partitionValue w.A.toEquivariantModel C))
        ≤ (ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) * (t * Real.sqrt Hx) :=
          mul_le_mul (hc'.trans hd) (mul_le_mul_of_nonneg_left hPartitionNormLeSqrt hTNonneg)
            (mul_nonneg hTNonneg (MetricCone.normOf_nonneg _)) (mul_nonneg hε (Real.sqrt_nonneg _))
      _ = ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by ring
  have hb : w.localPairing2 (Q j) y x - w.localPairing2 (Q j) y₀ x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    unfold Setup2.localPairing2
    exact (le_abs_self _).trans (key.trans hCenteredDistNormBound)
  linarith

end ZetaTheory.ResidueAssembly.PrimePairingLowerBounds
