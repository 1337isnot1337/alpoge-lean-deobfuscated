/- Reading edition
Assembles the split-channel construction into a final approximation statement with
logarithmic budget, prime-weighted mass deductions and error o + 2/T, under a
band-approximant hypothesis.
-/

module
public import P.Zeta.C.ChannelCoordinateSplitting
public import P.Zeta.C.CellStableGradedFamily
public import P.Zeta.G.GradedFamilyProjection
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.Zeta.F.FrameIterationStep
public import P.Zeta.E.EmptyIndexDegenerateCase
public import P.Zeta.S.StabilizerProjectionPathBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ResidueAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

theorem split_family_final_estimate (hH : BandApproximantExists) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.VanishingWeights sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → CellStableFamily w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : SampleDomain → ZMod (q' α)), Uniform2 X →
        |norm2 ((ζ' α h).Y X) ^ 2 - crossEnergy sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : SampleDomain → ∀ k : σ × Fin N, ZMod (q k.1), Uniform2 X → w.PathApproximation (y.Y X) R D o ∧
        dist (y.Y X) (w.stackedOutput N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1), Uniform2 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, totalProfileMass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.localPairing2 (Q j) (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω (Q j) (A j) X)) →
    ∀ (degreeVec : σ → ℕ) [∀ α, NeZero (degreeVec α)], (∀ α ∈ ch, degreeVec α = primeProductOf Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (degreeVec α) P) →
      (∀ α ∈ ch, (degreeVec α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : SampleDomain → SelectedCoordinatePairs N ch q degreeVec) (Z : SampleDomain → IsFiberStable N ch q q'), Uniform2 (pair2 C Z) →
      w.PathApproximation (stabilizerProj Z (pre N ch q q' degreeVec y (S ^ 10).toNNReal C Z))
        (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
        (D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, totalProfileMass sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
        (o + 2 / sc.T) := by
  obtain ⟨thresholdA, hA⟩ := FrameIteration.frame_iteration_step_exists hH
  obtain ⟨thresholdB, hB⟩ := StabilizerProjection2.projection_preserves_path_approx
  refine ⟨max thresholdA thresholdB, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr J M hM1 hM2 hM3 ch q' _ hQAux hChannelCondition ζ' hζ' y R D o ε hy hR1
    hSqrtLe12 hD1 hD2Eq2 hOBound4 hoLeInv hkAux4 hε2 m Q A hm hQ hLogQBound4 hL hA' hprim degreeVec _ hSizeCeilingEq hcop hcSmall C Z pairData2
  by_cases hσ : Fintype.card σ = 0
  · exact EmptyIndexCase.estimate_of_empty_index c w hw sc g S z hmid σ N a q Ω hfr hσ J M hM1 hM2 hM3 ch q' hQAux hChannelCondition ζ'
      hζ' y R D o ε hy hR1 hSqrtLe12 hD1 hD2Eq2 hOBound4 hoLeInv hkAux4 hε2 m Q A hm hQ hLogQBound4 hL hA' hprim degreeVec hSizeCeilingEq hcop hcSmall C Z pairData2
  obtain ⟨R₁, D₁, hR₁, hR₁', hDBound, hDAux, hap⟩ := hA c (le_of_max_le_left hc) w hw sc g S z hmid σ N a q Ω hfr
    (Nat.pos_of_ne_zero hσ) J M hM1 hM2 hM3 ch q' hQAux hChannelCondition ζ' hζ' y R D o ε hy hR1 hSqrtLe12 hD1 hD2Eq2 hOBound4 hoLeInv hkAux4 hε2
    m Q A hm hQ hLogQBound4 hL hA' hprim degreeVec hSizeCeilingEq hcop hcSmall C Z pairData2
  have hS : (1 : ℝ) ≤ S := by linarith [hmid.logBound2, hmid.valLeOne]
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS) hfr.alphaSizeBound
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hσ
  have hOneLeCardMulN : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hP := hB c (le_of_max_le_right hc) w sc g S z hmid ((Fintype.card σ * N : ℕ) : ℝ) hOneLeCardMulN Z pairData2.snd _ R₁ D₁ _ hap hR₁ hDBound
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneDivTwoTLeOne : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hErrorSumEq : ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) := by
    ring
  refine ZeroEstimates.Setup2.PathApproximation.mono _ hP ?_ ?_ (le_of_eq (by ring))
  · linarith
  · linarith

end ZetaTheory.ResidueAssembly
