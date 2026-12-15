/- Reading edition
Handles the degenerate case of an empty index type, establishing the final split-channel
approximation statement directly when there are no channels.
-/

module
public import P.Zeta.C.ChannelCoordinateSplitting
public import P.Zeta.C.CellStableGradedFamily
public import P.Zeta.G.GradedFamilyProjection
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ResidueAssembly.EmptyIndexCase

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

theorem estimate_of_empty_index : ∀ c : ℕ, ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → Fintype.card σ = 0 →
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
  intro c w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ hQPrime hQPrimeAux ζ' hζ' y R D o ε hy hR1
    hSqrtLe12 hD1 hD2Eq2 hOBound4 hoLeInv hkAux4 hε2 m Q A hm hQ hLogQBound4 hL hA' hprim degreeVec _ hSizeCeilingEq hcop hcSmall C Z pairData2
  haveI : IsEmpty σ := Fintype.card_eq_zero_iff.mp hσ
  haveI : IsEmpty {k : σ × Fin N // k.1 ∈ ch} := ⟨fun k => isEmptyElim k.1.1⟩
  haveI : IsEmpty {k : σ × Fin N // k.1 ∉ ch} := ⟨fun k => isEmptyElim k.1.1⟩
  have hX : Uniform2 (fun o => assembleCoordinates N ch q q' degreeVec (C o, Z o)) := by
    let e : (SelectedCoordinatePairs N ch q degreeVec × IsFiberStable N ch q q') ≃ (∀ k : σ × Fin N, ZMod (q k.1)) :=
      { toFun := assembleCoordinates N ch q q' degreeVec
        invFun := fun _ => (fun k => isEmptyElim k, fun k => isEmptyElim k, fun k => isEmptyElim k)
        left_inv := fun _ => Prod.ext (funext fun k => isEmptyElim k)
          (Prod.ext (funext fun k => isEmptyElim k) (funext fun k => isEmptyElim k))
        right_inv := fun _ => funext fun k => isEmptyElim k }
    have h1 : (fun o => assembleCoordinates N ch q q' degreeVec (C o, Z o)) = e ∘ pair2 C Z := funext fun _ => rfl
    rw [h1]
    exact pairData2.comp (uniform_fibers_equiv e)
  have hfix : Invariant2 Z (y.Y fun o => assembleCoordinates N ch q q' degreeVec (C o, Z o)) :=
    (y.fix _ hX).mono fun _ _ _ => by
      first
        | exact funext fun k => isEmptyElim k
        | exact Prod.ext (funext fun k => isEmptyElim k) (funext fun k => isEmptyElim k)
  have hF : partitionValue w.A.toEquivariantModel C = 0 := by
    have hC : C = fun _ => (fun k => isEmptyElim k : SelectedCoordinatePairs N ch q degreeVec) := funext fun _ => funext fun k => isEmptyElim k
    rw [hC]
    exact partitionElement_const _
  have hpre : stabilizerProj Z (pre N ch q q' degreeVec y (S ^ 10).toNNReal C Z) = y.Y fun o => assembleCoordinates N ch q q' degreeVec (C o, Z o) := by
    simp only [pre, hF, MetricCone.smul_zero2, MetricCone.box_zero]
    exact EventMeasure.stabilizer_proj_eq_of_fixed2 hfix
  have hap := (hy _ hX).1
  have e1 : ((Fintype.card σ * N : ℕ) : ℝ) = 0 := by simp [hσ]
  have hSumZero : ∀ j, ∑ α ∈ A j, totalProfileMass sc.n (a α) = 0 := fun j => by simp [Finset.eq_empty_of_isEmpty (A j)]
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTwoDivTPos : 0 < 2 / sc.T := div_pos two_pos (by linarith)
  rw [hpre]
  refine ZeroEstimates.Setup2.PathApproximation.mono _ hap ?_ ?_ ?_
  · simp only [e1, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
    linarith
  · simp only [e1, hSumZero, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, add_zero, le_refl]
  · linarith

end ZetaTheory.ResidueAssembly.EmptyIndexCase
