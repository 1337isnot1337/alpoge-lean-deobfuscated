/- Reading edition
Assuming a band-approximant hypothesis, bounds the distance between a split family and its
stacked counterpart by (ε + S¹⁰T^(−1/4))·√(|σ|N) under tower sandwich bounds.
-/

module
public import P.Zeta.C.ChannelCoordinateSplitting
public import P.Zeta.C.CellStableGradedFamily
public import P.Zeta.G.GradedFamilyProjection
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.Zeta.B.BandApproximantShiftComparison
public import P.Zeta.M.MixedStackEvaluation
public import P.Zeta.M.MixedStackSquaredDistance
public import P.Zeta.S.StabilizerProjectionOfPartitionSum
public import P.Zeta.M.MixedCoordinateNondegeneracy
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ResidueAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

theorem split_family_dist_le (hH : BandApproximantExists) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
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
    ∀ (degreeVec : σ → ℕ) [∀ α, NeZero (degreeVec α)], (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (degreeVec α) P) →
      (∀ α ∈ ch, (degreeVec α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : SampleDomain → SelectedCoordinatePairs N ch q degreeVec) (Z : SampleDomain → IsFiberStable N ch q q'), Uniform2 (pair2 C Z) →
      dist (stabilizerProj Z (pre N ch q q' degreeVec y (S ^ 10).toNNReal C Z))
          ((StructuralData.box (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toStructuralData)
            (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toStructuralData)).Y Z) ≤
        (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  obtain ⟨c₀, hc₀⟩ := BandShiftComparison.shifted_partition_dist_sq_bound hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z hMid σ _ _ N a q Ω _ hFApplied J M hM hMExtra hMAux ch q' _ h5 hQPrimeLe ζ' hζ' y R D o ε hy
    hR1 hRT hD0 hDT hONonneg ho hε0 hkAux4 degreeVec _ hcop hQRealLe C Z hNondegenerate13
  obtain ⟨X₁, E, X', hU, hrm, hDecompAux, hch, hoff⟩ := ResidueAssembly.exists_coordinate_extension N ch q q' degreeVec w C Z hNondegenerate13
  set ρ : ℝ≥0 := (S ^ 10).toNNReal with hρ
  have hHundredLeS : (100 : ℝ) ≤ S := hMid.logBound2.trans hMid.valLeOne
  have hT : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hOneLeRho : 1 ≤ ρ := by
    rw [hρ, ← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal (one_le_pow₀ (by linarith))
  have hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (liftedInputs ch X₁ E X' k) ⊞₂ ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k))) ^ 2 ≤ 100 / Real.sqrt sc.T := by
    intro k hk
    have hTripleNondegenerate : Uniform2 (fun o => (X₁ k o, E k o, X' k o)) :=
      ((nondegenerate_family_iff (E := fun k o => (X₁ k o, E k o, X' k o))).1 hU).1 k
    have h1 := (hc₀ c hc w hw sc g S z hMid (a k.1) (hFApplied.tiles k.1) (q k.1) (hFApplied.qCondition k.1) (J k.1) (M k.1)
      (hM k.1) (hMExtra k.1) (hMAux k.1) (q' k.1) (h5 k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (degreeVec k.1) (hcop k.1 hk)
      (hQRealLe k.1 hk) (X₁ k) (E k) (X' k) hTripleNondegenerate).2 ρ hOneLeRho
    have hrv : liftedInputs ch X₁ E X' k = fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
        ((degreeVec k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
      funext o
      simp only [liftedInputs, if_pos hk]
    rw [hrv]
    exact h1
  have hRhoEstimate := MixedCoordinateComparison.mixed_box_sum_dist_sq_le_card_mul J ζ' X₁ E X' hU ρ (by positivity) hδ
  have hOffsetEstimate := MixedCoordinateComparison.mixed_stack_box_eval_eq_sum J ζ' Z X₁ E X' hU (fun k hk ω => (hch k hk ω).2.2) hoff
  have hCombinedNondegenerate : Uniform2 (fun ω k => liftedInputs ch X₁ E X' k ω) := MixedCoordinateComparison.nondegenerate_of_joint_triples X₁ E X' hU
  have hYEstimate := (hy (fun ω k => liftedInputs ch X₁ E X' k ω) hCombinedNondegenerate).2
  have hFamilyEq2 : (fun o => ResidueAssembly.assembleCoordinates N ch q q' degreeVec (C o, Z o)) = fun o k => liftedInputs ch X₁ E X' k o := by
    funext o k
    exact hrm k o
  have hpre : ResidueAssembly.pre N ch q q' degreeVec y ρ C Z =
      y.Y (fun o k => liftedInputs ch X₁ E X' k o) ⊞₂ ρ • w.errorOutput ch X₁ E := by
    unfold ResidueAssembly.pre
    rw [hFamilyEq2, hDecompAux]
  have hcan := MixedCoordinateComparison.stabilizer_proj_box_partition_eq (w := w)
    (StructuralData.box (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toStructuralData)
      (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toStructuralData)) C Z hNondegenerate13 ρ
  have hCardMulNCastNonneg : (0 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (sc.T ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt sc.T)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hT.le]
    norm_num
  have hHundredLeSPow : (100 : ℝ) ≤ S ^ 20 := hHundredLeS.trans (le_self_pow₀ (by linarith) (by norm_num))
  have key : 100 / Real.sqrt sc.T ≤ (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [mul_pow, hsq, ← pow_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hHundredLeSPow (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hB : 0 ≤ S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hT.le _)) (Real.sqrt_nonneg _)
  have h2 : dist (w.stackedOutput N J (liftedInputs ch X₁ E X') ⊞₂ ρ • w.errorOutput ch X₁ E)
      ((coneSum Finset.univ fun k : σ × Fin N =>
        if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.errorOutput ch X₁ E) ≤
      S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hB two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hCardMulNCastNonneg]
    calc _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (100 / Real.sqrt sc.T) := hRhoEstimate
      _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left key hCardMulNCastNonneg
      _ = _ := mul_comm _ _
  have h1 : dist (y.Y (fun o k => liftedInputs ch X₁ E X' k o) ⊞₂ ρ • w.errorOutput ch X₁ E)
      (w.stackedOutput N J (liftedInputs ch X₁ E X') ⊞₂ ρ • w.errorOutput ch X₁ E) ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    (AuxiliaryTheory.PrimeCoordinates.TowerApproximation.dist_box_le_right _ _ _).trans hYEstimate
  calc dist (stabilizerProj Z (ResidueAssembly.pre N ch q q' degreeVec y ρ C Z))
        ((StructuralData.box (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toStructuralData)
          (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toStructuralData)).Y Z)
      = dist (stabilizerProj Z (ResidueAssembly.pre N ch q q' degreeVec y ρ C Z))
        (stabilizerProj Z ((StructuralData.box (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toStructuralData)
          (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toStructuralData)).Y Z ⊞₂ ρ • partitionValue w.A.toEquivariantModel C)) := by
        rw [hcan]
    _ ≤ dist (ResidueAssembly.pre N ch q q' degreeVec y ρ C Z)
        ((StructuralData.box (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toStructuralData)
          (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toStructuralData)).Y Z ⊞₂ ρ • partitionValue w.A.toEquivariantModel C) :=
        AuxiliaryTheory.PrimeCoordinates.TowerApproximation.dist_proj_le2 Z _ _
    _ ≤ dist (y.Y (fun o k => liftedInputs ch X₁ E X' k o) ⊞₂ ρ • w.errorOutput ch X₁ E)
          (w.stackedOutput N J (liftedInputs ch X₁ E X') ⊞₂ ρ • w.errorOutput ch X₁ E) +
        dist (w.stackedOutput N J (liftedInputs ch X₁ E X') ⊞₂ ρ • w.errorOutput ch X₁ E)
          ((coneSum Finset.univ fun k : σ × Fin N =>
            if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.errorOutput ch X₁ E) := by
        rw [hpre, hDecompAux, hOffsetEstimate]
        exact dist_triangle _ _ _
    _ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) +
        S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := add_le_add h1 h2
    _ = (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by ring

end ZetaTheory.ResidueAssembly
