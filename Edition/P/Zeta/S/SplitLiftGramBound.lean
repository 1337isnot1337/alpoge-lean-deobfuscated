/- Reading edition
Shows that fibre determinacy transfers stabilizer membership, and bounds the Gram pairing
of the split lift with the channel partition by 100·|σ|N/√T.
-/

module

public import P.Zeta.C.ChannelCoordinateSplitting
public import P.Zeta.C.CellStableGradedFamily
public import P.Zeta.G.GradedFamilyProjection
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.Zeta.P.PolarCombinationPathApproximation
public import P.Zeta.L.LiftedInputsLocalPairingBound
public import P.Zeta.B.BalancedScalePathApproximations
public import P.Zeta.B.BandApproximantShiftComparison
import P.Zeta.C.CRTSplittingAndIndependence
import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs
import P.ZeroEstimates.B.BalancedMapsAndIndependence
import P.ZeroEstimates.I.IndependentBoxSumIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ResidueAssembly.SplitGramBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

namespace MainArgument

theorem fixed_by_stabilizer_of_determined_by6 {A : ArithmeticModel} {Γ Δ : Type} {Y : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : determinedBy Y Z) {y : A.M.F}
    (hy : Invariant2 Y y) : Invariant2 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

end MainArgument

open MainArgument in
theorem gram_split_le (hH : BandApproximantExists) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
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
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
    ∀ (degreeVec : σ → ℕ) [∀ α, NeZero (degreeVec α)], (∀ α ∈ ch, degreeVec α = primeProductOf Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (degreeVec α) P) →
      (∀ α ∈ ch, (degreeVec α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : SampleDomain → SelectedCoordinatePairs N ch q degreeVec) (Z : SampleDomain → IsFiberStable N ch q q'), Uniform2 (pair2 C Z) →
      pairing2 (w.stackedOutput N J fun k ω => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) (partitionValue w.A.toEquivariantModel C) ≤
        100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
  classical
  obtain ⟨c₁, h₁⟩ := ZetaTheory.BandShiftComparison.shifted_partition_dist_sq_bound hH
  refine ⟨c₁, ?_⟩
  intro c hc w hw sc g S z hMid σ _ _ N a q Ω _ hF J M hM hMz hMQT ch q' _ hQPrimeLower hQPrimeLe ζ' hζ' m Q A _ _ _ _ _ degreeVec _
    _ hcop hcSmall C Z pairData2
  obtain ⟨X₁, E, X', hU, hFamilySpec, hcell, -, -⟩ := exists_coordinate_extension N ch q q' degreeVec w C Z pairData2
  have hFamilyEq : (fun k ω => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) = liftedInputs ch X₁ E X' :=
    funext fun k => funext fun ω => hFamilySpec k ω
  rw [hFamilyEq, hcell]
  set V : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) :=
    fun k ω => (X₁ k ω, E k ω, X' k ω) with hVDef
  have hUV : Uniform2 fun ω k => V k ω := hU
  have hVFamily : mutuallyIndep V := (nondegenerate_family_iff.1 hUV).2
  have hVNondegenerate : ∀ k, Uniform2 (V k) := (nondegenerate_family_iff.1 hUV).1
  have hFamilyNondegenerate : ∀ k, Uniform2 (liftedInputs ch X₁ E X' k) := by
    intro k
    let hk : ZMod (degreeVec k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun b =>
      if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((degreeVec k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
    let e : ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) ≃ ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) :=
      { toFun := fun p => (p.1 + hk p.2, p.2)
        invFun := fun p => (p.1 - hk p.2, p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h1 := Locality.nondegenerate_comp_equiv (hVNondegenerate k) e
    have h2 : (fun ω => e (V k ω)) = pair2 (liftedInputs ch X₁ E X' k) (fun ω => (E k ω, X' k ω)) := by
      funext ω
      simp only [e, hk, Equiv.coe_fn_mk, liftedInputs, pair2, hVDef]
      by_cases hk' : k.1 ∈ ch <;> simp [hk', add_assoc]
    rw [h2] at h1
    exact Uniform2.toPaired h1
  have hFamilyRelV : ∀ k, determinedBy (liftedInputs ch X₁ E X' k) (V k) := by
    intro k ω ω' h
    simp only [hVDef, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [liftedInputs, h1, h2, h3]
  let projectFirstTwo : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (degreeVec k.1) :=
    fun _ x => (x.1, x.2.1)
  have hV2 : mutuallyIndep fun k => projectFirstTwo k ∘ V k := ZeroEstimates.mutuallyIndep_comp hVFamily projectFirstTwo
  have hL2 : ∀ k, Loc (projectFirstTwo k ∘ V k) := hV2.1
  have hPairEqProjectionComp : ∀ k, pair2 (X₁ k) (E k) = projectFirstTwo k ∘ V k := fun k => funext fun ω => rfl
  obtain ⟨𝒦, hKSpec, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hV2
    (x := fun k => partitionValue w.A.toEquivariantModel (projectFirstTwo k ∘ V k)) fun k => ⟨polar_partitionElement (hL2 k), partitionElement_fixedByStabilizer (hL2 k)⟩
  set y : σ × Fin N → w.A.M.F := fun k => if k.1 ∈ ch then partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)) else 0
    with hyDef2
  have hcp : w.errorOutput ch X₁ E = coneSum Finset.univ y := by
    unfold Setup2.errorOutput
    exact IndependentCoordinates.finsetBoxSum_filter_eq_ite hKSpec (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => by rw [hPairEqProjectionComp k]; exact hmem k
  set x : σ × Fin N → w.A.M.F := fun k => (J k.1).Y (liftedInputs ch X₁ E X' k) with hxDef
  have hx : ∀ k, (x k).mean2 = 0 ∧ Invariant2 (V k) (x k) := fun k =>
    ⟨(J k.1).mean _ (hFamilyNondegenerate k), fixed_by_stabilizer_of_determined_by6 (hFamilyRelV k) ((J k.1).fix _ (hFamilyNondegenerate k))⟩
  have hy : ∀ k, (y k).mean2 = 0 ∧ Invariant2 (V k) (y k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · simp only [hyDef2, if_pos hk]
      rw [hPairEqProjectionComp k]
      refine ⟨ZeroEstimates.firstMoment_partitionElement _ (hL2 k), fixed_by_stabilizer_of_determined_by6 (fun ω ω' h => by simp only [Function.comp, h]) (partitionElement_fixedByStabilizer (hL2 k))⟩
    · simp only [hyDef2, if_neg hk]
      exact ⟨Filtration2.first_moment_eq_zero2, (stabilizer_fixed_closed_subcone _).1.zero⟩
  have hFamilyEqUniv : w.stackedOutput N J (liftedInputs ch X₁ E X') = coneSum Finset.univ x := by
    unfold Setup2.stackedOutput Setup2.combinedApproximant
    rfl
  rw [hFamilyEqUniv, hcp, (ZeroEstimates.splitPowerCoordinates hVFamily hx hy).2.2]
  have hHundredDivSqrtTNonneg : 0 ≤ 100 / Real.sqrt sc.T := by positivity
  have hGramLeHundredDivSqrtT : ∀ k : σ × Fin N, pairing2 (x k) (y k) ≤ 100 / Real.sqrt sc.T := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have hComponentBound := (h₁ c hc w hw sc g S z hMid (a k.1) (hF.tiles k.1) (q k.1) (hF.qCondition k.1) (J k.1) (M k.1)
        (hM k.1) (hMz k.1) (hMQT k.1) (q' k.1) (hQPrimeLower k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (degreeVec k.1) (hcop k.1 hk)
        (hcSmall k.1 hk) (X₁ k) (E k) (X' k) (hVNondegenerate k)).1
      have hxk : x k = (J k.1).Y fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
          ((degreeVec k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
        show (J k.1).Y (liftedInputs ch X₁ E X' k) = _
        congr 1
        funext o
        simp [liftedInputs, hk]
      rw [hxk]
      simp only [hyDef2, if_pos hk]
      exact (le_abs_self _).trans hComponentBound
    · simp only [hyDef2, if_neg hk, inner_zero_right2]
      exact hHundredDivSqrtTNonneg
  calc ∑ k, pairing2 (x k) (y k) ≤ ∑ _k : σ × Fin N, 100 / Real.sqrt sc.T := Finset.sum_le_sum fun k _ => hGramLeHundredDivSqrtT k
    _ = 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      ring

end ZetaTheory.ResidueAssembly.SplitGramBound

end
