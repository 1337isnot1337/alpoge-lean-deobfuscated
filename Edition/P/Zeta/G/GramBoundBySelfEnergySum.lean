/- Reading edition
Combines reduction comparison, matrix-change invariance and approximation hypotheses to
bound the Gram pairing of two gathered profiles by the sum of the second family's
self-energies plus a small error.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.A.ApproximateMatrixGramComparison
public import P.Zeta.C.CommonProfileShearStability
public import P.Zeta.G.GramSumProfileCostBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_le_constant_profile_gram_add_inv_pow : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → GaloisWeightFamily L) (s : GaloisWeightFamily L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (W : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)) (W' : ∀ i, SampleDomain → ResidueVector E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.SizeParams m (a i) (q i)) → (∀ i, E.SizeParams m s (q i)) → (∀ i, E.SizeParams m (c i) (q' i)) →
      (∀ i, E.SizeParams m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (a i)) → E.liftStable m r (E.Z ^ k')⁻¹ s → (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, E.AdmissibleModulus m r (q' i)) → (∀ i, E.AdmissibleModulus m r (q'' i)) →
      E.jointlyNondegenerate X → E.jointlyNondegenerate W → E.jointlyNondegenerate W' →
      (∀ i, prob (fun ω => E.upper_companion r (W i) ω ≠ E.matrixCombine G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, prob (fun ω => E.upper_companion r (W' i) ω ≠ E.matrixCombine G r X i ω) ≤ E.sc.τ / 16) →
      pairing2 (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 (E.combinedOutput c q' W)) ≤
        pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) (E.S.reduce2 (E.combinedOutput c q'' W')) + (E.Z ^ k)⁻¹ :=
  ApproximateMatrixComparison.gram_le_of_approx_matrix_change

theorem dist_constant_profile_le_inv_pow : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : GaloisWeightFamily L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i))
      (W : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)), G = 1 ∨ G = augmentedMatrix6 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.SizeParams m s (q i)) → (∀ i, E.SizeParams m s (q' i)) → E.liftStable m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, E.AdmissibleModulus m r (q' i)) → E.jointlyNondegenerate X → E.jointlyNondegenerate W →
      (∀ i, prob (fun ω => E.upper_companion r (W i) ω ≠ E.matrixCombine G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.reduce2 (E.combinedOutput (fun _ => s) q' W)) (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := dist_mapRefl_gatheredSum_of_agree (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := ApproximateMatrixComparison.common_profile_dist_le_of_shear (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX hResult hGood hSqrtBound hsAux hDepth hJInv
    hres => ?_⟩
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hInvPowCondition : ∀ k₀ ≤ max k₁ k₂, E.liftStable m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    liftStable.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeZ hk)) hGood
  rcases hG with rfl | rfl
  · refine h₁ E (hE.mono (le_max_left _ _)) m r (fun _ => s) q' q W X hcard (fun i => hResult i) (fun i => hfX i)
      (fun _ => hInvPowCondition k₁ (le_max_left _ _)) hsAux hSqrtBound hJInv hDepth fun i => ?_
    have h1 : E.matrixCombine 1 r X i = E.upper_companion r (X i) := by
      funext ω
      simp [matrixCombine, Matrix.one_apply]
    have hτ := E.sc.tauPos
    have hi := hres i
    rw [h1] at hi
    linarith
  · exact h₂ E (hE.mono (le_max_right _ _)) m r s _ q q' X W rfl hcard hr hfX hResult (hInvPowCondition k₂ (le_max_right _ _))
      hSqrtBound hsAux hDepth hJInv hres

theorem gram_le_sum_self_energy : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → GaloisWeightFamily L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.SizeParams m (b i) (q i)) → (∀ i, E.SizeParams m (c i) (q i)) → (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.jointlyNondegenerate X →
      pairing2 (E.S.reduce2 (E.combinedOutput b q X)) (E.S.reduce2 (E.combinedOutput c q X)) ≤ ∑ i, totalWeightSum m (c i) + (E.Z ^ k)⁻¹ :=
  ApproximateMatrixComparison.gram_sum_le_profile_cost

end ZetaTheory.ZeroDensityData2

end
