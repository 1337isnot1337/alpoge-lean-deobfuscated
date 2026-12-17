/- Reading edition
Proves one theorem, `mixed_box_sum_dist_sq_le_card_mul`. Assumes `J : ∀ α, w.VanishingWeights sc
(q α) (a α)`, `ζ' : ∀ α, α ∈ ch → CellStableFamily w sc (q' α) (a α)`, and `hU : Uniform2 (fun ω
k => (X₁ k ω, E k ω, X' k ω))`. Assumes `0 ≤ δ`. Assumes that for every `k : σ × Fin N` with
`k.1 ∈ ch`, the squared distance between `(J k.1).Y (liftedInputs ch X₁ E X' k)` and `(ζ' k.1
hk).Y (X' k)`, each box-summed with the same `ρ • partitionValue w.A.toEquivariantModel (pair2
(X₁ k) (E k))`, is at most `δ`. Concludes that the squared distance between `w.stackedOutput N J
(liftedInputs ch X₁ E X') ⊞₂ ρ • w.errorOutput ch X₁ E` and the `coneSum` of the mixed `Y`
terms, also box-summed with `ρ • w.errorOutput ch X₁ E`, is at most `((Fintype.card σ * N : ℕ) :
ℝ) * δ`. Coordinates outside `ch` contribute zero because the two sides agree there. Assumes
imported uniformity, invariance, and box-sum splitting results. Warning: the imported
`nondegenerate_of_joint_triples` and `nondegenerate_and_indep_of_prod`, and the local
`hNondegV`, concern `Uniform2` uniformity, not nondegeneracy.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.C.CellStableGradedFamily
public import P.Zeta.S.SelectedPartitionSumScaling
public import P.Zeta.M.MixedCoordinateNondegeneracy
public import P.Zeta.G.GradedFamilyChartAveraging
import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
import P.PrimeCoordinates.D.DigitExpansionsOfPolarFamilies
import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
import P.ZeroEstimates.I.IndependentBoxSumIdentities
import P.ZeroEstimates.B.BalancedMapsAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.MixedCoordinateComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

variable {w : Setup2} {sc : InfiniteDepthScaling} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' degreeVec : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (degreeVec α)]

theorem mixed_box_sum_dist_sq_le_card_mul {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → CellStableFamily w sc (q' α) (a α))
    (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1))
    (X' : ∀ k : σ × Fin N, SampleDomain → ZMod (q' k.1)) (hU : Uniform2 (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (ρ : ℝ≥0) {δ : ℝ} (hDeltaNonneg : 0 ≤ δ)
    (hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (liftedInputs ch X₁ E X' k) ⊞₂ ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k))) ^ 2 ≤ δ) :
    dist (w.stackedOutput N J (liftedInputs ch X₁ E X') ⊞₂ ρ • w.errorOutput ch X₁ E)
        ((coneSum Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.errorOutput ch X₁ E) ^ 2 ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
  obtain ⟨hNondegV, hVAux⟩ := nondegenerate_family_iff.mp hU
  have hUniformXOne : ∀ k, Uniform2 (X₁ k) := fun k => (DigitPartitions.nondegenerate_and_indep_of_prod (hNondegV k)).1
  have hUniformXPrime : ∀ k, Uniform2 (X' k) := fun k => (DigitPartitions.nondegenerate_and_indep_of_prod (DigitPartitions.nondegenerate_and_indep_of_prod (hNondegV k)).2.1).2.1
  have hUniformPair : ∀ k, Uniform2 (pair2 (X₁ k) (E k)) := fun k =>
    TransferCertificate.nondegenerate_comp_balanced TransferCertificate.fst_isBalanced _
      (TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (Equiv.prodAssoc _ _ _).symm) _ (hNondegV k))
  have hUniformPairFamily : Uniform2 (fun ω k => (X₁ k ω, E k ω)) :=
    TransferCertificate.nondegenerate_comp_balanced (isBalanced_pi_map fun _ => TransferCertificate.fst_isBalanced) _
      (TransferCertificate.nondegenerate_comp_balanced (isBalanced_pi_map fun _ => TransferCertificate.uniform_fibers_equiv (Equiv.prodAssoc _ _ _).symm) _ hU)
  have hUniformLiftedInputs : ∀ k, Uniform2 (liftedInputs ch X₁ E X' k) :=
    (nondegenerate_family_iff.mp (nondegenerate_of_joint_triples (ch := ch) X₁ E X' hU)).1
  have hA : ∀ k, Invariant2 (fun ω => (X₁ k ω, E k ω, X' k ω)) ((J k.1).Y (liftedInputs ch X₁ E X' k)) ∧
      ((J k.1).Y (liftedInputs ch X₁ E X' k)).mean2 = 0 := fun k =>
    ⟨Invariant2.mono ((J k.1).fix _ (hUniformLiftedInputs k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [liftedInputs, h.1, h.2.1, h.2.2],
      (J k.1).mean _ (hUniformLiftedInputs k)⟩
  have hB : ∀ k, Invariant2 (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ∧
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)).mean2 = 0 := by
    intro k
    split_ifs with h
    · exact ⟨Invariant2.mono ((ζ' k.1 h).fix _ (hUniformXPrime k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.2.2,
        (ζ' k.1 h).mean _ (hUniformXPrime k)⟩
    · exact ⟨Invariant2.mono ((J k.1).fix _ (hUniformXOne k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.1,
        (J k.1).mean _ (hUniformXOne k)⟩
  have hC : ∀ k, Invariant2 (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if k.1 ∈ ch then ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)) else (0 : w.A.M.F)) ∧
      (if k.1 ∈ ch then ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)) else (0 : w.A.M.F)).mean2 = 0 := by
    intro k
    split_ifs with h
    · exact ⟨Invariant2.mono ((StructuralData.scaledPartitionFamily (w := w) ρ).fix _ (hUniformPair k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          simp only [pair2, e.1, e.2.1],
        (StructuralData.scaledPartitionFamily (w := w) ρ).mean _ (hUniformPair k)⟩
    · exact ⟨TransferCertificate.zero_fixedByStabilizer2 _, TransferCertificate.zero_firstMoment⟩
  have hAC : ∀ k, Invariant2 (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((J k.1).Y (liftedInputs ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((J k.1).Y (liftedInputs ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)) else (0 : w.A.M.F))).mean2 = 0 :=
    fun k => ⟨EquivariantPartitions.fixed_box (hA k).1 (hC k).1, by rw [Filtration2.degree_box, (hA k).2, (hC k).2, add_zero]⟩
  have hBC : ∀ k, Invariant2 (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)) else (0 : w.A.M.F))).mean2 = 0 :=
    fun k => ⟨EquivariantPartitions.fixed_box (hB k).1 (hC k).1, by rw [Filtration2.degree_box, (hB k).2, (hC k).2, add_zero]⟩
  have hcell := smul_selected_partition_eq_box_sum (w := w) (ch := ch) X₁ E hUniformPairFamily ρ
  have hBoxSumEq : w.stackedOutput N J (liftedInputs ch X₁ E X') =
      coneSum Finset.univ fun k : σ × Fin N => (J k.1).Y (liftedInputs ch X₁ E X' k) := rfl
  have hACAux := (splitPowerCoordinates hVAux (fun k => ⟨(hA k).2, (hA k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  have hBCAux := (splitPowerCoordinates hVAux (fun k => ⟨(hB k).2, (hB k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  rw [hcell, hBoxSumEq, hACAux, hBCAux, dist_finset_box_sum_sq_eq_sum_of_indep w.A hVAux _ _ hAC hBC]
  calc ∑ k : σ × Fin N, dist ((J k.1).Y (liftedInputs ch X₁ E X' k) ⊞₂
          (if k.1 ∈ ch then ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)) else (0 : w.A.M.F)))
        ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
          (if k.1 ∈ ch then ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)) else (0 : w.A.M.F))) ^ 2
        ≤ ∑ _k : σ × Fin N, δ := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k.1 ∈ ch
          · simp only [hk, ↓reduceIte, ↓reduceDIte]
            exact hδ k hk
          · have hr : liftedInputs ch X₁ E X' k = X₁ k := by
              funext ω
              simp only [liftedInputs, hk, ↓reduceIte]
            simp only [hk, ↓reduceIte, ↓reduceDIte, hr, dist_self]
            norm_num
            exact hDeltaNonneg
      _ = ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]

end ZetaTheory.MixedCoordinateComparison
