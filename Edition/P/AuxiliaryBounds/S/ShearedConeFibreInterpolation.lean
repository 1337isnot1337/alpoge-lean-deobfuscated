/- Reading edition
Computes the fibre interpolation of sheared layered digit sums along k ≥ 3 distinct
residues, showing it equals k times a rebalanced cone with transferred weights, for pairs
and for families.
-/

module
public import P.AuxiliaryBounds.C.ConeFibreInterpolationTransfer
public import P.AuxiliaryBounds.T.TowerConstantsAndTransferSites
import P.AuxiliaryBounds.S.ShearPairShiftedSteps
import P.AuxiliaryBounds.P.PrimeShiftInvarianceAndBranchPoints
import P.PrimeCoordinates.R.RenamingGroupFixedProjection
import P.AuxiliaryBounds.I.ImportedPlaneHeightOrderTransfer
import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.AuxiliaryBounds.P.PencilRebalancingOfDigitSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : SampleDomain → σ → ZMod (p ^ n)}

theorem fibreInterp_sheared_pair_eq_smul (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ admissibleInterval p, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : Uniform2 (pair2 E₁ E₂)) {Δ : Type} {Z : SampleDomain → Δ} (hIndep60 : Indep (pair2 E₁ E₂) Z) {y : Fin k → W.M.F}
    (hy : ∀ i, Invariant2 Z (y i)) (s : ℤ) :
    hDataZ p u (fun i => (layeredDigitSum S n a (fun ω => E₁ ω + (u i : ZMod (p ^ n)) * E₂ ω) ⊞₂ layeredDigitSum S n c E₂) ⊞₂ y i) s =
      (k : ℝ≥0) • (layeredDigitSum S n (a - transferAmount k a c) (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂
        layeredDigitSum S n (c + transferAmount k a c) E₂) ⊞₂ hDataZ p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := WeightedStepFiberCompatibility.branch_space_injective (p := p) hu
  have hcard : (WeightedStepFiberCompatibility.threeBranchMatrices p u).card = k := WeightedStepFiberCompatibility.card_prime_projective_line hu
  have hw : ∀ i, y (Function.invFun (fun i => WeightedStepFiberCompatibility.branchSpace p (u i)) (WeightedStepFiberCompatibility.branchSpace p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ admissibleInterval p, a (m + 1) μ ≤ c m μ := fun m μ hμ => (hac m μ hμ).2
  rw [WeightedStepFiberCompatibility.fibre_interp_int_eq_fibre_interp (w := fun v => pairedCone S n a c E₁ E₂ v ⊞₂
    y (Function.invFun (fun i => WeightedStepFiberCompatibility.branchSpace p (u i)) v)) (fun i => by rw [hw i, pencil_branch_eq S ha hc hint hE]) s]
  have hk' : 3 ≤ (WeightedStepFiberCompatibility.threeBranchMatrices p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ admissibleInterval p, a m μ = c m μ ∨
      (2 * μ / (WeightedStepFiberCompatibility.threeBranchMatrices p u).card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ WeightedStepFiberCompatibility.threeBranchMatrices p u, Invariant2 Z (y (Function.invFun (fun i => WeightedStepFiberCompatibility.branchSpace p (u i)) v)) := by
    intro v hWitness
    simp only [WeightedStepFiberCompatibility.threeBranchMatrices, Finset.mem_image, Finset.mem_univ, true_and] at hWitness
    obtain ⟨i, rfl⟩ := hWitness
    rw [hw i]
    exact hy i
  have hcs := fibreInterp_pairedCone_add_fixed S hW ha hc hac hk' hd' hE hIndep60 hyw (WeightedStepFiberCompatibility.branchSpace p s)
  obtain ⟨ha', hc', hi'⟩ := constant_mix_shifted_admissible (N := WeightedStepFiberCompatibility.threeBranchMatrices p u) hW ha hc hac hk' hd'
  rw [hcard] at hcs ha' hc' hi'
  rw [hcs, ← WeightedStepFiberCompatibility.fibre_interp_int_eq_fibre_interp (w := fun v => y (Function.invFun (fun i => WeightedStepFiberCompatibility.branchSpace p (u i)) v)) hw s]
  congr 2
  unfold pairedCone component2
  rw [layeredDigitSum_cutOut S (a - _), layeredDigitSum_cutOut S (c + _)]
  change pairedCone S n (fun m => ZeroEstimates.cut2 p (a m - transferAmount k a c m)) (fun m => ZeroEstimates.cut2 p (c m + transferAmount k a c m))
    E₁ E₂ (WeightedStepFiberCompatibility.branchSpace p s) = _
  rw [pencil_branch_eq S ha' hc' (fun m μ hμ => (hi' m μ hμ).2) hE s, layeredDigitSum_cutOut S (a - _), layeredDigitSum_cutOut S (c + _)]
  rfl

theorem fibreInterp_sheared_family_eq_smul (hW : StandardWindowConventions) (hA : ∀ β, IsDecreasingProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ admissibleInterval p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hF : Uniform2 F) {Δ : Type} {Z : SampleDomain → Δ} (hIndep60 : Indep F Z) {y : Fin k → W.M.F} (hy : ∀ i, Invariant2 Z (y i)) (s : ℤ) :
    hDataZ p u (fun i => coneSum2 S n A (fun ω => Function.update (F ω) α (F ω α + (u i : ZMod (p ^ n)) * F ω γ)) ⊞₂ y i) s =
      (k : ℝ≥0) • coneSum2 S n (Function.update (Function.update A α (A α - transferAmount k (A α) (A γ))) γ
          (A γ + transferAmount k (A α) (A γ))) (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)) ⊞₂
        hDataZ p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := WeightedStepFiberCompatibility.branch_space_injective (p := p) hu
  have hcard : (WeightedStepFiberCompatibility.threeBranchMatrices p u).card = k := WeightedStepFiberCompatibility.card_prime_projective_line hu
  have hw : ∀ i, y (Function.invFun (fun i => WeightedStepFiberCompatibility.branchSpace p (u i)) (WeightedStepFiberCompatibility.branchSpace p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ admissibleInterval p, A α (m + 1) μ ≤ A γ m μ := fun m μ hμ => (hac m μ hμ).2
  rw [WeightedStepFiberCompatibility.fibre_interp_int_eq_fibre_interp (w := fun v => coneSum2 S n A (fun ω => Function.update (F ω) α
      (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y (Function.invFun (fun i => WeightedStepFiberCompatibility.branchSpace p (u i)) v))
    (fun i => by rw [hw i, multiDigitSum_update_shift_eq S hA hF hαγ hint]) s]
  have hk' : 3 ≤ (WeightedStepFiberCompatibility.threeBranchMatrices p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ admissibleInterval p, A α m μ = A γ m μ ∨
      (2 * μ / (WeightedStepFiberCompatibility.threeBranchMatrices p u).card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ WeightedStepFiberCompatibility.threeBranchMatrices p u, Invariant2 Z (y (Function.invFun (fun i => WeightedStepFiberCompatibility.branchSpace p (u i)) v)) := by
    intro v hWitness
    simp only [WeightedStepFiberCompatibility.threeBranchMatrices, Finset.mem_image, Finset.mem_univ, true_and] at hWitness
    obtain ⟨i, rfl⟩ := hWitness
    rw [hw i]
    exact hy i
  have hN : ∀ v ∈ WeightedStepFiberCompatibility.threeBranchMatrices p u, v ≠ OnePoint.infty := by
    intro v hWitness
    simp only [WeightedStepFiberCompatibility.threeBranchMatrices, Finset.mem_image, Finset.mem_univ, true_and] at hWitness
    obtain ⟨i, rfl⟩ := hWitness
    exact OnePoint.coe_ne_infty _
  obtain ⟨ha', hc', hi'⟩ := constant_mix_shifted_admissible (N := WeightedStepFiberCompatibility.threeBranchMatrices p u) hW (hA α) (hA γ) hac hk' hd'
  rw [pencil_interp_rebalance S hW hA hαγ hac hk' hd' hN hF hIndep60 hyw (s : ZMod p),
    ← WeightedStepFiberCompatibility.fibre_interp_int_eq_fibre_interp (w := fun v => y (Function.invFun (fun i => WeightedStepFiberCompatibility.branchSpace p (u i)) v)) hw s]
  rw [hcard] at ha' hc' hi'
  rw [hcard]
  have hB := decreasing_update_update (a' := A α - transferAmount k (A α) (A γ))
    (c' := A γ + transferAmount k (A α) (A γ)) hA hαγ ha' hc'
  congr 2
  rw [multiDigitSum_cutOut_update S hαγ _ _ (fun ω => Function.update (F ω) α
      (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) ((s : ZMod p) : OnePoint (ZMod p)) ω)),
    multiDigitSum_cutOut_update S hαγ _ _ (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)),
    multiDigitSum_update_shift_eq S hB hF hαγ (fun m μ hμ => by simpa [Function.update_of_ne hαγ] using (hi' m μ hμ).2) s]

end ZeroEstimates.Cone
