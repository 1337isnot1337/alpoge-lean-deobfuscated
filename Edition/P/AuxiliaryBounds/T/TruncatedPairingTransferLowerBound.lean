/- Reading edition
Under transfer hypotheses, finds an integer step point near a scaled partition element
whose truncated local pairing dominates a transfer cost minus an explicit shear error
budget.
-/

module
public import P.AuxiliaryBounds.G.GradedDataExtAndTransferStep
public import P.ZeroEstimates.S.SupportExtensionAndDegreeBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {ω : PrimeWeights2} {n : ℕ} {T scale12 supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {component2 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L}
  {cN : Fin k → ℤ} {D : LocalModels.Data2 w.W.M k}

open Classical in
theorem exists_step_point_pairing_bound (hI : TransferHypotheses w ω n T scale12 supportUpper τ gatherBound ε e₁ R B j component2 b k V cN D)
    (h3 : 3 * τ ≤ gatherBound)
    {t : ℝ} (hOneLe41 : 1 ≤ t) (ht : t ≤ scale12) {Θ : Type} [Fintype Θ] (Z : SampleDomain → Θ) (hDataZ : Uniform2 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : prob (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ gatherBound / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMem3 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, determinedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsIntegerStep y (shearGridSize scale12 T) ∧ dist y (t.toNNReal • partitionValue w.W Z) ≤ 3 ∧
      k * transferCost2 n b j component2 A₀ t - 2 * shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.supportFiltration.truncatedLocalPairing (LocalModels.chartMatrix (OnePoint.infty : OnePoint L)) y (shearGridSize scale12 T) := by
  obtain ⟨y, hyI, hyStep, hyAux, hAux⟩ := TransferStep2.le_sq_norm_sub_sq_norm hI h3 hOneLe41 ht Z hDataZ hΘ κ hκ A₀ hjNotMem3 hA
  refine ⟨y, hyI, hyStep, ?_⟩
  have hap : ∀ v, D.g v 0 0 * LocalModels.chartMatrix (OnePoint.infty : OnePoint L) 0 1 ≠
      D.g v 0 1 * LocalModels.chartMatrix (OnePoint.infty : OnePoint L) 0 0 := by
    intro v
    simp [hI.hg v, toF, upperShear2, LocalModels.chartMatrix, Matrix.map_apply]
  let extData : LocalModels.Data2 w.W.M (k + 1) :=
    { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (LocalModels.chartMatrix OnePoint.infty)
      det := fun v => by
        induction v using Fin.lastCases with
        | last => simp [LocalModels.chartMatrix, Matrix.det_fin_two]
        | cast v => simpa using D.det v
      pairwise_first_rows_independent := fun v u hvu => by
        induction v using Fin.lastCases with
        | last =>
          induction u using Fin.lastCases with
          | last => exact absurd rfl hvu
          | cast u =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro h
            exact hap u (by linear_combination -h)
        | cast v =>
          induction u using Fin.lastCases with
          | last => simpa using hap v
          | cast u =>
            simp only [Fin.snoc_castSucc]
            exact D.pairwise_first_rows_independent fun h => hvu (by rw [h])
      z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
      R := Fin.snoc (α := fun _ => ℕ) D.R (shearGridSize scale12 T)
      int := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyI
        | cast v => simpa using D.int v }
  have hp : ((0 : L), (1 : L)) ≠ 0 := by simp
  have hci := generic_fiber_norm_sq_increment_le D extData (fun v => by simp [extData]) (fun v => by simp [extData])
    (fun v => by simp [extData]) hp
  have hg := hAux extData (fun v => by simp [extData]) (fun v => by simp [extData]) (fun v => by simp [extData])
    (by simp [extData]) (by simp [extData]) (by simp [extData])
  have hgl : extData.g (Fin.last k) = LocalModels.chartMatrix OnePoint.infty := by simp [extData]
  have hLastZEqY : extData.z (Fin.last k) = y := by simp [extData]
  have hLastREq : extData.R (Fin.last k) = shearGridSize scale12 T := by simp [extData]
  rw [hgl, hLastZEqY, hLastREq] at hci
  have hy0 : 0 ≤ norm2 y ^ 2 := sq_nonneg _
  linarith

end ZeroEstimates.Field.Quantitative2
