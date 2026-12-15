/- Reading edition
Builds the alternative index window for a summand not already present in the base set and
proves the pencil cost there equals the transfer cost under domination of profiles at the
chosen Galois element.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses
public import P.AuxiliaryBounds.P.ProjectiveLinePencilsAndCosts
import P.AuxiliaryBounds.L.LogMeasureSupportIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.InfinityChartExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def transferWindowSet {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁) (component2 : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ Finset.univ ∪ (Finset.univ.filter (· ≠ component2)).image fun τ'' => (some (.inr j), τ'')

open Classical in
theorem pencilCost_eq_transferCost_notMem (hW : StandardWindowConventions) {p n : ℕ} [Fact p.Prime] {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁) (component2 : L ≃ₐ[ℚ] L)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hle : ∀ m μ, b (some (.inr j), component2) m μ ≤ b (none, component2) m μ) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMem3 : .inr j ∉ A₀) {t : ℝ} (ht : 0 ≤ t) :
    pencilCost p n b (none, component2) (some (.inr j), component2) (transferWindowSet A₀ j component2) t.toNNReal = transferCost2 n b j component2 A₀ t := by
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := fun α m μ hμ => by
    by_contra h
    exact hμ (hs α m μ h)
  have hConeEq : ∀ α, Cone.mass2 p n (b α) = totalWeight5 n (b α) := by
    intro α
    unfold Cone.mass2 totalWeight5
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ZeroEstimates.cut_eq_self_of_support hW (hs α m), AuxiliaryTheory.CoordinateModels.weightMass, ZeroEstimates.integral_logMeasure_eq2]
    refine ZeroEstimates.setIntegral_Ico_inv_eq_Ioi_div fun μ hμ => ?_
    simp [hz α m μ hμ]
  have hDiffProp : ∀ m, AuxiliaryTheory.CoordinateModels.weightInner p (ZeroEstimates.cut2 p fun μ => b (none, component2) m μ - b (some (.inr j), component2) m μ)
      (ZeroEstimates.cut2 p fun μ => min t.toNNReal μ.toNNReal) =
      ∫ μ in Set.Ioi (0 : ℝ), ((b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ) * min t μ / μ := by
    intro m
    rw [AuxiliaryTheory.CoordinateModels.weightInner, ZeroEstimates.integral_logMeasure_eq2, ZeroEstimates.setIntegral_Ico_inv_eq_Ioi_div]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ0 => ?_
      by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
      · simp only [ZeroEstimates.cut2, hW.1 p, Set.indicator_of_mem hμ]
        rw [NNReal.coe_sub (hle m μ), NNReal.coe_min, Real.coe_toNNReal _ ht,
          Real.coe_toNNReal _ (Set.mem_Ioi.1 hμ0).le]
      · simp [hz _ m μ hμ, ZeroEstimates.cut2, hW.1 p, Set.indicator_of_notMem hμ]
    · intro μ hμ
      simp [ZeroEstimates.cut2, hW.1 p, Set.indicator_of_notMem hμ]
  have hA : ∑ α ∈ transferWindowSet A₀ j component2, Cone.mass2 p n (b α) =
      ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, totalWeight5 n (b (some γ, τ')) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ component2), totalWeight5 n (b (some (.inr j), τ'')) := by
    unfold transferWindowSet
    rw [Finset.sum_union]
    · rw [Finset.sum_product, Finset.sum_image, Finset.sum_image]
      · congr 1
        · exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun τ _ => hConeEq _
        · exact Finset.sum_congr rfl fun τ _ => hConeEq _
      all_goals
        intro x _ y _ h
        simpa using h
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_product, Finset.mem_image] at h1 h2
      obtain ⟨⟨γ, hGammaMem, hγ⟩, -⟩ := h1
      obtain ⟨τ'', -, h⟩ := h2
      subst h
      simp only [Option.some.injEq] at hγ
      subst hγ
      exact hjNotMem3 hGammaMem
  have hsplit : ∑ τ' : L ≃ₐ[ℚ] L, totalWeight5 n (b (some (.inr j), τ')) =
      totalWeight5 n (b (some (.inr j), component2)) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ component2), totalWeight5 n (b (some (.inr j), τ'')) := by
    have hf : Finset.univ.filter (· ≠ component2) = Finset.univ.erase component2 := by
      ext
      simp
    rw [hf]
    exact (Finset.add_sum_erase _ (fun τ => totalWeight5 n (b (some (.inr j), τ))) (Finset.mem_univ component2)).symm
  unfold pencilCost transferCost2
  rw [Real.coe_toNNReal _ ht, hA, hConeEq, hsplit]
  rw [Finset.sum_congr rfl fun m _ => hDiffProp m]
  ring

end ZeroEstimates.Field.Quantitative2.InfinityChartExtension
