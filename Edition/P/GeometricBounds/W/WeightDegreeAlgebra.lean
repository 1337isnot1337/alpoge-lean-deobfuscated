/- Reading edition
Establishes algebraic rules for weight degrees on curve covers, including additivity,
scaling, the degree of the base weight, monotonicity under pointwise bounds, and
multiplication by d under degree-d pullbacks.
-/

import P.GeometricBounds.C.CurveWeightDegreeCharacterization

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CurveDegree
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {C : BranchedDomain X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

private theorem finsum_const_eq_ncard_mul {Y : Type} {F : Set Y} (hF : F.Finite) (c : ℝ) : ∑ᶠ _x ∈ F, c = F.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card F hF]

theorem hasDegree_add (hC : C.IsFiniteCover) (hφ : C.HasLogarithmicFiberSumGrowth φ δ) (hψ : C.HasLogarithmicFiberSumGrowth ψ δ') :
    C.HasLogarithmicFiberSumGrowth (φ + ψ) (δ + δ') := by
  obtain ⟨a, c, T, hT, h⟩ := (hasDegree_iff_log_expansion hC.1).1 hφ
  obtain ⟨a', c', T', hT', h'⟩ := (hasDegree_iff_log_expansion hC.1).1 hψ
  refine (hasDegree_iff_log_expansion hC.1).2 ⟨a + a', c + c', T ∪ T', hT.union hT', fun z hz => ?_⟩
  rw [mem_union, not_or] at hz
  simp only [Pi.add_apply]
  rw [finsum_mem_add_distrib (hC.2.2.2 _), Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (h z hz.1) (h' z hz.2)))
  congr 1
  ring

theorem hasDegree_smul (hC : C.IsFiniteCover) (c : ℝ) (hφ : C.HasLogarithmicFiberSumGrowth φ δ) : C.HasLogarithmicFiberSumGrowth (c • φ) (c * δ) := by
  obtain ⟨a, b, T, hT, h⟩ := (hasDegree_iff_log_expansion hC.1).1 hφ
  refine (hasDegree_iff_log_expansion hC.1).2 ⟨c • a, |c| * b, T, hT, fun z hz => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_finsum_mem, Finsupp.sum_smul_index (by simp)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg c))
  simp only [← abs_mul, mul_sub, Finsupp.mul_sum, mul_assoc]

theorem hasDegree_base_weight (sh : BranchedDomainBasicProperties) (hC : C.IsFiniteCover) : C.HasLogarithmicFiberSumGrowth C.α C.indexWeight := by
  refine (hasDegree_iff_log_expansion hC.1).2 ⟨0, 0, _, CurveData3.finite_univariate_zero_set hC.1, fun z hz => ?_⟩
  have h : ∑ᶠ x ∈ C.stableLead (fun _ => z), C.α x = ∑ᶠ _x ∈ C.stableLead (fun _ => z), Real.log (1 + ‖z‖ ^ 2) :=
    finsum_mem_congr rfl fun x hx => by rw [BranchedDomain.α, show C.p x = _ from hx.2, CurveData3.sum_norm_sq_fin_one]
  simp [h, finsum_const_eq_ncard_mul (hC.2.2.2 _), (sh 1 X C hC).2.1 _ hz]

theorem degree_le_of_pointwise_le (sh : BranchedDomainBasicProperties) (hC : C.IsFiniteCover) (hφ : C.HasLogarithmicFiberSumGrowth φ δ) (hψ : C.HasLogarithmicFiberSumGrowth ψ δ') {T : Set ℂ}
    (hT : T.Finite) {c : ℝ} (h : ∀ z ∉ T, ∀ x ∈ C.stableLead (fun _ => z), φ x ≤ ψ x + c) : δ ≤ δ' := by
  refine degree_le_of_fiber_sum_le hC.1 hφ hψ (hT.union (CurveData3.finite_univariate_zero_set hC.1)) (c := C.indexWeight * c) fun z hz => ?_
  rw [mem_union, not_or] at hz
  have hF := hC.2.2.2 fun _ => z
  rw [← (sh 1 X C hC).2.1 _ hz.2, ← finsum_const_eq_ncard_mul hF, ← finsum_mem_add_distrib hF,
    finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF]
  exact Finset.sum_le_sum fun x hx => h z hz.1 x (hF.mem_toFinset.1 hx)

theorem hasDegree_pull (hC : C.IsFiniteCover) (hφ : C.HasLogarithmicFiberSumGrowth φ δ) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {d : ℕ} (hπ : C.IsCoveringOfDegree π d) : (C.pull π).HasLogarithmicFiberSumGrowth (φ ∘ π) (d * δ) := by
  obtain ⟨a, c, h⟩ := hasDegree_smul hC d hφ
  refine ⟨a, c, fun s hs hs' => le_trans (le_of_eq ?_) (h s hs hs')⟩
  have hf : ∀ x ∈ C.stableLead s, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)
  have e : (C.pull π).stableLead s = ⋃ x ∈ C.stableLead s, π ⁻¹' {x} := (biUnion_preimage_singleton π (C.stableLead s)).symm
  rw [e, finsum_mem_biUnion (fun x _ y _ hxy => (disjoint_singleton.2 hxy).preimage π) (hC.2.2.2 s) hf]
  congr 3
  refine finsum_mem_congr rfl fun x hx => ?_
  rw [finsum_mem_congr (s := π ⁻¹' {x}) (f := φ ∘ π) (g := fun _ => φ x) rfl fun z hz => congrArg φ hz,
    finsum_const_eq_ncard_mul (hf x hx), ncard, hπ.2 x hx.1]
  simp

end ArithmeticCore.MilnorWood2.ChartCover2.CurveDegree
