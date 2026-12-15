/- Reading edition
Shows components of nondegenerate families stay nondegenerate, reductions to smaller
moduli remain close to integer lifts, and squared distances between cone points split as
sums of bounded subspace distances.
-/

module
public import P.AuxiliaryBounds.D.DigitSplittingIndependentLift
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.PrimeCoordinates.L.LogCircleMeasureUniqueness
public import P.PrimeCoordinates.N.NormalizedScalingOfFamilies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

theorem PrimeWeights2.for_most_le_of_weighted_sum_le (ω : PrimeWeights2) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {B K : ℝ}
    (hK : 0 < K) (hB : ∑ P ∈ ω.S, ω.w P * f P ≤ B) : ω.ForMostGoodPrimes (B / K) fun P => f P ≤ K := by
  unfold PrimeWeights2.ForMostGoodPrimes
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum (g := fun P => ω.w P * f P / K) fun P _ => ?_).trans ?_
  · by_cases h : f P ≤ K
    · simp only [h, not_true_eq_false, if_false]
      exact div_nonneg (mul_nonneg (ω.nonneg P) (hf P)) hK.le
    · simp only [h, not_false_eq_true, if_true]
      rw [le_div_iff₀ hK]
      exact mul_le_mul_of_nonneg_left (not_le.mp h).le (ω.nonneg P)
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hB hK.le

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem nondegenerate_component3 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → SampleDomain → ZMod (q α)}
    (hX : Uniform2 fun o α => X α o) (α : σ) : Uniform2 (X α) := by
  exact (nondegenerate_family_iff.mp hX).1 α

theorem exists_reduction_close {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → SampleDomain → ZMod (q α)}
    (hX : Uniform2 fun o α => X α o) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ E : σ → SampleDomain → ZMod m, Uniform2 (fun o α => E α o) ∧
      ∀ α, prob (fun o => E α o ≠ project2 m (lift2 (X α)) o) ≤ (m : ℝ) / q α := by
  have hUnitLoc : Loc (fun _ : SampleDomain => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : SampleDomain => ()) := by
    refine ⟨hX.1, hUnitLoc, fun c z => ?_⟩
    cases z
    simp [prob]
  obtain ⟨E, Q, hEQSpec, -, hpr⟩ := exists_independent_residue_decoder hX hUnitLoc hind hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have hFstProjection : isBalancedMap (fun (x : (α : σ) → ZMod m × Fin (q α / m)) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod m × Fin (q α / m) // (fun α => (x α).1) = c} ≃
          ((α : σ) → Fin (q α / m)) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact hEQSpec.comp hFstProjection
  · refine le_trans ?_ (hpr α)
    unfold prob
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    simp only [project2, lift2] at heq ⊢
    rw [heq]
    push_cast
    simp

theorem Cone.subspaceDistSq_le_n_log (p n : ℕ) [Fact p.Prime] {A B : ℕ → ℝ → ℝ≥0} (hA : ∀ m μ, A m μ ≤ 1)
    (hB : ∀ m μ, B m μ ≤ 1) : Cone.logDistanceSq2 p n A B ≤ n * Real.log p := by
  unfold Cone.logDistanceSq2
  have hLogMeasureUniv : (logMeasure p).real Set.univ = Real.log p := by
    have h := AuxiliaryTheory.PrimeCoordinates.LogCircle.map_logMeasure_log (p := p)
    have h1 : (logMeasure p) Set.univ = ((logMeasure p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    have hLogPNonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    rw [Measure.real, h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    simp [hLogPNonneg]
  have hfin : IsFiniteMeasure (logMeasure p) := by
    constructor
    have h := AuxiliaryTheory.PrimeCoordinates.LogCircle.map_logMeasure_log (p := p)
    have h1 : (logMeasure p) Set.univ = ((logMeasure p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    rw [h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have hCutPairLeLog : ∀ i, weightDistSq p (ZeroEstimates.cut2 p (A i)) (ZeroEstimates.cut2 p (B i)) ≤ Real.log p := fun i => by
    unfold weightDistSq
    have hle : ∀ μ, ((ZeroEstimates.cut2 p (A i) μ : ℝ) - ZeroEstimates.cut2 p (B i) μ) ^ 2 ≤ 1 := fun μ => by
      have ha : (ZeroEstimates.cut2 p (A i) μ : ℝ) ≤ 1 := by
        unfold ZeroEstimates.cut2; by_cases hm : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hA i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have hb : (ZeroEstimates.cut2 p (B i) μ : ℝ) ≤ 1 := by
        unfold ZeroEstimates.cut2; by_cases hm : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hB i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have ha0 : (0 : ℝ) ≤ ZeroEstimates.cut2 p (A i) μ := NNReal.coe_nonneg _
      have hCutBNonneg : (0 : ℝ) ≤ ZeroEstimates.cut2 p (B i) μ := NNReal.coe_nonneg _
      nlinarith
    by_cases hint : Integrable (fun μ => ((ZeroEstimates.cut2 p (A i) μ : ℝ) - ZeroEstimates.cut2 p (B i) μ) ^ 2) (logMeasure p)
    · calc ∫ μ, ((ZeroEstimates.cut2 p (A i) μ : ℝ) - ZeroEstimates.cut2 p (B i) μ) ^ 2 ∂logMeasure p ≤ ∫ _μ, (1 : ℝ) ∂logMeasure p :=
            integral_mono hint (integrable_const 1) hle
        _ = Real.log p := by rw [integral_const, smul_eq_mul, mul_one, hLogMeasureUniv]
    · rw [integral_undef hint]
      exact Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  calc ∑ i ∈ Finset.range n, weightDistSq p (ZeroEstimates.cut2 p (A i)) (ZeroEstimates.cut2 p (B i)) ≤ ∑ _i ∈ Finset.range n, Real.log p :=
        Finset.sum_le_sum fun i _ => hCutPairLeLog i
    _ = n * Real.log p := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem Setup2.dist_sq_conePoint_eq_sum (w : Setup2) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α)) (hB : ∀ α, IsDecreasingProfile n (B α))
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    dist (w.coneSum2 P n A E) (w.coneSum2 P n B E) ^ 2 = ∑ α, Cone.logDistanceSq2 (P : ℕ) n (A α) (B α) := by
  have hFamilyEq : ∀ C : σ → ℕ → ℝ → ℝ≥0, w.coneSum2 P n C E =
      (w.core P).shiftIncrement (Cone.coneSum2 (w.sys P hP) n C fun o α => E α o) := fun C => by
    unfold Setup2.coneSum2 Cone.coneSum2
    simp only [Setup2.cone2, dif_pos hP]
    exact (AuxiliaryTheory.PrimeCoordinates.LogCircle.map_filtration_box_sum _ _ _ _).symm
  rw [hFamilyEq A, hFamilyEq B, (w.core P).isometry_shift_increment.dist_eq]
  exact Cone.dist_sq_cone_sum_eq_block_sum (w.sys P hP) hA hB hE

end ZeroEstimates
