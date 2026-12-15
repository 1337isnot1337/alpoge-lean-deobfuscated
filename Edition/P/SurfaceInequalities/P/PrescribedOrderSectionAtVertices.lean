/- Reading edition
Relates exact orders to nonzero leading values after dividing by uniformizer powers,
records multiplicativity of leading values, and constructs sections of weight fifteen with
prescribed orders at chosen vertices.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

namespace PrescribedOrderStep

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (hC : FunctionFieldInputs) (P : Place5 k K)
include hC

theorem div_uniformizer_pow_integral (e : ℕ) {y : K} (hy : P.OrderAtLeast3 e y) : P.OrderAtLeast3 0 (y / P.uniformizer5 ^ e) := by
  have p0 := P.uniformizer_ne_zero4 hC.valNeZero
  by_cases hYNe8 : y = 0
  · subst hYNe8
    simpa using P.upperTail_zero2 0
  · have h := (P.upperTail_iff_of_ne_zero hYNe8).mp hy
    refine Or.inr ?_
    rw [P.order_div9 hC.existence3 hYNe8 (pow_ne_zero _ p0), P.order_pow18 hC.existence3 p0, P.order_uniformizer hC.valNeZero]
    linarith

theorem exact_order_iff_val_ne_zero (e : ℕ) {y : K} (hy : P.OrderAtLeast3 e y) :
    (y ≠ 0 ∧ P.order3 y = e) ↔ P.val (y / P.uniformizer5 ^ e) ≠ 0 := by
  have p0 := P.uniformizer_ne_zero4 hC.valNeZero
  by_cases hYNe8 : y = 0
  · subst hYNe8
    simp only [ne_eq, not_true_eq_false, false_and, zero_div, false_iff, not_not]
    exact (P.val_eq_zero_iff hC (P.upperTail_zero2 0)).mpr (P.upperTail_zero2 1)
  · have z0 : y / P.uniformizer5 ^ e ≠ 0 := div_ne_zero hYNe8 (pow_ne_zero _ p0)
    rw [P.val_ne_zero_iff2 hC z0 (div_uniformizer_pow_integral hC P e hy), P.order_div9 hC.existence3 hYNe8 (pow_ne_zero _ p0),
      P.order_pow18 hC.existence3 p0, P.order_uniformizer hC.valNeZero]
    constructor
    · rintro ⟨-, h⟩
      rw [h]
      ring
    · intro h
      exact ⟨hYNe8, by linarith⟩

theorem val_sum_of_regular {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, P.OrderAtLeast3 0 (f i)) :
    P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (P.val_eq_zero_iff hC (P.upperTail_zero2 0)).mpr (P.upperTail_zero2 1)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      P.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (h j (Finset.mem_insert_self j s))
        (P.bounded_sum27 hC.dualSpan s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem const_mul_order_ge (n : ℤ) (c : k) {y : K} (hy : P.OrderAtLeast3 n y) : P.OrderAtLeast3 n (algebraMap k K c * y) := by
  simpa using P.bounded_mul67 hC.existence3 (P.ordGe_zero_algebraMap hC.valZero c) hy

theorem val_algebra_map_mul2 (c : k) {y : K} (hy : P.OrderAtLeast3 0 y) : P.val (algebraMap k K c * y) = c * P.val y := by
  rw [P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (P.ordGe_zero_algebraMap hC.valZero c) hy,
    P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]

end PrescribedOrderStep

open PrescribedOrderStep in
theorem prescribed_order_section : PrescribedOrderStep := by
  intro T hAv hb _ hW hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS Z hZ
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have := hB.infinite_base
  have wr := hW L Ω F t hB X b S M hM.pre
  have li := hL L Ω F t hB hg X b S M hM hS 7
  have ex : ∀ γ : Z, ∃ w ∈ wronskianSet X b.1, HasPrescribedBranchOrder γ.1 (sectionReduction X M 15 γ.1 w) ∧
      ∀ β ∈ S.nodeSupport2, β ≠ γ.1 → β.2.OrderAtLeast3 2 (sectionReduction X M 15 β w) := by
    rintro ⟨γ, hγ⟩
    obtain ⟨a, ha, hWitness⟩ := li.1 (by norm_num) γ
    obtain ⟨a', ha', h1, h2⟩ := li.2.2 (by norm_num) γ (hZ γ hγ)
    exact ⟨_, ⟨a, ha, a', ha', rfl⟩, (wr.2 a ha a' ha' γ).1 hWitness h1,
      fun β hβ hBetaMem2 => (wr.2 a ha a' ha' β).2 hβ (h2 β hβ hBetaMem2)⟩
  choose w hw hs hn using ex
  have hWMulMem : ∀ i β, w i * M.gen X β ^ 15 ∈ M.CoordPolynomial β := fun i β =>
    ((hb L Ω F t hB X b S M hM.pre 15).1 (w i)).mp (wr.1 _ (subset_integralSpan (hw i))).1 β
  let e : S.ComponentPlace → ℕ := fun j => if j ∈ S.nodeSupport2 then 1 else 0
  have hUpperTail2 : ∀ i j : Z, j.1.2.OrderAtLeast3 (e j.1) (sectionReduction X M 15 j.1 (w i)) := by
    intro i j
    by_cases hj : j.1 ∈ S.nodeSupport2
    · simp only [e, hj, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        have h := (hs i).2
        simp only [hj, ↓reduceIte] at h
        exact Or.inr (by rw [h]; rfl)
      · exact Place5.bounded_mono232 _ (by norm_num) (hn i j.1 hj fun h => hij (Subtype.ext h.symm))
    · simp only [e, hj, ↓reduceIte]
      exact (hM.value j.1 _ (hWMulMem i j.1)).1
  have sh : ∀ (j : Z) (y : S.K j.1.1), j.1.2.OrderAtLeast3 (e j.1) y →
      (HasPrescribedBranchOrder j.1 y ↔ j.1.2.val (y / j.1.2.uniformizer5 ^ e j.1) ≠ 0) := by
    intro j y hy
    rw [← exact_order_iff_val_ne_zero hC _ _ hy]
    unfold HasPrescribedBranchOrder
    by_cases hj : j.1 ∈ S.nodeSupport2 <;> simp [e, hj]
  let m : Z → Z → L := fun i j => j.1.2.val (sectionReduction X M 15 j.1 (w i) / j.1.2.uniformizer5 ^ e j.1)
  obtain ⟨l, hl⟩ := hAv L Z m fun i => (sh i _ (hUpperTail2 i i)).mp (hs i)
  have hSumEq : ∀ β : S.ComponentPlace, sectionReduction X M 15 β (∑ i, algebraMap L Ω (l i) • w i) =
      ∑ i, algebraMap L (S.K β.1) (l i) * sectionReduction X M 15 β (w i) := by
    intro β
    have hWitness : ∀ i, M.v β.1 (w i * M.gen X β ^ 15) ≤ 1 := fun i => (hWMulMem i β).2.1
    unfold sectionReduction
    rw [Finset.sum_mul, (hM.red_sum _ _ fun i _ => ?_).1]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, hM.reduce_algebraMap_smul (b.valuation_algebra_map_le_one12 _) (hWitness i)]
    · rw [smul_mul_assoc, hM.val_smul3]
      exact mul_le_one' (b.valuation_algebra_map_le_one12 _) (hWitness i)
  refine ⟨∑ i, algebraMap L Ω (l i) • w i,
    sum_mem_integral_span _ _ fun i _ => smul_mem_integral_span (b.valuation_algebra_map_le_one12 _) (subset_integralSpan (hw i)), fun γ hγ => ?_, fun β hβ hBetaMem => ?_⟩
  · let j : Z := ⟨γ, hγ⟩
    have hy : ∀ i, γ.2.OrderAtLeast3 (e γ) (algebraMap L (S.K γ.1) (l i) * sectionReduction X M 15 γ (w i)) := fun i =>
      const_mul_order_ge hC _ _ _ (hUpperTail2 i j)
    rw [hSumEq]
    refine (sh j _ (γ.2.bounded_sum27 hC.dualSpan _ _ _ fun i _ => hy i)).mpr ?_
    rw [Finset.sum_div, val_sum_of_regular hC _ _ _ fun i _ => div_uniformizer_pow_integral hC _ _ (hy i)]
    simp_rw [mul_div_assoc]
    rw [Finset.sum_congr rfl fun i _ => val_algebra_map_mul2 hC _ (l i) (div_uniformizer_pow_integral hC _ _ (hUpperTail2 i j))]
    exact hl j
  · rw [hSumEq]
    refine β.2.bounded_sum27 hC.dualSpan _ _ _ fun i _ => const_mul_order_ge hC _ _ _ (hn i β hβ fun h => hBetaMem ?_)
    rw [h]
    exact i.2

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
