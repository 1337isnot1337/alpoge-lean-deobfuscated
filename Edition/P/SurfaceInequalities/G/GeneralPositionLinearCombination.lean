/- Reading edition
Shows residues commute with constant linear combinations and that generic linear
combinations avoid zeros at prescribed points, proving the general-case step from
hyperplane avoidance.
-/

import P.SurfaceInequalities.M.MultiplicativeLogFunctions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace GenericGrowthSectionAvoidance

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem regular_and_val_sum_linear_combination {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : FunctionFieldInputs) (x : Place5 k F)
    (A : Finset ι) (c : ι → k) (a : ι → F) (ha : ∀ i, x.OrderAtLeast3 0 (a i)) :
    x.OrderAtLeast3 0 (∑ i ∈ A, algebraMap k F (c i) * a i) ∧
      x.val (∑ i ∈ A, algebraMap k F (c i) * a i) = ∑ i ∈ A, c i * x.val (a i) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨Or.inl rfl, by simpa using x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul 0⟩
  | insert j A hj ih =>
    have h1 : x.OrderAtLeast3 0 (algebraMap k F (c j) * a j) := by
      simpa using x.bounded_mul67 hC.existence3 (x.ordGe_zero_algebraMap hC.valZero (c j)) (ha j)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, x.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul h1 ih.1,
      ih.2, ← Algebra.smul_def, x.val_smul2 hC _ (ha j), Algebra.smul_def]
    exact ⟨hC.dualSpan k F x 0 _ _ h1 ih.1, rfl⟩

theorem exists_hyperplane_excluding_section_zero [IsCurveFunctionField Ω F] (k : GaloisBasis) (hF : StructuralData) (ht : FunctionFieldBase L t) {s : ι → F} (hs : s ≠ 0) (y : Place5 Ω F) :
    ∃ z : ι → L, z ≠ 0 ∧ ∀ l, l ⬝ᵥ z ≠ 0 → constLinearCombination Ω s l ≠ 0 ∧ sectionDivisor Ω s (constLinearCombination Ω s l) y = 0 := by
  have hC := k.saturated_of_lift_base
  obtain ⟨f1, f2, ⟨i, hi, hfiEq⟩, -⟩ := (hF L Ω F t ht ι s hs).1 y
  have hr : ∀ e, y.OrderAtLeast3 0 (s e / s i) := fun e => by
    have := y.bounded_mul67 hC.existence3 (f2 e) (b := (s i)⁻¹) (m := -low s y) (Or.inr (by rw [y.valuation_order_inv hC.existence3 hi, hfiEq]))
    rwa [add_neg_cancel, ← div_eq_mul_inv] at this
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero L (one_ne_zero : (1 : Ω) ≠ 0)
  refine ⟨fun e => μ (y.val (s e / s i)), Function.ne_iff.2 ⟨i, by rwa [div_self hi, y.val_one2 hC]⟩, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := regular_and_val_sum_linear_combination hC y Finset.univ (fun e => algebraMap L Ω (l e)) _ hr
  have e : ∑ e, algebraMap Ω F (algebraMap L Ω (l e)) * (s e / s i) = constLinearCombination Ω s l / s i := by
    simp only [constLinearCombination, Finset.sum_div, mul_div_assoc]
  rw [e] at h1 h2
  have h3 : y.val (constLinearCombination Ω s l / s i) ≠ 0 := fun h => hl (by
    have := congrArg μ (h2.symm.trans h)
    simpa only [map_sum, ← Algebra.smul_def, map_smul, map_zero, dotProduct, smul_eq_mul (α := L)] using this)
  have h4 : constLinearCombination Ω s l ≠ 0 := fun h => h3 (by
    simpa [h] using y.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul 0)
  have h5 := (y.val_ne_zero_iff2 hC (div_ne_zero h4 hi) h1).1 h3
  rw [y.order_div9 hC.existence3 h4 hi, hfiEq] at h5
  exact ⟨h4, by rw [sectionDivisor, Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 h4, f1, ← sub_eq_add_neg, h5]⟩

end GenericGrowthSectionAvoidance

theorem canonical_general_step_holds : GenericGrowthSectionOfInputs := by
  intro k hBase hF hG L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ Y hs
  have hC := k.saturated_of_lift_base
  obtain ⟨X⟩ := k.nonempty_frame3 (Ω := Ω) (F := F)
  obtain ⟨𝒜, hM, hΦ, -, Z, hZSpec⟩ := hBase.atlas L Ω F t ht X Φ
  choose z hzMem22 hzProp4 using GenericGrowthSectionAvoidance.exists_hyperplane_excluding_section_zero k hF ht hs0
  obtain ⟨y₀⟩ := (hC.liftExt Ω F).nonempty
  refine ⟨((insert y₀ Y).image z ∪ (Z ×ˢ Finset.univ).image fun p e => p.1 (s e / s p.2)).erase 0,
    Finset.notMem_erase _ _, fun l hl => ?_⟩
  have h1 := fun y hy => hzProp4 y l (hl _ (Finset.mem_erase.2 ⟨hzMem22 y, Finset.mem_union_left _
    (Finset.mem_image_of_mem z (a := y) hy)⟩))
  refine ⟨⟨(h1 y₀ (Finset.mem_insert_self _ _)).1, (hF L Ω F t ht ι s hs0).2.2.1 l, fun b => ?_⟩,
    fun y hy => (h1 y (Finset.mem_insert_of_mem hy)).2⟩
  obtain ⟨g1, -, hRoots, hExistsIndex, -⟩ := hG L Ω F t ht X b _ _ (hM b) ι s Φ hs (hΦ b)
  obtain ⟨-, hOnePart, hOneBound, -⟩ := hBase.one L Ω F t ht X b _ _ (hM b) _ g1
  rcases hZSpec b with h | ⟨R, r1, -, r2⟩
  · obtain ⟨i⟩ := (𝒜.S b).pos
    refine ⟨_, _, (𝒜.M b).v i (constLinearCombination Ω s l) / componentGeneratorSize (𝒜.M b) (branchGenerator2 (𝒜.M b) s) i, hM b, hΦ b, fun i' => ?_⟩
    rw [Subsingleton.elim i' i, ← (hExistsIndex i).2, div_mul_cancel₀ _ (hOneBound i)]
  refine ⟨_, _, 1, hM b, hΦ b, fun i => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := r1 i
  obtain ⟨ζ, hζ, hZetaSpec⟩ := r2 β hβ
  obtain ⟨⟨a, ha⟩, hIndexSpec⟩ := hRoots β
  have ha0 : s a ≠ 0 := ha ▸ g1.ne β
  rw [← ha] at hIndexSpec
  have hV := (hM b).toIsReductionModel
  have hc : ∀ e, (𝒜.M b).v β.1 (mapConstant Ω (l e)) ≤ 1 := fun e => by rw [hV.ext]; exact b.valuation_algebra_map_le_one12 _
  obtain ⟨e1, e2⟩ := hV.red_sum (i := β.1) Finset.univ (fun e => mapConstant Ω (l e) * (s e / s a))
    fun e _ => hV.val_mul_le_one2 (hc e) (hIndexSpec e).2.1
  have e : ∑ e, mapConstant Ω (l e) * (s e / s a) = constLinearCombination Ω s l / s a := by simp only [constLinearCombination, Finset.sum_div, mul_div_assoc]
  rw [e] at e1 e2
  simp only [fun e => hV.addLe β.1 _ _ (hc e) (hIndexSpec e).2.1, hV.chartRegular] at e1
  have hIndep := (GenericGrowthSectionAvoidance.regular_and_val_sum_linear_combination hC β.2 Finset.univ l _ fun e => ((k.frame_property_of_model ht X (hM b)).value β _ (hIndexSpec e)).1).2
  have hLinCombNeZero : l ⬝ᵥ (fun e => ζ (s e / s a)) ≠ 0 := hl _ (Finset.mem_erase.2 ⟨Function.ne_iff.2 ⟨a, by
    rw [← hZetaSpec _ (hs.2 a a), div_self ha0, ReductionData5.ev, hV.red_one, β.2.val_one2 hC]
    exact one_ne_zero⟩, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(ζ, a), by simpa using hζ, rfl⟩)⟩)
  have hValEqOne := (hV.val_eq_one_iff_reduce_ne_zero e2).2 fun h => hLinCombNeZero (by
    rw [← e1, h] at hIndep
    simp only [dotProduct, fun e => (hZetaSpec _ (hs.2 e a)).symm, ReductionData5.ev, ← hIndep]
    simpa using β.2.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul 0)
  rw [map_div₀, div_eq_one_iff_eq ((map_ne_zero _).2 ha0)] at hValEqOne
  rw [one_mul, ← (hExistsIndex _).2, (hOnePart β).2.2.1, hValEqOne, ha]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
