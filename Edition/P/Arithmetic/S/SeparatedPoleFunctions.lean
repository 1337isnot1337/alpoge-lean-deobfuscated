/- Reading edition
Computes orders and residues of c divided by x minus q at places, sums residues over
finite sets, and shows separated pole choices are injective on pairs.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Helpers

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

private theorem upperTail_one_of_not_inv (hC : FunctionFieldInputs) (y : Place5 Ω F) {c q : Ω} (hc : c ≠ 0)
    {x : F} (h : ¬y.OrderAtLeast3 0 (algebraMap Ω F c / (x - algebraMap Ω F q))) :
    y.OrderAtLeast3 1 (x - algebraMap Ω F q) := by
  by_cases hd : x - algebraMap Ω F q = 0
  · exact Or.inl hd
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hNonzero : algebraMap Ω F c / (x - algebraMap Ω F q) ≠ 0 := div_ne_zero hc' hd
  rw [y.upperTail_iff_of_ne_zero hNonzero, y.order_div9 hC.existence3 hc' hd, hC.valZero Ω F y c hc] at h
  exact Or.inr (by omega)

private theorem upperTail_one_of_pole (hC : FunctionFieldInputs) (y : Place5 Ω F) (c q : Ω) {x : F}
    (hx : ¬y.OrderAtLeast3 0 x) : y.OrderAtLeast3 1 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
  have hd : ¬y.OrderAtLeast3 0 (x - algebraMap Ω F q) := fun h => hx (by
    have h2 := hC.dualSpan Ω F y 0 _ _ h (y.ordGe_zero_algebraMap hC.valZero q)
    rwa [sub_add_cancel] at h2)
  have hNe57 : x - algebraMap Ω F q ≠ 0 := fun h0 => hd (Or.inl h0)
  rw [y.upperTail_iff_of_ne_zero hNe57] at hd
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  refine Or.inr ?_
  rw [y.order_div9 hC.existence3 hc' hNe57, hC.valZero Ω F y c hc]
  omega

private theorem val_const_div_sub (hC : FunctionFieldInputs) (y : Place5 Ω F) (c q : Ω) {x : F}
    (hx : y.OrderAtLeast3 0 x) (hq : y.val x ≠ q) :
    y.OrderAtLeast3 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) ∧
      y.val (algebraMap Ω F c / (x - algebraMap Ω F q)) = c / (y.val x - q) := by
  have hTailSub : y.OrderAtLeast3 0 (x - algebraMap Ω F q) :=
    y.bounded_sub8 hC.existence3 hC.dualSpan hx (y.ordGe_zero_algebraMap hC.valZero q)
  have hValSub : y.val (x - algebraMap Ω F q) = y.val x - q := by
    apply y.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
    have h2 : x - algebraMap Ω F q - algebraMap Ω F (y.val x - q) = x - algebraMap Ω F (y.val x) := by
      rw [map_sub]; ring
    rw [h2]
    exact y.sub_val_upperTail hC.valMul hx
  have hNonzero : y.val x - q ≠ 0 := sub_ne_zero.mpr hq
  have hValZero : ∀ d : F, y.OrderAtLeast3 1 d → y.val d = 0 := fun d hd =>
    y.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul (by rwa [map_zero, sub_zero])
  have hNe57 : x - algebraMap Ω F q ≠ 0 := by
    intro h0
    apply hNonzero
    rw [← hValSub, h0]
    exact hValZero 0 (Or.inl rfl)
  have hJointZero : y.order3 (x - algebraMap Ω F q) = 0 := by
    have h0 : 0 ≤ y.order3 (x - algebraMap Ω F q) := (y.upperTail_iff_of_ne_zero hNe57).mp hTailSub
    by_contra hne'
    have h1 : y.OrderAtLeast3 1 (x - algebraMap Ω F q) := Or.inr (by omega)
    exact hNonzero (hValSub ▸ hValZero _ h1)
  have hTailDiv : y.OrderAtLeast3 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
    exact Or.inr (by rw [y.order_div9 hC.existence3 hc' hNe57, hC.valZero Ω F y c hc, hJointZero]; norm_num)
  refine ⟨hTailDiv, ?_⟩
  have hmul : algebraMap Ω F c / (x - algebraMap Ω F q) * (x - algebraMap Ω F q) = algebraMap Ω F c :=
    div_mul_cancel₀ _ hNe57
  have h3 := y.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hTailDiv hTailSub
  rw [hmul, y.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul, hValSub] at h3
  rw [eq_div_iff hNonzero]
  exact h3.symm

private theorem val_finset_sum2 (hC : FunctionFieldInputs) (y : Place5 Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, y.OrderAtLeast3 0 (f i)) : y.val (∑ i ∈ s, f i) = ∑ i ∈ s, y.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using y.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      y.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (h j (Finset.mem_insert_self j s))
        (y.bounded_sum27 hC.dualSpan s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Helpers

private theorem separated_pole_injective {Ω : Type} [Field Ω] {b : Valuation Ω ℝ≥0} {B : Finset Ω}
    {p : Ω × Ω → Ω} (hp : SeparatedPoleChoice b B p) {π π' : Ω × Ω} (hπ : π ∈ B.offDiag)
    (hπ' : π' ∈ B.offDiag) (hNonzero : π ≠ π') : p π ≠ p π' := by
  intro h
  have h1 := hp.proximity2 π hπ π' hπ' hNonzero
  rw [h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff, sub_eq_zero] at h1
  exact (Finset.mem_offDiag.mp hπ).2.2 h1.symm

theorem separated_pole_statement_holds : PoleSumRegularityStep := by
  intro hC L Ω F _ _ _ _ _ b hb _ x B p y hp hx
  have hc : ∀ π ∈ B.offDiag, π.2 - π.1 ≠ 0 := fun π hπ =>
    sub_ne_zero.mpr (Finset.mem_offDiag.mp hπ).2.2.symm
  have hTailSubAux := fun {d : F} {c : Ω} (h : y.OrderAtLeast3 1 (d - algebraMap Ω F c)) =>
    y.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul h
  refine ⟨fun hS π hπ => ?_, fun hB => ?_⟩
  · by_contra hNotNear
    have hValEq2 : y.val x = p π := hTailSubAux (upperTail_one_of_not_inv hC y (hc π hπ) hNotNear)
    have hTailOffDiag : ∀ π' ∈ B.offDiag.erase π, y.OrderAtLeast3 0 (poleFunction x p π') := by
      intro π' hπ'
      obtain ⟨hNonzero, hPiPrimeMem⟩ := Finset.mem_erase.mp hπ'
      by_contra h'
      have hValPiPrime : y.val x = p π' := hTailSubAux (upperTail_one_of_not_inv hC y (hc π' hPiPrimeMem) h')
      exact separated_pole_injective hp hPiPrimeMem hπ hNonzero (hValPiPrime.symm.trans hValEq2)
    apply hNotNear
    have hsplit : poleFunction x p π = (∑ π ∈ B.offDiag, poleFunction x p π) - ∑ π' ∈ B.offDiag.erase π, poleFunction x p π' := by
      rw [← Finset.add_sum_erase B.offDiag (poleFunction x p) hπ]
      ring
    rw [hsplit]
    exact y.bounded_sub8 hC.existence3 hC.dualSpan hS (y.bounded_sum27 hC.dualSpan _ 0 _ hTailOffDiag)
  · by_cases hx0 : y.OrderAtLeast3 0 x
    · have ha := hB hx0
      have hreg : ∀ π ∈ B.offDiag, y.OrderAtLeast3 0 (poleFunction x p π) ∧
          y.val (poleFunction x p π) = (π.2 - π.1) / (y.val x - p π) := by
        intro π hπ
        refine val_const_div_sub hC y _ _ hx0 fun h => ?_
        have h1 := hp.off π hπ _ ha
        rw [← h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
        exact hc π hπ h1
      refine ⟨y.bounded_sum27 hC.dualSpan _ 0 _ fun π hπ => (hreg π hπ).1, ?_⟩
      rw [val_finset_sum2 hC y _ _ fun π hπ => (hreg π hπ).1]
      refine Valuation.map_sum_le b fun π hπ => ?_
      rw [(hreg π hπ).2, map_div₀]
      have h1 : b (π.2 - π.1) ≤ b (y.val x - p π) := by
        rw [Valuation.map_sub_swap b (y.val x)]
        exact hp.off π hπ _ ha
      exact div_le_one_of_le₀ h1 zero_le
    · have h1 : y.OrderAtLeast3 1 (∑ π ∈ B.offDiag, poleFunction x p π) :=
        y.bounded_sum27 hC.dualSpan _ 1 _ fun π _ => upperTail_one_of_pole hC y _ _ hx0
      refine ⟨y.bounded_mono232 (by norm_num) h1, ?_⟩
      have h2 : y.val (∑ π ∈ B.offDiag, poleFunction x p π) = 0 := hTailSubAux (by rwa [map_zero, sub_zero])
      rw [h2, map_zero]
      exact zero_le

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
