/- Reading edition
Builds a valuation subring of the function field from a place and a valuation on residues,
showing elements or inverses are integral, and derives the bounded common extension
statement.
-/

import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace bounded_common_extension

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem val_zero2 (hL : FunctionFieldInputs) (P : Place5 Ω F) : P.val (0 : F) = 0 := by
  simpa using P.valuation_algebraMap_eq_one3 hL.existence3 hL.dualSpan hL.valZero hL.valMul (0 : Ω)

theorem mem_of_inv_not_integral (hL : FunctionFieldInputs) (P : Place5 Ω F) (b : Valuation Ω ℝ≥0) {a : F}
    (ha : a ≠ 0) (h : ¬P.OrderAtLeast3 0 a⁻¹) : P.OrderAtLeast3 0 a ∧ b (P.val a) ≤ 1 := by
  have hi : a⁻¹ ≠ 0 := inv_ne_zero ha
  rw [P.upperTail_iff_of_ne_zero hi, P.valuation_order_inv hL.existence3 ha] at h
  have h1 : P.OrderAtLeast3 1 a := (P.upperTail_iff_of_ne_zero ha).2 (by omega)
  have hWitness : P.val a = 0 :=
    P.val_eq_measure hL.existence3 hL.dualSpan hL.valZero hL.valMul (c := 0) (by simpa using h1)
  exact ⟨P.bounded_mono232 (by norm_num) h1, by simp [hWitness]⟩

def ring (hL : FunctionFieldInputs) (P : Place5 Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F where
  carrier := {a | P.OrderAtLeast3 0 a ∧ b (P.val a) ≤ 1}
  zero_mem' := ⟨P.upperTail_zero2 0, by simp [val_zero2 hL P]⟩
  one_mem' := by
    refine ⟨by simpa using P.ordGe_zero_algebraMap hL.valZero (1 : Ω), ?_⟩
    have := P.valuation_algebraMap_eq_one3 hL.existence3 hL.dualSpan hL.valZero hL.valMul (1 : Ω)
    rw [map_one] at this
    simp [this]
  add_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨hL.dualSpan Ω F P 0 a c ha hc, ?_⟩
    rw [P.val_add16 hL.existence3 hL.dualSpan hL.valZero hL.valMul ha hc]
    exact (b.map_add _ _).trans (max_le ha' hc')
  mul_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨by simpa using P.bounded_mul67 hL.existence3 ha hc, ?_⟩
    rw [P.val_mul50 hL.existence3 hL.dualSpan hL.valZero hL.valMul ha hc, map_mul]
    exact mul_le_one' ha' hc'
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨P.bounded_neg7 hL.existence3 ha, ?_⟩
    have hWitness : P.val (-a) = -P.val a := by
      apply P.val_eq_measure hL.existence3 hL.dualSpan hL.valZero hL.valMul
      have h := P.bounded_neg7 hL.existence3 (P.sub_val_upperTail hL.valMul ha)
      convert h using 1
      rw [map_neg]; ring
    rw [hWitness, Valuation.map_neg]
    exact ha'
  mem_or_inv_mem' := by
    intro a
    by_cases h0 : a = 0
    · left
      subst h0
      exact ⟨P.upperTail_zero2 0, by simp [val_zero2 hL P]⟩
    by_cases h1 : P.OrderAtLeast3 0 a⁻¹
    · by_cases h2 : P.OrderAtLeast3 0 a
      · have hWitness : P.val a * P.val a⁻¹ = 1 := by
          rw [← P.val_mul50 hL.existence3 hL.dualSpan hL.valZero hL.valMul h2 h1, mul_inv_cancel₀ h0]
          simpa using P.valuation_algebraMap_eq_one3 hL.existence3 hL.dualSpan hL.valZero hL.valMul (1 : Ω)
        have hb : b (P.val a) * b (P.val a⁻¹) = 1 := by rw [← map_mul, hWitness, map_one]
        rcases le_total (b (P.val a)) 1 with h | h
        · exact Or.inl ⟨h2, h⟩
        · refine Or.inr ⟨h1, ?_⟩
          calc b (P.val a⁻¹) = 1 * b (P.val a⁻¹) := (one_mul _).symm
            _ ≤ b (P.val a) * b (P.val a⁻¹) := mul_le_mul_of_nonneg_right h zero_le
            _ = 1 := hb
      · right
        refine mem_of_inv_not_integral hL P b (inv_ne_zero h0) ?_
        rwa [inv_inv]
    · exact Or.inl (mem_of_inv_not_integral hL P b h0 h1)

end bounded_common_extension

theorem bounded_common_extension : CommonExtensionReduction := by
  unfold CommonExtensionReduction PlaceValuationCompatibility forAllCurveSubfields ForAllFieldTowers
  intro hB L Ω K _ _ _ _ _ t x ht hx F _ _ _ _ _ P b
  obtain ⟨hL, -⟩ := hB
  let A := bounded_common_extension.ring hL P b.1
  let f := algebraMap F K
  obtain ⟨V, hV⟩ := (LocalSubring.map f A.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have hMapMem : ∀ a ∈ A, f a ∈ V := fun a ha => hle (Subring.mem_map.2 ⟨a, ha, rfl⟩)
  refine ⟨V, ?_, ?_⟩
  · intro c hc
    have hAlgMapMem : algebraMap Ω F c ∈ A := by
      refine ⟨P.ordGe_zero_algebraMap hL.valZero c, ?_⟩
      rw [P.valuation_algebraMap_eq_one3 hL.existence3 hL.dualSpan hL.valZero hL.valMul]
      exact hc
    rw [IsScalarTower.algebraMap_apply Ω F K]
    exact hMapMem _ hAlgMapMem
  · intro a
    constructor
    · intro ha
      by_contra hna
      change a ∉ A at hna
      have a0 : a ≠ 0 := fun h => hna (h ▸ A.zero_mem)
      have hi : a⁻¹ ∈ A := (A.mem_or_inv_mem a).resolve_left hna
      let y : (LocalSubring.map f A.toLocalSubring).toSubring :=
        ⟨f a⁻¹, Subring.mem_map.2 ⟨_, hi, rfl⟩⟩
      have hfaNeZero : f a ≠ 0 := (map_ne_zero f).2 a0
      have hu : IsUnit (Subring.inclusion hle y) := by
        refine IsUnit.of_mul_eq_one ⟨f a, ha⟩ (Subtype.ext ?_)
        change f a⁻¹ * f a = 1
        rw [map_inv₀, inv_mul_cancel₀ hfaNeZero]
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (hloc.map_nonunit y hu)
      obtain ⟨c, hc, hcEq⟩ := Subring.mem_map.1 w.2
      have h1 : f (a⁻¹ * c) = f 1 := by
        rw [map_mul, hcEq, map_one]
        exact congrArg Subtype.val hw
      have h2 : a⁻¹ * c = 1 := f.injective h1
      have h3 : c = a := by
        rw [← mul_right_inj' (inv_ne_zero a0), h2, inv_mul_cancel₀ a0]
      exact hna (h3 ▸ hc)
    · intro ha
      exact hMapMem a ha

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
