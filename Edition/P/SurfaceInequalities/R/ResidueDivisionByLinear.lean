/- Reading edition
Computes residues of η divided by x − c at places, showing they vanish away from branch
points, equal scaled residues at branch points, and equal the value at new points c.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.ResidueDivisionByLinear

open ValuedFunctionFields
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]

theorem residue_sum_finset_eq_zero (hC : FunctionFieldInputs) (X : Frame k K) (f : K) (U : Finset (Place5 k K))
    (hU : ∀ P ∉ U, X.residue4 P f = 0) : ∑ P ∈ U, X.residue4 P f = 0 := by
  obtain ⟨S, hS0, hS⟩ := hC.normFull k K X f
  have h1 : ∑ P ∈ U, X.residue4 P f = ∑ P ∈ U ∪ S, X.residue4 P f :=
    Finset.sum_subset Finset.subset_union_left fun P _ hPNotMem => hU P hPNotMem
  have h2 : ∑ P ∈ S, X.residue4 P f = ∑ P ∈ U ∪ S, X.residue4 P f :=
    Finset.sum_subset Finset.subset_union_right fun P _ hPNotMemS => hS0 P hPNotMemS
  rw [h1, ← h2, hS]

theorem upperTail_of_mem_R2 (hC : FunctionFieldInputs) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (P : Place5 k K) :
    P.OrderAtLeast3 (-(2 * X.K P)) η := by
  have h := (hC.spaceMono k K _ η).mp hη P
  simpa using h

omit [IsCurveFunctionField k K] in
theorem sub_algebraMap_ne_zero {x : K} (hx : Transcendental k x) (c : k) : x - algebraMap k K c ≠ 0 :=
  sub_ne_zero.mpr fun h => hx (h ▸ isAlgebraic_algebraMap c)

variable (X : Frame k K) {s : ℕ} (b : Fin s → k)

def placesAbove2 (c : k) : Set (Place5 k K) := {y | y.OrderAtLeast3 1 (X.x - algebraMap k K c)}

theorem residue_eq_zero_off_marked_fibers (hC : FunctionFieldInputs) (hO : FrameOrderProperties) (hb : GoodReductionData X b) {η : K} (hη : η ∈ X.R 2 0)
    (P : Place5 k K) (hP : ∀ i, P ∉ placesAbove2 X (b i)) : X.residue4 P η = 0 := by
  obtain ⟨-, -, -, -, hSubSpec2⟩ := hO k K X s b hb
  apply hC.basisSpec k K X P η
  have hg := upperTail_of_mem_R2 hC X hη P
  by_cases h0 : P.OrderAtLeast3 0 X.x
  · have h1 := P.sub_val_upperTail_one hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have hK := ((hSubSpec2 P).2 _ h1).2.2.2.1 hc
    rw [hK] at hg ⊢
    simpa using hg
  · have hK := ((hSubSpec2 P).1 h0).1
    rw [hK] at hg ⊢
    exact P.bounded_mono232 (by norm_num) hg

theorem residue_div_linear_eq_zero (hC : FunctionFieldInputs) (hO : FrameOrderProperties) (hb : GoodReductionData X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (P : Place5 k K) (hPc : P ∉ placesAbove2 X c) (hP : ∀ i, P ∉ placesAbove2 X (b i)) :
    X.residue4 P (η / (X.x - algebraMap k K c)) = 0 := by
  obtain ⟨hTranscendental11, -, -, -, hSubSpec2⟩ := hO k K X s b hb
  have hx := sub_algebraMap_ne_zero hTranscendental11 c
  apply hC.basisSpec k K X P
  have hg := upperTail_of_mem_R2 hC X hη P
  rw [div_eq_mul_inv]
  by_cases h0 : P.OrderAtLeast3 0 X.x
  · have h1 := P.sub_val_upperTail_one hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have hcNeX : c ≠ P.val X.x := by
      rintro rfl
      exact hPc h1
    have hK := ((hSubSpec2 P).2 _ h1).2.2.2.1 hc
    have hz := ((hSubSpec2 P).2 _ h1).2.2.2.2 c hcNeX
    have hi := P.inv_upperTail_zero hC hx hz
    rw [hK] at hg ⊢
    have := P.bounded_mul67 hC.existence3 hg hi
    simpa using this
  · obtain ⟨hK, hz⟩ := (hSubSpec2 P).1 h0
    have hi : P.OrderAtLeast3 1 (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.valuation_order_inv hC.existence3 hx, hz c]; rfl)
    rw [hK] at hg ⊢
    exact P.bounded_mono232 (by norm_num) (P.bounded_mul67 hC.existence3 hg hi)

theorem residue_div_linear_at_branch (hC : FunctionFieldInputs) (hO : FrameOrderProperties) (hb : GoodReductionData X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (i : Fin s) (hci : c ≠ b i) (P : Place5 k K) (hP : P ∈ placesAbove2 X (b i)) :
    X.residue4 P (η / (X.x - algebraMap k K c)) = X.residue4 P η / (b i - c) := by
  obtain ⟨hTranscendental11, -, -, -, hSubSpec2⟩ := hO k K X s b hb
  have hx := sub_algebraMap_ne_zero hTranscendental11 c
  have hxd := sub_algebraMap_ne_zero hTranscendental11 (b i)
  have hdc : b i - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hci)
  have hcd : c - b i ≠ 0 := sub_ne_zero.mpr hci
  set g : K := (X.x - algebraMap k K c)⁻¹ * algebraMap k K (c - b i)⁻¹ with hgDef
  have heq : η / (X.x - algebraMap k K c) =
      algebraMap k K (b i - c)⁻¹ * η + η * (X.x - algebraMap k K (b i)) * g := by
    have hSubNe : algebraMap k K (b i) - algebraMap k K c ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hdc
    have hDiffNe : algebraMap k K c - algebraMap k K (b i) ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hcd
    rw [hgDef, map_inv₀, map_inv₀, map_sub, map_sub]
    field_simp
    ring
  have hP' : P.OrderAtLeast3 1 (X.x - algebraMap k K (b i)) := hP
  have hspec := (hSubSpec2 P).2 _ hP'
  have hK := hspec.2.2.1
  have hz := hspec.2.2.2.2 c hci
  have hg0 : P.OrderAtLeast3 0 g := by
    have := P.bounded_mul67 hC.existence3 (P.inv_upperTail_zero hC hx hz) (P.ordGe_zero_algebraMap hC.valZero (c - b i)⁻¹)
    rw [zero_add] at this
    exact this
  have hd : P.OrderAtLeast3 (X.K P + 1) (X.x - algebraMap k K (b i)) := Or.inr (by rw [hK]; omega)
  have hreg : X.residue4 P (η * (X.x - algebraMap k K (b i)) * g) = 0 := by
    apply hC.basisSpec k K X P
    have := P.bounded_mul67 hC.existence3 (P.bounded_mul67 hC.existence3 (upperTail_of_mem_R2 hC X hη P) hd) hg0
    exact P.bounded_mono232 (by omega) this
  have hBasisData := (hC.basisData3 k K X P (algebraMap k K (b i - c)⁻¹ * η)
    (η * (X.x - algebraMap k K (b i)) * g) 0).1
  have hBasisZero := (hC.basisData3 k K X P η 0 (b i - c)⁻¹).2
  rw [heq, hBasisData, hreg, hBasisZero, add_zero, div_eq_inv_mul]

theorem residue_div_linear_at_new_point (hC : FunctionFieldInputs) (hO : FrameOrderProperties) (hb : GoodReductionData X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (hc : c ∉ Set.range b) (P : Place5 k K) (hP : P ∈ placesAbove2 X c) :
    X.residue4 P (η / (X.x - algebraMap k K c)) = P.val η := by
  obtain ⟨hTranscendental11, -, -, -, hSubSpec2⟩ := hO k K X s b hb
  have hx := sub_algebraMap_ne_zero hTranscendental11 c
  have hP' : P.OrderAtLeast3 1 (X.x - algebraMap k K c) := hP
  have hspec := (hSubSpec2 P).2 _ hP'
  have hK0 := hspec.2.2.2.1 hc
  have hz : P.order3 (X.x - algebraMap k K c) = 1 := by
    have := hspec.2.2.1
    omega
  have hD : X.D (X.x - algebraMap k K c) = 1 := by
    rw [map_sub, X.hD, Derivation.map_algebraMap, sub_zero]
  have hTailQuot : P.OrderAtLeast3 (-(X.K P) - 1) (η / (X.x - algebraMap k K c)) := by
    have hg := upperTail_of_mem_R2 hC X hη P
    have hi : P.OrderAtLeast3 (-1) (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.valuation_order_inv hC.existence3 hx, hz])
    rw [hK0] at hg ⊢
    rw [div_eq_mul_inv]
    have := P.bounded_mul67 hC.existence3 hg hi
    simpa using this
  rw [hC.basisBound k K X P _ _ hz hTailQuot, hD, div_one, div_mul_cancel₀ _ hx]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val.ResidueDivisionByLinear
