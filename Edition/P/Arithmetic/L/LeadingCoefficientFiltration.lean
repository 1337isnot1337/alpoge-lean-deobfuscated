/- Reading edition
Studies leading Laurent coefficients at a place for pluricanonical Riemann–Roch spaces,
showing linearity, existence of nonvanishing coefficients under a degree bound, and
multiplicativity under products and powers.
-/

import P.Arithmetic.H.HeightInequalityFramework
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Height

open Module Conjugation
open scoped NNReal Classical

namespace LeadingCoefficient

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem mem_section_space_iff (hC : FunctionFieldInputs) (X : Frame Ω F) (n : ℤ) (D : Divisor2 Ω F) (q : F) :
    q ∈ X.R n D ↔ ∀ P : Place5 Ω F, P.OrderAtLeast3 (-(n * X.K P) - D P) q := by
  unfold Frame.R
  rw [hC.spaceMono Ω F]
  refine forall_congr' fun P => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [neg_add, sub_eq_add_neg]

omit [IsCurveFunctionField Ω F] in
theorem upperTail_congr {P : Place5 Ω F} {a a' : ℤ} {q : F} (h : a = a') : P.OrderAtLeast3 a q ↔ P.OrderAtLeast3 a' q := by
  rw [h]

theorem mem_R_add_single_iff_leading_zero (hC : FunctionFieldInputs) (hFrameFacts : LaurentExpansionAxioms) (X : Frame Ω F) (x : Place5 Ω F) (n : ℤ)
    (E : Divisor2 Ω F) (q : F) :
    q ∈ X.R n (-(E + Finsupp.single x 1)) ↔ q ∈ X.R n (-E) ∧ differentialCoeff X n x.uniformizer5 x (E x) q = 0 := by
  have hz := x.order_uniformizer hC.valNeZero
  obtain ⟨-, -, -, -, h5, -, -, -, hOrderIff2, -⟩ := hFrameFacts Ω F X x x.uniformizer5 hz
  have hx : x.OrderAtLeast3 (-(n * X.K x) - (-(E + Finsupp.single x 1) : Divisor2 Ω F) x) q ↔
      x.OrderAtLeast3 (E x) (q / X.D x.uniformizer5 ^ n) ∧ differentialCoeff X n x.uniformizer5 x (E x) q = 0 := by
    rw [upperTail_congr (a' := (E x + 1) - n * X.K x) (by simp; ring), hOrderIff2, h5, h5]
    unfold differentialCoeff
    constructor
    · intro h
      exact ⟨fun l hl => h l (by omega), h (E x) (by omega)⟩
    · rintro ⟨h, h'⟩ l hl
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
      · exact h l hl
      · exact h'
  rw [mem_section_space_iff hC, mem_section_space_iff hC]
  constructor
  · intro h
    refine ⟨fun P => ?_, (hx.mp (h x)).2⟩
    by_cases hP : P = x
    · subst hP
      rw [upperTail_congr (a' := E P - n * X.K P) (by simp; ring), hOrderIff2]
      exact (hx.mp (h P)).1
    · have := h P
      rwa [upperTail_congr (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])] at this
  · rintro ⟨h, h'⟩ P
    by_cases hP : P = x
    · subst hP
      refine hx.mpr ⟨?_, h'⟩
      have := h P
      rwa [upperTail_congr (a' := E P - n * X.K P) (by simp; ring), hOrderIff2] at this
    · have := h P
      rwa [upperTail_congr (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])]

theorem R_neg_le_R_zero (hC : FunctionFieldInputs) (X : Frame Ω F) (n : ℤ) {E : Divisor2 Ω F} (hE : 0 ≤ E) :
    X.R n (-E) ≤ X.R n 0 := by
  intro q hq
  rw [mem_section_space_iff hC] at hq ⊢
  intro P
  have h1 := Finsupp.le_def.mp hE P
  exact P.bounded_mono232 (by simp at h1 ⊢; omega) (hq P)

theorem exists_linear_leading_coeff (hC : FunctionFieldInputs) (hFrameFacts : LaurentExpansionAxioms) (X : Frame Ω F) (x : Place5 Ω F) (n i : ℤ) :
    ∃ l : F →ₗ[Ω] Ω, ∀ q, l q = differentialCoeff X n x.uniformizer5 x i q := by
  obtain ⟨h1, h2, -⟩ := hFrameFacts Ω F X x x.uniformizer5 (x.order_uniformizer hC.valNeZero)
  refine ⟨{ toFun := fun q => differentialCoeff X n x.uniformizer5 x i q, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro a a'
    simp only [differentialCoeff, add_div]
    exact h1 _ _ _
  · intro c a
    simp only [differentialCoeff, smul_div_assoc, RingHom.id_apply]
    exact h2 _ _ _

theorem exists_leading_coeff_ne_zero (hC : FunctionFieldInputs) (hFrameFacts : LaurentExpansionAxioms) (X : Frame Ω F) (x : Place5 Ω F) (n : ℤ)
    (E : Divisor2 Ω F) (hGenusLe4 : 2 * (genus2 Ω F : ℤ) ≤ (n • X.K + -E).indexWeight) :
    ∃ u ∈ X.R n (-E), differentialCoeff X n x.uniformizer5 x (E x) u ≠ 0 := by
  by_contra hNonzero
  push Not at hNonzero
  have hnb := hC.weightSpec2 Ω F (n • X.K + -E) x hGenusLe4
  have heq : X.R n (-(E + Finsupp.single x 1)) = X.R n (-E) := by
    apply le_antisymm
    · intro q hq
      exact ((mem_R_add_single_iff_leading_zero hC hFrameFacts X x n E q).mp hq).1
    · intro q hq
      exact (mem_R_add_single_iff_leading_zero hC hFrameFacts X x n E q).mpr ⟨hq, hNonzero q hq⟩
  have hd : n • X.K + -E - Finsupp.single x 1 = n • X.K + -(E + Finsupp.single x 1) := by
    rw [neg_add, ← add_assoc, sub_eq_add_neg]
  unfold Frame.R at heq
  rw [hd, heq] at hnb
  omega

theorem mul_mem_and_leading_coeff_mul (hC : FunctionFieldInputs) (hFrameFacts : LaurentExpansionAxioms) (X : Frame Ω F) (x : Place5 Ω F) {m : ℤ}
    {E : Divisor2 Ω F} {u s : F} (hu : u ∈ X.R m (-E)) (hs : s ∈ X.R 3 0) :
    u * s ∈ X.R (m + 3) (-E) ∧
      differentialCoeff X (m + 3) x.uniformizer5 x (E x) (u * s) = differentialCoeff X m x.uniformizer5 x (E x) u * differentialCoeff X 3 x.uniformizer5 x 0 s := by
  have hz := x.order_uniformizer hC.valNeZero
  obtain ⟨-, -, -, -, -, -, -, hzProp, hOrderIff2, -⟩ := hFrameFacts Ω F X x x.uniformizer5 hz
  have hD := X.derivation_ne_zero_of_order_one3 hC.valZero hC.valMul2 hC.valInv x hz
  rw [mem_section_space_iff hC] at hu hs
  refine ⟨?_, ?_⟩
  · rw [mem_section_space_iff hC]
    intro P
    have := P.bounded_mul67 hC.existence3 (hu P) (hs P)
    exact (upperTail_congr (by simp; ring)).mp this
  · have hu' : x.OrderAtLeast3 (E x) (u / X.D x.uniformizer5 ^ m) :=
      (hOrderIff2 m (E x) u).mp ((upperTail_congr (by simp; ring)).mp (hu x))
    have hs' : x.OrderAtLeast3 0 (s / X.D x.uniformizer5 ^ (3 : ℤ)) :=
      (hOrderIff2 3 0 s).mp ((upperTail_congr (by simp)).mp (hs x))
    have := hzProp (E x) 0 _ _ hu' hs'
    rw [add_zero, div_mul_div_comm, ← zpow_add₀ hD] at this
    exact this

theorem jet_and_norm_mul_pow (hC : FunctionFieldInputs) (hFrameFacts : LaurentExpansionAxioms) (X : Frame Ω F) (x : Place5 Ω F) (ν : ℤ → F → ℝ≥0)
    (hν : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, ∀ q' ∈ X.R 3 0, ν (n + 3) (q * q') ≤ ν n q * ν 3 q')
    {m : ℤ} (hm : 2 ≤ m) {E : Divisor2 Ω F} (hE : 0 ≤ E) {u s : F} (hu : u ∈ X.R m (-E))
    (hs : s ∈ X.R 3 0) (j : ℕ) :
    u * s ^ j ∈ X.R (m + 3 * j) (-E) ∧
      differentialCoeff X (m + 3 * j) x.uniformizer5 x (E x) (u * s ^ j) = differentialCoeff X m x.uniformizer5 x (E x) u * differentialCoeff X 3 x.uniformizer5 x 0 s ^ j ∧
      ν (m + 3 * j) (u * s ^ j) ≤ ν m u * ν 3 s ^ j := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨hMulMem, hLeadingCoeff⟩ := mul_mem_and_leading_coeff_mul hC hFrameFacts X x h1 hs
    have e1 : m + 3 * ((j + 1 : ℕ) : ℤ) = m + 3 * j + 3 := by push_cast; ring
    rw [e1, pow_succ, ← mul_assoc]
    refine ⟨hMulMem, by rw [hLeadingCoeff, h2, pow_succ, mul_assoc], ?_⟩
    calc ν (m + 3 * j + 3) (u * s ^ j * s) ≤ ν (m + 3 * j) (u * s ^ j) * ν 3 s :=
          hν _ (by omega) _ (R_neg_le_R_zero hC X _ hE h1) _ hs
      _ ≤ ν m u * ν 3 s ^ j * ν 3 s := mul_le_mul_of_nonneg_right h3 zero_le
      _ = ν m u * ν 3 s ^ (j + 1) := by rw [pow_succ, mul_assoc]

end LeadingCoefficient

end ArithmeticCore.ValuedFunctionFields.Height
