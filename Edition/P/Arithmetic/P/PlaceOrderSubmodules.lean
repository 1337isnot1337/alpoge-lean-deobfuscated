/- Reading edition
Defines the submodule of elements with order at least n at a place, proves ultrametric
order behavior of sums, evaluates constant expansions, and finds sections avoiding a
subspace with prescribed orders.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.PlaceOrders2

open Module
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

def upperTailSubmodule (hL : FunctionFieldInputs) (P : Place5 k F) (n : ℤ) : Submodule k F where
  carrier := {f | P.OrderAtLeast3 n f}
  add_mem' ha hb := hL.dualSpan k F P n _ _ ha hb
  zero_mem' := P.upperTail_zero2 n
  smul_mem' c f hf := by
    rw [Algebra.smul_def]
    simpa using P.bounded_mul67 hL.existence3 (P.ordGe_zero_algebraMap hL.valZero c) hf

theorem mem_upperTailSubmodule (hL : FunctionFieldInputs) (P : Place5 k F) (n : ℤ) (f : F) :
    f ∈ upperTailSubmodule hL P n ↔ P.OrderAtLeast3 n f := Iff.rfl

theorem order_add_of_higher (hL : FunctionFieldInputs) (P : Place5 k F) {n : ℤ} {a b : F} (ha0 : a ≠ 0)
    (ha : P.order3 a = n) (hb : P.OrderAtLeast3 (n + 1) b) : a + b ≠ 0 ∧ P.order3 (a + b) = n := by
  have hsum : P.OrderAtLeast3 n (a + b) :=
    hL.dualSpan k F P n _ _ (Or.inr ha.ge) (P.bounded_mono232 (by omega) hb)
  have hNonzero : a + b ≠ 0 := by
    intro h
    have hab : a = -b := eq_neg_of_add_eq_zero_left h
    rcases P.bounded_neg7 hL.existence3 hb with h1 | h1
    · exact ha0 (hab.trans h1)
    · rw [← hab] at h1
      omega
  refine ⟨hNonzero, ?_⟩
  rcases hsum with h | h
  · exact absurd h hNonzero
  by_contra hlt
  have h2 : P.OrderAtLeast3 (n + 1) (a + b) := Or.inr (by omega)
  have h3 : P.OrderAtLeast3 (n + 1) a := by simpa using P.bounded_sub8 hL.existence3 hL.dualSpan h2 hb
  rcases h3 with h3 | h3
  · exact ha0 h3
  · omega

theorem scalar_descends_algebraMap (hL : FunctionFieldInputs) (P : Place5 k F) {z : F} (hz : P.order3 z = 1) (a : k) (i : ℤ) :
    P.laurentCoeff z i (algebraMap k F a) = if i = 0 then a else 0 := by
  have hmem : i ∈ Finset.Ico (min i 0) (max i 0 + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  refine (hL.latticeSpec k F P z (algebraMap k F a) 0 (min i 0) (max i 0 + 1)
    (fun j => if j = 0 then a else 0) hz (P.upperTail_zero2 0) (by omega) ?_).2 i hmem
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h0
    exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h0

theorem order_eq_one_of_frame (hL : FunctionFieldInputs) (Φ : Frame k F) (P : Place5 k F) {g : F} (hg : g ≠ 0)
    (hD : Φ.D g = 1) (h1 : 1 ≤ P.order3 g) (hK : Φ.K P = 0) : P.order3 g = 1 := by
  have : CharZero k := IsCurveFunctionField.charZero3 (k := k) (F := F)
  have hz := P.order_uniformizer hL.valNeZero
  obtain ⟨hDz, hOrderEq⟩ := Φ.canonical_order_eq_neg_order_deriv hL.valZero hL.valMul2 hL.valInv hL.valSub2 P hz
  have hJointZero : P.order3 (Φ.D P.uniformizer5) = 0 := by omega
  have hE := (hL.latticeFrame k F P P.uniformizer5 (Φ.D.restrictScalars ℤ) 0 hz
    (by intro c; simp)).2 g (P.order3 g - 1)
  simp only [Derivation.coe_restrictScalars, hD, hJointZero, Derivation.zero_apply, zero_add] at hE
  have hArith : P.order3 g - 1 + 1 - P.order3 g = 0 := by ring
  rw [hArith, Finset.Icc_self, Finset.sum_singleton, ← map_one (algebraMap k F),
    scalar_descends_algebraMap hL P hz] at hE
  have hm : P.order3 g - 1 - 0 + 1 = P.order3 g := by ring
  rw [hm] at hE
  by_contra hNonzero
  have hne' : P.order3 g - 1 ≠ 0 := by omega
  simp only [hne', ↓reduceIte] at hE
  have hc1 := (hL.latticeWitness k F P P.uniformizer5 (Φ.D P.uniformizer5) hz hDz).2
  rw [hJointZero] at hc1
  have hJointSpec := (hL.latticeWitness k F P P.uniformizer5 g hz hg).2
  have hc3 : ((P.order3 g : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hc1 hc3) hJointSpec hE.symm

theorem exists_section_outside_with_prescribed_orders (hL : FunctionFieldInputs) {U : Submodule k F} {E : Divisor2 k F} (hU : IsBasePointFree U E)
    (S : Finset (Place5 k F)) (V : Submodule k F) (hV : ¬ U ≤ V) :
    ∃ u ∈ U, u ∉ V ∧ ∀ P ∈ S, P.order3 u = -E P := by
  have : IsAlgClosed k := IsCurveFunctionField.isAlgClosed2 (k := k) (F := F)
  let p : Option S → Submodule k U := fun o => match o with
    | none => V.comap U.subtype
    | some P => (upperTailSubmodule hL P.1 (-E P.1 + 1)).comap U.subtype
  have hp : ∀ o, p o ≠ ⊤ := by
    intro o
    cases o with
    | none =>
      intro h
      apply hV
      intro u hu
      have hmem : (⟨u, hu⟩ : U) ∈ p none := h ▸ Submodule.mem_top
      simpa [p] using hmem
    | some P =>
      intro h
      obtain ⟨u, hu, hu0, huSpec⟩ := hU.2 P.1
      have hmem : (⟨u, hu⟩ : U) ∈ p (some P) := h ▸ Submodule.mem_top
      simp only [p, Submodule.mem_comap, Submodule.subtype_apply, mem_upperTailSubmodule] at hmem
      rcases hmem with h0 | h0
      · exact hu0 h0
      · omega
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x.1, x.2, fun h => hx none (by simpa [p] using h), fun P hP => ?_⟩
  have h1 := hx (some ⟨P, hP⟩)
  have h2 : P.OrderAtLeast3 (-E P) x.1 := (hL.spaceMono k F E x.1).1 (hU.1 x.2) P
  simp only [p, Submodule.mem_comap, Submodule.subtype_apply, mem_upperTailSubmodule, Place5.OrderAtLeast3,
    not_or, not_le] at h1
  rcases h2 with h2 | h2
  · exact absurd h2 h1.1
  · omega

end ArithmeticCore.ValuedFunctionFields.Pair.PlaceOrders2
