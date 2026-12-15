/- Reading edition
Defines when a function is regular at a place with a prescribed residue value, and shows
this is preserved by sums, products, powers, inverses and derivations with order bounds.
-/

import P.SurfaceInequalities.F.FrameAndSpecializationLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def HasWitness (y : Place5 k K) (a : K) (c : k) : Prop := y.OrderAtLeast3 0 a ∧ y.val a = c

variable [IsCurveFunctionField k K] (cl : FunctionFieldInputs) {y : Place5 k K} {a a' : K} {c c' : k}
include cl

theorem mem_section_space_iff_forall_places {X : Frame k K} {w : ℕ} : a ∈ X.R w 0 ↔ ∀ y : Place5 k K, y.OrderAtLeast3 (-(w * X.K y)) a := by
  rw [Frame.R, cl.spaceMono]
  simp

theorem HasWitness.const (c : k) : HasWitness y (algebraMap k K c) c :=
  ⟨y.ordGe_zero_algebraMap cl.valZero c, y.valuation_algebraMap_eq_one3 cl.existence3 cl.dualSpan cl.valZero cl.valMul c⟩

theorem HasWitness.add (h : HasWitness y a c) (h' : HasWitness y a' c') : HasWitness y (a + a') (c + c') :=
  ⟨cl.dualSpan k K y 0 _ _ h.1 h'.1, by rw [y.val_add16 cl.existence3 cl.dualSpan cl.valZero cl.valMul h.1 h'.1, h.2, h'.2]⟩

theorem HasWitness.mul (h : HasWitness y a c) (h' : HasWitness y a' c') : HasWitness y (a * a') (c * c') :=
  ⟨by simpa using y.bounded_mul67 cl.existence3 h.1 h'.1,
    by rw [y.val_mul50 cl.existence3 cl.dualSpan cl.valZero cl.valMul h.1 h'.1, h.2, h'.2]⟩

theorem HasWitness.smul (h : HasWitness y a c) (e : k) : HasWitness y (e • a) (e * c) := by
  rw [Algebra.smul_def]
  exact (HasWitness.const cl e).mul cl h

theorem HasWitness.neg2 (h : HasWitness y a c) : HasWitness y (-a) (-c) := by simpa using h.smul cl (-1)

theorem HasWitness.sub2 (h : HasWitness y a c) (h' : HasWitness y a' c') : HasWitness y (a - a') (c - c') := by
  simpa [sub_eq_add_neg] using h.add cl (h'.neg2 cl)

theorem HasWitness.sum2 {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, HasWitness y (f i) (g i)) :
    HasWitness y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using HasWitness.const cl (y := y) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add cl (ih fun j hj => h j (by simp [hj]))

theorem HasWitness.abelianProd {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, HasWitness y (f i) (g i)) :
    HasWitness y (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using HasWitness.const cl (y := y) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul cl (ih fun j hj => h j (by simp [hj]))

theorem HasWitness.pow (h : HasWitness y a c) (n : ℕ) : HasWitness y (a ^ n) (c ^ n) := by
  simpa using HasWitness.abelianProd cl (Finset.range n) fun _ _ => h

theorem HasWitness.eqOfLe (h : y.OrderAtLeast3 1 (a - algebraMap k K c)) : HasWitness y a c :=
  ⟨by simpa using cl.dualSpan k K y 0 _ _ (y.bounded_mono232 zero_le_one h) (y.ordGe_zero_algebraMap cl.valZero c),
    y.val_eq_measure cl.existence3 cl.dualSpan cl.valZero cl.valMul h⟩

theorem HasWitness.OrderAtLeast3 (h : HasWitness y a c) : y.OrderAtLeast3 1 (a - algebraMap k K c) := h.2 ▸ cl.valMul k K y a h.1

theorem HasWitness.inv2 (h : HasWitness y a c) (hc : c ≠ 0) : HasWitness y a⁻¹ c⁻¹ := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hc (h.2.symm.trans (by simpa using (HasWitness.const cl (y := y) 0).2))
  have h0 : y.OrderAtLeast3 0 a⁻¹ := by
    rw [y.upperTail_iff_of_ne_zero (inv_ne_zero ha), y.valuation_order_inv cl.existence3 ha]
    by_contra h1
    exact hc (h.2.symm.trans (HasWitness.eqOfLe cl (by simpa using (y.upperTail_iff_of_ne_zero ha).mpr (by omega))).2)
  have h1 := (h.mul cl ⟨h0, rfl⟩).2
  rw [mul_inv_cancel₀ ha, show y.val (1 : K) = 1 by simpa using (HasWitness.const cl (y := y) 1).2] at h1
  exact ⟨h0, eq_inv_of_mul_eq_one_right h1.symm⟩

theorem HasWitness.exists_prime_valuation_of_not_integral (h : ¬y.OrderAtLeast3 0 a) : HasWitness y a⁻¹ 0 := by
  have ha : a ≠ 0 := fun e => h (.inl e)
  rw [y.upperTail_iff_of_ne_zero ha] at h
  exact HasWitness.eqOfLe cl (by simpa using (y.upperTail_iff_of_ne_zero (inv_ne_zero ha)).mpr (by rw [y.valuation_order_inv cl.existence3 ha]; omega))

theorem order_pow20 {n : ℤ} (h : y.OrderAtLeast3 n a) (m : ℕ) : y.OrderAtLeast3 (m * n) (a ^ m) := by
  induction m with
  | zero => simpa using y.ordGe_zero_algebraMap cl.valZero 1
  | succ m ih => simpa [pow_succ, add_mul] using y.bounded_mul67 cl.existence3 ih h

theorem HasWitness.exists_conjugating {X : Frame k K} (h : HasWitness y X.x c) {s : ℕ} (b : Fin s → k) : HasWitness y (exists_conjugating X b) (∏ i, (c - b i)) :=
  HasWitness.abelianProd cl _ fun i _ => h.sub2 cl (.const cl (b i))

theorem derivation_order_bound (X : Frame k K) (h : y.OrderAtLeast3 0 a) : y.OrderAtLeast3 (-X.K y) (X.D a) := by
  have hz := y.order_uniformizer cl.valNeZero
  obtain ⟨h1, h2⟩ := X.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 y hz
  have h3 := (cl.latticeFrame k K y y.uniformizer5 (((X.D y.uniformizer5)⁻¹ • X.D).restrictScalars ℤ) 0 hz (by simp)).1.mpr
    (by simp [h1]) a ((cl.hMemIff k K y a).mpr h)
  have h4 := y.bounded_mul67 cl.existence3 ((y.upperTail_iff_of_ne_zero h1).mpr le_rfl) ((cl.hMemIff k K y _).mp h3)
  simpa [h1, h2] using h4

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
