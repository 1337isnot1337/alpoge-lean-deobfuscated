/- Reading edition
Bounds the height of a finite set by the sum of its singleton heights using pointwise
logarithmic estimates and linearity of the mean.
-/

import P.Arithmetic.D.DivisorsAndPluricanonicalVanishing

noncomputable section

namespace ArithmeticCore.CurveModuli.IsometryClass

open ValuedFunctionFields Conjugation Height curve2 IntermediateField Module
open scoped Classical NNReal

namespace HeightSubadditivity

variable {L Ω K : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem log_sup_eq_max_of_one_le {x y : ℝ≥0} (hx : 1 ≤ x) (hy : 1 ≤ y) : Real.log (x ⊔ y : ℝ≥0) = max (Real.log x) (Real.log y) := by
  have h : ∀ {x y : ℝ≥0}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun h1 h2 =>
    Real.log_le_log (by exact_mod_cast one_pos.trans_le h1) (by exact_mod_cast h2)
  rcases le_total x y with e | e
  · rw [sup_eq_right.2 e, max_eq_right (h hx e)]
  · rw [sup_eq_left.2 e, max_eq_left (h hy e)]

theorem log_one_sup_eq_max_neg_dim (x : ℝ≥0) : Real.log (1 ⊔ x : ℝ≥0) = max 0 (-size2 x) := by
  rw [size2, neg_neg]
  rcases le_total 1 x with e | e
  · rw [log_sup_eq_max_of_one_le le_rfl e]; simp
  · rw [sup_eq_left.2 e, max_eq_left (Real.log_nonpos x.coe_nonneg (by exact_mod_cast e))]; simp

theorem size_singleton (v : K → ℝ≥0) (a : K) : size v {a} = 1 ⊔ v a := by simp [size]

theorem finite_steps_log_one_sup (hM : MeanValueAxioms L t) (a : Ω) : IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => Real.log (1 ⊔ b.1 a : ℝ≥0) := by
  simp only [log_one_sup_eq_max_neg_dim]
  by_cases h : a = 0
  · simpa [h, neg_log_zero, Pi.zero_def] using hasFiniteDegreeSteps_zero (L := L) (t := t)
  · exact hM.map₂ (fun x _ => max 0 (-x)) _ _ (by simp) (hM.product a h).1 (hM.product a h).1

theorem log_size_has_finite_degree_steps_and_le_sum (hM : MeanValueAxioms L t) (i : K → Ω) (A : Finset K) :
    (IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => Real.log (size (fun a => b.1 (i a)) A)) ∧
      ∀ b : NormalizedPlace L t, Real.log (size (fun a => b.1 (i a)) A) ≤ ∑ a ∈ A, Real.log (1 ⊔ b.1 (i a) : ℝ≥0) := by
  induction A using Finset.induction_on with
  | empty => simpa [size, Pi.zero_def] using hasFiniteDegreeSteps_zero (L := L) (t := t)
  | insert a A ha ih =>
    have h1 : ∀ b : NormalizedPlace L t, Real.log (size (fun a => b.1 (i a)) (insert a A)) =
        max (Real.log (1 ⊔ b.1 (i a) : ℝ≥0)) (Real.log (size (fun a => b.1 (i a)) A)) := fun b => by
      rw [← log_sup_eq_max_of_one_le le_sup_left (show 1 ≤ size _ A from le_sup_left), size, size, Finset.sup_insert,
        sup_sup_distrib_left]
    simp only [h1]
    refine ⟨hM.map₂ max _ _ (by simp) (finite_steps_log_one_sup hM _) ih.1, fun b => ?_⟩
    have h2 : ∀ x : ℝ≥0, 0 ≤ Real.log (1 ⊔ x : ℝ≥0) := fun x => log_one_sup_eq_max_neg_dim x ▸ le_max_left _ _
    rw [Finset.sum_insert ha]
    exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => h2 _)) (le_add_of_nonneg_of_le (h2 _) (ih.2 b))

end HeightSubadditivity

open HeightSubadditivity in
theorem height_le_sum_singleton_heights : HeightSubadditivityOfInputs := by
  intro H L Ω K _ _ _ t ht i A
  have hM := H.degreeSub.mean L Ω t ht
  obtain ⟨h1, h2⟩ := hM.linear2.sum2 hM.both A _ fun a _ => finite_steps_log_one_sup hM (i a)
  simp only [CurveModuli.ht, size_singleton, id]
  rw [← h2]
  exact hM.linear2.mono hM.both (log_size_has_finite_degree_steps_and_le_sum hM i A).1 h1 fun b => by simpa only [Finset.sum_apply] using (log_size_has_finite_degree_steps_and_le_sum hM i A).2 b

end ArithmeticCore.CurveModuli.IsometryClass
