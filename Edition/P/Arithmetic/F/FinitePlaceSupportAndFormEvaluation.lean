/- Reading edition
Shows that finitely many nonzero coordinates differ from unit absolute value at only
finitely many finite places and bounds homogeneous evaluations there.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements

noncomputable section

namespace ArithmeticCore.TangentBounds.ProjectiveTangentHeight

open NumberField MvPolynomial

variable {ι F : Type} [Field F] [NumberField F]

theorem finite_places_nonunit_support {T : Type} [Finite T] (s : T → F) :
    {w : FinitePlace F | ∃ l, s l ≠ 0 ∧ w (s l) ≠ 1}.Finite := by
  have e : {w : FinitePlace F | ∃ l, s l ≠ 0 ∧ w (s l) ≠ 1} =
      ⋃ l, {w : FinitePlace F | s l ≠ 0 ∧ w (s l) ≠ 1} := by
    ext w
    simp
  rw [e]
  refine Set.finite_iUnion fun l => ?_
  by_cases h : s l = 0
  · simp [h]
  · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport h) fun w hw => hw.2

theorem finite_place_aeval_homogeneous_le [Fintype ι] (w : FinitePlace F) {e : ℕ} {p : MvPolynomial ι ℤ}
    (hp : p.IsHomogeneous e) (y : ι → F) (b : ι) (hb : ∀ a, w (y a) ≤ w (y b)) :
    w (aeval y p) ≤ w (y b) ^ e := by
  haveI : Nonempty ι := ⟨b⟩
  have hna : IsNonarchimedean w.1 := fun x z => FinitePlace.add_le w x z
  have h := hna.eval_mvPolynomial_le (hp.map (Int.castRingHom F)) y
  have h1 : (⨆ s : (map (Int.castRingHom F) p).support, w.1 ((map (Int.castRingHom F) p).coeff s)) ≤ 1 :=
    Real.iSup_le (fun s => by
      rw [coeff_map, eq_intCast]
      exact hna.apply_intCast_le_one (by simp) (by simp) fun a => by simp) zero_le_one
  have h2 : (⨆ i, w.1 (y i)) = w (y b) :=
    le_antisymm (ciSup_le hb) (le_ciSup (f := fun i => w.1 (y i)) (Finite.bddAbove_range _) b)
  rw [show aeval y p = eval y (map (Int.castRingHom F) p) by rw [eval_map, aeval_def, algebraMap_int_eq]]
  refine h.trans ?_
  rw [h2]
  calc _ ≤ 1 * w (y b) ^ e := mul_le_mul_of_nonneg_right h1 (pow_nonneg (apply_nonneg w _) e)
    _ = _ := one_mul _

end ArithmeticCore.TangentBounds.ProjectiveTangentHeight
