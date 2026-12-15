/- Reading edition
Proves by induction on the number of variables that the zero set of a nonzero complex
polynomial has Lebesgue measure zero.
-/

module

public import P.AbelianHeights.H.HeightAndThetaIdealStatements

namespace ArithmeticCore.AbelianHeights2

open MeasureTheory MvPolynomial

private lemma measurable_set_mv_polynomial_zeros {g : ℕ} (P : MvPolynomial (Fin g) ℂ) :
    MeasurableSet {z : Fin g → ℂ | eval z P = 0} :=
  (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const).measurableSet

private lemma volume_polynomial_zeros_eq_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    volume {y : ℂ | p.eval y = 0} = 0 :=
  (Polynomial.finite_setOfPred_isRoot hp).measure_zero _

private lemma cons_pi_fin_succ_above_zero {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (Fin.cons (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).1
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).2 : Fin (n + 1) → ℂ) = z := by
  simp [MeasurableEquiv.piFinSuccAbove]

private lemma volume_mv_polynomial_zeros_succ {n : ℕ}
    (ih : ∀ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 → volume {z : Fin n → ℂ | eval z Q = 0} = 0)
    (P : MvPolynomial (Fin (n + 1)) ℂ) (hP : P ≠ 0) :
    volume {z : Fin (n + 1) → ℂ | eval z P = 0} = 0 := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 with heDef2
  have he : MeasurePreserving e volume
      ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  set Q := finSuccEquiv ℂ n P with hQEq2
  have hQ : Q ≠ 0 := fun h => hP ((finSuccEquiv ℂ n).injective (h.trans (map_zero _).symm))
  have hlead : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  set S : Set (ℂ × (Fin n → ℂ)) := {p | (Q.map (eval p.2)).eval p.1 = 0} with hSDef
  have hpre : {z : Fin (n + 1) → ℂ | eval z P = 0} = e ⁻¹' S := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Q, ← eval_eq_eval_mv_eval', e,
      cons_pi_fin_succ_above_zero]
  have hS : MeasurableSet S :=
    e.measurableSet_preimage.mp (hpre ▸ measurable_set_mv_polynomial_zeros P)
  rw [hpre, he.measure_preimage_equiv, Measure.prod_apply_symm hS]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have hae : ∀ᵐ s ∂(volume : Measure (Fin n → ℂ)), eval s Q.leadingCoeff ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using ih _ hlead
  filter_upwards [hae] with s hs
  have hm : Q.map (eval s) ≠ 0 := by
    intro h
    apply hs
    have h' := congrArg (fun q => q.coeff Q.natDegree) h
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] using h'
  exact volume_polynomial_zeros_eq_zero hm

public theorem volume_mv_polynomial_zeros_eq_zero : polyZeroSetNull := by
  intro g
  induction g with
  | zero =>
    intro P hP
    have hempty : {z : Fin 0 → ℂ | eval z P = 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      apply hP
      apply MvPolynomial.funext
      intro x
      rw [Subsingleton.elim x z, hz, map_zero]
    rw [hempty, measure_empty]
  | succ n ih => exact volume_mv_polynomial_zeros_succ ih

end ArithmeticCore.AbelianHeights2
