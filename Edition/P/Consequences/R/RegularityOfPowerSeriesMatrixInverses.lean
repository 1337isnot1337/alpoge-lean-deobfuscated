/- Reading edition
Proves regularity of finite sums, determinants and inverse matrix entries when the
original entries are regular and the determinant has nonzero constant coefficient.
-/

module
public import P.Consequences.R.RegularPowerSeriesSubalgebra

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem IsRegularFraction.sum2 {m : Type} (s : Finset m) {f : m → MvPowerSeries T F}
    (hf : ∀ i ∈ s, IsRegularFraction x w (f i)) : IsRegularFraction x w (∑ i ∈ s, f i) :=
  Subalgebra.sum_mem (regularSubalgebra x w) hf

variable {m : Type} [Fintype m] [DecidableEq m] {M : Matrix m m (MvPowerSeries T F)}

private theorem exists_matrix_over_regular_subalgebra (hM : ∀ i j, IsRegularFraction x w (M i j)) :
    ∃ N : Matrix m m (regularSubalgebra x w),
      (regularSubalgebra x w).val.toRingHom.mapMatrix N = M :=
  ⟨fun i j => ⟨M i j, hM i j⟩, rfl⟩

theorem IsRegularFraction.det (hM : ∀ i j, IsRegularFraction x w (M i j)) : IsRegularFraction x w M.det := by
  obtain ⟨N, rfl⟩ := exists_matrix_over_regular_subalgebra hM
  rw [← RingHom.map_det]
  exact N.det.2

theorem is_unit_det_of_constant_coeff_ne_zero (h : MvPowerSeries.constantCoeff M.det ≠ 0) :
    IsUnit M.det :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

theorem IsRegularFraction.inv_entry (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hM : ∀ i j, IsRegularFraction x w (M i j)) (h : MvPowerSeries.constantCoeff M.det ≠ 0) (i j : m) :
    IsRegularFraction x w (M⁻¹ i j) := by
  have hinv : Ring.inverse M.det = M.det⁻¹ := by
    rw [← mul_one (Ring.inverse M.det), ← MvPowerSeries.mul_inv_cancel _ h, ← mul_assoc,
      Ring.inverse_mul_cancel _ (is_unit_det_of_constant_coeff_ne_zero h), one_mul]
  have hadj : IsRegularFraction x w (M.adjugate i j) := by
    obtain ⟨N, rfl⟩ := exists_matrix_over_regular_subalgebra hM
    rw [← RingHom.map_adjugate]
    exact (N.adjugate i j).2
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hinv]
  exact ((IsRegularFraction.det hM).inv2 hw0 h).mul hadj

end ArithmeticResults.GeneratedCotangent2
