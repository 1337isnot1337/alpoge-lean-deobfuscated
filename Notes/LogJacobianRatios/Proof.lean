import Mathlib

/-!
# A change of columns scales every logarithmic Jacobian by the same factor

The determinant argument needs only the values of the operators at the displayed
coordinates. No product rule, independence or characteristic assumption enters.
-/

noncomputable section
namespace LogJacobianRatios

variable {K L : Type} [Field K] [Field L] {I : Type} [Fintype I] [DecidableEq I]

-- Project 01 · P.M77983 · lines 15–16 · adapted
/-- Rows index functions, columns index operators. -/
def logDet (D : I → K → K) (u : I → K) : K :=
  (Matrix.of fun i j => D j (u i) / u i).det

variable (ι : K →+* L) {n : ℕ} (e : I ≃ Fin n)
  (D : Fin n → K → K) (E : I → L → L) (M : I → Fin n → L)

/-- Test the change rule only at the entries of a tuple. -/
def agreesOn {α : Type} (t : α → K) : Prop :=
  ∀ k i, E k (ι (t i)) = ∑ j, M k j * ι (D j (t i))

-- Project 01 · P.M09180 · lines 123–136 · adapted
/-- Reindexing both axes preserves the old determinant. The new columns
are combinations of the old columns, so the coefficient matrix goes on the right. -/
theorem scale (u : Fin n → K) (hu : agreesOn ι D E M u) :
    logDet E (ι ∘ u ∘ e) = (Matrix.of fun i k => M k (e i)).det * ι (logDet D u) := by
  let A := Matrix.of fun i j => D j (u i) / u i
  have factor : (Matrix.of fun i k => E k (ι (u (e i))) / ι (u (e i))) =
      (A.map ι).submatrix e e * Matrix.of fun i k => M k (e i) := by
    ext i k
    simp only [A, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.map_apply, hu k (e i), map_div₀, Finset.sum_div]
    exact (Fintype.sum_equiv e _ _ fun _ => by ring).symm
  unfold logDet
  simp only [Function.comp_apply]
  rw [factor, Matrix.det_mul, Matrix.det_submatrix_equiv_self, RingHom.map_det,
    RingHom.mapMatrix_apply, mul_comm]

-- Project 01 · P.M09180 · lines 138–151 · adapted
/-- Independent evaluations on any finite test family certify that the
change matrix has independent columns. The test family may differ from u. -/
theorem scale_ne_zero {β : Type} [Fintype β] (t : β → K) (ht : agreesOn ι D E M t)
    (hind : LinearIndependent L fun k i => E k (ι (t i))) :
    (Matrix.of fun i k => M k (e i)).det ≠ 0 := by
  let A := Matrix.of fun l i => ι (D (e i) (t l))
  let B := Matrix.of fun i k => M k (e i)
  have images : A.mulVecLin ∘ B.col = fun k i => E k (ι (t i)) := by
    funext k i
    simp only [A, B, Function.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Matrix.col_apply, Matrix.of_apply, ht k i]
    exact Fintype.sum_equiv e _ _ fun _ => mul_comm _ _
  rw [← images] at hind
  have independent : LinearIndependent L B.col := LinearIndependent.of_comp A.mulVecLin hind
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp independent)).ne_zero

/-- A comparison without division remains true even when the new columns collapse. -/
theorem cross (u v : Fin n → K) (hu : agreesOn ι D E M u) (hv : agreesOn ι D E M v) :
    logDet E (ι ∘ u ∘ e) * ι (logDet D v) =
      ι (logDet D u) * logDet E (ι ∘ v ∘ e) := by
  rw [scale ι e D E M u hu, scale ι e D E M v hv]
  ring

/-- One nonzero reference determinant on the target side suffices for cancellation. -/
theorem ratio (u v : Fin n → K) (hu : agreesOn ι D E M u) (hv : agreesOn ι D E M v)
    (hne : logDet E (ι ∘ v ∘ e) ≠ 0) :
    logDet E (ι ∘ u ∘ e) / logDet E (ι ∘ v ∘ e) = ι (logDet D u / logDet D v) := by
  rw [scale ι e D E M v hv] at hne
  rw [scale ι e D E M u hu, scale ι e D E M v hv,
    mul_div_mul_left _ _ (left_ne_zero_of_mul hne), map_div₀]

end LogJacobianRatios
