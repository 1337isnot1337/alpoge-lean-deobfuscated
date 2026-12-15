/- Reading edition
Reduces the determinant one statement to minor identities, using product and ring map
behaviour of a weight that is one at index zero and a scalar elsewhere.
-/

module
public import P.AbelianHeights.P.PatchMorphismAndScalingStatements

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open SlotRelation

private theorem prod_firstOrScalar {A : Type} [CommRing A] (u : A) (g : ℕ) :
    ∏ i : Fin (g + 1), firstOrScalar u i = u ^ g := by
  simp [Fin.prod_univ_succ, firstOrScalar]

private theorem map_firstOrScalar {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A')
    (u : A) {g : ℕ} (i : Fin g) : f (firstOrScalar u i) = firstOrScalar (f u) i := by
  unfold firstOrScalar
  split_ifs <;> simp

theorem detOneReduction_holds : detOneReduction := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 hDSpec φ hg hR hφ
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hg.ne'
  have hMinorEq : ∀ E, φ.onBase (π.polynomial2.minor E) = π'.polynomial2.minor E := fun E => by
    rw [π.minorEq, π'.minorEq, hR]
  have hu : IsUnit (π'.polynomial2.minor π.base) := hMinorEq π.base ▸ π.minorUnit.map φ.onBase
  have hFApplied := (hF B' K _ _ _ _ π'.polynomial2 π'.injective).2.2.2 π.base π'.base
  have hDiagMatrixEq : Matrix.diagonal (fun b => algebraMap B' T'
      (π'.lossWeight b * π'.polynomial2.minor π.base)) * φ.matrix =
      (algebraMap B' T').mapMatrix
        (Matrix.of fun b i => π'.polynomial2.minor (Function.update π'.base b (π.base i))) *
        Matrix.diagonal fun i =>
          algebraMap B' T' (firstOrScalar (π'.polynomial2.minor π.base) i) := by
    ext b i
    have h := hφ.2.2 b i
    simp only [PolynomialFrameModel.weightedReplacementMinor, PolynomialFrameModel.lossWeight, map_mul, hMinorEq, map_firstOrScalar φ.onBase] at h
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, PolynomialFrameModel.lossWeight] using h
  have := congrArg (fun M => algebraMap B' T' (π'.polynomial2.minor π'.base) * M.det) hDiagMatrixEq
  simp only [Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, ← map_prod,
    Finset.prod_mul_distrib, ← map_mul, PolynomialFrameModel.lossWeight, prod_firstOrScalar] at this
  have h := congrArg (fun x => algebraMap B' T' (π'.polynomial2.minor π.base ^ g * x)) hFApplied
  refine (((π'.minorUnit.pow (g + 1)).mul (hu.pow (g + 1))).map
    (algebraMap B' T')).mul_left_cancel ?_
  simp only [map_mul, map_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this h ⊢
  linear_combination this + h

end ArithmeticCore.AbelianHeights2.LogChartPatching
