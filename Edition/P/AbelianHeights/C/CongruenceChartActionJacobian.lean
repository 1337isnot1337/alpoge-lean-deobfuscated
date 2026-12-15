/- Reading edition
Builds the linear map induced by τ ↦ Vᵀ τ V on symmetric matrix coordinates, shows it has
integral matrix entries for integral V, and proves its Jacobian determinant is ±1 for
unimodular U.
-/

module
public import P.AbelianHeights.R.ReducedChartPartialInversion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem symmetricMatrixCoords_ofCoords (t : SymmetricIndex g → ℂ) : symmetricMatrixCoords (symmetricMatrixOfCoords t) = t := by
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rcases eq_or_ne i j with rfl | hNonzero
  · simp only [symmetricMatrixCoords, symmetricMatrixOfCoords_apply, le_refl, dite_true, ite_true]
    ring
  · have hji : ¬ j ≤ i := fun h => hNonzero (le_antisymm hij h)
    simp [symmetricMatrixCoords, symmetricMatrixOfCoords_apply, hij, hji, hNonzero]

private theorem evaluationMatrix_add (x y : ExtendedSymmetricIndex g → ℂ) : symmetricMatrixOfCoordinates (x + y) = symmetricMatrixOfCoordinates x + symmetricMatrixOfCoordinates y := by
  simp only [symmetricMatrixOfCoordinates, symmetricMatrixOfCoords, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem evaluationMatrix_smul (c : ℂ) (x : ExtendedSymmetricIndex g → ℂ) : symmetricMatrixOfCoordinates (c • x) = c • symmetricMatrixOfCoordinates x := by
  simp only [symmetricMatrixOfCoordinates, symmetricMatrixOfCoords, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem symmetricMatrixCoords_add (A B : Matrix (Fin g) (Fin g) ℂ) :
    symmetricMatrixCoords (A + B) = symmetricMatrixCoords A + symmetricMatrixCoords B := by
  funext p
  simp only [symmetricMatrixCoords, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

private theorem symmetricMatrixCoords_smul (c : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    symmetricMatrixCoords (c • A) = c • symmetricMatrixCoords A := by
  funext p
  simp only [symmetricMatrixCoords, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem isSymm_transpose_mul_mul (V : Matrix (Fin g) (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (Vᵀ * τ * V).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hτ.eq, Matrix.mul_assoc]

private def congruenceChartMap (V : Matrix (Fin g) (Fin g) ℂ) : (ExtendedSymmetricIndex g → ℂ) →ₗ[ℂ] ExtendedSymmetricIndex g → ℂ where
  toFun := reducedChartAction (fun τ => Vᵀ * τ * V) (fun _ => 1)
  map_add' x y := by
    funext o
    cases o with
    | none => simp [reducedChartAction]
    | some p =>
      simp only [reducedChartAction, Option.elim_some, Pi.add_apply, evaluationMatrix_add, Matrix.mul_add, Matrix.add_mul,
        symmetricMatrixCoords_add]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [reducedChartAction, mul_assoc]
    | some p =>
      simp only [reducedChartAction, Option.elim_some, Pi.smul_apply, evaluationMatrix_smul, Matrix.mul_smul, Matrix.smul_mul,
        symmetricMatrixCoords_smul, RingHom.id_apply]

private theorem congruenceChartMap_comp_inverse {V W : Matrix (Fin g) (Fin g) ℂ} (h : W * V = 1) :
    (congruenceChartMap V).comp (congruenceChartMap W) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun o => ?_
  cases o with
  | none => simp [congruenceChartMap, reducedChartAction]
  | some p =>
    change symmetricMatrixCoords (Vᵀ * symmetricMatrixOfCoordinates (reducedChartAction (fun τ => Wᵀ * τ * W) (fun _ => 1) x) * V) p = x (some p)
    rw [evaluation_matrix_reduced_action (fun τ hτ => isSymm_transpose_mul_mul W hτ)]
    have hc : Vᵀ * (Wᵀ * symmetricMatrixOfCoordinates x * W) * V = (W * V)ᵀ * symmetricMatrixOfCoordinates x * (W * V) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hc, h, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, symmetricMatrixOfCoordinates, symmetricMatrixCoords_ofCoords]

private theorem congruence_symmetricDirection_apply (V : Matrix (Fin g) (Fin g) ℂ) {a b : Fin g} (hab : a ≤ b) (i j : Fin g) :
    (Vᵀ * symmetricDirection ⟨(a, b), hab⟩ * V) i j = V a i * V b j + V b i * V a j := by
  simp only [symmetricDirection, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]

private theorem congruenceChartMatrix_entry_integral (U : Matrix (Fin g) (Fin g) ℤ) (o q : ExtendedSymmetricIndex g) :
    ∃ n : ℤ, LinearMap.toMatrix' (congruenceChartMap (U.map ((↑) : ℤ → ℂ))) o q = n := by
  rw [LinearMap.toMatrix'_apply]
  cases q with
  | none =>
    have hB : symmetricMatrixOfCoordinates (Pi.single (none : ExtendedSymmetricIndex g) (1 : ℂ)) = 0 := by
      simp [symmetricMatrixOfCoordinates, symmetricMatrixOfCoords]
    cases o with
    | none => exact ⟨1, by simp [congruenceChartMap, reducedChartAction]⟩
    | some p => exact ⟨0, by simp [congruenceChartMap, reducedChartAction, hB, symmetricMatrixCoords]⟩
  | some q =>
    have hB : symmetricMatrixOfCoordinates (Pi.single (some q) (1 : ℂ)) = symmetricDirection q := by
      simp [symmetricMatrixOfCoordinates, symmetricMatrixOfCoords, Pi.single_apply]
    cases o with
    | none => exact ⟨0, by simp [congruenceChartMap, reducedChartAction]⟩
    | some p =>
      obtain ⟨⟨i, j⟩, hij⟩ := p
      obtain ⟨⟨a, b⟩, hab⟩ := q
      have hSingleEvalEq : congruenceChartMap (U.map ((↑) : ℤ → ℂ)) (Pi.single (some ⟨(a, b), hab⟩) 1) (some ⟨(i, j), hij⟩) =
          symmetricMatrixCoords ((U.map ((↑) : ℤ → ℂ))ᵀ * symmetricDirection ⟨(a, b), hab⟩ * U.map ((↑) : ℤ → ℂ))
            ⟨(i, j), hij⟩ := by
        change symmetricMatrixCoords (_ * symmetricMatrixOfCoordinates (Pi.single (some ⟨(a, b), hab⟩) (1 : ℂ)) * _) ⟨(i, j), hij⟩ = _
        rw [hB]
      rw [hSingleEvalEq]
      simp only [symmetricMatrixCoords]
      split_ifs with h
      · refine ⟨U a i * U b i, ?_⟩
        obtain rfl : i = j := h
        simp only [congruence_symmetricDirection_apply _ hab, Matrix.map_apply]
        push_cast
        ring
      · refine ⟨U a i * U b j + U b i * U a j, ?_⟩
        simp only [congruence_symmetricDirection_apply _ hab, Matrix.map_apply]
        push_cast
        ring

private theorem congruenceChartMap_det_integral (U : Matrix (Fin g) (Fin g) ℤ) :
    ∃ n : ℤ, LinearMap.det (congruenceChartMap (U.map ((↑) : ℤ → ℂ))) = n := by
  choose M hM using congruenceChartMatrix_entry_integral U
  refine ⟨(Matrix.of M).det, ?_⟩
  have hA : LinearMap.toMatrix' (congruenceChartMap (U.map ((↑) : ℤ → ℂ))) = (Int.castRingHom ℂ).mapMatrix (Matrix.of M) :=
    Matrix.ext fun o q => by simp [hM]
  rw [← LinearMap.det_toMatrix', hA, ← RingHom.map_det]
  rfl

private theorem reducedChartAction_eq_congruenceMap (V : Matrix (Fin g) (Fin g) ℂ) :
    reducedChartAction (fun τ => Vᵀ * τ * V) (fun _ => 1) = ⇑(LinearMap.toContinuousLinearMap (congruenceChartMap V)) :=
  rfl

theorem contDiff_congruenceChartAction (U : Matrix (Fin g) (Fin g) ℤ) :
    ContDiff ℂ ∞ (reducedChartAction (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) := by
  rw [reducedChartAction_eq_congruenceMap]
  exact ContinuousLinearMap.contDiff _

theorem det_fderiv_congruenceAction_eq_pm_one {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (x : ExtendedSymmetricIndex g → ℂ) :
    LinearMap.det (fderiv ℂ (reducedChartAction (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (ExtendedSymmetricIndex g → ℂ) →ₗ[ℂ] ExtendedSymmetricIndex g → ℂ) = 1 ∨
      LinearMap.det (fderiv ℂ (reducedChartAction (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (ExtendedSymmetricIndex g → ℂ) →ₗ[ℂ] ExtendedSymmetricIndex g → ℂ) = -1 := by
  rw [reducedChartAction_eq_congruenceMap, ContinuousLinearMap.fderiv, LinearMap.coe_toContinuousLinearMap]
  have hWV : (U⁻¹).map ((↑) : ℤ → ℂ) * U.map ((↑) : ℤ → ℂ) = 1 := by
    have h := congrArg (Int.castRingHom ℂ).mapMatrix (Matrix.nonsing_inv_mul U hU)
    rw [map_mul, map_one] at h
    exact h
  obtain ⟨n, hn⟩ := congruenceChartMap_det_integral U
  obtain ⟨m, hm⟩ := congruenceChartMap_det_integral U⁻¹
  have hnm : (n : ℂ) * m = 1 := by
    rw [← hn, ← hm, ← LinearMap.det_comp, congruenceChartMap_comp_inverse hWV, LinearMap.det_id]
  have hnm' : n * m = 1 := by exact_mod_cast hnm
  rw [hn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm' with h | h <;> simp [h]

end ArithmeticCore.AbelianHeights2
