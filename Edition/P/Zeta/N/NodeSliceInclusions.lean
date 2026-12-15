/- Reading edition
Proves matrix identities for selections, lower projections and binomial shifts, and
inclusions of coefficient images into node jet spaces. Shows lower node factors map slice
subspaces into the appropriate slice of the stacked sum.
-/

module
public import P.Zeta.B.BinomialShiftInverses
public import P.Zeta.N.NodeFactorValuations
public import P.Zeta.L.LowerNodePolynomialFactorization
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.S.SaturatedFamilyJetsAndTransformations
public import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities
public import P.Auxiliary.P.PolynomialCoefficientMatrices

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.StackedRelative

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

namespace SliceInclusions

theorem sum_coeff_mul_x_pow_mul_coeff_eq_coeff_mul {K : Type} [CommRing K] (Q G : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * Polynomial.X ^ (j : ℕ)).coeff r * G.coeff j = (Q * G).coeff r := by
  rw [mul_comm Q G, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => G.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * Polynomial.X ^ j).coeff r * G.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem mult_matrix_mul_mult_matrix {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    multMatrix Q n n * multMatrix R n n = multMatrix (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, multMatrix]
  rw [sum_coeff_mul_x_pow_mul_coeff_eq_coeff_mul Q (R * Polynomial.X ^ (i : ℕ)) r.2, mul_assoc]

theorem cast_multMatrix_eq_map (q : ℤ[X]) (e e' : ℕ) :
    intMatrixCast ℚ (multMatrix q e e') = multMatrix (q.map (Int.castRingHom ℚ)) e e' := by
  rw [← LocalModels.map_multMatrix]
  rfl

theorem map_transpose_selection_le_stack {R : Type} [CommRing R] {N : SubmoduleModel R} {ι J : Type} [Fintype ι] [Fintype J]
    [DecidableEq ι] [DecidableEq J] (v : J) (T : J → N.Sub ι) :
    (T v).map (selectionMatrix R (fun i : ι => (i, v)))ᵀ ≤ SubmoduleModel.Sub.stack T := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  refine SubmoduleModel.Sub.mem_pi2.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [arithmeticAction_apply, Finset.sum_eq_single i]
    · simp [selectionMatrix, Matrix.transpose_apply]
    · intro c _ hc
      simp [selectionMatrix, Matrix.transpose_apply, Ne.symm hc]
    · simp
  · have h0 : (fun i => act2 N.W (selectionMatrix R (fun i : ι => (i, v)))ᵀ x (i, j)) = 0 := by
      funext i
      rw [arithmeticAction_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [selectionMatrix, Matrix.transpose_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem coordSelect_mul_transpose {b k : ℕ} (m : Fin k) :
    coordSelect (Fin b) m * (selectionMatrix ℤ (fun i : Fin b => (i, m)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, m)]
  · by_cases h : i = i' <;> simp [coordSelect, selectionMatrix, Matrix.transpose_apply, h]
  · intro c _ hc
    simp [coordSelect, selectionMatrix, Matrix.transpose_apply, hc]
  · simp

theorem low_mul_transpose_eq_zero {b k : ℕ} (m : Fin k) :
    low (Fin b) m * (selectionMatrix ℤ (fun i : Fin b => (i, m)))ᵀ = 0 := by
  ext p i
  rw [low, Matrix.diagonal_mul]
  by_cases h : p = (i, m)
  · subst h
    simp
  · simp [selectionMatrix, Matrix.transpose_apply, h]

theorem selection_mul_nodeBinom {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k) (b e : ℕ) (v : Fin k) :
    selectionMatrix ℤ (fun i : Fin b => (i, v)) * F.taylorCoeffMatrix2 b e = binomShiftMatrix (F.node v) b e := by
  ext j n
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, v)]
  · simp [selectionMatrix, UniformNodeData.taylorCoeffMatrix2, binomShiftMatrix]
  · intro c _ hc
    simp [selectionMatrix, hc]
  · simp

end SliceInclusions

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

namespace SliceInclusions

theorem g_eq_node_shear (m : Fin k) : F.E.g m = !![1, -(F.node m : ℚ); 0, 1] := by
  rw [F.E.cast m, F.mappedLift_eq m]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ZetaTheory.Probabilistic.shear6, intMatrixCast]

theorem map_binomShift_le_jets (𝔟 : SaturatedFamily A.M) (b e : ℕ) (m : Fin k) :
    (𝔟.b e).map (intMatrixCast ℚ (binomShiftMatrix (F.node m) b e)) ≤ 𝔟.jets (F.E.g m) b := by
  rw [cast_binomShift_eq_truncInv, ← g_eq_node_shear F m, truncInvSymPow, ← SubmoduleModel.Sub.map_map2]
  have hu : IsUnit (symPowMatrix (F.E.g m) e).det :=
    isUnit_iff_ne_zero.mpr (LocalModels.PolynomialAction2.det_symPowMatrix_ne_zero (F.E.det m) e)
  rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]
  unfold SaturatedFamily.jets
  exact le_iSup (fun e => ((𝔟.b e).comap2 (symPowMatrix (F.E.g m) e)).map (trunc ℚ b e)) e

end SliceInclusions

open SliceInclusions in
theorem nodeCoefficientImage_le (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b e : ℕ) (m : Fin k) :
    nodeCoefficientImage F ℓ 𝔟 b e m ≤ nodeJetSpace F ℓ 𝔟 b m :=
  (A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone (map_binomShift_le_jets F 𝔟 b e m))

open SliceInclusions in
theorem coefficientImage_le_stack (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b e : ℕ) :
    coefficientImage F ℓ 𝔟 b e ≤ SubmoduleModel.Sub.stack (nodeJetSpace F ℓ 𝔟 b) := by
  rw [SubmoduleModel.Sub.pi_eq_finset_inf_comap]
  refine Finset.le_inf fun v _ => ?_
  rw [← SubmoduleModel.Sub.map_le_iff_le_comap2]
  unfold coefficientImage
  rw [SubmoduleModel.Sub.map_map2, selection_mul_nodeBinom]
  exact nodeCoefficientImage_le F ℓ 𝔟 b e v

open SliceInclusions in
theorem cofactorStack_le_stack (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b i : ℕ) :
    growthMatchingClosure F ℓ 𝔟 b i ≤ SubmoduleModel.Sub.stack (nodeJetSpace F ℓ 𝔟 b) := by
  unfold growthMatchingClosure
  refine SubmoduleModel.Sub.pi_mono2 fun v => ?_
  unfold nodeJetSpace
  refine (A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone ?_)
  rw [cast_multMatrix_eq_map]
  exact 𝔟.map_poly_jets_le (F.E.det v) _ b

open SliceInclusions LowerNodeFactorization in
theorem map_lowerFactor_le_slice (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) {b i : ℕ} (hBLeI : b ≤ i) {e' e : ℕ}
    (he : e' + k * b ≤ e) (m : Fin k) :
    (nodeCoefficientImage F ℓ 𝔟 b e' m ⊔ (nodeJetSpace F ℓ 𝔟 b m).map (multMatrix (remainingNodeFactor F b i m) b b)).map
        (multMatrix (lowerNodeFactor F b m) b b) ≤
      ((coefficientImage F ℓ 𝔟 b e ⊔ growthMatchingClosure F ℓ 𝔟 b i) ⊓ SubmoduleModel.Sub.comap2 (low (Fin b) m) ⊥).map
        (coordSelect (Fin b) m) := by
  have hB : (A.placeImage ℓ (𝔟.b e')).map (multMatrix (lowerNodePoly F b m) e' e) ≤ A.placeImage ℓ (𝔟.b e) := by
    refine (A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone ?_)
    rw [cast_multMatrix_eq_map]
    refine LocalModels.Truncation.map_mult_matrix_le 𝔟.sat.mul fun j hj => ?_
    exact lt_of_le_of_lt (by simpa using Polynomial.natDegree_map_le)
      (natDegree_lowerNodePoly_add_lt F b he m j hj)
  rw [SubmoduleModel.Sub.map_sup2]
  refine sup_le ?_ ?_
  · have h1 : (A.placeImage ℓ (𝔟.b e')).map (F.taylorCoeffMatrix2 b e * multMatrix (lowerNodePoly F b m) e' e) ≤ coefficientImage F ℓ 𝔟 b e := by
      unfold coefficientImage
      rw [← SubmoduleModel.Sub.map_map2]
      exact SubmoduleModel.Sub.map_mono2 _ hB
    have h2 : (A.placeImage ℓ (𝔟.b e')).map (F.taylorCoeffMatrix2 b e * multMatrix (lowerNodePoly F b m) e' e) ≤
        SubmoduleModel.Sub.comap2 (low (Fin b) m) ⊥ := by
      rw [← SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.map_map2, ← Matrix.mul_assoc,
        low_mul_nodeBinom_mul_eq_zero F b he m, SubmoduleModel.Sub.map_zero2]
    calc (nodeCoefficientImage F ℓ 𝔟 b e' m).map (multMatrix (lowerNodeFactor F b m) b b) =
          ((A.placeImage ℓ (𝔟.b e')).map (F.taylorCoeffMatrix2 b e * multMatrix (lowerNodePoly F b m) e' e)).map (coordSelect (Fin b) m) := by
          unfold nodeCoefficientImage
          rw [SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, ← Matrix.mul_assoc, coordSelect_mul_nodeBinom_eq F b he m]
      _ ≤ _ := SubmoduleModel.Sub.map_mono2 _ (le_inf (h1.trans le_sup_left) h2)
  · have h1 : ((nodeJetSpace F ℓ 𝔟 b m).map (multMatrix (shiftedCofactorPow F i m) b b)).map (selectionMatrix ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        growthMatchingClosure F ℓ 𝔟 b i :=
      map_transpose_selection_le_stack m (fun v => (nodeJetSpace F ℓ 𝔟 b v).map (multMatrix (shiftedCofactorPow F i v) b b))
    have h2 : ((nodeJetSpace F ℓ 𝔟 b m).map (multMatrix (shiftedCofactorPow F i m) b b)).map (selectionMatrix ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        SubmoduleModel.Sub.comap2 (low (Fin b) m) ⊥ := by
      rw [← SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.map_map2, low_mul_transpose_eq_zero, SubmoduleModel.Sub.map_zero2]
    calc ((nodeJetSpace F ℓ 𝔟 b m).map (multMatrix (remainingNodeFactor F b i m) b b)).map (multMatrix (lowerNodeFactor F b m) b b) =
          (((nodeJetSpace F ℓ 𝔟 b m).map (multMatrix (shiftedCofactorPow F i m) b b)).map
            (selectionMatrix ℤ (fun j : Fin b => (j, m)))ᵀ).map (coordSelect (Fin b) m) := by
          have hM : coordSelect (Fin b) m * ((selectionMatrix ℤ (fun j : Fin b => (j, m)))ᵀ * multMatrix (shiftedCofactorPow F i m) b b) =
              multMatrix (lowerNodeFactor F b m) b b * multMatrix (remainingNodeFactor F b i m) b b := by
            rw [← Matrix.mul_assoc, coordSelect_mul_transpose, Matrix.one_mul, mult_matrix_mul_mult_matrix, shiftedCofactorPow_eq_mul F hBLeI m]
          simp only [SubmoduleModel.Sub.map_map2]
          rw [hM]
      _ ≤ _ := SubmoduleModel.Sub.map_mono2 _ (le_inf (h1.trans le_sup_right) h2)

end ZetaTheory.Probabilistic.StackedRelative
