/- Reading edition
Proves casting integer matrices to rationals is multiplicative and injective, and that the
integral adjoint matrix casts to the rational adjoint of the cast vector.
-/

import P.PureShimura.L.LieHomomorphismTransport

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LinearGroup.SubmoduleModel
open Matrix Module PureShimura2.L PureShimura2.Datum2
variable {D : Datum2}

theorem intMatrixToRat_mul {m n k : ℕ} (A : weights5 m n ℤ) (B : weights5 n k ℤ) : queryKey (A * B) = queryKey A * queryKey B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem intMatrixToRat_injective {m n : ℕ} {A B : weights5 m n ℤ} (h : queryKey A = queryKey B) : A = B := Matrix.map_injective Int.cast_injective h
theorem int_cast_ad_eq_rational_ad (x : Vec2 D.n ℤ) : queryKey (ad D.L ℤ x) = ad D.L ℚ (matrixCentralizer x) := adjoint_map_ringHom D.L (Int.castRingHom ℚ) x

theorem mul_eq_smul_one_of_reverse : IsogenyImageLevelCompatibility := fun D D' β h => by
  have im : (realMatrix β).mulVec '' D.X = D'.X := (Set.image_subset_iff.2 h.2.2.2).antisymm (basis_change_bijective_surjective h).2
  refine ⟨im, fun M p => ?_⟩
  obtain ⟨β', i, i'⟩ := exists_inverse_of_rank_eq h.1 h.2.1
  obtain ⟨d, A, -, q, a, -⟩ := exists_common_denominator_matrix β β
  obtain ⟨d', B, -, q', b, -⟩ := exists_common_denominator_matrix β' β'
  have o : ∀ {n : ℕ} (c : ℕ) (Z : SquareMatrix n ℤ), queryKey (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • queryKey Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.level2 (M * (d * d')), ∃ G : SquareMatrix D'.n ℤ, sameValueAt M G 1 ∧ queryKey G = β * castMap2 γ * β' := fun γ g => by
    choose Z z using (((canonical_heights_holds3 D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : castMap2 γ = queryKey (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg queryKey (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, intMatrixToRat_mul, intMatrixToRat_mul, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  refine ⟨_, Nat.mul_pos p (Nat.mul_pos q q'), Dvd.intro _ rfl, fun γ g => ?_⟩
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : queryKey G * β = β * castMap2 γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := intMatrixToRat_injective (by
    rw [intMatrixToRat_mul, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show castMap2 γ * castMap2 γ⁻¹ = 1 from (cast_integral_matrix_inv_products γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have hGamma := (((canonical_heights_holds3 D _).1 γ).1 g).1
  refine ⟨⟨G, G', gg, mul_eq_one_comm.1 gg⟩, ((canonical_heights_holds3 D' M).1 _).2 ⟨⟨fun x => intMatrixToRat_injective ?_, ?_⟩, c⟩, s⟩
  · rw [intMatrixToRat_mul, intMatrixToRat_mul, int_cast_ad_eq_rational_ad, int_cast_ad_eq_rational_ad, int_cast_mulVec_rat, f]
    exact mul_comp3 (lie_hom_inverse h.2.2.1 i i') (mul_comp3 ((canonical_heights_holds3 D M).2 γ hGamma).2.2.1 h.2.2.1) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ hGamma.2).trans im))
    rw [Set.image_image, Set.image_image, ← PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast, ← PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast]
    refine Set.image_congr fun x _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, ← s]; rfl

end PureShimura2.LinearGroup.SubmoduleModel
