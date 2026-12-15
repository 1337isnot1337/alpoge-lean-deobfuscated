/- Reading edition
Computes entries of products with block diagonal matrices, shows integer matrices agreeing
modulo every N are equal, and derives projector transport statements from Galois inverse
hypotheses.
-/

import P.MixedShimura.I.InertiaActionOnThetaValues
import P.MixedShimura.E.EffectiveSymplecticProductReduction

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 Siegel2.ValuationGaloisDescent
open MixedShimura2.MixedArithmeticBounds (rowSchedule)
variable {g r : ℕ}

def matrixBlock3 {R : Type} (P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) R) (j k : Fin r) : MatrixFamily g R := of fun i i' => P (i, j) (i', k)
lemma blockDiag_mul_apply {R : Type} [CommRing R] (A : MatrixFamily g R) (P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) R) (p q : SymplecticIndex g × Fin r) :
    (rowSchedule (Fin r) A * P) p q = (A * matrixBlock3 P p.2 q.2) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, rowSchedule, blockDiagonal_apply, matrixBlock3, of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma mul_blockDiag_apply {R : Type} [CommRing R] (A : MatrixFamily g R) (P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) R) (p q : SymplecticIndex g × Fin r) :
    (P * rowSchedule (Fin r) A) p q = (matrixBlock3 P p.2 q.2 * A) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, rowSchedule, blockDiagonal_apply, matrixBlock3, of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
lemma int_matrix_eq_of_forall_zmod {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ ℤ} (h : ∀ N : ℕ, 0 < N →
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B) : A = B := by
  ext i j
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (A i j) (B i j) ((B i j - A i j).natAbs + 1)).1
    (congrFun (congrFun (h ((B i j - A i j).natAbs + 1) (Nat.succ_pos _)) i) j)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by rw [Int.natAbs_natCast]; omega)
  omega

theorem projector_transport_congruence (is_galois_of_algebraic_alg_closed : GaloisInverseAndCommutantTransport) : PointedDifferentialAlgebra.ProjectorTransportCongruence := by
  intro g r σ τ τ' u D P mk ⟨hBaseCase, p1, p2, hTwoPowLeAck⟩
  obtain ⟨⟨u', -, hu⟩, hφ⟩ := is_galois_of_algebraic_alg_closed g σ τ τ' u mk
  have inv : ∀ N : ℕ, 0 < N → (Int.castRingHom (ZMod N)).mapMatrix (u N) *
      (Int.castRingHom (ZMod N)).mapMatrix (u' N) = 1 := fun N hPos13 =>
    mul_eq_one_comm.1 (by rw [← map_mul, congruent_iff_zmod_map.1 (hu N hPos13), map_one])
  have : ∀ j k, ∃ B : MatrixFamily g ℤ, hcLe2 τ' * toR (intToRat B) = toR (intToRat B) * hcLe2 τ' ∧
      ∀ N : ℕ, 0 < N → CongruentMod N (u N * matrixBlock3 P j k) (B * u N) := fun j k => by
    obtain ⟨φ', ⟨e, A, B, e0, hA, hB, hc⟩, cm⟩ := hφ (intToRat (matrixBlock3 P j k)) (by
      ext i i'
      have := congrFun (congrFun hTwoPowLeAck (i, j)) (i', k)
      rw [blockDiag_mul_apply, mul_blockDiag_apply] at this
      exact this)
    have hECastNe : (e : ℚ) ≠ 0 := by exact_mod_cast e0.ne'
    obtain rfl : A = (e : ℤ) • matrixBlock3 P j k := Matrix.map_injective (Int.cast_injective (α := ℚ))
      (hA.trans (int_matrix_to_rat_zsmul (e : ℤ) _).symm)
    obtain ⟨C, rfl⟩ := (matrix_congr_iff_exists_smul (N := e) (A := B) (B := 0)).1 (by
      have z : CongruentMod e ((e : ℤ) • matrixBlock3 P j k) 0 := matrix_congr_iff_exists_smul.2 ⟨_, (zero_add _).symm⟩
      rw [congruent_iff_zmod_map, ← mul_one ((Int.castRingHom (ZMod e)).mapMatrix B), ← inv e e0, ← mul_assoc, ← map_mul,
        ← congruent_iff_zmod_map.1 (hc e e0), map_mul, congruent_iff_zmod_map.1 z, map_zero, mul_zero, zero_mul])
    rw [zero_add] at hB hc
    rw [int_matrix_to_rat_zsmul, Int.cast_natCast] at hB
    refine ⟨C, by rwa [smul_right_injective _ hECastNe hB], fun N hPos13 => ?_⟩
    have h1 : CongruentMod N (u (e * N) * matrixBlock3 P j k) (C * u (e * N)) := fun a b => by
      have := hc (e * N) (Nat.mul_pos e0 hPos13) a b
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
      exact Int.dvd_of_mul_dvd_mul_left (by omega) this
    rw [congruent_iff_zmod_map, map_mul, map_mul] at h1 ⊢
    rwa [congruent_iff_zmod_map.1 (mk.action_entry_compatible N _ (Nat.mul_pos e0 hPos13) (Dvd.intro_left e rfl))]
  choose B b1 b2 using this
  obtain ⟨P', hP⟩ : ∃ P' : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ, ∀ j k, matrixBlock3 P' j k = B j k :=
    ⟨of fun p q => B p.2 q.2 p.1 q.1, fun _ _ => rfl⟩
  have hCommMod : ∀ N : ℕ, 0 < N → uniformHeightOrSubspace.placeDividesInt N (rowSchedule (Fin r) (u N) * P - P' * rowSchedule (Fin r) (u N)) := fun N hPos13 p q => by
    rw [Matrix.sub_apply, blockDiag_mul_apply, mul_blockDiag_apply, hP]; exact b2 _ _ N hPos13 _ _
  have hMapMatrix : ∀ (N : ℕ) (A : MatrixFamily g ℤ), (Int.castRingHom (ZMod N)).mapMatrix (rowSchedule (Fin r) A) =
      rowSchedule (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix A) := fun N A => blockDiagonal_map _ _ (map_zero _)
  have key : ∀ N : ℕ, 0 < N → ∃ (U : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) (ZMod N)) (k : ℤ), IsUnit U ∧
      U * (Int.castRingHom (ZMod N)).mapMatrix P = (Int.castRingHom (ZMod N)).mapMatrix P' * U ∧
      Uᵀ * (Int.castRingHom (ZMod N)).mapMatrix (rowSchedule (Fin r) (J (Fin g) ℤ)) * U =
        k • (Int.castRingHom (ZMod N)).mapMatrix (rowSchedule (Fin r) (J (Fin g) ℤ)) := fun N hPos13 => by
    obtain ⟨k, -, hk⟩ := mk.mul N hPos13
    refine ⟨(Int.castRingHom (ZMod N)).mapMatrix (rowSchedule (Fin r) (u N)), k,
      IsUnit.of_mul_eq_one (rowSchedule (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix (u' N))) ?_, ?_, ?_⟩
    · rw [hMapMatrix, rowSchedule, rowSchedule, ← blockDiagonal_mul]
      simp only [inv N hPos13]; exact blockDiagonal_one
    · rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      ext p q; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hCommMod N hPos13 p q)
    · rw [congruent_iff_zmod_map, map_mul, map_mul, map_zsmul] at hk
      rw [hMapMatrix, hMapMatrix, rowSchedule, rowSchedule, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
      exact congrArg _ (funext fun _ => hk)
  refine ⟨P', ⟨hBaseCase, int_matrix_eq_of_forall_zmod fun N hPos13 => ?_, int_matrix_eq_of_forall_zmod fun N hPos13 => ?_, ?_⟩, hCommMod⟩
  · obtain ⟨U, k, h1, h2, -⟩ := key N hPos13
    refine h1.mul_right_cancel ?_
    rw [map_mul, map_zsmul, smul_mul_assoc, mul_assoc, ← h2, ← mul_assoc, ← h2, mul_assoc, ← map_mul, p1, map_zsmul,
      mul_smul_comm]
  · obtain ⟨U, k, h1, h2, h3⟩ := key N hPos13
    have t : ∀ X : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ, (Int.castRingHom (ZMod N)).mapMatrix Xᵀ =
      ((Int.castRingHom (ZMod N)).mapMatrix X)ᵀ := fun _ => rfl
    have q := congrArg (Int.castRingHom (ZMod N)).mapMatrix p2
    rw [map_mul, map_mul, t] at q ⊢
    refine h1.mul_right_cancel (((isUnit_transpose _).2 h1).mul_left_cancel ?_)
    generalize (Int.castRingHom (ZMod N)).mapMatrix P = X at h2 q
    generalize (Int.castRingHom (ZMod N)).mapMatrix P' = X' at h2
    generalize (Int.castRingHom (ZMod N)).mapMatrix (rowSchedule (Fin r) (J (Fin g) ℤ)) = W at h3 q
    calc Uᵀ * (X'ᵀ * W * U) = (X' * U)ᵀ * W * U := by simp only [transpose_mul, mul_assoc]
      _ = Xᵀ * (Uᵀ * W * U) := by rw [← h2]; simp only [transpose_mul, mul_assoc]
      _ = Uᵀ * W * U * X := by rw [h3, mul_smul_comm, smul_mul_assoc, q]
      _ = Uᵀ * (W * X' * U) := by rw [mul_assoc, h2]; simp only [mul_assoc]
  · change _ * _ = _ * _
    ext p q
    have := congrFun (congrFun (b1 p.2 q.2) p.1) q.1
    rw [← hP] at this
    rw [blockDiag_mul_apply, mul_blockDiag_apply]; exact this

theorem projectorTransport_of_ext : PointedDifferentialAlgebra.ProjectorTransportFromExt := fun E => projector_transport_congruence E.fr.orbit_spec

end MixedShimura2.ValuationGaloisDescent
