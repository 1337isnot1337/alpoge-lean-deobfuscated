/- Reading edition
Builds the integer matrix whose columns are coefficients of shifted products of linear
forms attached to each lattice direction, computing degrees, reflections, and rational
base change of its entries.
-/

module

public import P.ZeroEstimates.S.SupportIntersectionDimensionBounds
public import P.ZeroEstimates.P.PolynomialCoefficientFiltrationShifts

@[expose] public section

noncomputable section
namespace ZeroEstimates
namespace SlotMatrix
open AuxiliaryTheory Polynomial

section ConeSection
variable {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (s : Fin k → ℕ) (e : ℕ)

def intRow (v : Fin k) (a : Fin 2) : ℤ × ℤ := (E.mappedLift v a 0, E.mappedLift v a 1)

def vertexRow (v : Fin k) (a : Fin 2) : ℚ × ℚ := (E.g v a 0, E.g v a 1)

def slotExponent2 (v : Fin k) : ℕ := 3 * s v + e - 2 * ∑ u, s u - 1

def blockPoly {R : Type} [CommRing R] (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) : R[X] :=
  linearPoly (q p.1 0) ^ (p.2 : ℕ) * linearPoly (q p.1 1) ^ (slotExponent2 s e p.1 - p.2) *
    ∏ u ∈ Finset.univ.erase p.1, linearPoly (q u 0) ^ (3 * s u)

def sylvesterBlockMatrix : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, linearPoly (intRow E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (blockPoly s e (intRow E) p).coeff r) c

variable {s e}

theorem slot_exponent_sum_eq (he : 2 * ∑ v, s v + 1 ≤ e) (p : Σ v, Fin (s v)) :
    (p.2 : ℕ) + (slotExponent2 s e p.1 - p.2) + ∑ u ∈ Finset.univ.erase p.1, 3 * s u = e + ∑ v, s v - 1 := by
  have h1 := Finset.sum_erase_add Finset.univ (fun u => 3 * s u) (Finset.mem_univ p.1)
  have h2 : ∑ u, 3 * s u = 3 * ∑ u, s u := by rw [Finset.mul_sum]
  have h3 : s p.1 ≤ ∑ u, s u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have h4 := p.2.2
  unfold slotExponent2
  omega

theorem natDegree_slot_le {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) : (blockPoly s e q p).natDegree ≤ e + ∑ v, s v - 1 := by
  rw [← slot_exponent_sum_eq he p]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_linearPoly_pow_le _ _) (natDegree_linearPoly_pow_le _ _))) (natDegree_prod_linearPoly_pow_le _ _ _))

theorem reflect_slot_swap {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) :
    reflect (e + ∑ v, s v - 1) (blockPoly s e q p) = blockPoly s e (fun v a => ((q v a).2, (q v a).1)) p := by
  rw [← slot_exponent_sum_eq he p, blockPoly, blockPoly, reflect_mul _ _ (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_linearPoly_pow_le _ _) (natDegree_linearPoly_pow_le _ _))) (natDegree_prod_linearPoly_pow_le _ _ _),
    reflect_mul _ _ (natDegree_linearPoly_pow_le _ _) (natDegree_linearPoly_pow_le _ _), reflect_linearPoly_pow,
    reflect_linearPoly_pow, reflect_prod_linearPoly_pow]

variable (s e)

theorem map_linearForm_intRow (v : Fin k) (a : Fin 2) :
    (linearPoly (intRow E v a)).map (Int.castRingHom ℚ) = linearPoly (vertexRow E v a) := by
  simp [linearPoly, intRow, vertexRow, E.cast v, intMatrixCast]

theorem productPoly_eq_prod : jointLinearProduct E s = ∏ v, linearPoly (vertexRow E v 0) ^ s v := rfl

theorem cast_matrix_inl_eq_multMatrix (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    intMatrixCast ℚ (sylvesterBlockMatrix E s e) r (Sum.inl j) = LocalModels.multMatrix (jointLinearProduct E s) e (e + ∑ v, s v) r j := by
  have h : ((∏ v, linearPoly (intRow E v 0) ^ s v) * X ^ (j : ℕ)).map (Int.castRingHom ℚ) =
      jointLinearProduct E s * X ^ (j : ℕ) := by
    simp [Polynomial.map_prod, map_linearForm_intRow, productPoly_eq_prod]
  simp only [intMatrixCast, Matrix.map_apply, sylvesterBlockMatrix, Sum.elim_inl, LocalModels.multMatrix]
  rw [← h, coeff_map]
  simp

theorem cast_matrix_inr_eq_coeff (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    intMatrixCast ℚ (sylvesterBlockMatrix E s e) r (Sum.inr p) = (blockPoly s e (vertexRow E) p).coeff r := by
  have h : (blockPoly s e (intRow E) p).map (Int.castRingHom ℚ) = blockPoly s e (vertexRow E) p := by
    simp [blockPoly, Polynomial.map_prod, map_linearForm_intRow]
  simp only [intMatrixCast, Matrix.map_apply, sylvesterBlockMatrix, Sum.elim_inr]
  rw [← h, coeff_map]
  simp

theorem action_sylvesterBlock_split (x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W) :
    act2 A.M.W (intMatrixCast ℚ (sylvesterBlockMatrix E s e)) x =
      act2 A.M.W (LocalModels.multMatrix (jointLinearProduct E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, coeffVector6 (e + ∑ v, s v) (blockPoly s e (vertexRow E) p) (x (Sum.inr p)) := by
  funext r
  simp only [arithmeticAction_apply, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, coeffVector6, cast_matrix_inl_eq_multMatrix,
    cast_matrix_inr_eq_coeff]

end ConeSection

end SlotMatrix

end ZeroEstimates
