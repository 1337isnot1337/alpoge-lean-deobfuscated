/- Reading edition
Enumerates integer polynomials of degree and coefficients at most B, counting (2B+1)^(B+1)
of them, and covers bounded algebraic numbers by their roots to bound the set.
-/

module
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField Module Polynomial StatementData ArithmeticCore.V.Vojta

private def polyOfBoundedCoeffs (B : ℕ) (v : Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) : ℤ[X] :=
  ∑ i : Fin (B + 1), C ((v i : ℤ)) * X ^ (i : ℕ)

private theorem degree_poly_of_bounded_le (B : ℕ) (v : Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) :
    (polyOfBoundedCoeffs B v).natDegree ≤ B :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)

private theorem exists_bounded_coeff_vector {B : ℕ} {f : ℤ[X]} (hf : IntPolynomialBound B f) :
    ∃ v, polyOfBoundedCoeffs B v = f := by
  obtain ⟨hfDeg, hcoeff⟩ := hf
  refine ⟨fun i => ⟨f.coeff i, Finset.mem_Icc.mpr (abs_le.mp (hcoeff i))⟩, ?_⟩
  rw [polyOfBoundedCoeffs]
  conv_rhs =>
    rw [as_sum_range' f (B + 1) (Nat.lt_succ_of_le hfDeg)]
    simp only [← C_mul_X_pow_eq_monomial]
  exact Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i) (B + 1)

private theorem card_bounded_coeff_vectors (B : ℕ) :
    Fintype.card (Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) = (2 * B + 1) ^ (B + 1) := by
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  congr 1
  omega

private theorem mem_roots_of_minpoly_multiple {F : Type} [Field F] [NumberField F] {x : F} {f : ℤ[X]}
    {c : ℚ} (hc : c ≠ 0) (hf : f.map (Int.castRingHom ℚ) = C c * minpoly ℚ x) :
    x ∈ (f.map (Int.castRingHom F)).roots := by
  have hMinpolyNe : minpoly ℚ x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.mpr hc) hMinpolyNe (by simpa using hf.symm)
  rw [mem_roots ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hfNe), IsRoot,
    ← algebraMap_int_eq, eval_map_algebraMap, ← aeval_map_algebraMap ℚ, algebraMap_int_eq, hf]
  simp

theorem bounded_algebraic_finite : BoundedHeightCountReduction := by
  classical
  intro G G' hL hM g F _ _ hF
  have hG := hL.1
  set B := G g
  set T : Finset F := Finset.univ.biUnion fun v =>
    ((polyOfBoundedCoeffs B v).map (Int.castRingHom F)).roots.toFinset
  have hsub : {x : F | ht x ≤ g} ⊆ T := by
    intro x hx
    obtain ⟨f, c, hc, hfB, hf⟩ := hM g F x hF (by exact_mod_cast hx)
    obtain ⟨v, rfl⟩ := exists_bounded_coeff_vector hfB
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
      Multiset.mem_toFinset.mpr (mem_roots_of_minpoly_multiple hc hf)⟩
  have hT : T.card ≤ (2 * B + 1) ^ (B + 1) * B := by
    refine Finset.card_biUnion_le.trans ?_
    rw [← card_bounded_coeff_vectors, ← smul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (degree_poly_of_bounded_le B v)))
  have hB : B ≤ G^[1] g := hG.growth_le_step (i := 0) le_rfl
  have h₂ : 2 ≤ G^[1] g := le_trans (Nat.le_add_left 2 g) (hG.add_two_le_growth g)
  have hLowerBound30 : 2 * B ≤ G^[2] g := hG.val_prod_le_add h₂ hB
  have h₁ : 1 ≤ G^[2] g := hG.up (i := 1) (by omega) (by norm_num)
  have hbase : 2 * B + 1 ≤ G^[3] g := hG.val_add_le hLowerBound30 h₁
  have hBLeIter : B + 1 ≤ G^[3] g := hG.val_add_le (hG.up hB (by norm_num)) h₁
  have hPowLeIter : (2 * B + 1) ^ (B + 1) ≤ G^[4] g := hG.twice_pow_le hbase hBLeIter
  have hN : (2 * B + 1) ^ (B + 1) * B ≤ G' g :=
    hL.le (hG.val_prod_le_add hPowLeIter (hG.up hB (by norm_num))) (by norm_num)
  calc {x : F | ht x ≤ g}.encard ≤ (T : Set F).encard := Set.encard_le_encard hsub
    _ = T.card := Set.encard_coe_eq_coe_finsetCard T
    _ ≤ G' g := by exact_mod_cast hT.trans hN

end ArithmeticResults.HomogeneousMap
