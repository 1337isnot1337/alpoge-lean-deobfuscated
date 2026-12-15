/- Reading edition
Proves that a total degree bound on bivariate rational polynomials is stable under sums,
products, powers and constants, and hence preserved by the affine shift written as a ring
homomorphism on monomials.
-/

module
public import P.Arithmetic.C.CurveCountingInputStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial

private lemma degree_bound_mono2 {G : ℚ[X][X]} {r s : ℕ} (hrs : r ≤ s) (hG : totalDegreeLe G r) :
    totalDegreeLe G s :=
  fun i j h => hG i j (by omega)

private lemma degree_bound_sum2 {ι : Type*} {s : Finset ι} {f : ι → ℚ[X][X]} {r : ℕ}
    (hf : ∀ k ∈ s, totalDegreeLe (f k) r) : totalDegreeLe (∑ k ∈ s, f k) r := by
  intro i j h
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k hk => hf k hk i j h

private lemma degree_bound_add {G H : ℚ[X][X]} {r : ℕ} (hG : totalDegreeLe G r) (hH : totalDegreeLe H r) :
    totalDegreeLe (G + H) r := by
  intro i j h
  rw [coeff_add, coeff_add, hG i j h, hH i j h, add_zero]

private lemma degree_bound_mul {G H : ℚ[X][X]} {r s : ℕ} (hG : totalDegreeLe G r) (hH : totalDegreeLe H s) :
    totalDegreeLe (G * H) (r + s) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff]
  refine Finset.sum_eq_zero fun kl hCeil => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun combinedGeneratorSystem hmn => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hCeil hmn
  by_cases h1 : r < kl.1 + combinedGeneratorSystem.1
  · rw [hG _ _ h1, zero_mul]
  · rw [hH kl.2 combinedGeneratorSystem.2 (by omega), mul_zero]

private lemma degree_bound_const (c : ℚ) : totalDegreeLe (C (C c)) 0 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_C]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma degree_bound_C_X : totalDegreeLe (C X) 1 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_X]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma degree_bound_X : totalDegreeLe (X : ℚ[X][X]) 1 := by
  intro i j h
  rw [coeff_X]
  split_ifs with hi
  · subst hi
    rw [coeff_one]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma degree_bound_pow {G : ℚ[X][X]} {r : ℕ} (hG : totalDegreeLe G r) (n : ℕ) :
    totalDegreeLe (G ^ n) (n * r) := by
  induction n with
  | zero => simpa using degree_bound_const 1
  | succ n ih => simpa [pow_succ, Nat.succ_mul] using degree_bound_mul ih hG

private lemma bivariate_monomial_expansion (G : ℚ[X][X]) :
    G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, C (C ((G.coeff i).coeff j)) * (C X) ^ j * X ^ i := by
  calc G = ∑ i ∈ G.support, C (G.coeff i) * X ^ i := G.as_sum_support_C_mul_X_pow
    _ = _ := Finset.sum_congr rfl fun i _ => by
      conv_lhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]

private def bivariateShiftHom (a b : ℚ) : ℚ[X][X] →+* ℚ[X][X] :=
  (compRingHom (X + C (C b))).comp (mapRingHom (compRingHom (X + C a)))

private lemma shift_eq_shiftAlgHom (G : ℚ[X][X]) (a b : ℚ) : shift G a b = bivariateShiftHom a b G := rfl

private lemma shiftAlgHom_const (a b c : ℚ) : bivariateShiftHom a b (C (C c)) = C (C c) := by
  simp [bivariateShiftHom]

private lemma shiftAlgHom_C_X (a b : ℚ) : bivariateShiftHom a b (C X) = C X + C (C a) := by
  simp [bivariateShiftHom]

private lemma shiftAlgHom_X (a b : ℚ) : bivariateShiftHom a b X = X + C (C b) := by
  simp [bivariateShiftHom]

theorem shift_preserves_degree_bound : ShiftPreservesDegreeBound := by
  intro G a b r hG
  rw [shift_eq_shiftAlgHom, bivariate_monomial_expansion G, map_sum]
  refine degree_bound_sum2 fun i _ => ?_
  rw [map_sum]
  refine degree_bound_sum2 fun j hj => ?_
  have hij : i + j ≤ r := by
    by_contra h
    exact (mem_support_iff.mp hj) (hG i j (by omega))
  rw [map_mul, map_mul, map_pow, map_pow, shiftAlgHom_const, shiftAlgHom_C_X, shiftAlgHom_X]
  have hx : totalDegreeLe (C X + C (C a) : ℚ[X][X]) 1 :=
    degree_bound_add degree_bound_C_X (degree_bound_mono2 (by omega) (degree_bound_const a))
  have hy : totalDegreeLe (X + C (C b) : ℚ[X][X]) 1 :=
    degree_bound_add degree_bound_X (degree_bound_mono2 (by omega) (degree_bound_const b))
  refine degree_bound_mono2 ?_
    (degree_bound_mul (degree_bound_mul (degree_bound_const _) (degree_bound_pow hx j))
      (degree_bound_pow hy i))
  omega

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
