/- Reading edition
Derives bounds excluding consecutive square values of separable rational polynomials and
square values of separable cubics along nonconstant rational arithmetic progressions.
-/

module

public import P.Consequences.P.PowerfulValuesAndPolynomialRigidity
public import P.Consequences.P.PrimitiveSquarefreePolynomialNormalization
public import P.Consequences.S.SquarefreeMultiplierFactorialBound
public import P.Consequences.S.SquareProductsAndPowerfulDivisibility
public import P.Consequences.S.SeparableIntegerDiscriminant

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open Polynomial ArithmeticCore.V.Vojta

private theorem squareful_away_mul_mul {c a b m : ℤ} (h : IsPowerfulAwayFrom c m) :
    IsPowerfulAwayFrom (c * a * b) m := fun p hp hpPow hpAux =>
  h p hp hpPow fun hpc => hpAux (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpc _) _)

private theorem separable_comp_affine {K : Type*} [Field K] {g : K[X]} (hg : g.Separable)
    (a : K) {b : K} (hb : b ≠ 0) : (g.comp (C a + C b * X)).Separable := by
  rw [Polynomial.Separable, derivative_comp]
  have h : IsCoprime (g.comp (C a + C b * X)) ((derivative g).comp (C a + C b * X)) :=
    IsCoprime.map hg (compRingHom (C a + C b * X))
  have hu : IsUnit (derivative (C a + C b * X)) := by simpa using hb
  exact ((isCoprime_mul_unit_left_left hu _ _).2 h.symm).symm

private theorem separable_square_bound_of_lift {G G' : ℕ → ℕ} (hG : Lift G G') (hApplication : PrimitivePowerfulValueObstruction G) :
    SeparableSquareValueObstruction G' := by
  intro r hr f hFrameEstimate hfd hsq
  have hGLePow : G r ≤ G' r := hG.le (i := 1) (by simp) (by norm_num)
  have hrLe3 : r < G' r := (hG.1.lowerTail r).trans_le hGLePow
  have hfNe : f ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hfd
    omega
  obtain ⟨c, s, g, hc, hs, hg, rfl⟩ := DiscriminantIdealSquareCriterion.exists_primitive_squarefree_scaling f hfNe
  have hc0 : c ≠ 0 := hc.ne_zero
  have hu : (c : ℚ) * s ^ 2 ≠ 0 := mul_ne_zero (by exact_mod_cast hc0) (pow_ne_zero _ hs)
  have hgd : g.natDegree = r := by
    rwa [natDegree_C_mul hu, natDegree_map_eq_of_injective (RingHom.injective_int _)] at hfd
  have hgs : (g.map (Int.castRingHom ℚ)).Separable := hFrameEstimate.of_mul_right
  have hSquare5 (n : ℕ) (hn : n < G' r) : IsSquare (c * g.eval (n : ℤ)) := by
    obtain ⟨y, hy⟩ := hsq n hn
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨y / s, ?_⟩
    rw [eval_mul, eval_C, ← Int.cast_natCast, eval_intCast_map, eq_intCast] at hy
    push_cast
    field_simp
    linear_combination hy
  have hUpper2 : c ∣ (r.factorial : ℤ) :=
    DiscriminantIdealSquareCriterion.squarefree_multiplier_dvd_factorial r (G' r) c g hc hg hgd.le hrLe3 hSquare5
  refine hApplication r g c hg (by omega) hgd.le
    (DiscriminantIdealSquareCriterion.discr_ne_zero_of_separable_map_rat g (by omega) hgs) hc0 hUpper2 fun i hi => ?_
  by_cases hgi : g.eval (i : ℤ) = 0
  · exact Or.inl hgi
  · exact Or.inr (squareful_away_mul_mul
      (DiscriminantIdealSquareCriterion.powerful_away_of_square_product c _ hgi (hSquare5 i (by omega))))

theorem derive_square_and_cubic_bounds : SquareValueObstructionReduction := by
  intro G G' hG hApplication
  have hsq := separable_square_bound_of_lift hG hApplication
  refine ⟨hsq, fun g hg hdeg a b hb hVal2 => hsq 3 (by norm_num) _ (separable_comp_affine hg a hb)
    ?_ fun i hi => by simpa [eval_comp] using hVal2 i hi⟩
  rw [natDegree_comp, hdeg, mul_eq_left₀ (by norm_num)]
  compute_degree!

end ArithmeticResults.HomogeneousMap
