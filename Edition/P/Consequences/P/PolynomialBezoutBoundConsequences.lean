/- Reading edition
Combines degree-bounded Bézout identities for coprime polynomials with an assumed
coefficient bound to derive two polynomial estimates under a lifted growth function.
-/

module
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs
public import P.Consequences.D.DegreeBoundedPolynomialBezout

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open NumberField Polynomial StatementData ArithmeticCore.V.Vojta

variable {F : Type} [Field F] [NumberField F]

private theorem polynomial_bound_zero (g : ℕ) : PolynomialHeightBound g (0 : F[X]) :=
  ⟨by simp, fun _ => by simp⟩

private theorem polynomial_bound_one (g : ℕ) : PolynomialHeightBound g (1 : F[X]) :=
  ⟨by simp, fun k => by rw [coeff_one]; split_ifs <;> simp⟩

private theorem exists_bezout_of_nat_degree_le {K : Type} [Field K] {A B : K[X]} {g : ℕ}
    (hA : A.natDegree ≤ g) (hB : B.natDegree ≤ g) (h : IsCoprime A B) :
    ∃ u v : K[X], u.natDegree ≤ g ∧ v.natDegree ≤ g ∧ u * A + v * B = 1 := by
  have hmax := max_le hA hB
  rcases Nat.eq_zero_or_pos (max A.natDegree B.natDegree) with h0 | hn
  · have hANatDegreeZero : A.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_left _ _)
    have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_right _ _)
    obtain ⟨u₀, v₀, huv⟩ := h
    rw [eq_C_of_natDegree_eq_zero hANatDegreeZero, eq_C_of_natDegree_eq_zero hB0] at huv ⊢
    refine ⟨C (u₀.coeff 0), C (v₀.coeff 0), by simp, by simp, ?_⟩
    have h₀ := congr_arg (coeff · 0) huv
    simp only [coeff_add, coeff_mul_C, coeff_one_zero] at h₀
    rw [← C_mul, ← C_mul, ← C_add, h₀, C_1]
  · obtain ⟨u, v, huv, hu, hWitness⟩ := ArithmeticResults.AuxiliaryLemmas.exists_bezout_natDegree_le_pred K A B _ h hn rfl
    exact ⟨u, v, hu.trans (by omega), hWitness.trans (by omega), huv⟩

theorem derive_paired_polynomial_bounds : BezoutAndQuotientReduction := by
  intro G G' hL hC
  have hG (g : ℕ) : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
  refine ⟨fun g F _ _ A B hA hB hAB => ?_, fun g F _ _ A q hANatDegreeZero hA hqProp => ?_⟩
  · obtain ⟨u₀, v₀, hu0, hv₀, h₀⟩ := exists_bezout_of_nat_degree_le hA.1 hB.1 hAB
    obtain ⟨u, v, -, -, hu, hWitness, h⟩ :=
      hC g g F A B 1 le_rfl hA hB (polynomial_bound_one g) ⟨u₀, v₀, hu0, hv₀, h₀⟩
    exact ⟨u, v, hu.mono (hG g), hWitness.mono (hG g), h⟩
  · have hq : q.natDegree ≤ g := by
      rcases eq_or_ne q 0 with rfl | hqPos2
      · simp
      · have := hqProp.1
        rw [natDegree_mul hANatDegreeZero hqPos2] at this
        omega
    obtain ⟨u, v, -, -, hu, -, h⟩ := hC g q.natDegree F A 0 (A * q) hq hA (polynomial_bound_zero g) hqProp
      ⟨q, 0, le_rfl, by simp, by ring⟩
    rw [mul_zero, add_zero, mul_comm] at h
    obtain rfl := mul_left_cancel₀ hANatDegreeZero h
    exact hu.mono (hG g)

end ArithmeticResults.HomogeneousMap
