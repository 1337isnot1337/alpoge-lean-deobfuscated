import RationalAbc.Size

/-!
# Why the chosen parameters work

For j ≥ 2, write s = (depth j + 1)² and t = 2 · depthExponent j + 5.
The degree is D = 400st and the rank is r = 600j. The difficult inequality
becomes j(3092s + 1) ≤ 396st. The choice of t gives 11t ≥ 86j + 11,
so 396st ≥ 3096js + 396s. This leaves room for the extra j.
-/

namespace RationalAbcReading

-- Project 11 · P.M41697 · lines 94–94
def DegreeBalance (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

-- Project 11 · P.M09223 · lines 47–48
def AdmissibleParameters : Prop := ∀ j : ℕ, 2 ≤ j → DegreeBalance j (rankParameter j) (depth j) (degreeParameter j) (ambientDegree j) ∧ 1000 ≤ scaleParameter j ∧
  3 * rankParameter j + 5 ≤ instanceSize j ∧ depth j + 1 ≤ instanceSize j

-- Project 11 · P.M59357 · lines 6–47
-- The floor in the depth exponent costs at most j / 11. Clear the denominator.
private lemma depthExponent_lower_bounds (j : ℕ) (hj : 2 ≤ j) : 4 ≤ depthExponent j ∧ 86 * j + 11 ≤ 11 *
    (2 * depthExponent j + 5) := by
  unfold depthExponent
  omega

private lemma sixteen_le_depth (j : ℕ) (hj : 2 ≤ j) : 16 ≤ depth j :=
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ depthExponent j := Nat.pow_le_pow_right (by norm_num) (depthExponent_lower_bounds j hj).1

private lemma polynomialPart_le_instanceSize (j : ℕ) : (rankParameter j + 2) ^ 3 * (ambientDegree j + 1) ≤ instanceSize j := by
  unfold instanceSize requiredSize
  omega

-- Check the degree inequality, the minimum scale and both lower bounds on size.
theorem parameters_admissible : AdmissibleParameters := by
  intro j hj
  have hL := (depthExponent_lower_bounds j hj).2
  have hm := sixteen_le_depth j hj
  have hPolynomialPart := polynomialPart_le_instanceSize j
  have hs : 289 ≤ (depth j + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  -- After canceling 2Djr, the degree inequality reduces to the key bound below.
  -- The coefficient 3092 collects 77 · 40 from the ambient degree and 12 from the balance.
  · unfold DegreeBalance ambientDegree degreeParameter scaleParameter rankParameter
    generalize (depth j + 1) ^ 2 = s at hs ⊢
    generalize 2 * depthExponent j + 5 = t at hL ⊢
    have key : j * (3092 * s + 1) ≤ 396 * s * t := by nlinarith
    nlinarith [key]
  -- The scale is 40s, where s ≥ 17².
  · unfold scaleParameter
    omega
  -- The cubic factor already dominates the rank requirement.
  · have hr : 3 * rankParameter j + 5 ≤ (rankParameter j + 2) ^ 3 := by
      generalize rankParameter j = r
      have h4 : 2 ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc 3 * r + 5 ≤ 2 ^ 2 * (r + 2) := by norm_num; omega
        _ ≤ (r + 2) ^ 2 * (r + 2) := Nat.mul_le_mul_right _ h4
        _ = (r + 2) ^ 3 := by ring
    have : (rankParameter j + 2) ^ 3 ≤ (rankParameter j + 2) ^ 3 * (ambientDegree j + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- The ambient degree term alone covers depth + 1.
  · have hN : depth j + 1 ≤ ambientDegree j + 1 := by
      unfold ambientDegree scaleParameter
      nlinarith
    have : ambientDegree j + 1 ≤ (rankParameter j + 2) ^ 3 * (ambientDegree j + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega

end RationalAbcReading
