/- Reading edition
Establishes basic properties of the gcd content and primitive part of integer vectors,
including divisibility, negation behaviour, and the factorizations of dot products and
squared norms.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyCaseSplit

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

namespace PrimitivePartFacts

variable {d : ℕ}

theorem content_nonneg (x : Fin d → ℤ) : 0 ≤ content2 x :=
  Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd (s := Finset.univ) (f := x))

theorem content_dvd_coord (x : Fin d → ℤ) (i : Fin d) : content2 x ∣ x i :=
  Finset.gcd_dvd (Finset.mem_univ i)

theorem content_eq_zero_iff2 (x : Fin d → ℤ) : content2 x = 0 ↔ x = 0 := by
  unfold content2
  rw [Finset.gcd_eq_zero_iff, funext_iff]
  simp

theorem eq_content_smul_primitive (x : Fin d → ℤ) : x = content2 x • primitivePart x := by
  funext i
  simp only [primitivePart, Pi.smul_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' (content_dvd_coord x i)).symm

theorem content_primitive_eq_one {x : Fin d → ℤ} (hx : x ≠ 0) : content2 (primitivePart x) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) hi

theorem content_neg (x : Fin d → ℤ) : content2 (-x) = content2 x := by
  apply Int.dvd_antisymm (content_nonneg _) (content_nonneg _)
  · exact Finset.dvd_gcd fun i _ => by simpa using content_dvd_coord (-x) i
  · exact Finset.dvd_gcd fun i _ => by simpa using (content_dvd_coord x i).neg_right

theorem primitive_neg (x : Fin d → ℤ) : primitivePart (-x) = -primitivePart x := by
  funext i
  simp only [primitivePart, content_neg, Pi.neg_apply]
  exact Int.neg_ediv_of_dvd (content_dvd_coord x i)

theorem dot_eq_content_mul_primitive_dot (x y : Fin d → ℤ) : x ⬝ᵥ y = content2 x * (primitivePart x ⬝ᵥ y) := by
  conv_lhs => rw [eq_content_smul_primitive x]
  rw [smul_dotProduct, smul_eq_mul]

theorem normSq_nonneg4 (x : Fin d → ℤ) : 0 ≤ normSq4 x := by
  unfold normSq4 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem normSq_eq_content_sq_mul (x : Fin d → ℤ) : normSq4 x = content2 x ^ 2 * normSq4 (primitivePart x) := by
  unfold normSq4
  conv_lhs => rw [eq_content_smul_primitive x]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

end PrimitivePartFacts

open PrimitivePartFacts in
theorem primitive_part_facts_hold : PrimitivePartFacts := by
  intro d x y
  refine ⟨content_nonneg x, content_dvd_coord x, fun hx => ⟨?_, content_primitive_eq_one hx⟩,
    eq_content_smul_primitive x, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (content_nonneg x) fun h => hx ((content_eq_zero_iff2 x).1 h.symm)
  · rw [primitive_neg]
    simp [normSq4]
  · rw [dot_eq_content_mul_primitive_dot, mul_eq_zero, content_eq_zero_iff2, or_comm]
  · rcases eq_or_ne x 0 with hx | hx
    · have h0 : primitivePart x = 0 := by
        funext i
        simp [primitivePart, hx]
      rw [h0, hx]
    · have hg : 1 ≤ content2 x := lt_of_le_of_ne (content_nonneg x)
        (fun h => hx ((content_eq_zero_iff2 x).1 h.symm))
      rw [normSq_eq_content_sq_mul x]
      have hp := normSq_nonneg4 (primitivePart x)
      have : 1 ≤ content2 x ^ 2 := one_le_pow₀ hg
      nlinarith

end ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation
