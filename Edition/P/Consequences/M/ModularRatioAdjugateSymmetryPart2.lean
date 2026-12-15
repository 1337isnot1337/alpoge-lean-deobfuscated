/- Reading edition
Shows that replacing a matrix by its adjugate and swapping the two variables leaves the
modular ratio unchanged, checking the symmetry factor by factor for exponents, products,
logarithmic tails and twists.
-/

module
public import P.Consequences.M.MatrixFourierCoefficientEvennessPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

private theorem triangularCoeff_adjugate (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t) (a : ℤ)
    (b : ZMod p) (d : ℤ) : triangularCoeff c ψ.adjugate a b d = triangularCoeff c ψ d (-b) a := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * d)) (upperTriangular d (-b) a)
  have hX : (upperTriangular d (-b) a : ModMatrix p).adjugate = upperTriangular a b d := by
    simp [upperTriangular, Matrix.adjugate_fin_two_of]
  rw [hX] at h
  simp only [triangularCoeff]
  rw [h, mul_comm a d]

private theorem triangularCoeff_adjugate_neg (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (hψ : ψ.det = t) (a : ℤ) (b : ZMod p) (d : ℤ) :
    triangularCoeff c ψ.adjugate a b (-d) = triangularCoeff c ψ d b (-a) := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * -d)) (-upperTriangular d b (-a))
  have hX : (-upperTriangular d b (-a) : ModMatrix p).adjugate = upperTriangular a b (-d) := by
    simp [upperTriangular, Matrix.adjugate_fin_two_of]
  rw [hX, H.coeff_neg_matrix hF hψ] at h
  simp only [triangularCoeff]
  rw [h]
  congr 1
  ring

private theorem sub_stdAddChar_pow_symm {e : ℤ} (he : (2 * p : ℤ) ∣ e) (b : ZMod p) (u v : ℂ) :
    (u - ZMod.stdAddChar b * v) ^ e = (v - ZMod.stdAddChar (-b) * u) ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h1 : (ZMod.stdAddChar b : ℂ) * ZMod.stdAddChar (-b) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hp : (ZMod.stdAddChar b : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hfac : u - ZMod.stdAddChar b * v =
      -(ZMod.stdAddChar b : ℂ) * (v - ZMod.stdAddChar (-b) * u) := by
    linear_combination (-u) * h1
  have h2 : (-(ZMod.stdAddChar b : ℂ)) ^ (2 * (p : ℤ)) = 1 := by
    rw [show (2 * (p : ℤ)) = ((2 * p : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul, neg_sq,
      ← pow_mul, mul_comm, pow_mul, hp, one_pow]
  rw [hfac, mul_zpow, _root_.zpow_mul, h2, _root_.one_zpow, one_mul]

private theorem exponentSum_adjugate_zero (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t) :
    exponentSum2 0 c ψ.adjugate m₀ = exponentSum2 1 c ψ m₀ := by
  simp only [exponentSum2, triangularCoeff_adjugate H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem exponentSum_adjugate_one (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t) :
    exponentSum2 1 c ψ.adjugate m₀ = exponentSum2 0 c ψ m₀ := by
  simp only [exponentSum2, triangularCoeff_adjugate H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem finiteProduct_adjugate_swap (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : finiteProduct c ψ.adjugate m₀ τ₂ τ₁ = finiteProduct c ψ m₀ τ₁ τ₂ := by
  simp only [finiteProduct, triangularCoeff_adjugate H hψ]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ fun b => ?_
  exact sub_stdAddChar_pow_symm ((H.2.2 ψ hψ).2.2.1 _ _) b _ _

private def swapTripleEquiv (p : ℕ) : ℕ × ZMod p × ℕ ≃ ℕ × ZMod p × ℕ where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem logTail_adjugate_swap (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) : logTail c ψ.adjugate τ₂ τ₁ = logTail c ψ τ₁ τ₂ := by
  unfold logTail
  conv_rhs => rw [← (swapTripleEquiv p).tsum_eq]
  congr 1
  funext x
  rw [triangularCoeff_adjugate_neg hF H hψ]
  simp only [swapTripleEquiv, Equiv.coe_fn_mk]
  rw [mul_right_comm (ZMod.stdAddChar x.2.1 : ℂ)]

private theorem normalizedProduct_adjugate_swap (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) : normalizedProduct c ψ.adjugate m₀ τ₂ τ₁ = normalizedProduct c ψ m₀ τ₁ τ₂ := by
  simp only [normalizedProduct]
  rw [exponentSum_adjugate_zero H hψ, exponentSum_adjugate_one H hψ,
    finiteProduct_adjugate_swap H hψ, logTail_adjugate_swap hF H hψ,
    mul_comm (qParam p τ₂ ^ (-exponentSum2 1 c ψ m₀))]

private theorem discriminantTwist_adjugate_zero (τ : ℍ) : discriminantTwist 0 ψ.adjugate τ = discriminantTwist 1 ψ τ := by
  simp [discriminantTwist, Matrix.adjugate_fin_two, div_neg, neg_div]

private theorem discriminantTwist_adjugate_one (τ : ℍ) : discriminantTwist 1 ψ.adjugate τ = discriminantTwist 0 ψ τ := by
  simp [discriminantTwist, Matrix.adjugate_fin_two, neg_div_neg_eq]

private theorem jExponent_adjugate (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t) :
    jExponent c ψ.adjugate m₀ = jExponent c ψ m₀ := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1
  simp only [jExponent]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa using h (-((p * k : ℕ) : ℤ) ^ 2) 0

theorem IsAdmissibleData.modularRatio_adjugate_swap (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : modularRatio c ψ m₀ N₀ τ₁ τ₂ = modularRatio c ψ.adjugate m₀ N₀ τ₂ τ₁ := by
  have hAdj10 : ψ.adjugate 1 0 = -ψ 1 0 := by simp [Matrix.adjugate_fin_two]
  have he : Even (jExponent c ψ m₀) := ⟨12 * ∑ k ∈ Finset.Icc 1 m₀,
    c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0, by simp only [jExponent]; ring⟩
  simp only [modularRatio]
  rw [normalizedProduct_adjugate_swap hF H hψ, discriminantTwist_adjugate_zero, discriminantTwist_adjugate_one,
    jExponent_adjugate H hψ, ← neg_sub (modularJ τ₁) (modularJ τ₂), he.neg_zpow]
  simp only [hAdj10, neg_eq_zero]
  ring

end ArithmeticResults
