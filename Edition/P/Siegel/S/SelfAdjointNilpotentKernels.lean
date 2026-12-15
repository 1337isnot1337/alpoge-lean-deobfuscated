/- Reading edition
Shows an operator self-adjoint for a positive definite form has nilpotent powers killing
only its own kernel, giving gradient stability that places the intersection with the
polarization kernel inside the commutator span.
-/

import Mathlib
import P.Siegel.A.AtypicalAnalyticFrameworkAssembly

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

private lemma mulVec_eq_zero_of_sq_mulVec_eq_zero {n : Type} [Fintype n] {H z : Matrix n n ℝ}
    (hH : H.PosDef) (hz : zᵀ * H = H * z) (v : n → ℝ) (h : z *ᵥ (z *ᵥ v) = 0) :
    z *ᵥ v = 0 := by
  by_contra hNonzero
  have hpos := hH.dotProduct_mulVec_pos hNonzero
  have hHermitianFormZero : star (z *ᵥ v) ⬝ᵥ H *ᵥ (z *ᵥ v) = 0 := by
    rw [star_trivial, mulVec_mulVec, ← hz, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, h, zero_dotProduct]
  linarith

private lemma mul_eq_zero_of_sq_mul_eq_zero {n : Type} [Fintype n] [DecidableEq n]
    {H z : Matrix n n ℝ} (hH : H.PosDef) (hz : zᵀ * H = H * z) (M : Matrix n n ℝ)
    (h : z * (z * M) = 0) : z * M = 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  apply mulVec_eq_zero_of_sq_mulVec_eq_zero hH hz
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, h, Matrix.zero_mulVec]

private lemma mul_eq_zero_of_pow_mul_eq_zero2 {n : Type} [Fintype n] [DecidableEq n]
    {H z : Matrix n n ℝ} (hH : H.PosDef) (hz : zᵀ * H = H * z) (k : ℕ) (M : Matrix n n ℝ)
    (h : z ^ (k + 1) * M = 0) : z * M = 0 := by
  induction k generalizing M with
  | zero => simpa using h
  | succ k ih =>
    apply mul_eq_zero_of_sq_mul_eq_zero hH hz
    apply ih
    rw [← mul_assoc, ← pow_succ]
    exact h

theorem exists_holomorphic_locus_chart : hHost := by
  intro g J L hJProperties hJCondition hLCondition hIdealProp z hz
  obtain ⟨hZMemLevel, hZMemAnti⟩ := Submodule.mem_inf.mp hz
  have hanti : z * J + J * z = 0 := by simpa [pp] using hZMemAnti
  have hzJ : z * J = -(J * z) := eq_neg_of_add_eq_zero_left hanti
  obtain ⟨hJSq, -, hH⟩ := hJProperties
  have hZSelfAdjoint : zᵀ * (-(Matrix.J (Fin g) ℝ * J)) = (-(Matrix.J (Fin g) ℝ * J)) * z := by
    have hSymplecticLie : zᵀ * Matrix.J (Fin g) ℝ = -(Matrix.J (Fin g) ℝ * z) :=
      eq_neg_of_add_eq_zero_left (hJCondition z hZMemLevel)
    calc zᵀ * (-(Matrix.J (Fin g) ℝ * J)) = -((zᵀ * Matrix.J (Fin g) ℝ) * J) := by
          rw [mul_neg, mul_assoc]
      _ = Matrix.J (Fin g) ℝ * (z * J) := by rw [hSymplecticLie, neg_mul, neg_neg, mul_assoc]
      _ = (-(Matrix.J (Fin g) ℝ * J)) * z := by rw [hzJ, mul_neg, neg_mul, mul_assoc]
  have hJMulPowMem : ∀ m : ℕ, J * z ^ (m + 1) ∈ L := by
    intro m
    induction m with
    | zero =>
      have hCommPow2 : J * z ^ (0 + 1) = (1 / 2 : ℝ) • (J * z - z * J) := by
        rw [hzJ, zero_add, pow_one]
        module
      rw [hCommPow2]
      exact L.smul_mem _ (hIdealProp z hZMemLevel)
    | succ m ih =>
      have hright : (J * z ^ (m + 1)) * z = J * z ^ (m + 1 + 1) := by
        rw [mul_assoc, ← pow_succ]
      have hleft : z * (J * z ^ (m + 1)) = -(J * z ^ (m + 1 + 1)) := by
        rw [← mul_assoc, hzJ, neg_mul, mul_assoc, ← pow_succ']
      have hCommPow2 : J * z ^ (m + 1 + 1) =
          (1 / 2 : ℝ) • ((J * z ^ (m + 1)) * z - z * (J * z ^ (m + 1))) := by
        rw [hright, hleft]
        module
      rw [hCommPow2]
      exact L.smul_mem _ (hLCondition _ ih z hZMemLevel)
  have hCommuteSquare : Commute J (z * z) := by
    show J * (z * z) = z * z * J
    rw [mul_assoc z z J, hzJ, mul_neg, ← mul_assoc z J z, hzJ, neg_mul, neg_neg, mul_assoc]
  have hodd : ∀ n : ℕ, z * (z * z) ^ (n + 1) ∈ minimalBreakpoints (L : Set (MatrixFamily g ℝ)) := by
    intro n
    set W := (z * z) ^ (n + 1) with hW
    have hJCommuteW : Commute J W := hCommuteSquare.pow_right _
    have hZCommuteW : Commute z W := ((Commute.refl z).mul_right (Commute.refl z)).pow_right _
    have hJWMmemL : J * W ∈ L := by
      have hWEqEvenPow : W = z ^ (2 * n + 1 + 1) := by
        rw [hW, ← sq, ← pow_mul]
        congr 1
      rw [hWEqEvenPow]
      exact hJMulPowMem _
    have hJzMem : J * z ∈ L := by simpa using hJMulPowMem 0
    have hJWMulJZ : (J * W) * (J * z) = -(z * W) := by
      calc (J * W) * (J * z) = J * (W * J) * z := by simp only [mul_assoc]
        _ = (J * J) * (W * z) := by rw [← hJCommuteW.eq]; simp only [mul_assoc]
        _ = -(z * W) := by rw [hJSq, neg_one_mul, ← hZCommuteW.eq]
    have hJZMulJW : (J * z) * (J * W) = z * W := by
      calc (J * z) * (J * W) = J * (z * J) * W := by simp only [mul_assoc]
        _ = -((J * J) * (z * W)) := by rw [hzJ]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = z * W := by rw [hJSq, neg_one_mul, neg_neg]
    have hzWBracket : z * W = (-1 / 2 : ℝ) • ((J * W) * (J * z) - (J * z) * (J * W)) := by
      rw [hJWMulJZ, hJZMulJW]
      module
    rw [hzWBracket]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J * W, hJWMmemL, J * z, hJzMem, rfl⟩)
  have hZMulPolyMem : ∀ s : Polynomial ℝ,
      z * ((z * z) * Polynomial.aeval (z * z) s) ∈ minimalBreakpoints (L : Set (MatrixFamily g ℝ)) := by
    intro s
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← pow_succ']
    exact Submodule.smul_mem _ _ (hodd i)
  have hint : IsIntegral ℝ (z * z) := IsIntegral.of_finite ℝ (z * z)
  obtain ⟨q, hpq, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (minpoly.ne_zero hint) 0
  have hQConstNeZero : q.coeff 0 ≠ 0 := by
    rw [Polynomial.C_0, sub_zero, Polynomial.X_dvd_iff] at hq
    exact hq
  have hMinpolyFactorEval : (z * z) ^ Polynomial.rootMultiplicity 0 (minpoly ℝ (z * z)) *
      Polynomial.aeval (z * z) q = 0 := by
    have := minpoly.aeval ℝ (z * z)
    rw [hpq] at this
    simpa using this
  set Q := Polynomial.aeval (z * z) q with hQDef
  have hZMulQZero : z * Q = 0 := by
    apply mul_eq_zero_of_pow_mul_eq_zero2 hH hZSelfAdjoint (2 * Polynomial.rootMultiplicity 0 (minpoly ℝ (z * z)))
    rw [pow_succ', pow_mul, sq, mul_assoc, hMinpolyFactorEval, mul_zero]
  have hQ : Q = (z * z) * Polynomial.aeval (z * z) (Polynomial.divX q) +
      algebraMap ℝ (MatrixFamily g ℝ) (q.coeff 0) := by
    rw [hQDef]
    nth_rewrite 1 [← Polynomial.X_mul_divX_add q]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have hsum : z * ((z * z) * Polynomial.aeval (z * z) (Polynomial.divX q)) =
      -(q.coeff 0 • z) := by
    rw [hQ, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at hZMulQZero
    exact eq_neg_of_add_eq_zero_left hZMulQZero
  have hzeq : z = (-(q.coeff 0)⁻¹) • (z * ((z * z) *
      Polynomial.aeval (z * z) (Polynomial.divX q))) := by
    rw [hsum, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hQConstNeZero, one_smul]
  rw [hzeq]
  exact Submodule.smul_mem _ _ (hZMulPolyMem _)

end Siegel2.AnalyticUniformization
