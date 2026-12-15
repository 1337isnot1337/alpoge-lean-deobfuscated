/- Reading edition
Proves that a symmetric matrix pairing with second theta derivatives in a weighted
relation family must vanish, using weighted homogeneous rescaling of theta constants.
-/

module
public import P.AbelianHeights.H.HeightAndKernelStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.LeftBaseConditionReduction
open MvPolynomial ArithmeticCore.V.Vojta Matrix

private theorem aeval_weighted_homogeneous_scale5 {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

public theorem theta_tangent_nondegeneracy : ThetaTangentNondegeneracy := by
  intro g M s R hR τ hτ E₀ hADetNeZero a κ μ B hProdNeZero hB hNondeg
  have hκ : κ ≠ 0 := left_ne_zero_of_mul hProdNeZero
  have hThetaNeZero : thetaConstant M τ a ≠ 0 := right_ne_zero_of_mul hProdNeZero
  have hQ : ∀ e e' : EvenChar g M, ∑ j, ∑ k, B j k *
      (weightedThetaSeries2 {j} M τ 0 e.1 * weightedThetaSeries2 {k} M τ 0 e'.1) = 0 := by
    intro e e'
    obtain ⟨hb, hRForall⟩ := hR a e e'
    have h := hRForall τ hτ
    dsimp only at h
    obtain ⟨h1, h2⟩ := h
    simp only [thetaGradient2] at h2
    set r := fun c => aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (thetaRootOfUnity M) (thetaConstant M τ))
      (R a e e' c) with hr
    have hAevalEq : ∀ c, aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (thetaRootOfUnity M) fun b =>
        κ * thetaConstant M τ b) (R a e e' c) = κ ^ 3 * r c := by
      intro c
      rw [show (fun o : Option (ThetaCharacteristic g M) => o.elim (thetaRootOfUnity M) fun b => κ * thetaConstant M τ b) =
        fun v => κ ^ (v.elim 0 fun _ => 1) * v.elim (thetaRootOfUnity M) (thetaConstant M τ) from
          funext fun o => by cases o <;> simp]
      exact aeval_weighted_homogeneous_scale5 (hb c).2 κ _
    set S := fun c => ∑ j, ∑ k, B j k * weightedThetaSeries2 {j, k} M τ 0 c with hS
    have hp := hNondeg e e'
    simp only [hAevalEq] at hp
    have hSumEq : ∑ c, κ ^ 3 * r c * (μ * (κ * thetaConstant M τ c) + S c) =
        κ ^ 3 * μ * κ * ∑ c, r c * thetaConstant M τ c + κ ^ 3 * ∑ c, r c * S c := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hswap : ∑ c, r c * S c = ∑ j, ∑ k, B j k * ∑ c, r c * weightedThetaSeries2 {j, k} M τ 0 c := by
      simp only [hS, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
    have hsym : ∑ j, ∑ k, B j k * (weightedThetaSeries2 {k} M τ 0 e.1 * weightedThetaSeries2 {j} M τ 0 e'.1) =
        ∑ j, ∑ k, B j k * (weightedThetaSeries2 {j} M τ 0 e.1 * weightedThetaSeries2 {k} M τ 0 e'.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hB.apply j k]
    have hScaledEq : κ ^ 3 * (2 ^ g * thetaConstant M τ a ^ 2) * (2 * ∑ j, ∑ k, B j k *
        (weightedThetaSeries2 {j} M τ 0 e.1 * weightedThetaSeries2 {k} M τ 0 e'.1)) = 0 := by
      rw [← hp, hSumEq, hswap, h1, mul_zero, zero_add]
      have h3 : ∑ j, ∑ k, B j k * ∑ c, r c * weightedThetaSeries2 {j, k} M τ 0 c =
          ∑ j, ∑ k, B j k * (2 ^ g * thetaConstant M τ a ^ 2 *
            (weightedThetaSeries2 {j} M τ 0 e.1 * weightedThetaSeries2 {k} M τ 0 e'.1 +
              weightedThetaSeries2 {k} M τ 0 e.1 * weightedThetaSeries2 {j} M τ 0 e'.1)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [h2 j k]
      rw [h3]
      have hsplit : ∑ j, ∑ k, B j k * (2 ^ g * thetaConstant M τ a ^ 2 *
          (weightedThetaSeries2 {j} M τ 0 e.1 * weightedThetaSeries2 {k} M τ 0 e'.1 +
            weightedThetaSeries2 {k} M τ 0 e.1 * weightedThetaSeries2 {j} M τ 0 e'.1)) =
          2 ^ g * thetaConstant M τ a ^ 2 *
            ((∑ j, ∑ k, B j k * (weightedThetaSeries2 {j} M τ 0 e.1 * weightedThetaSeries2 {k} M τ 0 e'.1)) +
              ∑ j, ∑ k, B j k * (weightedThetaSeries2 {k} M τ 0 e.1 * weightedThetaSeries2 {j} M τ 0 e'.1)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hsym]
      ring
    have hScaleNeZero : κ ^ 3 * (2 ^ g * thetaConstant M τ a ^ 2) * 2 ≠ 0 := by
      have : (2 : ℂ) ≠ 0 := two_ne_zero
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ hThetaNeZero))) this
    rw [← mul_assoc] at hScaledEq
    exact (mul_eq_zero.mp hScaledEq).resolve_left hScaleNeZero
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => weightedThetaSeries2 {j} M τ 0 (E₀ i).1 with hA
  have hADetUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hADetNeZero
  have hMulTransposeZero : A * B * Aᵀ = 0 := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← hQ (E₀ i) (E₀ i')]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hA, Matrix.of_apply]
    ring
  have hATDetUnit : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  calc B = A⁻¹ * (A * B * Aᵀ) * Aᵀ⁻¹ := by
        rw [Matrix.mul_assoc A, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul A hADetUnit, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv Aᵀ hATDetUnit, Matrix.mul_one]
    _ = 0 := by rw [hMulTransposeZero, Matrix.mul_zero, Matrix.zero_mul]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.LeftBaseConditionReduction
