/- Reading edition
Establishes scaling laws for curve roots and a derivative invariant, bounds complex roots,
and gives explicit house estimates for products and remainders in number fields.
-/

import P.ExplicitBounds.C.CurveNormsDerivativesAndDehomogenization
import P.ExplicitBounds.S.SmallIntegralGeneratorsAndDiscriminants

noncomputable section

namespace ArithBounds.Curves2

open NumberField Polynomial Module ArithmeticCore.D

theorem discriminant_eval_scaled_ne_zero {K : Type} [Field K] {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G)
    {x t : K} (hx : x ≠ 0) (h₁ : MvPolynomial.eval ![1, t] (normInAdjoinRoot G (derivative G)) ≠ 0) :
    MvPolynomial.eval ![x, x * t] (normInAdjoinRoot G (derivative G)) ≠ 0 := by
  have h := eval_scaled_of_is_homogeneous (discriminant_isHomogeneous hG) x 1 t
  rw [mul_one] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ hx) h₁

theorem eval_scaled_root {K : Type} [Field K] {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G)
    {s t : K} (x : K) (h : G.eval₂ (MvPolynomial.eval ![1, t]) s = 0) :
    G.eval₂ (MvPolynomial.eval ![x, x * t]) (s * x ^ a) = 0 := by
  have h' := eval_scale hG x 1 t s
  rwa [mul_one, h, mul_zero, mul_comm (x ^ a)] at h'

theorem norm_root_le {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : 0 ≤ μ) (c : ℕ → ℂ) (y : ℂ)
    (hc : ∀ i < N, ‖c i‖ ≤ μ ^ (N - i)) (hy : y ^ N + ∑ i ∈ Finset.range N, c i * y ^ i = 0) :
    ‖y‖ ≤ N * μ := by
  by_contra! hlt
  have hMuLeNMul : μ ≤ N * μ := le_mul_of_one_le_left hμ (by exact_mod_cast hN)
  have hy0 : 0 < ‖y‖ := hμ.trans_lt (hMuLeNMul.trans_lt hlt)
  have hsum : ‖y‖ ^ N ≤ N * (μ * ‖y‖ ^ (N - 1)) := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_left hy, norm_neg]
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ μ * ‖y‖ ^ (N - 1))
      fun i hi ↦ ?_).trans_eq (by simp)
    obtain ⟨k, hk⟩ : ∃ k, N - i = k + 1 := ⟨N - i - 1, by simp at hi; omega⟩
    calc ‖c i * y ^ i‖ ≤ μ ^ (N - i) * ‖y‖ ^ i := by
          rw [norm_mul, norm_pow]; gcongr; exact hc i (Finset.mem_range.1 hi)
      _ = μ * μ ^ k * ‖y‖ ^ i := by rw [hk, pow_succ']
      _ ≤ μ * ‖y‖ ^ k * ‖y‖ ^ i := by gcongr; exact hMuLeNMul.trans hlt.le
      _ = μ * ‖y‖ ^ (N - 1) := by rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [← pow_sub_one_mul (by omega : N ≠ 0)] at hsum
  have hpos : 0 < ‖y‖ ^ (N - 1) := pow_pos hy0 _
  nlinarith

theorem norm_mul_le_house {F : Type} [Field F] [NumberField F] (w : F) (x : 𝓞 F) (φ : F →+* ℂ) :
    ‖φ w‖ * |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤
      house (w * x) * max 1 (house (x : F)) ^ (finrank ℚ F - 1) := by
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  have hx := pow_le_pow_left₀ (house_nonneg (x : F)) (le_max_right 1 (house (x : F)))
    (finrank ℚ F - 1)
  calc ‖φ w‖ * |((Algebra.norm ℤ x : ℤ) : ℝ)|
      ≤ ‖φ w‖ * (‖φ x‖ * house (x : F) ^ (finrank ℚ F - 1)) := by
        rw [hN]; gcongr; exact norm_norm_le_norm_mul_house_pow _ φ
    _ = ‖φ (w * x)‖ * house (x : F) ^ (finrank ℚ F - 1) := by rw [map_mul, norm_mul, mul_assoc]
    _ ≤ house (w * x) * max 1 (house (x : F)) ^ (finrank ℚ F - 1) :=
        mul_le_mul (norm_embedding_le_house _ φ) hx (pow_nonneg (house_nonneg _) _)
          (house_nonneg _)

theorem exists_house_remainder_le {F : Type} [Field F] [NumberField F] (x u : 𝓞 F) (hx : x ≠ 0) :
    ∃ q : 𝓞 F, house ((u - q * x : 𝓞 F) : F) ≤
      house (x : F) *
        (finrank ℚ F * (Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2) ^ finrank ℚ F) := by
  obtain ⟨θ, hθ, hHouseBound⟩ := NumberFieldBounds.exists_integral_generator_house_le F
  obtain ⟨pb, hpb⟩ := NumberFieldBounds.exists_powerBasis_of_adjoin_eq_top (θ : F) hθ
  set M : ℝ := Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2
  have hM : 1 ≤ M := by
    have : 0 ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F := by positivity
    linarith
  set r := pb.basis.repr ((u : F) / x)
  set q : 𝓞 F := ∑ k, (⌊r k⌋ : 𝓞 F) * θ ^ (k : ℕ)
  refine ⟨q, ?_⟩
  have hsum : (u : F) / x = ∑ k, (r k : F) * (θ : F) ^ (k : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr ((u : F) / x)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerBasis.coe_basis, hpb, Algebra.smul_def]
    rfl
  have hq : (q : F) = ∑ k, ((⌊r k⌋ : ℤ) : F) * (θ : F) ^ (k : ℕ) := by
    push_cast [q]
    rfl
  have heq : ((u - q * x : 𝓞 F) : F) =
      x * ∑ k, ((Int.fract (r k) : ℚ) : F) * (θ : F) ^ (k : ℕ) := by
    have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
    have h : ((u - q * x : 𝓞 F) : F) = x * ((u : F) / x - q) := by
      push_cast
      field_simp
    rw [h, hsum, hq, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.fract]
    push_cast
    ring
  rw [heq]
  refine (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ ↦ ?_
  rw [canonicalEmbedding.apply_at, map_sum]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ M ^ finrank ℚ F)
    fun k _ ↦ ?_).trans_eq (by simp [pb.finrank])
  rw [map_mul, map_pow, map_ratCast, norm_mul, norm_pow, Complex.norm_ratCast]
  have hf : |((Int.fract (r k) : ℚ) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by exact_mod_cast Int.fract_nonneg (r k))]
    exact_mod_cast (Int.fract_lt_one (r k)).le
  have hEmbeddingNormLe : ‖φ θ‖ ≤ M := (norm_embedding_le_house _ φ).trans (by linarith)
  calc |((Int.fract (r k) : ℚ) : ℝ)| * ‖φ θ‖ ^ (k : ℕ) ≤ 1 * M ^ (k : ℕ) := by gcongr
    _ ≤ M ^ finrank ℚ F := by
        rw [one_mul]; exact pow_le_pow_right₀ hM (by rw [pb.finrank]; exact k.2.le)

end ArithBounds.Curves2
