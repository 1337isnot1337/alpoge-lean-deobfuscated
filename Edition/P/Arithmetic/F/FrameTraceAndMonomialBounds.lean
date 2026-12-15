/- Reading edition
Derives local lattice membership and archimedean norm bounds from trace coefficients, then
bounds Eisenstein monomials at finite and infinite places.
-/

module
public import P.Arithmetic.F.FrameMonomialCoefficientIndependence
public import P.Arithmetic.F.FrameIntegralityFromTraceCoefficients
public import P.Arithmetic.F.FrameHeightFromTraceCoefficients

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace FrameSystem

variable {S : FrameSystem F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {b : Fin m → K}

private theorem valuation_natCast_le_one9 (N : ℕ) : l.valuation F (N : F) ≤ 1 := by
  simpa using l.valuation_le_one (N : 𝓞 F)

theorem factorial_smul_mem_of_trace_bounds (hE : S.FrameBounds E k n D) {s : K} (hs : s ∈ E) {N : ℕ}
    (h : ∀ c j i, j < n →
      l.valuation F (N * ((S.frame c).tracePoly ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ 1) :
    ((n.factorial * N : ℕ) : F) • s ∈ S.localLattice E k l := by
  refine mem_localLattice.2 ⟨E.smul_mem _ hs, fun c _ => ?_⟩
  have hu := (hE.isBounded c s hs).1
  have hf : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [map_smul]
  refine Frame.mem_integral_closure_of_trace_integral (IsIntegral.smul _ hu) (hE.degree_le c) fun j hj i => ?_
  have key : ∀ x : F, (n.factorial : F)⁻¹ * (((n.factorial * N : ℕ) : F) ^ (j + 1) * x) =
      ((n.factorial * N : ℕ) : F) ^ j * (N * x) := fun x => by push_cast; field_simp; ring
  rw [_root_.smul_pow, Frame.tracePoly_smul (hu.pow _), coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, key,
    map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (valuation_natCast_le_one9 _) _) (h c j i (hj.trans_le (hE.degree_le c)))

theorem norm_le_of_trace_coeff_bounds [Finite Φ] (hE : S.FrameBounds E k n D) {s : K} (hs : s ∈ E) {A : ℝ}
    (h : ∀ c j i, j < n → v (((S.frame c).tracePoly ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ A) :
    S.norm B k v s ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨c, hc, heq⟩ := exists_frame_norm_eq (S := S) (B := B) (k := k) (v := v) s
  rw [heq]
  exact Frame.height_le_of_trace_coeff_bound (hE.isBounded c s hs) (hE.degree_le c)
    fun j hj i => h c j i (hj.trans_le (hE.degree_le c))

theorem scaled_eisenstein_valuation_le_one {N : ℕ} (hb : ∀ a, (N : F) • b a ∈ S.localLattice E k l) {c : Φ}
    (hc : c ∈ S.initialData6 l) {s : K} (hs : s ∈ S.localLattice E k l) (hN : N ≠ 0) {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n)
    (i : ℕ) : l.valuation F ((N : F) ^ (n - 1) * (S.frame c).trivializedProductTraceCoeff k b γ i s) ≤ 1 := by
  classical
  have hcSpec := (mem_localLattice.1 hs).2 c hc
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hy : ∀ a, (N : F) • (S.frame c).triv k (b a) ∈ (S.frame c).localIntegralClosure l := fun a => by
    rw [← map_smul]; exact (mem_localLattice.1 (hb a)).2 c hc
  have hxi : (S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a ∈ (S.frame c).localIntegralClosure l :=
    mul_mem hcSpec (prod_mem fun a _ => pow_mem (hy a) _)
  have hxw : (S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a =
      ((N : F) ^ ∑ a, γ a)⁻¹ • ((S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a) := by
    rw [eq_inv_smul_iff₀ (pow_ne_zero _ hN')]
    simp only [Algebra.smul_def, map_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  rw [Frame.trivializedProductTraceCoeff, hxw, Frame.tracePoly_smul (Frame.integral_of_mem_order_ring hxi), coeff_smul, smul_eq_mul,
    ← mul_assoc, ← pow_sub₀ _ hN' (by omega : ∑ a, γ a ≤ n - 1), map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (valuation_natCast_le_one9 _) _) (Frame.trace_integral_coeffs hxi i)

theorem eisenstein_abs_le_of_norm_bounds [Finite Φ] (hE : S.FrameBounds E k n D) (hB : n * D ≤ B) (hBasisMem11 : ∀ a, b a ∈ E) {A : ℝ}
    (hA : 1 ≤ A) (hb : ∀ a, S.norm B k v (b a) ≤ A) {c : Φ} (hc : c ∈ S.parameterData v) {s : K} (hs : s ∈ E)
    {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n) (i : ℕ) :
    v ((S.frame c).trivializedProductTraceCoeff k b γ i s) ≤ lagrangeCoeffConstant B * n * A ^ (n - 1) * S.norm B k v s := by
  classical
  have hBounded : ∀ a, (S.frame c).HasPoleBound2 D ((S.frame c).triv k (b a)) := fun a => hE.isBounded c _ (hBasisMem11 a)
  have hu : (S.frame c).HasPoleBound2 B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) :=
    ((hE.isBounded c s hs).mul (Frame.degree_bound_prod_pow hBounded γ)).mono
      (by nlinarith [Nat.mul_le_mul_right D (show ∑ a, γ a + 1 ≤ n by omega)])
  have hProdBound : (S.frame c).matrixHeight v B (∏ a, (S.frame c).triv k (b a) ^ γ a) ≤ A ^ (n - 1) := by
    refine (Frame.matrixHeight_prod_le _ _).trans ?_
    calc ∏ a, (S.frame c).matrixHeight v B ((S.frame c).triv k (b a) ^ γ a) ≤ ∏ a, A ^ γ a := by
          refine Finset.prod_le_prod₀ (fun a _ => Frame.matrixHeight_nonneg _) fun a _ => ?_
          rw [Frame.matrixHeight_pow]
          exact pow_le_pow_left₀ (Frame.matrixHeight_nonneg _) ((frame_norm_le_norm hc _).trans (hb a)) _
      _ = A ^ ∑ a, γ a := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ A ^ (n - 1) := pow_le_pow_right₀ hA (by omega)
  have hsup : (S.frame c).matrixHeight v B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) ≤
      S.norm B k v s * A ^ (n - 1) :=
    (Frame.matrixHeight_mul_le _ _).trans
      (mul_le_mul (frame_norm_le_norm hc s) hProdBound (Frame.matrixHeight_nonneg _) (norm_nonneg2 s))
  have h0 : 0 ≤ lagrangeCoeffConstant B := zero_le_one.trans (one_le_lagrangeCoeffConstant B)
  have hDegLe : ((S.frame c).degree3 : ℝ) ≤ n := by exact_mod_cast hE.degree_le c
  refine (hu.trace_coeff_place_le i).trans ?_
  calc lagrangeCoeffConstant B * (S.frame c).degree3 * (S.frame c).matrixHeight v B
        ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a)
      ≤ lagrangeCoeffConstant B * n * (S.norm B k v s * A ^ (n - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hDegLe h0) hsup (Frame.matrixHeight_nonneg _)
          (mul_nonneg h0 (Nat.cast_nonneg _))
    _ = _ := by ring

end FrameSystem

end ArithmeticCore.FrobeniusProjectiveFiltration
