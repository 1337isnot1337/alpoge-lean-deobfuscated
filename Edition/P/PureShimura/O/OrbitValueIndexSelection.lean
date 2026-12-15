/- Reading edition
Under the perturbed grid hypothesis, selects e+1 theta coordinates such that any
homogeneous polynomial vanishing on these coordinates along all bounded-level
Galois-invariant orbit translates of y must be zero.
-/

import P.PureShimura.H.HomogeneousVanishingOnRationalGrid
import P.PureShimura.P.ParametrizedThetaCharts

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix MvPolynomial Metric
variable {D : Datum2}

theorem exists_indices_of_orbit_vanishing (inducedMap : PerturbedGridNonvanishing) (k₀ : ℕ) : ∃ c : ℕ, ∀ (κ : Type) (θ : Vec2 D.n ℝ → κ → ℂ) V y e (X W : ℝ) (Y : ℕ), 2 ≤ X → Y ≤ X → 1 ≤ W →
    W ≤ Real.exp X → bigN θ V y e W Y → ∃ I : Fin (e + 1) → κ, ∀ (j : ℕ) (Φ : MvPolynomial (Fin (e + 1)) ℂ), Φ.IsHomogeneous j →
      (∀ α (N : ℕ), IsIntegralHom2 D N α → ((k₀ * N : ℕ) : ℝ) ≤ Real.exp ((X + j) ^ c) → realMatrix α *ᵥ y - y ∈ project2 V →
        eval (θ (realMatrix α *ᵥ y) ∘ I) Φ = 0) → Φ = 0 := by
  choose c₀ h0 using homogeneous_eq_zero_of_grid_vanishing inducedMap
  obtain ⟨c₁, h1⟩ := Finite.exists_le fun m : Fin (D.n + 1) => c₀ m
  obtain ⟨c, hc⟩ := exists_pow_bound_polynomial (Polynomial.C (k₀ : ℝ) + Polynomial.C (D.n : ℝ) *
    (2 * (Polynomial.X * (12 + 3 * Polynomial.X + 2 * Polynomial.X + Polynomial.X ^ c₁ + 1) + Polynomial.X)))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one] at hc
  refine ⟨c, fun κ θ V y e X W Y hTwoLeX hNondeg hYBound hWLeExp ⟨m, I, Ψ, combinedGeneratorSystem, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have hjCastNonneg : (0 : ℝ) ≤ j := j.cast_nonneg
  have hjAddTwoLeXAddJ : (j : ℝ) + 2 ≤ X + j := by linarith
  replace hNondeg : Y ≤ X + j := by linarith
  replace hWLeExp : W ≤ Real.exp (X + j) := hWLeExp.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at hjAddTwoLeXAddJ hNondeg hWLeExp hc z
  have hZNonneg : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ c₀ m) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ c₁) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) hWLeExp 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) hjAddTwoLeXAddJ _).trans
          (pow_le_pow_right₀ (by linarith) (h1 ⟨m, Nat.lt_succ_of_le combinedGeneratorSystem⟩)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ c₁ := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ c₁ = u at l1 u0 hc
  have hCeilExpLeExpAddOne : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ hYBound d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, hNBound, hSampleDegrees, s, -, hSampleAux⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [hSampleAux, eval_smul_homogeneous7 hΦ, z α N hNBound (le_trans ?_ (Real.exp_le_exp.2 hc)) hSampleDegrees, mul_zero]
  have hCeilExpPowMulWLe : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hCeilExpLeExpAddOne Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hNondeg (by positivity))))) hWLeExp (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) hCeilExpPowMulWLe 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)

end PureShimura2.GeometricPointStabilizers.bigN
