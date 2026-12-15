/- Reading edition
Shows rational matrices acting on the domain admit linear growth bounds on cusp sets, and
that local chart data is preserved under right multiplication by arithmetic automorphisms.
-/

import P.PureShimura.A.ArithmeticAutomorphismsOfDomain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Lattice5
open Matrix Complex Filter Topology Metric PureShimura2.L
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
open PureShimura2.H
variable {D : Datum2}

theorem exists_equivariant_bound {c : D.NilpotentConeData} (h : HasGradingProjectors c) {ε : ℝ} (ε0 : 0 < ε) : ∃ (α : SquareMatrix D.n ℚ) (B : ℝ), D.EquivariantBasisChanges D α ∧
    ∀ y ∈ c.set, ‖modularAction D α y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨π, p1, -, hPiSpec, hPiAux⟩ := h
  obtain ⟨B, hB⟩ := c.rowSchedule
  obtain ⟨s, s0, s1⟩ := exists_rat_btwn (lt_min ε0 one_pos)
  have s2 : 0 < s := by exact_mod_cast s0
  have iso := hPiAux s⁻¹ (inv_pos.2 s2)
  have k : (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) * π 4 = (s * s) • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, hPiSpec, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, hPiSpec, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.inv_zpow', neg_neg, _root_.zpow_two]
  generalize (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) = α at iso k
  have hEigen : ∀ j, realMatrix α *ᵥ (fun i => (c.N j i : ℝ)) = (s * s : ℝ) • fun i => (c.N j i : ℝ) := fun j => by
    have e : (fun i => (c.N j i : ℝ)) = countable_algebraicClosure_rat (matrixCentralizer (c.N j)) := funext fun i => (Rat.cast_intCast _).symm
    have e2 : α *ᵥ matrixCentralizer (c.N j) = (s * s) • matrixCentralizer (c.N j) := by
      rw [← p1 j, mulVec_mulVec, k, smul_mulVec]
    rw [e, realMatrix_mulVec_cast, e2]
    exact funext fun i => by simp [countable_algebraicClosure_rat]
  obtain ⟨T, hT⟩ : ∃ T : Vec2 D.n ℝ →L[ℝ] Vec2 D.n ℝ, ∀ v, T v = realMatrix α *ᵥ v := ⟨LinearMap.toContinuousLinearMap (realMatrix α).mulVecLin, fun _ => rfl⟩
  refine ⟨α, ‖T‖ * B + ε * B, iso, fun y ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have b := hB t t0 x hx y ht
  have hEigenSum : T (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = (s * s : ℝ) • ∑ j, (t j / 2) • fun i => (c.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hT, hEigen, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = S at b hEigenSum
  have e1 : modularAction D α y = T (y + S) - (s * s : ℝ) • S := by rw [map_add, hEigenSum, add_sub_cancel_right, hT]; rfl
  have e2 : ‖S‖ ≤ B + ‖y‖ := by
    have := norm_sub_le (y + S) y
    rw [add_sub_cancel_left] at this
    linarith
  have hSSqLeEps : (s * s : ℝ) ≤ ε := (mul_le_of_le_one_left s0.le (lt_min_iff.1 s1).2.le).trans (lt_min_iff.1 s1).1.le
  have hMulBound := mul_le_mul hSSqLeEps e2 (norm_nonneg _) ε0.le
  have hNormSub := norm_sub_le (T (y + S)) ((s * s : ℝ) • S)
  rw [norm_smul, Real.norm_of_nonneg (mul_self_nonneg _)] at hNormSub
  rw [e1]
  linarith [T.le_opNorm_of_le b]
theorem realMatrix_cast_eq (γ : IntGL D.n) : realMatrix (castMap2 γ) = hgZero2 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem actOn_intCast_eq_arithmeticAction (α : SquareMatrix D.n ℚ) (γ : IntGL D.n) (y : Vec2 D.n ℝ) : modularAction D (α * castMap2 γ) y = modularAction D α (act2 γ y) := by
  show realMatrix (α * castMap2 γ) *ᵥ y = realMatrix α *ᵥ hgZero2 ℝ γ *ᵥ y
  rw [ratMatrixToReal_mul, realMatrix_cast_eq, mulVec_mulVec]
theorem chartData_mul_arithAut {q : ℕ} {α : SquareMatrix D.n ℚ} (h : HasBoundedDenominator D q α) {γ : IntGL D.n} (g : IsAut2 D.L D.y₀ γ) : HasBoundedDenominator D q (α * castMap2 γ) := by
  refine ⟨⟨(rank_mul_eq_left_of_isUnit_det _ α (isUnit_det_of_right_inverse (cast_integral_matrix_inv_products (R := ℚ) γ).1)).trans h.1.1, rfl,
    harm.mul h.1.2.2.1 (cast_matrix_intertwines_ad g), fun y hy => ?_⟩, fun i j => ?_⟩
  · show modularAction D (α * castMap2 γ) y ∈ D.X
    rw [actOn_intCast_eq_arithmeticAction]
    exact h.1.2.2.2 _ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms g hy)
  rw [mul_apply]
  refine Finset.sum_induction _ (fun x : ℚ => x.den ∣ q) (fun a b ha hb => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd ha hb))
    (one_dvd q) fun k _ => (Rat.mul_den_dvd _ _).trans ?_
  rw [show (castMap2 γ k j).den = 1 from Rat.den_intCast _, mul_one]
  exact h.2 i k

end PureShimura2.Z.Lattice5
