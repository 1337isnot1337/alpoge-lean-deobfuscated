/- Reading edition
Uses biadditive polarization, independence and integral Weierstrass invariant estimates to
derive a height bound depending on the parameters d and s under the stated hypotheses.
-/

module
public import P.Consequences.E.ExplicitArithmeticCorollaryStatements

@[expose] public section

namespace ArithmeticResults

open Real WeierstrassCurve

section Abstract

variable {G : Type*} [AddCommGroup G] (H : G → ℝ)

private lemma quad_three_add_balanced
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) (x y z : G) :
    H (x + y + z) + H x + H y + H z = H (x + y) + H (y + z) + H (x + z) := by
  have hA := hH (x + y) z
  have hC := hH x (y - z)
  have hD := hH (x + z) y
  have hE := hH y z
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x + z - y by abel] at hC
  rw [show x + z + y = x + y + z by abel] at hD
  linarith

private lemma exists_biadditive_polarization2
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) :
    ∃ F : G →+ G →+ ℝ, (∀ x y, F x y = (H (x + y) - H x - H y) / 2) ∧ ∀ x, F x x = H x := by
  have h3 := quad_three_add_balanced H hH
  let F : G →+ G →+ ℝ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => (H (x + y) - H x - H y) / 2) (fun a b => by
      have := h3 x a b
      rw [← add_assoc]
      linarith))
    (fun a b => by
      ext y
      have := h3 a b y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      linarith)
  refine ⟨F, fun x y => rfl, fun x => ?_⟩
  have h0 := hH 0 0
  have hx := hH x x
  rw [add_zero, sub_zero] at h0
  rw [sub_self] at hx
  change (H (x + x) - H x - H x) / 2 = H x
  linarith

private lemma biadditive_diagonal_sum_expand (F : G →+ G →+ ℝ) {k : ℕ} (P : Fin k → G) (v : Fin k → ℤ) :
    F (∑ i, v i • P i) (∑ i, v i • P i) = ∑ i, ∑ j, F (P i) (P j) * v i * v j := by
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
    Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Abstract

private lemma one_le_invariant_size_of_integral (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ invariantSize (W.map (Int.castRingHom ℂ)) := by
  unfold invariantSize
  rw [map_c₄, map_c₆, eq_intCast, eq_intCast, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h4 : W.c₄ = 0
  · have h6 : W.c₆ ≠ 0 := by
      intro h6
      apply hΔ
      have := W.c_relation
      rw [h4, h6] at this
      linarith
    have : (1 : ℝ) ≤ |(W.c₆ : ℝ)| := by exact_mod_cast Int.one_le_abs h6
    exact le_max_of_le_right (one_le_pow₀ this)
  · have : (1 : ℝ) ≤ |(W.c₄ : ℝ)| := by exact_mod_cast Int.one_le_abs h4
    exact le_max_of_le_left (one_le_pow₀ this)

private lemma log_coefficient_size_pos (A B : ℤ) : 0 < shortCurveHeight A B :=
  Real.log_pos (lt_max_of_lt_right (by norm_num))

private lemma not_torsion_of_linearIndependent {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (hWitness : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, hS⟩
  apply hWitness
  have h1 : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp only [mul_smul, ← Finset.smul_sum, natCast_zsmul, hS]
  funext i
  have := Fintype.linearIndependent_iff.1 hP _ h1 i
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by exact_mod_cast h) hn.ne'
  · exact h

theorem height_bound_of_inv_bound_and_size : RegulatorBoundFromHeightInputs := by
  intro d s hSM hReductionInput6 hHeightLower hMatrixScale2 k W hΔ hMin2 P hP
  obtain ⟨hd, hL⟩ := hHeightLower
  have hdNonneg : (0 : ℝ) < d := one_div_pos.1 hd
  obtain ⟨A, B, e, hdisc, hReductionBound, hsize, hHeight⟩ := hSM W hΔ hMin2
  have hH : ∀ x y, canonicalHeight4 (e (x + y)) + canonicalHeight4 (e (x - y)) =
      2 * canonicalHeight4 (e x) + 2 * canonicalHeight4 (e y) := by
    intro x y
    rw [map_add, map_sub]
    exact hReductionInput6 A B hdisc _ _
  obtain ⟨F, hF, hdiag⟩ := exists_biadditive_polarization2 (fun x => canonicalHeight4 (e x)) hH
  let mulSpec : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => F (P i) (P j)
  have hreg : heightPairingDet2 (W.baseChange ℚ) P = mulSpec.det := by
    unfold heightPairingDet2
    congr 1
    ext i j
    simp only [Matrix.of_apply, mulSpec, hF, hHeight]
  have hsymm : mulSpec.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [Matrix.of_apply, mulSpec, hF, add_comm (P j) (P i)]
    ring
  set μ := 1 / (d : ℝ) * shortCurveHeight A B with hMuDef
  have hμ : 0 < μ := mul_pos hd (log_coefficient_size_pos A B)
  have hLow4 : ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, mulSpec i j * v i * v j := by
    intro v hWitness
    have hnt : ¬ IsOfFinAddOrder (e (∑ i, v i • P i)) := by
      rw [← addOrderOf_pos_iff, AddEquiv.addOrderOf_eq, addOrderOf_pos_iff]
      exact not_torsion_of_linearIndependent hP hWitness
    have h1 := hL A B hdisc hReductionBound _ hnt
    rw [← hdiag, biadditive_diagonal_sum_expand] at h1
    exact h1
  obtain ⟨U, hU⟩ := hMatrixScale2 k mulSpec μ hsymm hμ hLow4
  have hAction4 : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have h := congrFun (congrFun (Units.mul_inv U) l) l
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [funext_iff, Pi.zero_apply] at hl
    simp [hl] at h
  have hProdBound : μ ^ k ≤ ∏ l, ∑ i, ∑ j, mulSpec i j * (U : Matrix (Fin k) (Fin k) ℤ) l i *
      (U : Matrix (Fin k) (Fin k) ℤ) l j := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k => μ)
      (fun _ _ => hμ.le) (fun l _ => hLow4 _ (hAction4 l))
    simpa using this
  set m := k * (k - 1) / 2
  have hDetAux4 : μ ^ k ≤ (4 / 3) ^ m * mulSpec.det := hProdBound.trans hU
  have hDetAux : 0 ≤ mulSpec.det := by
    have h1 : 0 < (4 / 3 : ℝ) ^ m * mulSpec.det := (pow_pos hμ k).trans_le hDetAux4
    exact (pos_of_mul_pos_right h1 (by positivity)).le
  have hlog : 0 ≤ log (invariantSize (W.map (Int.castRingHom ℂ))) :=
    Real.log_nonneg (one_le_invariant_size_of_integral W hΔ)
  have hsμ : log (invariantSize (W.map (Int.castRingHom ℂ))) ≤ (d : ℝ) * s * μ := by
    rw [hMuDef, ← mul_assoc, mul_assoc (d : ℝ), mul_comm (s : ℝ), ← mul_assoc,
      mul_one_div_cancel hdNonneg.ne', one_mul]
    exact hsize
  have hPowBound8 : log (invariantSize (W.map (Int.castRingHom ℂ))) ^ k ≤ ((d : ℝ) * s) ^ k * μ ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog hsμ k
  have hFourthPower : (4 / 3 : ℝ) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  rw [hreg]
  unfold regulatorBoundConstant
  push_cast
  calc log (invariantSize (W.map (Int.castRingHom ℂ))) ^ k ≤ ((d : ℝ) * s) ^ k * μ ^ k := hPowBound8
    _ ≤ ((d : ℝ) * s) ^ k * ((4 / 3) ^ m * mulSpec.det) :=
        mul_le_mul_of_nonneg_left hDetAux4 (by positivity)
    _ ≤ ((d : ℝ) * s) ^ k * (2 ^ m * mulSpec.det) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFourthPower hDetAux) (by positivity)
    _ = 2 ^ m * ((d : ℝ) * s) ^ k * mulSpec.det := by ring

end ArithmeticResults
